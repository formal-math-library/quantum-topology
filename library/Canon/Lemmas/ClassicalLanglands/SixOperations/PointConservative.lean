import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedSupport
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointConservativeComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.RegularKoszulKashiwara
import Mathlib.RingTheory.Nakayama

/-!
# Points detect holonomic modules

For finitely many holonomic modules over the operators of a smooth algebra `A` with coordinates,
not all zero, there are a basic open `D(g)` on which some of them is nonzero, a closed point `m`
of it and functions `y` vanishing at `m`, such that on each of the localised modules each `y`
maps the common kernel of those before it onto itself and the common kernel `K` of all of them
has `m K ≠ K` unless the module is zero.  With the modules the cohomology of a bounded complex
this says that some derived point fibre of the complex is nonzero: by
`DerivedCategory.not_prop_of_coregular` a triangulated class whose members have
`m X = X` for their top cohomology `X` does not contain the localised complex.

## Main results

* `DerivedGeometry.CoordinateSystem.exists_point_smul_torsionBySet_ne`
-/

noncomputable section

universe u

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}

/-- A finite product of modules of small characteristic dimension has small characteristic
dimension. -/
theorem HasCharDimLE.pi_fin [IsNoetherianRing R] {d : ℕ} : ∀ {N : ℕ}
    (M : Fin (N + 1) → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module D (M i)],
    (∀ i, Φ.HasCharDimLE (M i) d) → Φ.HasCharDimLE (∀ i, M i) d
  | 0, M, _, _, h =>
    (h 0).of_surjective (LinearMap.pi (Fin.cases LinearMap.id fun i => i.elim0)) fun x =>
      ⟨x 0, funext fun i => by obtain rfl : i = 0 := Fin.fin_one_eq_zero i; rfl⟩
  | N + 1, M, _, _, h =>
    (h 0).of_exact (pi_fin (fun i => M i.succ) fun i => h i.succ)
      (LinearMap.single D M 0) (LinearMap.ker_eq_bot.1 (LinearMap.ker_single D M 0))
      (LinearMap.pi fun i => LinearMap.proj i.succ)
      (fun x => ⟨Fin.cons (α := M) 0 x, funext fun i => Fin.cons_succ (α := M) 0 x i⟩)
      fun x => ⟨fun hx => ⟨x 0, funext (Fin.cases (by simp) fun i => by
          simpa using (congrFun hx i).symm)⟩,
        fun ⟨a, ha⟩ => funext fun i => by simp [← ha]⟩

variable {R' D' : Type u} [CommRing R'] [Ring D'] [Algebra R R'] {S : Submonoid R}
  {Ψ : DifferentialFrame R' D' n} {ψ : D →+* D'}

/-- A finite product of localisations is a localisation of the product. -/
theorem IsModuleLocalization.pi {ι : Type*} [Fintype ι] [Nonempty ι] {M M' : ι → Type u}
    [∀ i, AddCommGroup (M i)] [∀ i, Module D (M i)] [∀ i, AddCommGroup (M' i)]
    [∀ i, Module D' (M' i)] {ℓ : ∀ i, M i →+ M' i}
    (h : ∀ i, IsModuleLocalization S Φ Ψ ψ (ℓ i)) :
    IsModuleLocalization S Φ Ψ ψ (AddMonoidHom.pi fun i => (ℓ i).comp (Pi.evalAddMonoidHom M i)) where
  toIsFrameLocalization := (h (Classical.arbitrary ι)).toIsFrameLocalization
  map_smul P m := funext fun i => (h i).map_smul P (m i)
  surj y := by
    classical
    choose s hs m hm using fun i => (h i).surj (y i)
    refine ⟨∏ i, s i, prod_mem fun i _ => hs i,
      fun i => Φ.coeff (∏ j ∈ Finset.univ.erase i, s j) • m i, funext fun i => ?_⟩
    show Ψ.coeff (algebraMap R R' (∏ i, s i)) • y i = ℓ i (Φ.coeff _ • m i)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, map_mul, mul_smul, hm i,
      (h i).coeff_smul]
  exists_of_eq_zero m hm := by
    classical
    choose s hs h₀ using fun i => (h i).exists_of_eq_zero (m i) (congrFun hm i)
    refine ⟨∏ i, s i, prod_mem fun i _ => hs i, funext fun i => ?_⟩
    show Φ.coeff (∏ i, s i) • m i = 0
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_smul, h₀, smul_zero]

end DifferentialFrame

namespace DerivedGeometry.CoordinateSystem

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- The functions act on a module over the operators. -/
abbrev functionModule (M : Type u) [AddCommGroup M] [Module (differentialOperators k A) M] {n : ℕ}
    (c : CoordinateSystem k A (Fin n)) : Module A M :=
  Module.compHom M c.differentialFrame.coeff

/-- **Points detect holonomic modules.** -/
theorem exists_point_smul_torsionBySet_ne [Algebra.FiniteType k A] [Algebra.Smooth k A] {n : ℕ}
    (c : CoordinateSystem k A (Fin n)) {N : ℕ} (M : Fin (N + 1) → Type u)
    [∀ q, AddCommGroup (M q)] [∀ q, Module (differentialOperators k A) (M q)]
    (hM : ∀ q, c.differentialFrame.HasCharDimLE (M q) n) (hne : ∃ q, Nontrivial (M q)) :
    ∃ g : A, ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
      [IsLocalization.Away g B], ∃ m : Ideal B, m.IsMaximal ∧
        ∃ (d : ℕ) (y : Fin d → B), (∀ j, y j ∈ m) ∧
          ∀ (ψ : differentialOperators k A →+* differentialOperators k B)
            (M' : Fin (N + 1) → Type u) [∀ q, AddCommGroup (M' q)]
            [∀ q, Module (differentialOperators k B) (M' q)] (ℓ : ∀ q, M q →+ M' q),
            (∀ q, DifferentialFrame.IsModuleLocalization (Submonoid.powers g) c.differentialFrame
              (c.localization (Submonoid.powers g) B).differentialFrame ψ (ℓ q)) →
            (∃ q, Nontrivial (M' q)) ∧ ∀ q,
              letI := (c.localization (Submonoid.powers g) B).functionModule (M' q)
              (∀ (j : Fin d) (x : M' q), (∀ i < j, y i • x = 0) →
                ∃ v, (∀ i < j, y i • v = 0) ∧ y j • v = x) ∧
              (Nontrivial (M' q) → m • Submodule.torsionBySet B (M' q) (Set.range y) ≠
                Submodule.torsionBySet B (M' q) (Set.range y)) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨q₀, hq₀⟩ := hne
  have : Nontrivial (∀ q, M q) := Pi.nontrivial_at q₀
  obtain ⟨p, hp, ⟨m₀, hm₀⟩, hmin⟩ :=
    DifferentialFrame.exists_minimal_prime_support c.differentialFrame (M := ∀ q, M q)
  obtain ⟨q₁, hq₁⟩ : ∃ q, ∀ s ∉ p, c.differentialFrame.coeff s • m₀ q ≠ 0 := by
    by_contra! h
    choose s hs hs₀ using h
    refine hm₀ (∏ q, s q) (fun hmem => ?_) (funext fun q => ?_)
    · obtain ⟨q, -, hq⟩ := hp.prod_mem_iff.1 hmem
      exact hs q hq
    · show c.differentialFrame.coeff (∏ q, s q) • m₀ q = 0
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q), map_mul, mul_smul, hs₀, smul_zero]
  obtain ⟨g, r, d, h, hg, -, -, H⟩ := c.exists_adapted_support (M := ∀ q, M q)
    (DifferentialFrame.HasCharDimLE.pi_fin M hM) p ⟨m₀, hm₀⟩ hmin
  refine ⟨g, fun B _ _ _ _ _ => ?_⟩
  obtain ⟨c', -, hJ, H'⟩ := H B
  have hprime : c'.subspaceIdeal.IsPrime := hJ ▸ IsLocalization.isPrime_of_isPrime_disjoint
    (Submonoid.powers g) B p hp ((Ideal.disjoint_powers_iff_notMem_of_isPrime _).2 hg)
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal _ hprime.ne_top
  refine ⟨m, hm, d, fun j => c'.slice.coord j,
    fun j => hJm (Ideal.subset_span ⟨j, rfl⟩), fun ψ M' _ _ ℓ hℓ => ?_⟩
  let Ψ := (c.localization (Submonoid.powers g) B).differentialFrame
  obtain ⟨-, htor, -, hfin, hfree, -⟩ := H' ψ (∀ q, M' q) _ (.pi hℓ)
  refine ⟨⟨q₁, (hℓ q₁).nontrivial (m := m₀ q₁) fun s hs => hq₁ s ?_⟩, fun q => ?_⟩
  · obtain ⟨i, rfl⟩ := hs
    exact fun hi => hg (hp.mem_of_pow_mem i hi)
  let := (c.localization (Submonoid.powers g) B).functionModule (M' q)
  let : Algebra ℚ B := ((algebraMap k B).comp (algebraMap ℚ k)).toAlgebra
  let : Module ℚ (M' q) := Module.compHom (M' q) (Ψ.coeff.comp (algebraMap ℚ B))
  have htorq : c'.slice.IsTorsion (M' q) := fun x j => by
    obtain ⟨a, ha⟩ := htor (Pi.single q x) j
    refine ⟨a, ?_⟩
    simpa using congrFun ha q
  refine ⟨fun j x hx => (c'.slice.isTorsionX_weyl htorq).exists_X_apply_eq {l | l < j}
    (lt_irrefl (a := j)) hx, fun hnt heq => ?_⟩
  -- the common kernel is finitely generated and torsion-free over the closed subset
  let K : Submodule B (M' q) := Submodule.torsionBySet B (M' q) (Set.range c'.slice.coord)
  have hmemK {x : M' q} : x ∈ K ↔ x ∈ c'.slice.kernel (M' q) :=
    (Submodule.mem_torsionBySet_iff _ _).trans ⟨fun hx j => hx ⟨_, j, rfl⟩,
      fun hx ⟨_, j, e⟩ => by subst e; exact hx j⟩
  let := kernelModule c' (∀ q, M' q)
  have hfg : K.FG := by
    obtain ⟨T, hT⟩ := hfin.fg_top
    refine ⟨T.image fun u : c'.slice.kernel (∀ q, M' q) => u.1 q, le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_⟩
    · intro x hx
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hx
      exact hmemK.2 fun j => congrFun (u.2 j) q
    have hx' : Pi.single q x ∈ c'.slice.kernel (∀ q, M' q) := fun j => funext fun i => by
      by_cases hi : i = q
      · subst hi
        simpa using hmemK.1 hx j
      · simp [Pi.single_eq_of_ne hi]
    suffices hs : ∀ u ∈ Submodule.span (B ⧸ c'.subspaceIdeal) (T : Set (c'.slice.kernel (∀ q, M' q))),
        ((u : c'.slice.kernel (∀ q, M' q)) : ∀ q, M' q) q ∈
          Submodule.span B ↑(T.image fun u : c'.slice.kernel (∀ q, M' q) => u.1 q) by
      have := hs ⟨_, hx'⟩ (hT ▸ Submodule.mem_top)
      simpa using this
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => exact Submodule.subset_span (Finset.mem_image_of_mem _ hu)
    | zero => exact zero_mem _
    | add u v _ _ hu hv => exact add_mem hu hv
    | smul a u _ hu =>
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      have e := congrFun (c'.slice.coe_coeff_smul b u) q
      exact e ▸ Submodule.smul_mem _ b hu
  obtain ⟨a, ha, hkill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m K hfg heq.ge
  have hamem : a ∉ c'.subspaceIdeal := fun hJa => hm.ne_top ((Ideal.eq_top_iff_one m).2
    (by simpa using m.sub_mem (hJm hJa) ha))
  have : Subsingleton (c'.slice.kernel (M' q)) := subsingleton_of_forall_eq 0 fun u => by
    have hu' : Pi.single q (u : M' q) ∈ c'.slice.kernel (∀ q, M' q) := fun j => funext fun i => by
      by_cases hi : i = q
      · subst hi
        simpa using u.2 j
      · simp [Pi.single_eq_of_ne hi]
    have h₀ : Ideal.Quotient.mk c'.subspaceIdeal a •
        (⟨_, hu'⟩ : c'.slice.kernel (∀ q, M' q)) = 0 := by
      refine Subtype.ext ((c'.slice.coe_coeff_smul a _).trans (funext fun i => ?_))
      by_cases hi : i = q
      · subst hi
        have := hkill u (hmemK.2 u.2)
        simp only [Pi.smul_apply, Pi.single_eq_same, ZeroMemClass.coe_zero, Pi.zero_apply]
        exact this
      · simp [Pi.single_eq_of_ne hi]
    rcases smul_eq_zero.1 h₀ with h₁ | h₁
    · exact (hamem (Ideal.Quotient.eq_zero_iff_mem.1 h₁)).elim
    · exact Subtype.ext (by simpa using congrFun (congrArg Subtype.val h₁) q)
  exact not_subsingleton (M' q) (c'.slice.components htorq).injective.subsingleton

end DerivedGeometry.CoordinateSystem

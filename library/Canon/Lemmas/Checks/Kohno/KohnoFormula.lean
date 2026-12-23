import Canon.Lemmas.Checks.Kohno.WittFormula
import Canon.Lemmas.Checks.LowerCentralRanks

/-!
# Kohno's formula for the lower central series of the pure braid group

Lima-Filho and Schenck (*Holonomy Lie algebras and the LCS formula for subarrangements of `A_n`*,
introduction) recall the formula `∏ (1 - t ^ k) ^ φ_k = ∏_{i < n} (1 - i t)` for the ranks `φ_k` of
the quotients of the lower central series of the pure braid group on `n` strands. Combing writes the
Drinfeld–Kohno Lie algebra, part by part, as the sum of the free Lie algebras on `i` generators for
`i < n`, and Witt's formula gives one factor for each of them.

* `Checks.KohnoFormula.nonempty_equiv_gradedPart_succ`: combing in one degree.
* `Checks.KohnoFormula.hasProd_pureBraidGroup`: Kohno's formula.
* `Checks.KohnoFormula.sum_divisors_finrank`: the numbers `d * φ_d` for the divisors `d` of `m` add
  up to the sum of the powers `i ^ m`.
-/

namespace Checks.KohnoFormula

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Group.LowerCentralGraded.commGroupQuot

section Graded

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- An element whose image under an injective map of degree zero is homogeneous is homogeneous. -/
theorem mem_of_map_mem {𝒱 : ℕ → Submodule K V} {𝒲 : ℕ → Submodule K W} (h𝒱 : ⨆ d, 𝒱 d = ⊤)
    (h𝒲 : iSupIndep 𝒲) {T : V →ₗ[K] W} (hT : Function.Injective T)
    (hdeg : ∀ d, ∀ v ∈ 𝒱 d, T v ∈ 𝒲 d) {v : V} {d : ℕ} (hv : T v ∈ 𝒲 d) : v ∈ 𝒱 d := by
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp
    (h𝒱 ▸ Submodule.mem_top : v ∈ ⨆ d, 𝒱 d)
  have h1 : (f.sum fun _ x => x) = f d + (f.erase d).sum fun _ x => x :=
    (Finsupp.add_sum_erase' f d (fun _ x => x) fun _ => rfl).symm
  have h2 : T ((f.erase d).sum fun _ x => x) = 0 := by
    refine Submodule.disjoint_def.mp (h𝒲 d) _ ?_ ?_
    · rw [h1, map_add] at hv
      exact (add_mem_cancel_left (hdeg d _ (hf d))).mp hv
    · rw [map_finsuppSum]
      refine Submodule.sum_mem _ fun e he => ?_
      rw [Finsupp.support_erase, Finset.mem_erase] at he
      refine Submodule.mem_iSup_of_mem e (Submodule.mem_iSup_of_mem he.1 ?_)
      rw [Finsupp.erase_ne he.1]
      exact hdeg e _ (hf e)
  rw [h1, hT (h2.trans (map_zero T).symm), add_zero]
  exact hf d

end Graded

variable (K : Type*) [Field K] [CharZero K] (n : ℕ)

/-- **Combing.** The part of degree `d` on `n + 1` strands is the sum of the part of degree `d` of
the free Lie algebra on the chords that end on the last strand and of the part of degree `d` on the
other strands. -/
theorem nonempty_equiv_gradedPart_succ (d : ℕ) :
    Nonempty ((FreeLieAlgebra.gradedPart K (Fin n) d × gradedPart K n d) ≃ₗ[K]
      gradedPart K (n + 1) d) := by
  have hne : ∀ {i j : Fin n}, i ≠ j → i.castSucc ≠ j.castSucc := fun h e =>
    h (Fin.castSucc_injective n e)
  -- the free part at the last strand
  let ρ := HorizontalAlgebra.lastStrandLie (K := K) (genFamily K (n := n + 1))
  have hρ : ∀ f, toChords K (n + 1) (ρ f) = HorizontalAlgebra.strandFree K (Fin.last n)
      (FreeLieAlgebra.toFreeAlgebra K (Fin n) f) := by
    have h : (toChords K (n + 1)).comp ρ =
        (HorizontalAlgebra.strandFree K (Fin.last n)).toLieHom.comp
          (FreeLieAlgebra.toFreeAlgebra K (Fin n)) := FreeLieAlgebra.hom_ext fun i => by
      rw [LieHom.comp_apply, HorizontalAlgebra.lastStrandLie_of,
        genFamily_of_ne K (Fin.castSucc_lt_last i).ne, toChords_gen, LieHom.comp_apply,
        FreeLieAlgebra.toFreeAlgebra_of]
      exact (HorizontalAlgebra.strandFree_last_ι i).symm
    exact LieHom.congr_fun h
  -- the other strands
  obtain ⟨ψ, hψ⟩ := exists_lieHom K (fun i j : Fin n => genFamily K i.castSucc j.castSucc)
    (fun i j _ => genFamily_comm K _ _)
    (fun i j l m hij hlm hil him hjl hjm => lie_genFamily_of_disjoint K _ _ _ _ (hne hij)
      (hne hlm) (hne hil) (hne him) (hne hjl) (hne hjm))
    (fun i j l hij hil hjl => lie_genFamily_add K _ _ _ (hne hij) (hne hil) (hne hjl))
  have hψ' : ∀ a, toChords K (n + 1) (ψ a) = HorizontalAlgebra.inclSucc K n (toChords K n a) := by
    have h : (toChords K (n + 1)).comp ψ =
        (HorizontalAlgebra.inclSucc K n).toLieHom.comp (toChords K n) :=
      lieHom_ext K fun i j hij => by
        rw [LieHom.comp_apply, hψ, genFamily_of_ne K (hne hij), toChords_gen, LieHom.comp_apply,
          toChords_gen]
        exact (HorizontalAlgebra.inclSucc_chord i j hij).symm
    exact LieHom.congr_fun h
  -- the removal of the last strand
  let π := HorizontalAlgebra.restrict K (Fin.castSucc : Fin n → Fin (n + 1))
    (Fin.castSucc_injective n)
  have hπρ : ∀ f, π (toChords K (n + 1) (ρ f)) = 0 := by
    have h : π.toLieHom.comp ((toChords K (n + 1)).comp ρ) = 0 := FreeLieAlgebra.hom_ext fun i => by
      rw [LieHom.comp_apply, LieHom.comp_apply, HorizontalAlgebra.lastStrandLie_of,
        genFamily_of_ne K (Fin.castSucc_lt_last i).ne, toChords_gen]
      exact HorizontalAlgebra.restrict_chord_of_notMem _ _ _ _ _ (Or.inr (by
        rintro ⟨a, ha⟩; exact (Fin.castSucc_lt_last a).ne ha))
    exact LieHom.congr_fun h
  have hπψ : ∀ a, π (toChords K (n + 1) (ψ a)) = toChords K n a := by
    have h : π.toLieHom.comp ((toChords K (n + 1)).comp ψ) = toChords K n :=
      lieHom_ext K fun i j hij => by
        rw [LieHom.comp_apply, LieHom.comp_apply, hψ, genFamily_of_ne K (hne hij), toChords_gen,
          toChords_gen]
        exact HorizontalAlgebra.restrict_chord _ _ i j (hne hij)
    exact LieHom.congr_fun h
  have hρinj : Function.Injective ρ := fun f g h =>
    FreeLieAlgebra.toFreeAlgebra_injective (HorizontalAlgebra.strandFree_injective (Fin.last n)
      (by rw [← hρ, ← hρ, h]))
  have hρd : ∀ e, ∀ f ∈ FreeLieAlgebra.gradedPart K (Fin n) e, ρ f ∈ gradedPart K (n + 1) e :=
    fun e f hf => mem_gradedPart_of_toChords_mem K (by
      rw [hρ]
      exact HorizontalAlgebra.strandFree_mem_gradedPart _
        (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart hf))
  have hψd : ∀ a ∈ gradedPart K n d, ψ a ∈ gradedPart K (n + 1) d := fun a ha =>
    mem_gradedPart_of_toChords_mem K (by
      rw [hψ']
      exact HorizontalAlgebra.inclSucc_mem_gradedPart (toChords_mem_gradedPart K ha))
  let T : (FreeLieAlgebra.gradedPart K (Fin n) d × gradedPart K n d) →ₗ[K]
      gradedPart K (n + 1) d :=
    LinearMap.coprod ((ρ : _ →ₗ[K] _).restrict (hρd d)) ((ψ : _ →ₗ[K] _).restrict hψd)
  have hT : ∀ x, (T x : DrinfeldKohnoLieAlgebra K (n + 1)) = ρ x.1 + ψ x.2 := fun x => rfl
  refine ⟨LinearEquiv.ofBijective T ⟨(injective_iff_map_eq_zero T).mpr ?_, ?_⟩⟩
  · rintro ⟨⟨f, hf⟩, ⟨a, ha⟩⟩ h
    have h1 : ρ f + ψ a = 0 := by rw [← hT (⟨f, hf⟩, ⟨a, ha⟩), h, ZeroMemClass.coe_zero]
    have h2 : a = 0 := toChords_injective K (by
      have h3 := hπρ f
      rw [eq_neg_of_add_eq_zero_left h1, map_neg, map_neg, hπψ, neg_eq_zero] at h3
      rw [h3, map_zero])
    rw [h2, map_zero, add_zero] at h1
    exact Prod.ext (Subtype.ext (hρinj (h1.trans (map_zero ρ).symm))) (Subtype.ext h2)
  · rintro ⟨y, hy⟩
    obtain ⟨f, x, hx, rfl⟩ := HorizontalAlgebra.exists_eq_lastStrandLie_add (genFamily K)
      (genFamily_comm K) (lie_genFamily_of_disjoint K) (lie_genFamily_add K) (lieSpan_genFamily K) y
    obtain ⟨a, rfl⟩ : ∃ a, ψ a = x := by
      have h : HorizontalAlgebra.otherStrandsLie (K := K) (genFamily K (n := n + 1)) ≤ ψ.range :=
        LieSubalgebra.lieSpan_le.mpr (by
          rintro _ ⟨i, j, hij, rfl⟩
          exact ⟨gen K i j hij, (hψ i j hij)⟩)
      exact h hx
    have ha : a ∈ gradedPart K n d := mem_gradedPart_of_toChords_mem K (by
      have h := HorizontalAlgebra.restrict_mem_gradedPart (Fin.castSucc : Fin n → Fin (n + 1))
        (Fin.castSucc_injective n) (toChords_mem_gradedPart K hy)
      rwa [map_add, map_add, hπρ, zero_add, hπψ] at h)
    have hf : f ∈ FreeLieAlgebra.gradedPart K (Fin n) d :=
      mem_of_map_mem FreeLieAlgebra.iSup_gradedPart
        (DirectSum.Decomposition.isInternal
          (HorizontalAlgebra.gradedPart K (n + 1))).submodule_iSupIndep
        (T := ((toChords K (n + 1)).comp ρ : _ →ₗ[K] _))
        ((toChords_injective K).comp hρinj)
        (fun e g hg => toChords_mem_gradedPart K (hρd e g hg))
        (toChords_mem_gradedPart K ((add_mem_cancel_right (hψd a ha)).mp hy))
    exact ⟨(⟨f, hf⟩, ⟨a, ha⟩), Subtype.ext (hT _)⟩

omit [CharZero K] in
/-- On no strands the Drinfeld–Kohno Lie algebra is zero. -/
theorem subsingleton_zero : Subsingleton (DrinfeldKohnoLieAlgebra K 0) := by
  have h : {x : DrinfeldKohnoLieAlgebra K 0 | ∃ i j, i ≠ j ∧ x = genFamily K i j} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  have h1 := lieSpan_genFamily K (n := 0)
  rw [h, LieSubalgebra.span_empty] at h1
  exact ⟨fun a b => by
    rw [(LieSubalgebra.mem_bot a).mp (h1 ▸ LieSubalgebra.mem_top a),
      (LieSubalgebra.mem_bot b).mp (h1 ▸ LieSubalgebra.mem_top b)]⟩

/-- The homogeneous parts are finite-dimensional. -/
instance finite_gradedPart (d : ℕ) : Module.Finite K (gradedPart K n d) := by
  induction n with
  | zero =>
    have := subsingleton_zero K
    infer_instance
  | succ n ih =>
    obtain ⟨e⟩ := nonempty_equiv_gradedPart_succ K n d
    exact Module.Finite.equiv e

/-- One more strand adds to the dimension of the part of degree `d` that of the free Lie algebra on
`n` generators in this degree. -/
theorem finrank_gradedPart_succ (d : ℕ) : Module.finrank K (gradedPart K (n + 1) d) =
    Module.finrank K (gradedPart K n d) +
      Module.finrank K (FreeLieAlgebra.gradedPart K (Fin n) d) := by
  obtain ⟨e⟩ := nonempty_equiv_gradedPart_succ K n d
  rw [← e.finrank_eq, Module.finrank_prod, add_comm]

/-- The dimensions of the parts of the Drinfeld–Kohno Lie algebra on `n` strands are the exponents
in `∏ (1 - t ^ d) ^ φ d = ∏_{i < n} (1 - i t)`. -/
theorem X_pow_dvd_prod_sub (m : ℕ) : PowerSeries.X ^ (m + 1) ∣
    ∏ d ∈ Finset.Icc 1 m, (1 - PowerSeries.X ^ d) ^ Module.finrank K (gradedPart K n d) -
      ∏ i ∈ Finset.range n, (1 - (i : PowerSeries ℤ) * PowerSeries.X) := by
  induction n with
  | zero =>
    have := subsingleton_zero K
    simp [Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    have h := dvd_mul_sub_mul ih (WittFormula.X_pow_dvd_prod_sub K (Fin n) m)
    rw [Nat.card_fin, ← Finset.prod_range_succ, ← Finset.prod_mul_distrib] at h
    simpa only [finrank_gradedPart_succ, pow_add _ (Module.finrank K _)] using h

/-- The sums over divisors of the dimensions are power sums. -/
theorem sum_divisors_finrank {m : ℕ} (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, d * Module.finrank K (gradedPart K n d) = ∑ i ∈ Finset.range n, i ^ m := by
  induction n with
  | zero =>
    have := subsingleton_zero K
    simp [Module.finrank_zero_of_subsingleton]
  | succ n ih =>
    simp only [finrank_gradedPart_succ, mul_add, Finset.sum_add_distrib, ih,
      WittFormula.sum_divisors_finrank K (Fin n) hm, Nat.card_fin, Finset.sum_range_succ]

open scoped PowerSeries.WithPiTopology in
/-- **Kohno's formula** for the ranks `φ_k` of the lower central series of the pure braid group on
`n` strands: `∏ (1 - t ^ k) ^ φ_k = ∏_{i < n} (1 - i t)`. -/
theorem hasProd_pureBraidGroup :
    HasProd (fun k : ℕ+ => (1 - PowerSeries.X ^ (k : ℕ) : PowerSeries ℤ) ^
        Module.finrank ℤ (Group.LowerCentralGraded.Piece (Braid.PureBraidGroup n) k))
      (∏ i ∈ Finset.range n, (1 - (i : PowerSeries ℤ) * PowerSeries.X)) := by
  simp only [LowerCentralRanks.finrank_pureBraidGroup]
  exact PowerProducts.hasProd_of_dvd (w := fun k => Module.finrank ℚ (gradedPart ℚ n k))
    (X_pow_dvd_prod_sub ℚ n)

end Checks.KohnoFormula

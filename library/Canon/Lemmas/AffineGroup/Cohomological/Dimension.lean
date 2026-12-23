/-
Finite cohomological dimension of affine groups in characteristic zero.
-/
import Canon.Lemmas.AffineGroup.Cohomological.Covering
import Canon.Lemmas.AffineGroup.Cohomological.FreeModule
import Canon.Lemmas.AffineGroup.Cohomological.ModuleLocalization
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Mathlib.CategoryTheory.Abelian.Injective.Dimension

/-!
# Finite cohomological dimension

Let `A` be a comodule algebra with finitely many semi-invariants without common zero whose
localisations have total integrals.  An equivariant module has injective dimension less than
their number, by induction through the localisation sequence of one of them.  If `A` also has a
normalised invariant functional, every comodule is a summand of an equivariant module, so the
same bound holds for every comodule.  For an affine group of finite type in characteristic zero
the coordinate ring of an ambient `GL_n` is such an algebra.

## Main results

* `RightComodule.IsAlgebraCoaction.hasInjectiveDimensionLT`: the bound.
* `AffineGroup.exists_hasInjectiveDimensionLT`: finite cohomological dimension.
-/

noncomputable section

open TensorProduct CategoryTheory Limits

universe u

namespace Comod

variable {k A : Type u} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- A sequence of comodules that is short exact on vectors is short exact. -/
theorem shortExact_mk {X Y Z : Comod.{u, u, u} k A} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : Function.Exact (Hom.toLinearMap f) (Hom.toLinearMap g))
    (hf : Function.Injective (Hom.toLinearMap f)) (hg : Function.Surjective (Hom.toLinearMap g)) :
    (ShortComplex.mk f g (hom_ext hfg.linearMap_comp_eq_zero)).ShortExact := by
  have _ : Mono f := (forget k A).mono_of_mono_map ((ModuleCat.mono_iff_injective _).mpr hf)
  have _ : Epi g := (forget k A).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).mpr hg)
  exact
    { exact := (ShortComplex.exact_map_iff_of_faithful _ (forget k A)).mp
        ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hfg) }

end Comod

namespace RightComodule

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- An equivariant module killed elementwise by powers of the members of a set which, together
with the members of a list of semi-invariants whose localisations have total integrals,
generates the unit ideal, has injective dimension less than the length of the list. -/
theorem EquivariantModule.hasInjectiveDimensionLT (hP : P.IsAlgebraCoaction) (l : List A)
    (hl : ∀ q ∈ l, ∃ (hq : P.IsSemiInvariant q) (φ : H →ₗ[k] Localization.Away q),
      (hP.away (Localization.Away q) q hq).IsTotalIntegral φ)
    (J : Set A) (hJ : Ideal.span ({x | x ∈ l} ∪ J) = ⊤) (M : EquivariantModule P)
    (hM : ∀ a ∈ J, ∀ m : M.comod.carrier, ∃ n : ℕ, a ^ n • m = 0) :
    HasInjectiveDimensionLT M.comod l.length := by
  induction l generalizing J M with
  | nil =>
    have hJ' : Ideal.span J = ⊤ := by simpa using hJ
    have h0 : ∀ m : M.comod.carrier, m = 0 := by
      intro m
      let I : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A M.comod.carrier m)
      have hle : Ideal.span J ≤ I.radical := Ideal.span_le.mpr fun a ha ↦ by
        obtain ⟨n, hn⟩ := hM a ha m
        exact ⟨n, by simpa [I] using hn⟩
      obtain ⟨n, hn⟩ := hle (hJ'.ge (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A)))
      simpa [I] using hn
    exact ((IsZero.iff_id_eq_zero M.comod).mpr (Comod.hom_ext
      (LinearMap.ext fun m ↦ h0 m))).hasInjectiveDimensionLT_zero
  | cons q l ih =>
    obtain ⟨hq, φ, hφ⟩ := hl q (List.mem_cons_self ..)
    obtain ⟨M', M₀, e, i, hiker, hicoker, hinj⟩ := exists_away hP M hq
    have hM₀ : Injective M₀.comod := Injective.of_iso e.symm (M'.injective hφ)
    obtain ⟨T, j, hjinj, hjr⟩ := exists_kernel i
    obtain ⟨I, p, hps, hpk⟩ := exists_cokernel j
    obtain ⟨Q, r, hrs, hrk⟩ := exists_cokernel i
    have hl' : ∀ x ∈ l, ∃ (hx : P.IsSemiInvariant x) (φ : H →ₗ[k] Localization.Away x),
        (hP.away (Localization.Away x) x hx).IsTotalIntegral φ :=
      fun x hx ↦ hl x (List.mem_cons_of_mem q hx)
    have hspan : Ideal.span ({x | x ∈ l} ∪ insert q J) = ⊤ := by
      refine top_unique (hJ.ge.trans (Ideal.span_mono ?_))
      rintro x (hx | hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr (Set.mem_insert _ _)
        · exact Or.inl hx
      · exact Or.inr (Set.mem_insert_of_mem q hx)
    -- the kernel of the localisation
    have hT : HasInjectiveDimensionLT T.comod l.length := by
      refine ih hl' (insert q J) hspan T fun a ha t ↦ ?_
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · obtain ⟨n, hn⟩ := hiker (j.toLinearMap t)
          (LinearMap.mem_ker.mp (hjr.le (LinearMap.mem_range_self _ t)))
        exact ⟨n, hjinj (by rw [map_smul, hn, map_zero])⟩
      · obtain ⟨n, hn⟩ := hM a ha (j.toLinearMap t)
        exact ⟨n, hjinj (by rw [map_smul, hn, map_zero])⟩
    -- the cokernel of the localisation
    have hQ : HasInjectiveDimensionLT Q.comod l.length := by
      refine ih hl' (insert q J) hspan Q fun a ha z ↦ ?_
      obtain ⟨y, rfl⟩ := hrs z
      obtain ⟨n, x, hx⟩ := hicoker y
      have hzero : ∀ x', r.toLinearMap (i.toLinearMap x') = 0 := fun x' ↦
        LinearMap.mem_ker.mp (hrk.ge (LinearMap.mem_range_self _ x'))
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact ⟨n, by rw [← map_smul, ← hx, hzero]⟩
      · obtain ⟨m, hm⟩ := hM a ha x
        have hay : a ^ m • y = 0 :=
          hinj n _ (by rw [smul_comm, ← hx, ← map_smul, hm, map_zero])
        exact ⟨m, by rw [← map_smul, hay, map_zero]⟩
    -- the image of the localisation
    have hker : ∀ x, p.toLinearMap x = 0 ↔ i.toLinearMap x = 0 := fun x ↦ by
      rw [← LinearMap.mem_ker, hpk, hjr, LinearMap.mem_ker]
    let im : I.comod.carrier →ₗ[A] M₀.comod.carrier :=
      (LinearMap.ker p.toLinearMap).liftQ i.toLinearMap
          (fun x hx ↦ LinearMap.mem_ker.mpr ((hker x).mp hx)) ∘ₗ
        (p.toLinearMap.quotKerEquivOfSurjective hps).symm.toLinearMap
    have him : ∀ x, im (p.toLinearMap x) = i.toLinearMap x := fun x ↦ by
      simp [im]
    have himc : M₀.comod.coact ∘ₗ im.restrictScalars k =
        (im.restrictScalars k).rTensor H ∘ₗ I.comod.coact := by
      refine LinearMap.ext fun z ↦ ?_
      obtain ⟨x, rfl⟩ := hps z
      have hp' := LinearMap.congr_fun p.comm x
      have hi' := LinearMap.congr_fun i.comm x
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars] at hp' hi' ⊢
      rw [hp', him, hi', ← LinearMap.rTensor_comp_apply]
      congr 2
      exact LinearMap.ext fun y ↦ (him y).symm
    let imh : I.comod ⟶ M₀.comod := Comod.ofHom (im.restrictScalars k) himc
    have himinj : Function.Injective im := (injective_iff_map_eq_zero im).mpr fun z hz ↦ by
      obtain ⟨x, rfl⟩ := hps z
      exact (hker x).mpr ((him x).symm.trans hz)
    have hex₂ : Function.Exact (Comod.Hom.toLinearMap imh) (Comod.Hom.toLinearMap r.toComod) := by
      intro y
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := hrk.le (LinearMap.mem_ker.mpr hy)
        exact ⟨p.toLinearMap x, (him x).trans hx⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨x, rfl⟩ := hps z
        exact LinearMap.mem_ker.mp (hrk.ge ⟨x, (him x).symm⟩)
    have hex₁ : Function.Exact (Comod.Hom.toLinearMap j.toComod)
        (Comod.Hom.toLinearMap p.toComod) := fun x ↦
      ⟨fun hx ↦ hpk.le (LinearMap.mem_ker.mpr hx), fun hx ↦ LinearMap.mem_ker.mp (hpk.ge hx)⟩
    have hI : HasInjectiveDimensionLT I.comod (l.length + 1) :=
      (Comod.shortExact_mk imh r.toComod hex₂ himinj hrs).hasInjectiveDimensionLT_X₁
        l.length hQ (hasInjectiveDimensionLT_of_ge M₀.comod 1 _ (Nat.le_add_left 1 _))
    exact (Comod.shortExact_mk j.toComod p.toComod hex₁ hjinj hps).hasInjectiveDimensionLT_X₂
      (l.length + 1) (hasInjectiveDimensionLT_of_ge T.comod l.length _ (Nat.le_succ _)) hI

/-- The bound for all comodules. -/
theorem IsAlgebraCoaction.hasInjectiveDimensionLT (hP : P.IsAlgebraCoaction) (φ : A →ₗ[k] k)
    (hφ1 : φ 1 = 1)
    (hφ : ∀ a, TensorProduct.lid k H (φ.rTensor H (P.coact a)) = φ a • (1 : H))
    (s : Finset A) (hs : Ideal.span (s : Set A) = ⊤)
    (hst : ∀ q ∈ s, ∃ (hq : P.IsSemiInvariant q) (φ : H →ₗ[k] Localization.Away q),
      (hP.away (Localization.Away q) q hq).IsTotalIntegral φ)
    (V : Comod.{u, u, u} k H) : HasInjectiveDimensionLT V s.card := by
  obtain ⟨M, ⟨hret⟩⟩ := EquivariantModule.exists_free_retract hP φ hφ1 hφ V
  have : HasInjectiveDimensionLT M.comod s.card := by
    rw [← Finset.length_toList]
    refine EquivariantModule.hasInjectiveDimensionLT hP s.toList
      (fun q hq ↦ hst q (Finset.mem_toList.mp hq)) ∅ ?_ M fun a ha ↦ ha.elim
    simpa using hs
  exact hret.hasInjectiveDimensionLT s.card

end RightComodule

namespace AffineGroup

/-- An affine group of finite type over a field of characteristic zero has finite cohomological
dimension: one bound holds for the injective dimensions of all its representations. -/
theorem exists_hasInjectiveDimensionLT (k H : Type u) [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] :
    ∃ N : ℕ, ∀ V : Comod.{u, u, u} k H, HasInjectiveDimensionLT V (N + 1) := by
  obtain ⟨d, c, hc, htop⟩ := HopfAlgebra.exists_comatrix_adjoin_eq_top (k := k) (H := H)
  obtain ⟨φ, hφ1, hφ⟩ := exists_invariant_functional hc
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  obtain ⟨s, hs, hst⟩ := exists_finset_semiInvariant_totalIntegral hc htop
  refine ⟨s.card, fun V ↦ ?_⟩
  have := (isAlgebraCoaction_coordComodule hc).hasInjectiveDimensionLT φ hφ1 hφ s hs hst V
  exact hasInjectiveDimensionLT_of_ge V s.card (s.card + 1) (Nat.le_succ _)

end AffineGroup

/-
Maximal tori of affine algebraic groups in characteristic zero and their Lie algebras.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylAction
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Criterion
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Torus
import Canon.Lemmas.SatakeCategory.DualGroup.MaximalTorus
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Maximal tori

A maximal toral subspace of the Lie algebra gives a maximal torus, and for a maximal torus `T`
a semisimple element commuting with `t = Lie T` lies in `t`. The centraliser of `t` is therefore
nilpotent, and in a connected reductive group a nilpotent element of it is orthogonal for the
Killing form to the whole Lie algebra, hence central, hence zero: the centraliser of `t` is `t`.

## Main results

* `HopfAlgebra.exists_minimal_isTorus_ker`: maximal tori exist.
* `HopfAlgebra.semisimplePart_mem_range_map`: semisimple parts of elements commuting with `t`.
* `HopfAlgebra.IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero`: the centraliser of `t`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

universe u v w

/-- An endomorphism whose eigenvectors span a finite-dimensional space is semisimple. -/
theorem Module.End.isSemisimple_of_top_le_iSup_eigenspace {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {f : Module.End K V}
    (h : ⊤ ≤ ⨆ μ, f.eigenspace μ) : f.IsSemisimple := by
  let S := (f.finite_hasEigenvalue).toFinset
  let p : Polynomial K := ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)
  have hp : Squarefree p := (Polynomial.separable_prod_X_sub_C_iff'.2
    fun _ _ _ _ hxy ↦ hxy).squarefree
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp (LinearMap.ker_eq_top.1 ?_)
  refine top_le_iff.1 (h.trans (iSup_le fun μ x hx ↦ ?_))
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hv : f.HasEigenvector μ x := ⟨hx, hx0⟩
    rw [LinearMap.mem_ker, Module.End.aeval_apply_of_hasEigenvector hv, Polynomial.eval_prod,
      Finset.prod_eq_zero ((f.finite_hasEigenvalue).mem_toFinset.2
        (Module.End.hasEigenvalue_of_hasEigenvector hv)) (by simp), zero_smul]

namespace FDComod

open HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] (φ : H →ₐc[k] AddMonoidAlgebra k X) (M : FDComod k H)

/-- The Lie algebra of a torus acts semisimply. -/
theorem isSemisimple_lieAction_map (x : PointDerivation k (AddMonoidAlgebra k X)) :
    (M.lieAction (PointDerivation.map φ x)).IsSemisimple := by
  refine Module.End.isSemisimple_of_top_le_iSup_eigenspace ?_
  rw [← FDComod.iSup_weightSpace φ M]
  exact iSup_le fun χ v hv ↦ Submodule.mem_iSup_of_mem (characterDifferential χ x)
    (Module.End.mem_eigenspace_iff.2 (action_map_apply_of_mem_weightSpace φ M hv x))

/-- The Lie algebra of a torus acts by commuting maps. -/
theorem commute_lieAction_map (x y : PointDerivation k (AddMonoidAlgebra k X)) :
    Commute (M.lieAction (PointDerivation.map φ x)) (M.lieAction (PointDerivation.map φ y)) := by
  refine LinearMap.ext fun v ↦ ?_
  have hv : v ∈ ⨆ χ, weightSpace φ M χ := FDComod.iSup_weightSpace φ M ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem χ w hw =>
    have h : ∀ z, M.lieAction (PointDerivation.map φ z) w = characterDifferential χ z • w :=
      action_map_apply_of_mem_weightSpace φ M hw
    simp only [Module.End.mul_apply, h, map_smul]
    exact smul_comm _ _ _
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]

variable {M}

/-- Generating coefficients make the action of the Lie algebra faithful. -/
theorem lieAction_injective (hM : Algebra.adjoin k (coeffSpan M : Set H) = ⊤) :
    Function.Injective M.lieAction :=
  (injective_iff_map_eq_zero _).2 fun _ h ↦ eq_zero_of_action_eq_zero hM h

end FDComod

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X]

/-- An element acting semisimply on a comodule with generating coefficients is its own semisimple
part. -/
theorem semisimplePart_eq_of_isSemisimple {M : FDComod k H}
    (hM : Algebra.adjoin k (FDComod.coeffSpan M : Set H) = ⊤) {ξ : PointDerivation k H}
    (hss : (M.lieAction ξ).IsSemisimple) : ξ.semisimplePart = ξ :=
  FDComod.lieAction_injective hM <| Module.End.ext_maxGenEigenspace
    (Module.End.iSup_maxGenEigenspace_eq_top _) fun a v hv ↦ by
      rw [FDComod.lieAction_semisimplePart_apply M ξ hv]
      rw [hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
        Module.End.mem_eigenspace_iff] at hv
      exact hv.symm

omit [CharZero k] [IsAlgClosed k] in
/-- The Lie algebra of a torus is commutative. -/
theorem lie_map_map (φ : H →ₐc[k] AddMonoidAlgebra k X)
    (x y : PointDerivation k (AddMonoidAlgebra k X)) :
    ⁅PointDerivation.map φ x, PointDerivation.map φ y⁆ = 0 := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  refine FDComod.lieAction_injective hM ?_
  rw [map_zero, LieHom.map_lie, ← commute_iff_lie_eq]
  exact M.commute_lieAction_map φ x y

/-- The Lie algebra of a torus is toral. -/
theorem isToral_range_map (φ : H →ₐc[k] AddMonoidAlgebra k X) :
    PointDerivation.IsToral (LinearMap.range (PointDerivation.map φ).toLinearMap) where
  lie_eq_zero := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact lie_map_map φ x y
  semisimplePart_eq := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
    exact semisimplePart_eq_of_isSemisimple hM (M.isSemisimple_lieAction_map φ x)

/-- A toral subspace lies in the Lie algebra of its torus. -/
theorem _root_.HopfAlgebra.PointDerivation.IsToral.le_range_map
    {t : Submodule k (PointDerivation k H)} (ht : PointDerivation.IsToral t) :
    t ≤ LinearMap.range (PointDerivation.map (toralTorusMap ht)).toLinearMap := by
  intro ξ hξ
  let l : toralCharacters ht →+ k :=
    AddMonoidHom.mk' (fun χ ↦ (χ : Module.Dual k t) ⟨ξ, hξ⟩) fun _ _ ↦ rfl
  rw [← range_torusLieHom]
  refine ⟨l, PointDerivation.ext fun f ↦ ?_⟩
  rw [torusLieHom_apply]
  refine LinearMap.congr_fun (ext_functionWeightSpace ht
    (a := PointDerivation.toForm k H (torusLie (toralTorusMap ht) l))
    (b := PointDerivation.toForm k H ξ) fun χ u hu ↦ ?_) f
  have h1 : PointDerivation.toForm k H ξ u = χ ⟨ξ, hξ⟩ * counit (R := k) u := by
    rw [← smul_eq_mul, ← map_smul, ← mem_functionWeightSpace.1 hu ⟨ξ, hξ⟩,
      invariantDerivation_apply, counit_formTranslate]
  rw [toForm_torusLie, h1]
  by_cases h0 : counit (R := k) u = 0
  · rw [toralTorusMap_of_counit_eq_zero ht hu h0, map_zero, h0, mul_zero]
  · rw [toralTorusMap_of_mem ht ⟨χ, u, hu, h0⟩ hu, characterForm_single, mul_comm]
    rfl

/-- The characters of the torus of a toral subspace form a lattice. -/
theorem free_finite_toralCharacters {t : Submodule k (PointDerivation k H)}
    (ht : PointDerivation.IsToral t) :
    Module.Free ℤ (toralCharacters ht) ∧ Module.Finite ℤ (toralCharacters ht) := by
  have : Module.Finite ℤ (toralCharacters ht) :=
    Module.Finite.iff_addGroup_fg.2 (fg_toralCharacters ht)
  have : IsAddTorsionFree (toralCharacters ht) := ⟨fun n hn χ ψ h ↦ Subtype.ext (LinearMap.ext
    fun x ↦ mul_left_cancel₀ (Nat.cast_ne_zero.2 hn : (n : k) ≠ 0)
      (by simpa [nsmul_eq_mul] using LinearMap.congr_fun (congrArg Subtype.val h) x))⟩
  exact ⟨Module.free_of_finite_type_torsion_free', inferInstance⟩

/-- The Lie algebra of a torus given by its ideal is toral. -/
theorem isToral_idealLie {J : Ideal H} [J.IsHopfIdeal k]
    (hJ : IsOppositeBorelPair.IsTorus k J) :
    PointDerivation.IsToral (idealLie k J).toSubmodule := by
  obtain ⟨-, _, hspan⟩ := hJ
  let Γ := GroupLike k (H ⧸ J)
  let L : MonoidAlgebra k Γ →ₐc[k] (H ⧸ J) :=
    MonoidAlgebra.liftGroupLikeBialgHom (R := k) (A := H ⧸ J)
  have hLc : ∀ p, L p = Finsupp.linearCombination k (GroupLike.val : Γ → H ⧸ J)
      (MonoidAlgebra.coeffLinearEquiv k p) := fun p ↦ by
    induction p using MonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single g c => simp [L, MonoidAlgebra.liftGroupLikeBialgHom, BialgHom.ofAlgHom, Algebra.smul_def]
  have hL : Function.Bijective L := by
    refine ⟨fun p q h ↦ ?_, fun x ↦ ?_⟩
    · rw [hLc, hLc] at h
      exact (MonoidAlgebra.coeffLinearEquiv k).injective (linearIndep_groupLikeVal h)
    · have hx : x ∈ Submodule.span k {g : H ⧸ J | IsGroupLikeElem k g} :=
        hspan ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem g hg =>
        exact ⟨MonoidAlgebra.single (⟨g, hg⟩ : Γ) 1, by
          simp [hLc]⟩
      | zero => exact ⟨0, map_zero _⟩
      | add a b _ _ ha hb =>
        obtain ⟨p, rfl⟩ := ha
        obtain ⟨q, rfl⟩ := hb
        exact ⟨p + q, map_add _ _ _⟩
      | smul c a _ ha =>
        obtain ⟨p, rfl⟩ := ha
        exact ⟨c • p, map_smul _ _ _⟩
  let ψ : H →ₐc[k] AddMonoidAlgebra k (Additive (GroupLike k (H ⧸ J))) :=
    ((MonoidAlgebra.toAdditiveBialgEquiv k k (GroupLike k (H ⧸ J))).toBialgHom.comp
      (BialgEquiv.ofBijective L hL).symm.toBialgHom).comp
      (Bialgebra.Quotient.mkBialgHom J)
  have hψ : Function.Surjective ψ :=
    ((MonoidAlgebra.toAdditiveBialgEquiv k k _).surjective.comp
      (BialgEquiv.ofBijective L hL).symm.surjective).comp Ideal.Quotient.mk_surjective
  have hle : (idealLie k J).toSubmodule ≤ LinearMap.range
      (PointDerivation.map (H' := AddMonoidAlgebra k (Additive Γ)) ψ).toLinearMap := by
    intro ξ hξ
    rw [← range_torusLieHom]
    exact mem_range_torusLieHom_of_forall_ker hψ fun a ha ↦ hξ a (Ideal.Quotient.eq_zero_iff_mem.1
      ((BialgEquiv.ofBijective L hL).symm.injective
        ((MonoidAlgebra.toAdditiveBialgEquiv k k _).injective (ha.trans (by simp)))))
  exact ⟨fun ξ hξ η hη ↦ (isToral_range_map ψ).lie_eq_zero ξ (hle hξ) η (hle hη),
    fun ξ hξ ↦ (isToral_range_map ψ).semisimplePart_eq ξ (hle hξ)⟩

omit [Algebra.FiniteType k H] in
/-- The kernel of a torus map lies in the ideal of a subspace of its Lie algebra. -/
theorem ker_le_generatedIdeal [Module.Free ℤ X] [Module.Finite ℤ X]
    (φ : H →ₐc[k] AddMonoidAlgebra k X) {s : Submodule k (PointDerivation k H)}
    (hs : s ≤ LinearMap.range (PointDerivation.map φ).toLinearMap) :
    RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X) ≤ generatedIdeal s :=
  ker_eq_generatedIdeal_range_map φ ▸ generatedIdeal_anti hs

/-- **Maximal tori exist.** -/
theorem exists_minimal_isTorus_ker :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
      (φ : H →ₐc[k] AddMonoidAlgebra k X), Function.Surjective φ ∧
      Minimal (IsOppositeBorelPair.IsTorus k)
        (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)) := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  have h0 : PointDerivation.IsToral (⊥ : Submodule k (PointDerivation k H)) :=
    ⟨fun ξ hξ η _ ↦ by rw [(Submodule.mem_bot k).1 hξ, zero_lie],
      fun ξ hξ ↦ semisimplePart_eq_of_isSemisimple hM (by
        rw [(Submodule.mem_bot k).1 hξ, map_zero]; exact Module.End.isSemisimple_zero)⟩
  obtain ⟨t, ht, htmax⟩ := (wellFounded_gt (α := Submodule k (PointDerivation k H))).has_min
    {t | PointDerivation.IsToral t} ⟨⊥, h0⟩
  obtain ⟨hfree, hfin⟩ := free_finite_toralCharacters ht
  have hφ := toralTorusMap_surjective ht
  have hdom : IsDomain (AddMonoidAlgebra k (toralCharacters ht)) := by
    have : UniqueSums (toralCharacters ht) :=
      (Module.Free.chooseBasis ℤ _).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
    exact NoZeroDivisors.to_isDomain _
  refine ⟨toralCharacters ht, inferInstance, hfree, hfin, toralTorusMap ht, hφ,
    SatakeCategory.isTorus_ker _ hφ, fun J hJ hle ↦ ?_⟩
  have : J.IsHopfIdeal k := hJ.1.1
  have htJ : t ≤ (idealLie k J).toSubmodule := fun ξ hξ a ha ↦
    toForm_eq_zero_of_mem_generatedIdeal t (ker_le_generatedIdeal _ ht.le_range_map (hle ha)) hξ
  have : ConnectedSpace (PrimeSpectrum (H ⧸ J)) := hJ.1.2.2
  have heq : t = (idealLie k J).toSubmodule := eq_of_le_of_not_lt htJ fun hlt ↦
    htmax _ (isToral_idealLie hJ) hlt
  exact (ker_le_generatedIdeal _ ht.le_range_map).trans
    (heq ▸ (eq_generatedIdeal_idealLie (k := k) J).ge)

variable [Module.Free ℤ X] [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  (hφ : Function.Surjective φ)
  (hmax : Minimal (IsOppositeBorelPair.IsTorus k)
    (RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X)))

include hφ hmax in
/-- A toral subspace containing the Lie algebra of a maximal torus is equal to it. -/
theorem le_range_map_of_isToral {s : Submodule k (PointDerivation k H)}
    (hs : PointDerivation.IsToral s)
    (hle : LinearMap.range (PointDerivation.map φ).toLinearMap ≤ s) :
    s ≤ LinearMap.range (PointDerivation.map φ).toLinearMap := by
  obtain ⟨_, _⟩ := free_finite_toralCharacters hs
  have hdom : IsDomain (AddMonoidAlgebra k (toralCharacters hs)) := by
    have : UniqueSums (toralCharacters hs) :=
      (Module.Free.chooseBasis ℤ _).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
    exact NoZeroDivisors.to_isDomain _
  have hker : RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X) ≤
      RingHom.ker (toralTorusMap hs : H →ₐ[k] AddMonoidAlgebra k (toralCharacters hs)) := by
    refine hmax.le_of_le (SatakeCategory.isTorus_ker _ (toralTorusMap_surjective hs)) ?_
    rw [ker_eq_generatedIdeal_range_map φ, ker_eq_generatedIdeal_range_map (toralTorusMap hs)]
    exact generatedIdeal_anti (hle.trans hs.le_range_map)
  intro ξ hξ
  obtain ⟨x, rfl⟩ := hs.le_range_map hξ
  rw [← range_torusLieHom]
  refine mem_range_torusLieHom_of_forall_ker hφ fun a ha ↦ ?_
  have h0 : toralTorusMap hs a = 0 := hker (RingHom.mem_ker.2 ha)
  exact (congrArg (PointDerivation.toForm k _ x) h0).trans (map_zero _)

include hφ hmax in
/-- An element commuting with the Lie algebra of a maximal torus has its semisimple part in it. -/
theorem semisimplePart_mem_range_map {ξ : PointDerivation k H}
    (hξ : ∀ x, ⁅PointDerivation.map φ x, ξ⁆ = 0) :
    ξ.semisimplePart ∈ LinearMap.range (PointDerivation.map φ).toLinearMap := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have hss : (M.lieAction ξ.semisimplePart).IsSemisimple :=
    Module.End.isSemisimple_of_top_le_iSup_eigenspace <|
      (Module.End.iSup_maxGenEigenspace_eq_top (M.lieAction ξ)).ge.trans (iSup_mono fun a v hv ↦
        Module.End.mem_eigenspace_iff.2 (FDComod.lieAction_semisimplePart_apply M ξ hv))
  have hc : ∀ x, Commute (M.lieAction (PointDerivation.map φ x)) (M.lieAction ξ.semisimplePart) :=
    fun x ↦ Module.End.ext_maxGenEigenspace (f := M.lieAction ξ)
      (Module.End.iSup_maxGenEigenspace_eq_top _) fun a v hv ↦ by
        have hc : Commute (M.lieAction ξ) (M.lieAction (PointDerivation.map φ x)) :=
          (commute_iff_lie_eq.2 (by rw [← LieHom.map_lie, hξ, map_zero])).symm
        simp only [Module.End.mul_apply, FDComod.lieAction_semisimplePart_apply M ξ hv, map_smul,
          FDComod.lieAction_semisimplePart_apply M ξ
            (Module.End.mapsTo_maxGenEigenspace_of_comm hc a hv)]
  let s := LinearMap.range (PointDerivation.map φ).toLinearMap ⊔
    Submodule.span k {ξ.semisimplePart}
  have hs : ∀ η ∈ s, ∃ x, ∃ c : k, η = PointDerivation.map φ x + c • ξ.semisimplePart :=
    fun η hη ↦ by
      obtain ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hη
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact ⟨x, c, rfl⟩
  refine le_range_map_of_isToral hφ hmax (s := s) ⟨fun η hη η' hη' ↦ ?_, fun η hη ↦ ?_⟩
    le_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · obtain ⟨x, c, rfl⟩ := hs η hη
    obtain ⟨y, d, rfl⟩ := hs η' hη'
    refine FDComod.lieAction_injective hM ?_
    rw [map_zero, LieHom.map_lie, ← commute_iff_lie_eq, map_add, map_smul, map_add, map_smul]
    exact ((M.commute_lieAction_map φ x y).add_right ((hc x).smul_right d)).add_left
      (((hc y).symm.smul_left c).add_right
        (((Commute.refl (M.lieAction ξ.semisimplePart)).smul_left c).smul_right d))
  · obtain ⟨x, c, rfl⟩ := hs η hη
    refine semisimplePart_eq_of_isSemisimple hM ?_
    rw [map_add, map_smul]
    exact (M.isSemisimple_lieAction_map φ x).add_of_commute ((hc x).smul_right c)
      (Module.End.IsSemisimple_smul c hss)

include hφ hmax in
/-- The centraliser of the Lie algebra of a maximal torus consists of its elements plus elements
acting nilpotently. -/
theorem exists_sub_mem_nilpotentCone
    {ξ : PointDerivation k H} (hξ : ∀ x, ⁅PointDerivation.map φ x, ξ⁆ = 0) :
    ∃ x, ξ - PointDerivation.map φ x ∈ nilpotentCone k H := by
  obtain ⟨x, hx⟩ := semisimplePart_mem_range_map hφ hmax hξ
  refine ⟨x, fun M ↦ ?_⟩
  rw [show PointDerivation.map φ x = ξ.semisimplePart from hx]
  change IsNilpotent (M.lieAction (ξ - ξ.semisimplePart))
  rw [map_sub, FDComod.lieAction, RightComodule.lieAction_semisimplePart]
  exact Module.End.isNilpotent_sub_semisimplePart_of_finite _ _

variable (hH : IsReductive k H) [ConnectedSpace (PrimeSpectrum H)]

include hφ hmax hH in
/-- **The Lie algebra of a maximal torus of a connected reductive group is its centraliser.** -/
theorem IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero
    {ξ : PointDerivation k H} (hξl : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = 0) :
    ξ ∈ LinearMap.range (torusLieHom φ) := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  have : FiniteDimensional k (PointDerivation k H) :=
    FiniteDimensional.of_injective M.lieAction.toLinearMap (FDComod.lieAction_injective hM)
  have htt := lie_map_map φ
  have hξ : ∀ x, ⁅PointDerivation.map φ x, ξ⁆ = 0 := fun x ↦ by
    obtain ⟨l, hl⟩ : PointDerivation.map φ x ∈ LinearMap.range (torusLieHom φ) :=
      range_torusLieHom (φ := φ) ▸ ⟨x, rfl⟩
    rw [← hl, torusLieHom_apply, hξl]
  rw [range_torusLieHom]
  let c : LieSubalgebra k (PointDerivation k H) :=
    { carrier := {η | ∀ x, ⁅PointDerivation.map φ x, η⁆ = 0}
      add_mem' := fun {a b} ha hb x ↦ by rw [lie_add, ha, hb, add_zero]
      zero_mem' := fun x ↦ lie_zero _
      smul_mem' := fun r a ha x ↦ by rw [lie_smul, ha, smul_zero]
      lie_mem' := fun {a b} ha hb x ↦ by rw [leibniz_lie, ha, hb, zero_lie, lie_zero, add_zero] }
  have hcnil : LieRing.IsNilpotent c := (LieAlgebra.isNilpotent_iff_forall (R := k)).2 fun η ↦ by
    obtain ⟨x, hx⟩ := exists_sub_mem_nilpotentCone hφ hmax η.2
    obtain ⟨n, hn⟩ := isNilpotent_ad_of_mem_nilpotentCone hx
    refine ⟨n, LinearMap.ext fun η' ↦ Subtype.ext ?_⟩
    have key : ∀ m, (((LieAlgebra.ad k c η ^ m) η' : c) : PointDerivation k H) =
        (LieAlgebra.ad k (PointDerivation k H) (η.1 - PointDerivation.map φ x) ^ m) η'.1 :=
      fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih,
            LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, sub_lie,
            ((LieAlgebra.ad k c η ^ m) η' : c).2 x, sub_zero]
    rw [key, hn]
    rfl
  obtain ⟨x, hx⟩ := exists_sub_mem_nilpotentCone hφ hmax hξ
  set ν := ξ - PointDerivation.map φ x with hν
  suffices h : ν = 0 from ⟨x, (sub_eq_zero.1 h).symm⟩
  have hνc : ∀ y, ⁅PointDerivation.map φ y, ν⁆ = 0 := fun y ↦ by
    rw [lie_sub, hξ y, htt, sub_self]
  have hνad := isNilpotent_ad_of_mem_nilpotentCone hx
  have hκc : ∀ η ∈ c, killingForm k (PointDerivation k H) ν η = 0 := fun η hη ↦ by
    change LieModule.traceForm k c (PointDerivation k H) ⟨ν, hνc⟩ ⟨η, hη⟩ = 0
    rw [LieModule.traceForm_eq_sum_finrank_nsmul_mul]
    refine Finset.sum_eq_zero fun χ _ ↦ ?_
    rw [χ.apply_eq_zero_of_isNilpotent ⟨ν, hνc⟩ hνad, zero_mul, smul_zero]
  have hκ : ∀ η, killingForm k (PointDerivation k H) ν η = 0 := by
    let f : PointDerivation k (AddMonoidAlgebra k X) → Module.End k (PointDerivation k H) :=
      fun y ↦ LieAlgebra.ad k (PointDerivation k H) (PointDerivation.map φ y)
    have hf : ∀ y z, Commute (f y) (f z) := fun y z ↦ commute_iff_lie_eq.2 (by
      simp only [f, ← LieHom.map_lie, htt, map_zero])
    have hf_eigen : ∀ y a, ∀ η ∈ (f y).maxGenEigenspace a, f y η = a • η := fun y a η hη ↦ by
      have h := Module.End.intertwine_mem_maxGenEigenspace (L := M.lieAction.toLinearMap)
        (g := LieAlgebra.ad k (Module.End k M) (M.lieAction (PointDerivation.map φ y)))
        (fun z ↦ by simp [f, LieHom.map_lie]) hη
      rw [(LieAlgebra.ad_isSemisimple_of_isSemisimple
        (M.isSemisimple_lieAction_map φ y)).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
        Module.End.mem_eigenspace_iff] at h
      refine FDComod.lieAction_injective hM ?_
      rw [map_smul]
      simpa [f, LieHom.map_lie] using h
    intro η
    refine LinearMap.mem_ker.1 ((?_ : (⊤ : Submodule k (PointDerivation k H)) ≤
      LinearMap.ker (killingForm k (PointDerivation k H) ν)) Submodule.mem_top)
    rw [← Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      f (fun y z _ ↦ hf y z) (fun y ↦ Module.End.iSup_maxGenEigenspace_eq_top _)]
    refine iSup_le fun χ v hv ↦ LinearMap.mem_ker.2 ?_
    have hv' : ∀ y, ⁅PointDerivation.map φ y, v⁆ = χ y • v := fun y ↦
      hf_eigen y _ v ((Submodule.mem_iInf _).1 hv y)
    by_cases h0 : ∀ y, χ y = 0
    · exact hκc v fun y ↦ by rw [hv', h0, zero_smul]
    · obtain ⟨y, hy⟩ := not_forall.1 h0
      have h := LieModule.traceForm_apply_lie_apply k (PointDerivation k H) (PointDerivation k H)
        ν (PointDerivation.map φ y) v
      rw [hv', ← lie_skew, hνc, neg_zero, map_zero, LinearMap.zero_apply, map_smul] at h
      exact (smul_eq_zero.1 h.symm).resolve_left hy
  have hν0 : ν ∈ LieAlgebra.center k (PointDerivation k H) := by
    let d := LieAlgebra.derivedSeries k (PointDerivation k H) 1
    have : LieAlgebra.HasTrivialRadical k d :=
      LieAlgebra.hasTrivialRadical_derivedSeries_of_radical_eq_center hH.radical_eq_center
    obtain ⟨z, hz, y, hy, hzy⟩ := (LieSubmodule.mem_sup _ _ ν).1
      ((LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center
        hH.radical_eq_center).sup_eq_top ▸ LieSubmodule.mem_top ν)
    have hadz : LieAlgebra.ad k (PointDerivation k H) z = 0 := LinearMap.ext fun η ↦ by
      rw [LieAlgebra.ad_apply, ← lie_skew, (LieModule.mem_maxTrivSubmodule k _ _ z).1 hz η,
        neg_zero, LinearMap.zero_apply]
    have hκz : ∀ η, killingForm k (PointDerivation k H) z η = 0 := fun η ↦ by
      rw [LieModule.traceForm_apply_apply]
      change LinearMap.trace k _ (LieAlgebra.ad k (PointDerivation k H) z ∘ₗ _) = 0
      rw [hadz, LinearMap.zero_comp, map_zero]
    have hy0 : (⟨y, hy⟩ : d) = 0 := by
      refine LinearMap.ker_eq_bot'.1 (LieAlgebra.IsKilling.ker_killingForm_eq_bot k d) _
        (LinearMap.ext fun w ↦ ?_)
      rw [LieIdeal.killingForm_eq, LinearMap.zero_apply]
      change killingForm k (PointDerivation k H) y w.1 = 0
      have h := hκ w.1
      rwa [← hzy, map_add, LinearMap.add_apply, hκz, zero_add] at h
    have hy' : y = 0 := congrArg Subtype.val hy0
    rw [← hzy, hy', add_zero]
    exact hz
  refine FDComod.lieAction_injective hM ?_
  have hnil : IsNilpotent (M.lieAction ν) := hx M
  refine Module.End.ext_maxGenEigenspace (f := M.lieAction ν)
    (Module.End.iSup_maxGenEigenspace_eq_top _) fun a v hv ↦ ?_
  rw [map_zero, LinearMap.zero_apply]
  have h := FDComod.lieAction_semisimplePart_apply M ν hv
  rw [hH.semisimplePart_eq_self hν0] at h
  by_cases hv0 : v = 0
  · rw [hv0, map_zero]
  · have hev := Module.End.hasEigenvalue_of_hasEigenvector
      (⟨Module.End.mem_eigenspace_iff.2 h, hv0⟩ : (M.lieAction ν).HasEigenvector a v)
    rw [h, (hev.isNilpotent_of_isNilpotent hnil).eq_zero, zero_smul]

end HopfAlgebra

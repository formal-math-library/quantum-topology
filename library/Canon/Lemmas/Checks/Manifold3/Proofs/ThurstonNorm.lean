/-
The Thurston norm of a second homology class is that of the dual class of degree one.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.PoincareDualMap
import Canon.Lemmas.Checks.Manifold3.Proofs.CollaredSurface
import Canon.Lemmas.Checks.Manifold3.Proofs.PassageClass
import Canon.Lemmas.SingularHomology.StandardSurfaceClass

/-!
# The Thurston norm and Poincaré duality

The Thurston norm of a class in the second homology of a closed oriented 3-manifold is the least
complexity of an embedded surface that carries the class.  The Thurston norm of a class of degree
one is the least complexity of a dual surface.  A surface that is dual to a class of degree one
carries its Poincaré dual, and a surface that carries the Poincaré dual is dual to the class, so the
two norms agree.

## Main results

* `Checks.SurfaceDuality.isSurfaceClass_of_isDualSurface`: a dual surface carries the dual class.
* `Checks.SurfaceDuality.thurstonNorm_eq_thurstonNormOfHom`: the norm of a class in second homology
  is that of its dual class of degree one.
-/

open AlgebraicTopology Set Topology Checks.DualSurface Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SurfaceDuality

/-- Disjoint surfaces carry together the sum of their classes. -/
theorem isSurfaceClass_iUnion {X : Type} [TopologicalSpace X] [T2Space X] {κ : Type*} [Fintype κ]
    {T : κ → Set X} {β : κ → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)} (h : ∀ j, IsSurfaceClass (T j) (β j))
    (hT : Pairwise fun i j => Disjoint (T i) (T j)) : IsSurfaceClass (⋃ j, T j) (∑ j, β j) := by
  classical
  have key : ∀ s : Finset κ, IsSurfaceClass (⋃ j ∈ s, T j) (∑ j ∈ s, β j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using isSurfaceClass_empty_iff.2 rfl
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
      refine (h i).union ih (disjoint_iUnion₂_right.2 fun j hj => hT ?_)
      rintro rfl
      exact hi hj
  simpa using key Finset.univ

/-- A class that a surface carries is the sum of classes that the parts of the surface carry. -/
theorem exists_sum_of_parts {X : Type} [TopologicalSpace X] {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)} (h : IsSurfaceClass S α) {κ : Type*}
    [Fintype κ] {C : κ → Set ↥S} (hopen : ∀ j, IsOpen (C j))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : ⋃ j, C j = univ) :
    ∃ β : κ → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X),
      (∀ j, IsSurfaceClass (Subtype.val '' C j) (β j)) ∧ α = ∑ j, β j := by
  obtain ⟨β, hβ, hα⟩ := h.exists_sum_of_partition C hopen hdisj hcover
  refine ⟨_, fun j => ?_, hα⟩
  have h1 := (hβ j).map (⟨fun x : ↥(C j) => ((x : S) : X),
    continuous_subtype_val.comp continuous_subtype_val⟩ : C(↥(C j), X))
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  convert h1 using 1
  ext x
  simp

/-- The space of a closed oriented 3-manifold is a closed topological 3-manifold. -/
theorem isClosedTopologicalManifold_carrier (M : BordismB.ClosedOrientedManifold (2 + 1)) :
    Canon.IsClosedTopologicalManifold 3 M.carrier :=
  ⟨inferInstance, inferInstance,
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier,
    eq_univ_of_forall fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩⟩

variable {M : BordismB.ClosedOrientedManifold (2 + 1)} [PathConnectedSpace M.carrier]
  {γ : singularCohomologyB ℤ M.carrier ℤ 1}
  {α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M.carrier)}

/-- A surface that is dual to a class of degree one carries the Poincaré dual of the class. -/
theorem isSurfaceClass_of_isDualSurface (h : M.IsPoincareDual (q := 2) (p := 1) γ α)
    {x₀ : M.carrier}
    {φ : FundamentalGroup M.carrier x₀ →* Multiplicative ℤ}
    (hφ : ∀ p, singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ γ (Additive.ofMul p) = (φ p).toAdd)
    {S : Set M.carrier} {k : ℕ} (hS : IsDualSurface φ S) (hk : Surface.HasChiMinus S k) :
    TopManifold.IsProperSubmanifold 3 2 S ∧ IsSurfaceClass S α := by
  have hSc : IsCompact S := isCompact_iff_compactSpace.2 hk.compactSpace
  obtain ⟨c, hc, hcf⟩ := exists_isTwoSidedCollar_of_isDualSurface hSc.isClosed hS
  obtain ⟨hSp, hp⟩ :=
    isProperSubmanifold_of_isTwoSidedCollar (isClosedTopologicalManifold_carrier M) hk hc
  obtain ⟨n, C, g, hC, hdisj, hcover, htype⟩ := exists_closed_pieces hk hp
  choose f hf using fun j => exists_isPassage hSc hc (hC j)
  have hβ : ∀ j, IsSurfaceClass (Subtype.val '' C j)
      (M.poincareDualMap (q := 2) (p := 1) (turnClass (f j))) := fun j => by
    obtain ⟨β, hβ⟩ := exists_isSurfaceClass_of_isOfType (htype j)
    rcases (hf j).isPoincareDual_or hc hSc (hC j) (htype j) hβ with h | h
    · rwa [M.isPoincareDual_iff_poincareDualMap_eq.1 h]
    · rw [M.isPoincareDual_iff_poincareDualMap_eq.1 h]
      exact hβ.neg
  have hγ : turnClass (∏ j, f j) = γ := by
    refine (singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀).injective
      (AddMonoidHom.ext fun p => ?_)
    exact (singularCohomologyOneEquivHom_turnClass _ x₀ p.toMul).trans
      ((congrArg _ (hcf _ (IsPassage.prod hf hc hdisj hcover) _)).trans (hφ _).symm)
  have hU : ⋃ j, Subtype.val '' C j = S := by
    rw [← image_iUnion, hcover, image_univ, Subtype.range_coe]
  have hα := isSurfaceClass_iUnion hβ fun i j hij =>
    (disjoint_image_iff Subtype.val_injective).2 (hdisj hij)
  rw [hU, ← map_sum, ← turnClass_prod, hγ, M.isPoincareDual_iff_poincareDualMap_eq.1 h] at hα
  exact ⟨hSp, hα⟩

/-- The norm of the Poincaré dual of a class of degree one is at most the norm of this class: a
surface that is dual to the class carries the Poincaré dual. -/
theorem thurstonNorm_le_thurstonNormOfHom (h : M.IsPoincareDual (q := 2) (p := 1) γ α)
    {x₀ : M.carrier}
    {φ : FundamentalGroup M.carrier x₀ →* Multiplicative ℤ}
    (hφ : ∀ p, singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ γ (Additive.ofMul p) = (φ p).toAdd) :
    thurstonNorm α ≤ thurstonNormOfHom φ := by
  refine le_iInf₂ fun S k => le_iInf₂ fun hS hk => ?_
  obtain ⟨hSp, hα⟩ := isSurfaceClass_of_isDualSurface h hφ hS hk
  exact iInf_le_of_le S (iInf_le_of_le k (iInf_le_of_le hSp (iInf_le_of_le hα
    (iInf_le_of_le hk le_rfl))))

/-- The norm of a class of degree one is at most the norm of its Poincaré dual: a surface that
carries the Poincaré dual is dual to the class, once its components are oriented by the carried
class. -/
theorem thurstonNormOfHom_le_thurstonNorm (h : M.IsPoincareDual (q := 2) (p := 1) γ α)
    {x₀ : M.carrier}
    {φ : FundamentalGroup M.carrier x₀ →* Multiplicative ℤ}
    (hφ : ∀ p, singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ γ (Additive.ofMul p) = (φ p).toAdd) :
    thurstonNormOfHom φ ≤ thurstonNorm α := by
  refine le_iInf₂ fun S k => le_iInf fun hSp => le_iInf₂ fun hα hk => ?_
  have hSc : IsCompact S := isCompact_iff_compactSpace.2 hk.compactSpace
  obtain ⟨c, hc⟩ := exists_isTwoSidedCollar_of_isProperSubmanifold
    (isClosedTopologicalManifold_carrier M) M.isOrientableManifold_other hk hSp
  obtain ⟨n, C, g, hC, hdisj, hcover, htype⟩ := exists_closed_pieces hk hα.2.1
  obtain ⟨β, hβ, hαβ⟩ := exists_sum_of_parts hα (fun j => (hC j).isOpen) hdisj hcover
  choose f hf using fun j => exists_isPassage hSc hc (hC j)
  have he : ∀ j, ∃ e : ℤˣ, M.poincareDualMap (q := 2) (p := 1) (turnClass (f j ^ (e : ℤ))) = β j :=
    fun j => by
      rcases (hf j).isPoincareDual_or hc hSc (hC j) (htype j) (hβ j) with h | h
      · refine ⟨1, ?_⟩
        rw [Units.val_one, zpow_one]
        exact M.isPoincareDual_iff_poincareDualMap_eq.1 h
      · refine ⟨-1, ?_⟩
        have h1 := M.isPoincareDual_iff_poincareDualMap_eq.1 h.neg
        rw [neg_neg] at h1
        rw [Units.val_neg, Units.val_one, turnClass_zpow, neg_one_smul, h1]
  choose e he using he
  -- the collar is turned over along the parts with a negative sign
  choose j hj using fun s : ↥S => mem_iUnion.1 (hcover.symm ▸ mem_univ s)
  have hjC : ∀ i, ∀ s ∈ C i, j s = i := fun i s hs => by
    by_contra hne
    exact (hdisj hne).le_bot ⟨hj s, hs⟩
  have hε : Continuous fun s => ((e (j s) : ℤ) : ℝ) := continuous_iff_continuousAt.2 fun s =>
    continuousAt_const.congr (f := fun _ => ((e (j s) : ℤ) : ℝ)) <| by
      filter_upwards [(hC (j s)).isOpen.mem_nhds (hj s)] with t ht
      rw [hjC _ t ht]
  have hc' := isTwoSidedCollar_mul hc hε fun s => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hF := IsPassage.prod (fun i => (hf i).zpow (ε := fun s => ((e (j s) : ℤ) : ℝ)) (e := e i)
    fun s hs => by rw [hjC i s hs]) hc' hdisj hcover
  have hγ : turnClass (∏ i, f i ^ (e i : ℤ)) = γ := by
    refine M.bijective_poincareDualMap.1 ?_
    rw [turnClass_prod, map_sum, M.isPoincareDual_iff_poincareDualMap_eq.1 h, hαβ]
    exact Finset.sum_congr rfl fun i _ => he i
  refine iInf_le_of_le S (iInf_le_of_le k (iInf_le_of_le (hF.isDualSurface hSc hc' fun p => ?_)
    (iInf_le _ hk)))
  have h1 := singularCohomologyOneEquivHom_turnClass (∏ i, f i ^ (e i : ℤ)) x₀ p
  rw [hγ, hφ] at h1
  exact h1.symm

/-- **The Thurston norm and Poincaré duality.**  On a closed connected oriented 3-manifold the norm
of a class in second homology, the least complexity of an embedded surface that carries the class,
is the norm of the class of degree one of which it is the Poincaré dual, the least complexity of a
surface that is dual to this class. -/
theorem thurstonNorm_eq_thurstonNormOfHom (h : M.IsPoincareDual (q := 2) (p := 1) γ α)
    (x₀ : M.carrier) :
    thurstonNorm α = thurstonNormOfHom
      (AddMonoidHom.toMultiplicativeRight (singularCohomologyOneEquivHom ℤ M.carrier ℤ x₀ γ)) :=
  le_antisymm (thurstonNorm_le_thurstonNormOfHom h fun _ => rfl)
    (thurstonNormOfHom_le_thurstonNorm h fun _ => rfl)

end Checks.SurfaceDuality

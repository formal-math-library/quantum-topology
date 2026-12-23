/-
Lagrangian subspaces of the first homology of a closed oriented surface.
-/
import Canon.Bordism.MarkedSurface
import Canon.Lemmas.Bordism.ClopenPairing
import Canon.Lemmas.Bordism.ComponentLagrangian
import Canon.Lemmas.LinearAlgebra.LagrangianTransport

/-!
# Lagrangian subspaces of the first homology of a surface

Andersen and Ueno (*The WRT-TQFT from conformal field theory*, section 2.1) give a closed oriented
surface `Σ` a Lagrangian subspace of `H₁(Σ; ℤ)`.  On a connected surface this is a subgroup which is
maximal among those on which the intersection pairing vanishes; in general it is the direct sum of
such subgroups for the connected components of `Σ`.

The marked surfaces of the library carry a subgroup of the first cohomology instead, and the
Lagrangian subspaces of the first homology are the Poincaré duals of these subgroups.  Here both
are shown to agree with the definition of Andersen and Ueno.  Poincaré duality is bijective in
degree one and identifies the classes which vanish off a component with the first homology of the
component, where the cup product pairing becomes the intersection pairing of the component.

## Main definitions

* `BordismB.ClosedOrientedManifold.component M c`: the connected component `c` of a closed oriented
  manifold, with the map `BordismB.ClosedOrientedManifold.componentMap M c` of first homology groups
  induced by its inclusion.

## Main results

* `BordismB.ClosedOrientedManifold.isHomologyLagrangian_iff`: the Lagrangian subspaces of the first
  homology are the direct sums of maximal isotropic subgroups for the components.
* `BordismB.ClosedOrientedManifold.isHomologyLagrangian_iff_maximal`: the case of a connected
  surface.
* `BordismB.MarkedSurface.existsUnique_markedSurface_iff`: the marked surfaces of the library are
  those of Andersen and Ueno.
-/

open AlgebraicTopology Set SingularHomology TopologicalSpace
open scoped Manifold

noncomputable section

/-- A Lagrangian submodule is a maximal one among the submodules on which the form vanishes. -/
theorem LinearMap.BilinForm.isLagrangianB_iff_maximal {R V : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] {ω : LinearMap.BilinForm R V} {L : Submodule R V} :
    ω.IsLagrangianB L ↔ Maximal (fun K : Submodule R V => ∀ x ∈ K, ∀ y ∈ K, ω x y = 0) L :=
  and_congr_right fun _ => forall_congr' fun _ => forall_comm

namespace BordismB

namespace ClosedOrientedManifold

section Component

variable {m : ℕ} (M : ClosedOrientedManifold m) (c : ConnectedComponents M.carrier)

/-- The points of a connected component of a closed manifold form an open and closed subset. -/
theorem isClopen_preimage_connectedComponents :
    IsClopen (ConnectedComponents.mk ⁻¹' {c} : Set M.carrier) := by
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin m)) M.carrier
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [connectedComponents_preimage_singleton]
  exact isClopen_connectedComponent

/-- The connected component `c` of a closed oriented manifold, as a closed oriented manifold. -/
def component : ClosedOrientedManifold m :=
  M.restrictOpens ⟨_, (M.isClopen_preimage_connectedComponents c).isOpen⟩
    (M.isClopen_preimage_connectedComponents c).isClosed

/-- The map of first homology groups induced by the inclusion of the connected component `c`. -/
def componentMap : integralH1 (M.component c).carrier →ₗ[ℤ] integralH1 M.carrier :=
  integralH1.map ⟨Subtype.val, continuous_subtype_val⟩

end Component

variable {S : ClosedOrientedManifold 2}

/-- The first homology of a component is a direct summand of the first homology of the surface, and
the projection onto it vanishes on the other components. -/
theorem exists_leftInverse_componentMap (c : ConnectedComponents S.carrier) :
    ∃ r : integralH1 S.carrier →ₗ[ℤ] integralH1 (S.component c).carrier,
      (∀ x, r (S.componentMap c x) = x) ∧
        ∀ d ≠ c, ∀ x, r (S.componentMap d x) = 0 := by
  obtain ⟨p, hp⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨r, hr, hr'⟩ := exists_retraction (S.isClopen_preimage_connectedComponents c).isClosed
    (U := ⟨_, (S.isClopen_preimage_connectedComponents c).isOpen⟩) ⟨p, hp⟩
  refine ⟨integralH1.map r, fun x => ?_, fun d hd x => ?_⟩
  · refine (integralH1.map_comp_apply r ⟨Subtype.val, continuous_subtype_val⟩ x).symm.trans ?_
    rw [show r.comp ⟨Subtype.val, continuous_subtype_val⟩ = ContinuousMap.id _ from
      ContinuousMap.ext hr, integralH1.map_id]
    rfl
  · refine (integralH1.map_comp_apply r ⟨Subtype.val, continuous_subtype_val⟩ x).symm.trans ?_
    rw [show r.comp ⟨Subtype.val, continuous_subtype_val⟩ = ContinuousMap.const _ ⟨p, hp⟩ from
      ContinuousMap.ext fun y : (S.component d).carrier => hr' y.1 fun h => hd (y.2.symm.trans h),
      integralH1.map_const]
    rfl

/-- The parts of a sum of subgroups of the first homology groups of the components. -/
theorem comap_iSup_map_componentMap (L : ∀ c, Submodule ℤ (integralH1 (S.component c).carrier))
    (c : ConnectedComponents S.carrier) :
    (⨆ d, (L d).map (S.componentMap d)).comap (S.componentMap c) = L c := by
  obtain ⟨r, hr, hr'⟩ := exists_leftInverse_componentMap c
  refine le_antisymm (fun x hx => ?_) fun x hx =>
    Submodule.mem_iSup_of_mem c (Submodule.mem_map_of_mem hx)
  rw [← hr x]
  refine (iSup_le fun d => ?_ : (⨆ d, (L d).map (S.componentMap d)) ≤ (L c).comap r) hx
  rintro _ ⟨y, hy, rfl⟩
  rw [Submodule.mem_comap]
  by_cases h : d = c
  · subst h
    rwa [hr]
  · rw [hr' d h]
    exact (L c).zero_mem

/-- Poincaré duality identifies the classes of the first cohomology which vanish off a component
with the first homology of the component. -/
theorem exists_componentClasses_equiv (p : S.carrier) :
    ∃ f : S.componentClasses p ≃ₗ[ℤ]
        integralH1 (S.component (p : ConnectedComponents S.carrier)).carrier,
      ∀ a, S.componentMap _ (f a) = S.poincareDualMap (q := 1) (p := 1) a := by
  have hU := (S.isClopen_preimage_connectedComponents (p : ConnectedComponents S.carrier))
  have hker : S.componentClasses p = LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(ConnectedComponents.mk ⁻¹'
        {(p : ConnectedComponents S.carrier)} : Set S.carrier)ᶜ, S.carrier))) := by
    rw [connectedComponents_preimage_singleton]
    rfl
  set i : C((S.component (p : ConnectedComponents S.carrier)).carrier, S.carrier) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  set g : S.componentClasses p →ₗ[ℤ]
      integralH1 (S.component (p : ConnectedComponents S.carrier)).carrier :=
    ((S.component (p : ConnectedComponents S.carrier)).poincareDualMap (q := 1) (p := 1) ∘ₗ
      singularCohomologyB.map ℤ ℤ 1 i).domRestrict (S.componentClasses p)
  have hg : ∀ a, S.componentMap _ (g a) = S.poincareDualMap (q := 1) (p := 1) a := fun a =>
    (isPoincareDual_iff_poincareDualMap_eq.1 (isPoincareDual_of_restrictOpens
      (U := ⟨_, hU.isOpen⟩) hU.isClosed (LinearMap.mem_ker.1 (hker.le a.2))
        (isPoincareDual_poincareDualMap _))).symm
  refine ⟨LinearEquiv.ofBijective g ⟨fun a b hab => Subtype.ext ?_, fun x => ?_⟩, hg⟩
  · exact S.bijective_poincareDualMap_one.1
      ((hg a).symm.trans ((congrArg _ hab).trans (hg b)))
  · obtain ⟨b, rfl⟩ := (S.component _).bijective_poincareDualMap_one.2 x
    obtain ⟨a, rfl, ha⟩ := exists_map_eq_and_map_compl_eq_zero (U := ⟨_, hU.isOpen⟩) hU.isClosed b
    exact ⟨⟨a, hker.ge (LinearMap.mem_ker.2 ha)⟩, rfl⟩

/-- The part of a subgroup in the first homology of a component is Lagrangian for the intersection
pairing of the component exactly when its dual classes are Lagrangian for the cup product pairing in
the summand of the component. -/
theorem isLagrangianB_comap_componentMap_iff
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) (p : S.carrier)
    {ω : LinearMap.BilinForm ℤ
      (integralH1 (S.component (p : ConnectedComponents S.carrier)).carrier)}
    (hω : (S.component (p : ConnectedComponents S.carrier)).IsIntersectionPairing ω)
    (Λ : Submodule ℤ (integralH1 S.carrier)) :
    ω.IsLagrangianB (Λ.comap (S.componentMap p)) ↔
      (β.restrict (S.componentClasses p)).IsLagrangianB
        ((Λ.comap (S.poincareDualMap (q := 1) (p := 1))).comap (S.componentClasses p).subtype) := by
  obtain ⟨f, hf⟩ := exists_componentClasses_equiv p
  have hval : ∀ a b, ω (f a) (f b) = β.restrict (S.componentClasses p) a b := fun a b => by
    obtain ⟨ω', hω', -⟩ := S.existsUnique_isIntersectionPairing
    rw [(existsUnique_isIntersectionPairing _).unique hω (hω'.restrictOpens
      (S.isClopen_preimage_connectedComponents (p : ConnectedComponents S.carrier)).isClosed)]
    exact (congrArg₂ (fun c d => ω' c d) (hf a) (hf b)).trans (hω'.apply_of_isPoincareDual hβ
      (isPoincareDual_poincareDualMap _) (isPoincareDual_poincareDualMap _))
  have hmap : Λ.comap (S.componentMap p) = ((Λ.comap (S.poincareDualMap (q := 1) (p := 1))).comap
      (S.componentClasses p).subtype).map (f : _ →ₗ[ℤ] _) := by
    ext x
    obtain ⟨a, rfl⟩ := f.surjective x
    refine (congrArg (· ∈ Λ) (hf a)).to_iff.trans (Iff.symm ?_)
    exact f.injective.mem_set_image
  rw [hmap, LinearMap.BilinForm.isLagrangianB_map_equiv_iff f hval]

/-- A subgroup of the first homology is a Lagrangian subspace exactly when its dual classes form a
Lagrangian subgroup of the first cohomology. -/
theorem isHomologyLagrangian_iff_isCupLagrangian_comap (Λ : Submodule ℤ (integralH1 S.carrier)) :
    S.IsHomologyLagrangian Λ ↔
      S.IsCupLagrangian (Λ.comap (S.poincareDualMap (q := 1) (p := 1))) := by
  have hD := S.bijective_poincareDualMap_one
  constructor
  · rintro ⟨L, hL, h⟩
    convert hL using 1
    ext a
    refine (h _).trans ⟨?_, fun ha => ⟨a, ha, isPoincareDual_poincareDualMap a⟩⟩
    rintro ⟨b, hb, hba⟩
    rwa [← hD.1 (isPoincareDual_iff_poincareDualMap_eq.1 hba)]
  · refine fun h => ⟨_, h, fun c => ⟨fun hc => ?_, ?_⟩⟩
    · obtain ⟨a, rfl⟩ := hD.2 c
      exact ⟨a, hc, isPoincareDual_poincareDualMap a⟩
    · rintro ⟨a, ha, hac⟩
      rw [← isPoincareDual_iff_poincareDualMap_eq.1 hac]
      exact ha

/-- **Lagrangian subspaces of the first homology.**  A subgroup of the first homology of a closed
oriented surface is a Lagrangian subspace if and only if it is the direct sum of subgroups `L c` of
the first homology groups of the connected components `c`, each of which is maximal among the
subgroups on which the intersection pairing of the component vanishes. -/
theorem isHomologyLagrangian_iff (Λ : Submodule ℤ (integralH1 S.carrier)) :
    S.IsHomologyLagrangian Λ ↔
      ∃ L : ∀ c, Submodule ℤ (integralH1 (S.component c).carrier),
        (∀ c, ∃ ω, (S.component c).IsIntersectionPairing ω ∧
            Maximal (fun K => ∀ x ∈ K, ∀ y ∈ K, ω x y = 0) (L c)) ∧
          Λ = ⨆ c, (L c).map (S.componentMap c) := by
  simp_rw [← LinearMap.BilinForm.isLagrangianB_iff_maximal]
  obtain ⟨β, hβ⟩ := FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one ℤ S
  have hD := S.bijective_poincareDualMap_one
  rw [isHomologyLagrangian_iff_isCupLagrangian_comap]
  constructor
  · rintro ⟨β', hβ', hsum, h⟩
    obtain rfl : β' = β := IsCupPairing.eq (k := 1) hβ' hβ
    refine ⟨fun c => Λ.comap (S.componentMap c), fun c => ?_, le_antisymm (fun y hy => ?_)
      (iSup_le fun c => Submodule.map_comap_le _ _)⟩
    · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨ω, hω, -⟩ := (S.component p).existsUnique_isIntersectionPairing
      exact ⟨ω, hω, (isLagrangianB_comap_componentMap_iff hβ p hω Λ).2 (h p)⟩
    · obtain ⟨a, rfl⟩ := hD.2 y
      refine (iSup_le fun p b hb => ?_ : _ ≤ Submodule.comap (S.poincareDualMap (q := 1) (p := 1))
        (⨆ c, (Λ.comap (S.componentMap c)).map (S.componentMap c))) (hsum.le hy)
      obtain ⟨f, hf⟩ := exists_componentClasses_equiv p
      exact Submodule.mem_iSup_of_mem (p : ConnectedComponents S.carrier)
        ⟨f ⟨b, hb.2⟩, (congrArg (· ∈ Λ) (hf ⟨b, hb.2⟩)).mpr hb.1, hf ⟨b, hb.2⟩⟩
  · rintro ⟨L, hL, rfl⟩
    refine ⟨β, hβ, ?_, fun p => ?_⟩
    · refine le_antisymm (fun a ha => ?_) (iSup_le fun p => inf_le_left)
      have hle : (⨆ c, (L c).map (S.componentMap c)) ≤
          (⨆ p, (⨆ c, (L c).map (S.componentMap c)).comap (S.poincareDualMap (q := 1) (p := 1)) ⊓
            S.componentClasses p).map (S.poincareDualMap (q := 1) (p := 1)) := by
        refine iSup_le fun c => ?_
        obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
        obtain ⟨f, hf⟩ := exists_componentClasses_equiv p
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨b, rfl⟩ := f.surjective x
        exact ⟨b, Submodule.mem_iSup_of_mem p ⟨Submodule.mem_iSup_of_mem _ ⟨f b, hx, hf b⟩, b.2⟩,
          (hf b).symm⟩
      obtain ⟨b, hb, hba⟩ := hle ha
      rwa [← hD.1 hba]
    · obtain ⟨ω, hω, h⟩ := hL p
      rw [← isLagrangianB_comap_componentMap_iff hβ p hω, comap_iSup_map_componentMap]
      exact h

/-- **Lagrangian subspaces of a connected surface.**  In the first homology of a connected closed
oriented surface with the intersection pairing `ω`, the Lagrangian subspaces are the subgroups which
are maximal among those on which `ω` vanishes. -/
theorem isHomologyLagrangian_iff_maximal [PreconnectedSpace S.carrier]
    {ω : LinearMap.BilinForm ℤ (integralH1 S.carrier)} (hω : S.IsIntersectionPairing ω)
    (Λ : Submodule ℤ (integralH1 S.carrier)) :
    S.IsHomologyLagrangian Λ ↔ Maximal (fun K => ∀ x ∈ K, ∀ y ∈ K, ω x y = 0) Λ := by
  rw [← LinearMap.BilinForm.isLagrangianB_iff_maximal]
  obtain ⟨β, hβ⟩ := FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one ℤ S
  have hD := S.bijective_poincareDualMap_one
  rw [isHomologyLagrangian_iff_isCupLagrangian_comap]
  trans β.IsLagrangianB (Λ.comap (S.poincareDualMap (q := 1) (p := 1)))
  · refine Iff.trans ⟨?_, fun h => ⟨β, hβ, h⟩⟩
      (singularCohomologyB.iSup_inf_ker_and_isLagrangianB_restrict_iff β _)
    rintro ⟨β', hβ', h⟩
    obtain rfl : β' = β := IsCupPairing.eq (k := 1) hβ' hβ
    exact h
  · rw [← LinearMap.BilinForm.isLagrangianB_map_equiv_iff (LinearEquiv.ofBijective _ hD)
      fun a b => hω.apply_of_isPoincareDual hβ (isPoincareDual_poincareDualMap a)
        (isPoincareDual_poincareDualMap b)]
    exact iff_of_eq (congrArg _ (Submodule.map_comap_eq_of_surjective hD.2 Λ))

end ClosedOrientedManifold

/-- **The marked surfaces of Andersen and Ueno.**  Let `S` be a closed oriented surface with marked
points `P` and tangent rays `V`, and `Λ` a subgroup of its first homology.  There is exactly one
marked surface `(S, P, V, L)` such that `Λ` consists of the Poincaré duals of the classes of `L` if
and only if `Λ` is the direct sum of subgroups `L c` of the first homology groups of the connected
components `c` of `S`, each of which is maximal among the subgroups on which the intersection
pairing of the component vanishes. -/
theorem MarkedSurface.existsUnique_markedSurface_iff (S : ClosedOrientedManifold 2)
    (P : Finset S.carrier) (V : ∀ p : P, Module.RaySpace (TangentSpace (𝓡 2) (p : S.carrier)))
    (Λ : Submodule ℤ (integralH1 S.carrier)) :
    (∃! M : MarkedSurface, ∃ L h, M = ⟨S, P, V, L, h⟩ ∧
        ∀ y, y ∈ Λ ↔ ∃ a ∈ L, @ClosedOrientedManifold.IsPoincareDual 1 1 S a y) ↔
      ∃ L : ∀ c, Submodule ℤ (integralH1 (S.component c).carrier),
        (∀ c, ∃ ω, (S.component c).IsIntersectionPairing ω ∧
            Maximal (fun K => ∀ x ∈ K, ∀ y ∈ K, ω x y = 0) (L c)) ∧
          Λ = ⨆ c, (L c).map (S.componentMap c) := by
  rw [← ClosedOrientedManifold.isHomologyLagrangian_iff]
  refine ⟨fun ⟨_, ⟨L, h, _, hL⟩, _⟩ => ⟨L, h, hL⟩, fun ⟨L, h, hL⟩ =>
    ⟨⟨S, P, V, L, h⟩, ⟨L, h, rfl, hL⟩, ?_⟩⟩
  rintro _ ⟨L', h', rfl, hL'⟩
  have hle : ∀ {A B : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)},
      (∀ y, y ∈ Λ ↔ ∃ a ∈ A, @ClosedOrientedManifold.IsPoincareDual 1 1 S a y) →
        (∀ y, y ∈ Λ ↔ ∃ a ∈ B, @ClosedOrientedManifold.IsPoincareDual 1 1 S a y) → A ≤ B :=
    fun hA hB a ha => by
      have hd := ClosedOrientedManifold.isPoincareDual_poincareDualMap (q := 1) (p := 1) (M := S) a
      obtain ⟨b, hb, hba⟩ := (hB _).1 ((hA _).2 ⟨a, ha, hd⟩)
      rwa [← S.bijective_poincareDualMap_one.1
        (ClosedOrientedManifold.isPoincareDual_iff_poincareDualMap_eq.1 hba)]
  obtain rfl := le_antisymm (hle hL' hL) (hle hL hL')
  rfl

end BordismB

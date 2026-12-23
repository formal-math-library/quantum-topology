/-
Boundary groups of three-manifolds: pairing and product regions, carried over.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.CompactOrientable
import Canon.Bridge.Proofs.Manifold.Peripheral
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.Incompressible
import Canon.Topology.ThreeManifold.PeripheralStructure
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.OfDiscsRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySeparation
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PeripheralPairing

/-!
# Boundary components and their groups

Two boundary points have the same group along a path in the sense of subgroups exactly when each
loop at one of them corresponds to a loop at the other, which is the form of the other part of the library.  An
isomorphism that respects peripheral structures sends a boundary sphere to a boundary component
with trivial group, so to a sphere.  A manifold whose interior is irreducible is irreducible, so
it has an oriented side model in which the side is peripherally rigid.

## Main results

* `Export.map_range_map_eq_iff`
* `Export.exists_boundary_pairing_of_preserves`
* `Export.isIrreducible_of_open_side`
* `Export.nonempty_homeomorph_prod_of_groups_eq`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval Topology.Homotopy
open Path.Homotopic (Quotient)

noncomputable section

namespace Export

section

variable {A M : Type} [TopologicalSpace A] [TopologicalSpace M] (i : C(A, M))

/-- The group at `a` goes along `γ` exactly onto that at `c` when each loop at either point
corresponds to one at the other. -/
theorem map_range_map_eq_iff {a c : A} (γ : Path (i a) (i c)) :
    (FundamentalGroup.map i a).range.map
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom =
      (FundamentalGroup.map i c).range ↔
    (∀ β : Quotient c c, ∃ α : Quotient a a,
      (α.map i).trans (Path.Homotopic.Quotient.mk γ) =
        (Path.Homotopic.Quotient.mk γ).trans (β.map i)) ∧
      ∀ α : Quotient a a, ∃ β : Quotient c c,
        (α.map i).trans (Path.Homotopic.Quotient.mk γ) =
        (Path.Homotopic.Quotient.mk γ).trans (β.map i) := by
  have key : ∀ (α : Quotient a a) (β : Quotient c c),
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map i a α) =
        FundamentalGroup.map i c β ↔
      (α.map i).trans (Path.Homotopic.Quotient.mk γ) =
        (Path.Homotopic.Quotient.mk γ).trans (β.map i) := fun α β => by
    show (Path.Homotopic.Quotient.mk γ).symm.trans
      ((α.map i).trans (Path.Homotopic.Quotient.mk γ)) = β.map i ↔ _
    constructor
    · intro h
      rw [← h, ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ)
        (Path.Homotopic.Quotient.mk γ).symm]
      simp
    · intro h
      rw [h, ← Path.Homotopic.Quotient.trans_assoc]
      simp
  constructor
  · intro h
    refine ⟨fun β => ?_, fun α => ?_⟩
    · obtain ⟨_, ⟨α, rfl⟩, hα⟩ := h.ge ⟨β, rfl⟩
      exact ⟨α, (key α β).1 hα⟩
    · obtain ⟨β, hβ⟩ := h.le ⟨_, ⟨α, rfl⟩, rfl⟩
      exact ⟨β, (key α β).1 hβ.symm⟩
  · rintro ⟨hle, hge⟩
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
      obtain ⟨β, hβ⟩ := hge α
      exact ⟨β, ((key α β).2 hβ).symm⟩
    · rintro _ ⟨β, rfl⟩
      obtain ⟨α, hα⟩ := hle β
      exact ⟨_, ⟨α, rfl⟩, (key α β).2 hα⟩

/-- The group of a space at a point has the same image as the group of its component. -/
theorem range_map_connectedComponent (a : A) :
    (FundamentalGroup.map (i.comp ⟨Subtype.val, continuous_subtype_val⟩ :
        C(connectedComponent a, M)) ⟨a, mem_connectedComponent⟩).range =
      (FundamentalGroup.map i a).range := by
  have hs := (Canon.bijective_map_val_of_connectedComponent_subset (L := connectedComponent a)
    (x := a) mem_connectedComponent subset_rfl).2
  ext η
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨_, (Canon.fundamentalGroup_map_comp_apply i
      (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponent a, A)) _ α).symm⟩
  · rintro ⟨β, rfl⟩
    obtain ⟨α, rfl⟩ := hs β
    exact ⟨α, Canon.fundamentalGroup_map_comp_apply i
      (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponent a, A)) _ α⟩

end

section Pairing

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- An isomorphism that preserves peripheral structures sends no boundary sphere to a surface of
the other manifold that is no sphere. -/
theorem isEmpty_component_sphere_of_preserves [CompactSpace N] [PathConnectedSpace M]
    (hNo : Canon.IsOrientableManifold 3 N) {x : M} {y : N}
    {φ : FundamentalGroup M x ≃* FundamentalGroup N y}
    (hφ : Canon.PreservesPeripheralStructure φ)
    (hNi : Canon.IsPi1Injective (Canon.manifoldBoundary 3 N))
    (hns : ∀ b : Canon.manifoldBoundary 3 N,
      IsEmpty (connectedComponent b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (a : Canon.manifoldBoundary 3 M) :
    IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun θ => ?_⟩
  let iM : C(Canon.manifoldBoundary 3 M, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let iN : C(Canon.manifoldBoundary 3 N, N) := ⟨Subtype.val, continuous_subtype_val⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (connectedComponent a) := θ.toHomotopyEquiv.simplyConnectedSpace
  have hbot : (FundamentalGroup.map iM a).range = ⊥ := by
    rw [← range_map_connectedComponent iM a, MonoidHom.range_eq_bot_iff]
    refine MonoidHom.ext fun α => ?_
    rw [Subsingleton.elim α 1, map_one, MonoidHom.one_apply]
  obtain ⟨b, -, hb⟩ := hφ.le ⟨_, ⟨a, PathConnectedSpace.joined _ _, rfl⟩, rfl⟩
  obtain ⟨q, hq⟩ := hb.le ⟨_, ⟨PathConnectedSpace.somePath (a : M) x, rfl⟩, rfl⟩
  have hq' : (FundamentalGroup.map iN b).range.map
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q).toMonoidHom =
      ((FundamentalGroup.map iM a).range.map (FundamentalGroup.fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath (a : M) x)).toMonoidHom).map φ.toMonoidHom := hq
  rw [hbot, Subgroup.map_bot, Subgroup.map_bot] at hq'
  have hb0 : (FundamentalGroup.map iN b).range = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ (MulEquiv.injective _)).1 hq'
  have hsub : Subsingleton
      (FundamentalGroup (connectedComponent b) ⟨b, mem_connectedComponent⟩) := by
    refine subsingleton_of_forall_eq 1 fun β => ?_
    refine (Canon.bijective_map_val_of_connectedComponent_subset (L := connectedComponent b)
      (x := b) mem_connectedComponent subset_rfl).1 ((hNi b) ?_)
    rw [map_one, map_one]
    exact Subgroup.eq_bot_iff_forall _ |>.1 hb0 _ ⟨_, rfl⟩
  have hB := hNo.isClosedTopologicalManifold_boundaryComponent b
  have : ConnectedSpace (connectedComponent b) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have := Canon.nontrivial_fundamentalGroup_of_isEmpty_homeomorph_sphere hB (hns b)
    ⟨b, mem_connectedComponent⟩
  exact not_subsingleton _ hsub

/-- The older pairing theorem, with boundaries given as sets equal to the boundaries and with the
separation of components stated through subgroups. -/
theorem exists_boundary_pairing_of_preserves [CompactSpace M] [ConnectedSpace M] [CompactSpace N]
    [ConnectedSpace N] (hMo : Canon.IsOrientableManifold 3 M)
    (hNo : Canon.IsOrientableManifold 3 N) {B : Set M} {C : Set N}
    (hB : B = Canon.manifoldBoundary 3 M) (hC : C = Canon.manifoldBoundary 3 N)
    (hNb : C.Nonempty) (hMi : Manifold3.IsPi1Injective B) (hNi : Manifold3.IsPi1Injective C)
    (hns : ∀ b : C, IsEmpty (connectedComponent b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hsepM : ∀ (a c : B) (γ : Path (a : M) c),
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M)) a).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom =
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M)) c).range →
      c ∈ connectedComponent a)
    (hsepN : ∀ (a c : C) (γ : Path (a : N) c),
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C, N)) a).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom =
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C, N)) c).range →
      c ∈ connectedComponent a)
    {x : M} {y : N} (φ : FundamentalGroup M x ≃* FundamentalGroup N y)
    (hφ : Canon.PreservesPeripheralStructure φ) :
    ∃ (h : B ≃ₜ C) (Θ : ∀ p q : B, Quotient (p : M) q ≃ Quotient (h p : N) (h q)),
      (∀ (p q r : B) (γ : Quotient (p : M) q) (δ : Quotient (q : M) r),
        Θ p r (γ.trans δ) = (Θ p q γ).trans (Θ q r δ)) ∧
      (∀ (p q : B) (α : Quotient p q),
        Θ p q (α.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M))) =
          (α.map (h : C(B, C))).map (⟨Subtype.val, continuous_subtype_val⟩ : C(C, N))) ∧
      ∀ (H : M ≃ₜ N) (hH : ∀ p : B, H p = (h p : N)),
        (∀ (p q : B) (γ : Quotient (p : M) q),
          Θ p q γ = (γ.map (H : C(M, N))).cast (hH p).symm (hH q).symm) →
        ∃ δ : Path (H x) y, ∀ g : FundamentalGroup M x,
          φ g = FundamentalGroup.fundamentalGroupMulEquivOfPath δ
            (FundamentalGroup.map (H : C(M, N)) x g) := by
  subst hB hC
  have := hMo.1.locallyPathConnectedSpace
  have := hNo.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hMns := isEmpty_component_sphere_of_preserves hNo hφ hNi hns
  have : Nonempty (Canon.manifoldBoundary 3 M) := by
    obtain ⟨b⟩ := hNb.to_subtype
    obtain ⟨_, ⟨a, -, -⟩, -⟩ := hφ.ge ⟨b, PathConnectedSpace.joined _ _, rfl⟩
    exact ⟨a⟩
  obtain ⟨h, Θ, hΘ⟩ := hφ.exists_boundary_pairing hNo hMo hNi hMi hMns
    (fun a c g hle hge => by
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
      exact hsepN a c γ ((map_range_map_eq_iff
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, N)) γ).2 ⟨hle, hge⟩))
    fun a c g hle hge => by
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
      exact hsepM a c γ ((map_range_map_eq_iff
        (⟨Subtype.val, continuous_subtype_val⟩ : C(_, M)) γ).2 ⟨hle, hge⟩)
  exact ⟨h, Θ.toEquiv, Θ.map_trans, Θ.map_boundary, hΘ⟩

end Pairing

section Product

/-- A manifold whose interior is homeomorphic to an irreducible space is irreducible. -/
theorem isIrreducible_of_open_side {P : Type*} [TopologicalSpace P] {h : P → ℝ}
    (hc : Continuous h) {M : Type*} [TopologicalSpace M] (e : M ≃ₜ {x // 0 ≤ h x})
    (he : ∀ x : M, h (e x) = 0 ↔ x ∈ Canon.manifoldBoundary 3 M)
    (hb : Manifold3.IsIrreducible {x | 0 < h x}) : Manifold3.IsIrreducible M := by
  intro c hco
  let v : {x : P | 0 < h x} → M := fun y => e.symm ⟨y.1, le_of_lt (α := ℝ) y.2⟩
  have hvi : IsOpenEmbedding v := by
    refine e.symm.isOpenEmbedding.comp
      (g := e.symm) (f := fun y : {x : P | 0 < h x} =>
        (⟨y.1, le_of_lt (α := ℝ) y.2⟩ : {x // 0 ≤ h x}))
      ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
    rw [show (range fun y : {x : P | 0 < h x} =>
      (⟨y.1, le_of_lt (α := ℝ) y.2⟩ : {x // 0 ≤ h x})) = {z | 0 < h z.1} from
        ext fun z => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hz => ⟨⟨z.1, hz⟩, rfl⟩⟩]
    exact isOpen_lt continuous_const (hc.comp continuous_subtype_val)
  have hpos : ∀ p, 0 < h (e (c p)) := fun p => by
    refine lt_of_le_of_ne (e (c p)).2 fun h0 => ?_
    have hmem : c p ∈ Canon.manifoldBoundary 3 M := (he _).1 h0.symm
    let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp)
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := ⟨p⟩
    exact hmem ⟨(hco.toOpenPartialHomeomorph c).symm.trans
      (((chartAt (EuclideanSpace ℝ (Fin 2)) p.1).prod (OpenPartialHomeomorph.refl ℝ)).trans
        L.toHomeomorph.toOpenPartialHomeomorph),
      by simp [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]⟩
  let c' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → {x : P | 0 < h x} :=
    fun p => ⟨(e (c p)).1, hpos p⟩
  have hvc : v ∘ c' = c := funext fun p => e.symm_apply_apply (c p)
  obtain ⟨f, hf, hfo, hfS⟩ := hb c' (.of_comp _ hvi (by rwa [hvc]))
  refine ⟨v ∘ f, hvi.isEmbedding.comp hf, ?_, ?_⟩
  · rw [image_comp]
    exact hvi.isOpenMap _ hfo
  · rw [image_comp, hfS, ← range_comp]
    exact congrArg range (funext fun x => congrFun hvc (x, 0))

/-- Two boundary components with one group along a path bound a product, the boundary given as a
set equal to the boundary and the groups read in the components. -/
theorem nonempty_homeomorph_prod_of_groups_eq {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hMo : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M)
    {B : Set M} (hB : B = Canon.manifoldBoundary 3 M) (hπ : ∀ x : M, Subsingleton (π_ 2 M x))
    (hinj : Manifold3.IsPi1Injective B) {a c : B}
    (hns : IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hac : c ∉ connectedComponent a) (γ : Path (a : M) c)
    (hγ : (FundamentalGroup.map (⟨fun z => (z.1 : M), by fun_prop⟩ : C(connectedComponent a, M))
        ⟨a, mem_connectedComponent⟩).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom =
      (FundamentalGroup.map (⟨fun z => (z.1 : M), by fun_prop⟩ : C(connectedComponent c, M))
        ⟨c, mem_connectedComponent⟩).range) :
    Nonempty (M ≃ₜ connectedComponent a × I) := by
  subst hB
  let ι : C(Canon.manifoldBoundary 3 M, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨hle, hge⟩ := (map_range_map_eq_iff ι γ).1 <| by
    rw [← range_map_connectedComponent ι a, ← range_map_connectedComponent ι c]
    exact hγ
  obtain ⟨P, _, _, _, _, _, _, o, h, hh, hb, hP, hr, hne, e, he⟩ :=
    hirr.exists_sideModel hMo ⟨a, a.2⟩
  exact hh.nonempty_homeomorph_prod_of_boundary_groups hb hne
    (Canon.Chartwise.isPeripherallyRigid_of_chains o o
      (Canon.Chartwise.not_forall_isStageChain_univ hP) hh hb (subset_univ _) hr hne)
    e he hMo hπ hinj hns hac (Path.Homotopic.Quotient.mk γ) hle hge

end Product

end Export

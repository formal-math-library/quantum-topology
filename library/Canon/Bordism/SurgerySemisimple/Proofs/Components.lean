/-
Partition functions of closed manifolds that are not connected.
-/
import Canon.Bordism.Category
import Canon.Bordism.PartitionFunction
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Components
import Canon.Manifold.OrientedHomeomorphic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Reduction to connected manifolds

A partition function is multiplicative over the pieces of a closed manifold.  So a theory which does
not distinguish connected closed manifolds in a relation that matches pieces does not distinguish
any closed manifolds in it; an example is the relation of being oriented homeomorphic.

## Main definitions

* `BordismB.TQFT.piece`: an open and closed piece of a closed manifold.

## Main results

* `BordismB.TQFT.partitionFunction_eq_of_piece`: the reduction for a relation.
* `BordismB.TQFT.partitionFunction_eq_of_forall_connected`: the one for homeomorphisms.
-/

open CategoryTheory MonoidalCategory Set Function
open TopologicalSpace (Clopens)
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace BordismB

namespace TQFT

variable {m : ℕ} {k : Type u} [CommRing k]

/-- The endomorphisms of the empty manifold. -/
private abbrev Closed (m : ℕ) :=
  BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m)

/-- An open and closed piece of a closed manifold. -/
def piece (W : Closed m) (U : Clopens W.carrier) : Closed m :=
  have : CompactSpace U.toOpens := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  have : BoundarylessManifold (𝓡∂ (m + 1)) U.toOpens :=
    ⟨fun x => ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) U.toOpens x).isInteriorPoint_iff
      (by simp)).2 BoundarylessManifold.isInteriorPoint⟩
  ofClosed U.toOpens (W.orientation.restrictOpens U.toOpens)

/-- The partition function of a composite is the product. -/
private theorem partitionFunction_mk_comp (Z : TQFT m (ModuleCat.{u} k)) {W₁ W₂ X : Closed m}
    (h : (Hom.mk W₁).comp (Hom.mk W₂) = Hom.mk X) :
    Z.partitionFunction X = Z.partitionFunction W₁ * Z.partitionFunction W₂ := by
  let f : Closed m → (Z.obj (ClosedOrientedManifold.empty m) ⟶
      Z.obj (ClosedOrientedManifold.empty m)) := fun W =>
    Z.map (Hom.mk W : ClosedOrientedManifold.empty m ⟶ ClosedOrientedManifold.empty m)
  have hf : f X = f W₁ ≫ f W₂ := by
    simp only [f, ← Z.map_comp]
    exact congrArg Z.map h.symm
  have hee : ∀ v : Z.obj (ClosedOrientedManifold.empty m),
      (ε Z.toFunctor).hom ((η Z.toFunctor).hom v) = v := fun v =>
    congrArg (fun φ : Z.obj (ClosedOrientedManifold.empty m) ⟶
      Z.obj (ClosedOrientedManifold.empty m) => φ.hom v) (Functor.Monoidal.η_ε Z.toFunctor)
  let e : Z.obj (ClosedOrientedManifold.empty m) := (ε Z.toFunctor).hom (1 : k)
  have he : ∀ W, (f W).hom e = Z.partitionFunction W • e := fun W => by
    have h1 : (η Z.toFunctor).hom ((f W).hom e) = Z.partitionFunction W := rfl
    refine (hee _).symm.trans ?_
    rw [h1, ← map_smul, smul_eq_mul, mul_one]
  show (η Z.toFunctor).hom ((f X).hom e) = _
  rw [hf]
  show (η Z.toFunctor).hom ((f W₂).hom ((f W₁).hom e)) = _
  rw [he, map_smul, he, map_smul, map_smul]
  have hη : (η Z.toFunctor).hom e = (1 : k) :=
    congrArg (fun φ : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) => φ.hom (1 : k))
      (Functor.Monoidal.ε_η Z.toFunctor)
  rw [hη, smul_eq_mul, smul_eq_mul, mul_one]

/-- The partition function is the product over two complementary pieces. -/
theorem partitionFunction_eq_mul (Z : TQFT m (ModuleCat.{u} k)) (W : Closed m)
    (U : Clopens W.carrier) :
    Z.partitionFunction W = Z.partitionFunction (piece W U) * Z.partitionFunction (piece W Uᶜ) := by
  refine partitionFunction_mk_comp Z (Hom.mk_comp_mk_eq_of_isGluing
    (IsGluing.mk (j₁ := fun x : U.toOpens => (x : W.carrier))
      (j₂ := fun x : (Uᶜ).toOpens => (x : W.carrier))
      continuous_subtype_val continuous_subtype_val Subtype.val_injective Subtype.val_injective
      ?_ (fun x y => ⟨fun hxy => ?_, fun ⟨z, _⟩ => z.elim⟩) (fun x _ => ?_) (fun x _ => ?_)
      (fun x _ => ?_) (fun x _ => ?_) (fun z => z.elim) ⟨1, one_pos, fun p _ => p.2.elim⟩
      ⟨1, one_pos, fun p _ => p.2.elim⟩))
  · show range (Subtype.val : U.toOpens → W.carrier) ∪
      range (Subtype.val : (Uᶜ).toOpens → W.carrier) = univ
    rw [Subtype.range_coe, Subtype.range_coe]
    exact union_compl_self (U : Set W.carrier)
  · let x' : U.toOpens := x
    let y' : (Uᶜ).toOpens := y
    have h2 : (x' : W.carrier) = (y' : W.carrier) := hxy
    exact absurd (h2 ▸ x'.2) y'.2
  · exact Manifold.isLocalDiffeomorph_subtype_val U.toOpens x
  · exact W.orientation.restrictOpens_preserves U.toOpens x
  · exact Manifold.isLocalDiffeomorph_subtype_val (Uᶜ).toOpens x
  · exact W.orientation.restrictOpens_preserves (Uᶜ).toOpens x

/-- Closed manifolds without points have the partition function one. -/
theorem partitionFunction_eq_one (Z : TQFT m (ModuleCat.{u} k)) (W : Closed m)
    [IsEmpty W.carrier] : Z.partitionFunction W = 1 := by
  have : IsEmpty (cylinder (ClosedOrientedManifold.empty m)).carrier :=
    isEmpty_cylinder_empty m
  have h : (Hom.mk W : ClosedOrientedManifold.empty m ⟶ ClosedOrientedManifold.empty m) =
      𝟙 (ClosedOrientedManifold.empty m) := Quotient.sound
    ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
       contMDiff_toFun := fun x => isEmptyElim x
       contMDiff_invFun := fun x => isEmptyElim x }, fun x => isEmptyElim x,
      ⟨1, one_pos, fun p _ => p.2.elim⟩, ⟨1, one_pos, fun p _ => p.2.elim⟩⟩
  unfold partitionFunction
  rw [h]
  erw [Z.toFunctor.map_id, Category.id_comp]
  exact congrArg (fun φ : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) => φ.hom (1 : k))
    (Functor.Monoidal.ε_η Z.toFunctor)

/-- **Reduction to connected manifolds**: let a relation of closed manifolds match the pieces of the
first one with pieces of the second one.  A theory which does not distinguish connected manifolds in
the relation does not distinguish any. -/
theorem partitionFunction_eq_of_piece (Z : TQFT m (ModuleCat.{u} k))
    {R : Closed m → Closed m → Prop}
    (hempty : ∀ M N, R M N → IsEmpty M.carrier → IsEmpty N.carrier)
    (hpiece : ∀ M N, R M N → ∀ U : Clopens M.carrier, ∃ V : Clopens N.carrier,
      R (piece M U) (piece N V) ∧ R (piece M Uᶜ) (piece N Vᶜ))
    (H : ∀ M N, R M N → ConnectedSpace M.carrier → Z.partitionFunction M = Z.partitionFunction N)
    {M N : Closed m} (h : R M N) : Z.partitionFunction M = Z.partitionFunction N := by
  classical
  suffices key : ∀ (n : ℕ) (M N : Closed m) (F : Finset M.carrier), F.card ≤ n →
      (∀ z, ∃ x ∈ F, z ∈ connectedComponent x) → R M N →
        Z.partitionFunction M = Z.partitionFunction N by
    have : LocallyConnectedSpace M.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) M.carrier
    obtain ⟨F, -, hF⟩ := isCompact_univ.elim_nhds_subcover
      (fun x : M.carrier => connectedComponent x)
      (fun x _ => isOpen_connectedComponent.mem_nhds mem_connectedComponent)
    refine key F.card M N F le_rfl (fun z => ?_) h
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (hF (mem_univ z))
    exact ⟨x, hx, hz⟩
  intro n
  induction n with
  | zero =>
    intro M N F hF hcov h
    have : IsEmpty M.carrier := ⟨fun z => by
      obtain ⟨x, hx, -⟩ := hcov z
      exact absurd (Finset.card_pos.2 ⟨x, hx⟩) (by omega)⟩
    have := hempty M N h this
    rw [partitionFunction_eq_one Z M, partitionFunction_eq_one Z N]
  | succ n ih =>
    intro M N F hF hcov h
    rcases F.eq_empty_or_nonempty with hF0 | ⟨x, hx⟩
    · exact ih M N F (by simp [hF0]) hcov h
    have : LocallyConnectedSpace M.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) M.carrier
    let U : Clopens M.carrier :=
      ⟨connectedComponent x, isClosed_connectedComponent, isOpen_connectedComponent⟩
    obtain ⟨V, hV, hV'⟩ := hpiece M N h U
    rw [partitionFunction_eq_mul Z M U, partitionFunction_eq_mul Z N V]
    congr 1
    · exact H _ _ hV (isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := x)))
    · let F' : Finset (piece M Uᶜ).carrier := F.subtype (· ∈ (Uᶜ : Set M.carrier))
      refine ih _ _ F' ?_ (fun z => ?_) hV'
      · have h1 : F'.card = (F.filter (· ∈ (Uᶜ : Set M.carrier))).card := Finset.card_subtype _ _
        have h2 : F.filter (· ∈ (Uᶜ : Set M.carrier)) ⊂ F :=
          Finset.filter_ssubset.2 ⟨x, hx, fun h => h mem_connectedComponent⟩
        have h3 := Finset.card_lt_card h2
        omega
      · obtain ⟨y, hy, hzy⟩ := hcov (Subtype.val (z : (Uᶜ).toOpens))
        have hyU : y ∈ (Uᶜ : Set M.carrier) := fun hyU => (z : (Uᶜ).toOpens).2 (by
          show _ ∈ connectedComponent x
          rwa [connectedComponent_eq hyU])
        exact ⟨⟨y, hyU⟩, Finset.mem_subtype.2 hy,
          ClosedOrientedManifold.mem_connectedComponent_subtype (Uᶜ).isClopen hyU
            (z : (Uᶜ).toOpens).2 hzy⟩

/-- The domain of the preferred chart of an open piece at a point. -/
private theorem mem_extChartAt_source_opens {H : Type} [TopologicalSpace H] {X : Type}
    [TopologicalSpace X] [ChartedSpace H X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : ModelWithCorners ℝ E H} (U : TopologicalSpace.Opens X) (x z : U) :
    z ∈ (extChartAt I x).source ↔ (z : X) ∈ (extChartAt I (x : X)).source := by
  rw [extChartAt_source, extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source, mem_preimage]

/-- An oriented homeomorphism restricts to pieces which it matches. -/
private theorem exists_homeomorph_piece {M N : Closed m} (h : M.carrier ≃ₜ N.carrier)
    (hh : M.orientation.HomeomorphPreserves N.orientation h) (U : Clopens M.carrier)
    (V : Clopens N.carrier) (hUV : ∀ x, x ∈ U ↔ h x ∈ V) :
    ∃ g : (piece M U).carrier ≃ₜ (piece N V).carrier,
      (piece M U).orientation.HomeomorphPreserves (piece N V).orientation g := by
  refine ⟨(h.subtype hUV : U.toOpens ≃ₜ V.toOpens), fun x _ => ?_⟩
  obtain ⟨A, S, G, hA, hS, hSs, hmaps, hG, hy⟩ :=
    hh (Subtype.val (x : U.toOpens)) BoundarylessManifold.isInteriorPoint
  refine ⟨A, (Subtype.val : U.toOpens → M.carrier) ⁻¹' S, fun p => G ((p.1 : U.toOpens).1, p.2), hA,
    continuous_subtype_val.continuousAt.preimage_mem_nhds hS, fun y hy => ?_, fun y hy => ?_,
    hG.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨hp.1, hp.2⟩, fun y hyS => ?_⟩
  · exact (mem_extChartAt_source_opens U.toOpens (x : U.toOpens) (y : U.toOpens)).2 (hSs hy)
  · exact (mem_extChartAt_source_opens V.toOpens ((h.subtype hUV : U.toOpens ≃ₜ V.toOpens) x)
      ((h.subtype hUV : U.toOpens ≃ₜ V.toOpens) y)).2 (hmaps hy)
  · obtain ⟨h0, h1, h2⟩ := hy _ hyS
    exact ⟨h0, h1, fun t ht => (h2 t ht).trans Subtype.ext_iff.symm⟩

/-- **Reduction to connected manifolds** for homeomorphisms. -/
theorem partitionFunction_eq_of_forall_connected (Z : TQFT m (ModuleCat.{u} k))
    (H : ∀ X Y : BordismB (𝟙_ (ClosedOrientedManifold m)) (𝟙_ (ClosedOrientedManifold m)),
      ConnectedSpace X.carrier → ConnectedSpace Y.carrier → ∀ h : X.carrier ≃ₜ Y.carrier,
        X.orientation.HomeomorphPreserves Y.orientation h →
          Z.partitionFunction X = Z.partitionFunction Y)
    (M N : BordismB (𝟙_ (ClosedOrientedManifold m)) (𝟙_ (ClosedOrientedManifold m)))
    (h : M.carrier ≃ₜ N.carrier) (hh : M.orientation.HomeomorphPreserves N.orientation h) :
    Z.partitionFunction M = Z.partitionFunction N := by
  refine partitionFunction_eq_of_piece Z (R := fun M N => ∃ h : M.carrier ≃ₜ N.carrier,
    M.orientation.HomeomorphPreserves N.orientation h) (fun M N ⟨h, _⟩ _ => h.symm.toEquiv.isEmpty)
    (fun M N ⟨h, hh⟩ U => ?_) (fun M N ⟨h, hh⟩ _ =>
      H M N ‹_› (h.surjective.connectedSpace h.continuous) h hh) ⟨h, hh⟩
  let V : Clopens N.carrier := ⟨h.symm ⁻¹' U, U.isClopen.preimage h.symm.continuous⟩
  exact ⟨V, exists_homeomorph_piece h hh U V fun x => by
      show x ∈ U ↔ h.symm (h x) ∈ U
      rw [h.symm_apply_apply],
    exists_homeomorph_piece h hh Uᶜ Vᶜ fun x => by
      show x ∉ U ↔ h.symm (h x) ∉ U
      rw [h.symm_apply_apply]⟩

end TQFT

end BordismB

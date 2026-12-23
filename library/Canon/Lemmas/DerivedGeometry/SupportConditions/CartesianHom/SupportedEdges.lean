import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeHom
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveRestriction
import Canon.Lemmas.DerivedGeometry.QCohSections
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedPairs
import Canon.Lemmas.InfinityCat.FullSubfamily

/-!
# CoCartesian edges of supported modules

A coCartesian edge of modules over points between supported modules is coCartesian in the
supported family.  In particular the edge of the map of a semifree module to its base change is
one, when the base change is supported.

## Main results

* `InfinityCat.isCoCartesianEdge_preimage_inf_fullSubcomplex`
* `DerivedGeometry.Prestack.isCoCartesianEdge_pairEdge`
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace InfinityCat

/-- An edge of a full subfamily over a simplicial subset of the base is coCartesian as soon as it
is coCartesian in the family. -/
theorem isCoCartesianEdge_preimage_inf_fullSubcomplex {X B : SSet.{u}} {q : X ⟶ B}
    {A : B.Subcomplex} {P : Set (X _⦋0⦌)}
    {r : ((A.preimage q ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex) : SSet.{u}) ⟶
      (A : SSet.{u})}
    (hr : r ≫ A.ι = (A.preimage q ⊓ InfinityCat.fullSubcomplex X P).ι ≫ q)
    (e : ((A.preimage q ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex) : SSet.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge q e.1) : IsCoCartesianEdge r e := by
  let P' : Set ((A.preimage q : SSet.{u}) _⦋0⦌) := {x | x.1 ∈ P}
  let V := InfinityCat.fullSubcomplex (A.preimage q : SSet.{u}) P'
  let W : X.Subcomplex := A.preimage q ⊓ InfinityCat.fullSubcomplex X P
  let θ₀ : (W : SSet.{u}) ⟶ (A.preimage q : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  let θ : (W : SSet.{u}) ⟶ (V : SSet.{u}) :=
    Subcomplex.lift θ₀ (InfinityCat.range_le_fullSubcomplex θ₀ fun x =>
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2.2)
  have : IsIso θ := ⟨Subcomplex.lift (V.ι ≫ (A.preimage q).ι) (le_inf
      (by rintro d _ ⟨x, rfl⟩; exact x.1.2)
      (InfinityCat.range_le_fullSubcomplex _ fun x =>
        (InfinityCat.vertex_mem_fullSubcomplex_iff (P := P') _).1 x.2)),
    rfl, rfl⟩
  have hθ : θ ≫ V.ι ≫ A.fromPreimage q = r ≫ 𝟙 _ := by
    rw [Category.comp_id, ← cancel_mono A.ι, hr]
    rfl
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_horiz_isIso ⟨hθ⟩) ?_
  exact isCoCartesianEdge_fullSubcomplex_ι_comp (A.fromPreimage q) P' (θ.app _ e)
    (IsCoCartesianEdge.of_isPullback (LeftLocalization.isPullback_fromPreimage q A) he)

end InfinityCat

namespace DerivedGeometry

namespace Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} [Algebra ℚ k] {D : Type (u + 1)}
  [Category.{u + 1} D] {j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})} {N : SupportCondition Y}
  {d d' : D}

/-- **The edge of a map of supported pairs is coCartesian** if the extension of the map to the
base change is a quasi-isomorphism. -/
theorem isCoCartesianEdge_pairEdge {X X' : SemifreePair k} (hX : IsSupportedPair j N d X)
    (hX' : IsSupportedPair j N d' X') (l : d ⟶ d') (f : X ⟶ X') (hf)
    (hq : DGModule.quasiIsomorphisms X'.alg.1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))) :
    IsCoCartesianEdge (supportedModulesProj Y N) (pairEdge hX hX' l f hf).edge :=
  isCoCartesianEdge_preimage_inf_fullSubcomplex (Subcomplex.lift_ι _ _) _
    (IsCoCartesianEdge.of_isPullback (isPullback_modulesOverPoints Y)
      (SemifreePair.isCoCartesianEdge_edge_proj f hq))

/-- **The edge of the map to the base change is coCartesian.** -/
theorem isCoCartesianEdge_pairEdge_toBaseChange (φ : (levelAlgebra j d).1 ⟶ (levelAlgebra j d').1)
    {M : SemifreeModule (levelAlgebra j d).1.obj}
    (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩)
    (hM' : IsSupportedPair j N d' ⟨levelAlgebra j d', M.baseChange φ.hom⟩) (l : d ⟶ d') (hf) :
    IsCoCartesianEdge (supportedModulesProj Y N)
      (pairEdge hM hM' l (SemifreePair.toBaseChange φ M) hf).edge := by
  refine isCoCartesianEdge_pairEdge hM hM' l _ hf ?_
  have h : DGModule.baseChangeLift φ.hom (DGModule.toBaseChangeHom φ.hom M) =
      𝟙 (M.baseChange φ.hom).toDGModule := (M.baseChange φ.hom).hom_ext fun i => by
    exact (DGModule.baseChangeLift_gen φ.hom (DGModule.toBaseChangeHom φ.hom M) i).trans
      (SemifreeModule.toBaseChange_gen φ.hom i)
  show DGModule.quasiIsomorphisms _
    (DGModule.baseChangeLift φ.hom (DGModule.toBaseChangeHom φ.hom M))
  rw [h]
  exact fun n => ⟨fun y hy => ⟨y, hy, by
      show y - y ∈ _
      rw [sub_self]
      exact zero_mem _⟩, fun _ _ hx => hx⟩

end Prestack

end DerivedGeometry

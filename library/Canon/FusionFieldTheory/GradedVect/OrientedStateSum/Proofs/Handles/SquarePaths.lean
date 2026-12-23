/-
Squares and arrows of the 1-morphisms of vector spaces with equal components.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.PairingSeparable
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.UnitCell
import Canon.Lemmas.FusionFieldTheory.Converse.VectInvertibleBimod

/-!
# Squares over vector spaces

Over an algebraically closed field the invertible bimodule categories between vector spaces are
trivial, so the loops of objects at vector spaces are connected.  Hence an arrow of the
1-morphisms from vector spaces to themselves is determined, up to paths, by the component of its
square, also after a weak equivalence of spaces of such arrows that carries squares to squares.

* `FusionFieldTheory.Handles.loopsConnected_core_vect`: the loops at vector spaces.
* `FusionFieldTheory.Handles.π₀_mk_eq_of_π₀_mk_square`: **components from squares.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory.Converse
open TensorCat.FinTensorCat (vect)

variable {k : Type} [Field k] [IsAlgClosed k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

include P in
/-- In a presentation over an algebraically closed field the loops of objects at vector spaces are
connected. -/
theorem loopsConnected_core_vect :
    LoopsConnected (A.obj (1 : ℕ)).core (P.obj (vect k)) := by
  refine loopsConnected_core P.complete fun a ha => ?_
  obtain ⟨M, hM⟩ := exists_oneClass_eq P (hoCat.homMk a)
  rw [← hM] at ha ⊢
  have := isSemisimple_vect_of_isIso_oneClass P M
  obtain ⟨N, hN, -⟩ := (isIso_oneClass_iff P M).1 ha
  obtain ⟨Z, ⟨c⟩⟩ := FinBimodCat.exists_composite M N
  obtain ⟨Φ⟩ := hN Z c
  rw [← (oneClass_eq_iff P).2 (nonempty_equivalence_regular_of_composite c Φ), oneClass_regular]

/-- **Components from squares.** If a weak equivalence from the 1-morphisms of vector spaces
carries squares to squares by `η`, a point whose square has the component of that of an arrow `e`
has the component of the image of `e`. -/
theorem π₀_mk_eq_of_π₀_mk_square {W : NUpleSimplicialSpace.{0} 2}
    (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ⟶ W)
    (hΦ : ∀ K, IsWeakEquivalence (Φ.app K)) {K : Fin 2 → SimplexCategory} {T : SSet.{0}}
    (c : W.obj (op K) ⟶ T) (η : ((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op K) ⟶ T)
    (hη : IsWeakEquivalence η)
    (hc : Φ.app (op K) ≫ c = (TCPresentation.homSpaceArrow (A.obj (1 : ℕ)) (P.obj (vect k))
      (P.obj (vect k))).app (op K) ≫ η)
    (z : (W.obj (op K)) _⦋0⦌)
    (e : ((oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).obj (op K)) _⦋0⦌)
    (h : SSet.π₀.mk (c.app (op ⦋0⦌) z) = SSet.π₀.mk (η.app (op ⦋0⦌)
      (((TCPresentation.homSpaceArrow (A.obj (1 : ℕ)) (P.obj (vect k))
        (P.obj (vect k))).app (op K)).app (op ⦋0⦌) e))) :
    SSet.π₀.mk z = SSet.π₀.mk ((Φ.app (op K)).app (op ⦋0⦌) e) := by
  let X := A.obj (1 : ℕ)
  let x := P.obj (vect k)
  have hX : IsCompleteNFoldSegal X := P.complete
  let arr := (TCPresentation.homSpaceArrow X x x).app (op K)
  obtain ⟨z', hz'⟩ := (hΦ (op K)).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨e', rfl⟩ := SSet.π₀.mk_surjective z'
  rw [SSet.mapπ₀_mk] at hz'
  have happ : ∀ y, c.app (op ⦋0⦌) ((Φ.app (op K)).app (op ⦋0⦌) y) =
      η.app (op ⦋0⦌) (arr.app (op ⦋0⦌) y) := fun y =>
    congrArg (fun t => t.app (op ⦋0⦌) y) hc
  have harr : SSet.π₀.mk (arr.app (op ⦋0⦌) e') = SSet.π₀.mk (arr.app (op ⦋0⦌) e) := by
    refine hη.bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← happ]
    exact (Bridge.π₀_mk_app_eq c hz').trans h
  refine hz'.symm.trans (Bridge.π₀_mk_app_eq (Φ.app (op K)) ?_)
  -- the homotopy fibre over the pair of the object
  let K₀ := (consFunctor 2).obj (⦋0⦌, K)
  let t : X.core ⟶ X.obj (op K₀) := X.map (toZero K₀).op
  have : SSet.KanComplex X.core := hX.2.1 _
  have : SSet.KanComplex (X.obj (op K₀)) := hX.2.1 _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op K)) := hX.2.1 _
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj (op K)) := hX.2.1 _
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj (op K)) ((X.curry _⦋0⦌).obj (op K))
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op K)) := this
  let u : zeroIndex 3 ⟶ K₀ := fun _ => SimplexCategory.const _ _ 0
  have ht : IsWeakEquivalence t := by
    have hu : IsWeakEquivalence (X.map u.op) :=
      CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hX.1.2 0) u
        (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl
    have hcomp : t ≫ X.map u.op = 𝟙 _ := by
      refine (X.map_comp (toZero K₀).op u.op).symm.trans ?_
      exact (congrArg (fun f => X.map (Quiver.Hom.op f))
        (hom_zeroIndex_ext (u ≫ toZero K₀) (𝟙 _))).trans (X.map_id _)
    exact hu.of_comp_right (hcomp ▸ isWeakEquivalence_id _)
  have h₀ : LoopsConnected ((X.curry _⦋0⦌).obj (op K)) (t.app (op ⦋0⦌) x) :=
    (loopsConnected_iff_of_isWeakEquivalence t ht rfl).1 (loopsConnected_core_vect P)
  refine Normalisation.π₀_mk_eq_of_π₀_mk_fst ?_ _ _ harr
  exact (h₀.prod h₀).congr (congrArg SSet.π₀.mk (Prod.ext (const_app_vertex (K := Δ[0]) _
    (SSet.yonedaEquiv (𝟙 _))).symm (const_app_vertex (K := Δ[0]) _
    (SSet.yonedaEquiv (𝟙 _))).symm))

end FusionFieldTheory.Handles

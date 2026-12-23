/-
The label of a cut cell with an empty middle slice.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SquareLabels

/-!
# Cuts at an empty slice

Let a cut cell have its middle slice on the leg of the regular bimodule category of vector spaces
and its two sides in the components of the images of the arrows of `t` into it and `s` out of it.
Then its long side is labelled by the composite of `t` and `s`, each composed with an
identification of its other slice: the label of a cut circle, without identification of the
empty slice.

## Main results

* `FusionFieldTheory.Handles.exists_legsLabel_iso_cut`: **the label of the long side.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {M Q : FinBimodCat k (vect k) (vect k)} {W : NUpleSimplicialSpace.{0} 2}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ⟶ W)
  {F G H : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {f : F ⟶ W.curry _⦋0⦌} {g : G ⟶ W.curry _⦋0⦌} {h : H ⟶ W.curry _⦋0⦌}
  {a : (Functor.const _).obj Δ[0] ⟶ F} {b : (Functor.const _).obj Δ[0] ⟶ G}
  {c : (Functor.const _).obj Δ[0] ⟶ H}
  (ha : a ≫ f = (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).objPoint (P.one M) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hb : b ≫ g = (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).objPoint
    (P.one (regular (vect k))) ≫ (curryMap Φ).app (op ⦋0⦌))
  (hc : c ≫ h = (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).objPoint (P.one Q) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (kW : ∀ K, SSet.KanComplex (W.obj K)) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))
  (kF : ∀ K, SSet.KanComplex (F.obj K)) (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))
  (kG : ∀ K, SSet.KanComplex (G.obj K)) (cG : ∀ K, IsWeakEquivalence (toUnit (G.obj K)))
  (kH : ∀ K, SSet.KanComplex (H.obj K)) (cH : ∀ K, IsWeakEquivalence (toUnit (H.obj K)))

include ha hb hc kW hΦ kF cF kG cG kH cH in
/-- **The label of the long side.** When the sides of a cut cell with an empty middle slice lie in
the components of the images of the arrows of `t` and `s`, its long side is labelled by
`(u ≫ t) ≫ (s ≫ v)` for equivalences `u` and `v` of the two slices. -/
theorem exists_legsLabel_iso_cut (t : M ⟶ regular (vect k)) (s : regular (vect k) ⟶ Q)
    (o : (legsComp f g h).Obj)
    (ht : SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) (objMap (legsFirst f g h) o)) =
      SSet.π₀.mk ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (objMap (TCPresentation.homSpaceArrow
          (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)))
          (P.one M) (P.one (regular (vect k)))) (P.two t))))
    (hs : SSet.π₀.mk ((hoPullback.fst _ _).app (op ⦋0⦌) (objMap (legsSecond f g h) o)) =
      SSet.π₀.mk ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex 1))).app (op ⦋0⦌)
        (objMap (TCPresentation.homSpaceArrow
          (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)))
          (P.one (regular (vect k))) (P.one Q)) (P.two s)))) :
    ∃ (u : M ⟶ M) (v : Q ⟶ Q),
      (∃ u' : M ⟶ M, Nonempty (u ≫ u' ≅ 𝟙 M) ∧ Nonempty (u' ≫ u ≅ 𝟙 M)) ∧
      (∃ v' : Q ⟶ Q, Nonempty (v ≫ v' ≅ 𝟙 Q) ∧ Nonempty (v' ≫ v ≅ 𝟙 Q)) ∧
      Nonempty ((legsLabel P Φ ha hc).obj ((u ≫ t) ≫ (s ≫ v)) ≅
        hoCat.mk (objMap (legsComposite f g h) o)) := by
  obtain ⟨u, u₀, hu, ⟨w₀, ⟨e₀⟩, -⟩, ⟨i⟩⟩ :=
    exists_legsLabel_iso_of_π₀_eq P Φ ha hb kW hΦ kF cF kG cG t _ ht
  obtain ⟨v, hv, ⟨j⟩⟩ := exists_legsLabel_iso_of_π₀_eq_vect P Φ hb hc kW hΦ kG cG kH cH s _ hs
  -- an equivalence of the empty slice is the identity
  obtain ⟨e⟩ := nonempty_iso_id_of_comp_iso_id e₀
  obtain ⟨K, -⟩ := exists_cutIso P Φ ha hb hc kW hΦ kF cF kG cG kH cH
  refine ⟨u, v, hu, hv, ⟨K (hoCat.mk o) (u ≫ t) (s ≫ v) ?_ ?_⟩⟩
  · exact (legsLabel P Φ ha hb).mapIso (Bicategory.whiskerLeftIso u
      ((Bicategory.rightUnitor t).symm ≪≫ Bicategory.whiskerLeftIso t e.symm)) ≪≫ i
  · exact j

end FusionFieldTheory.Handles

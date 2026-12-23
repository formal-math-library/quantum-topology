/-
A fully dualizable finite tensor category is separable.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Assembly
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ImageTwoCells
import Canon.FusionFieldTheory.Framed.Proofs.Converse.UniversalOfImage
import Canon.FusionFieldTheory.Framed.Proofs.Converse.VectDoubleLoops
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TwoReading
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.DualPart
import Canon.Lemmas.FusionFieldTheory.Converse.TransferSections

/-!
# Fully dualizable finite tensor categories are separable

Let `P` be a presentation over a perfect field. The part with duals of the target holds an object
over every fully dualizable object, so a fully dualizable labelled object has duality data whose
evaluation and coevaluation are adjointable there; their units make the evaluation and the
coevaluation projectively universal, and so the tensor category is separable.

* `FusionFieldTheory.isSeparable_of_isFullyDualizable`: the theorem.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  TensorCat.FinBimodCat

open scoped MonoidalCategory

namespace FusionFieldTheory

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- A 2-morphism over an image has the component of its label among the images. -/
theorem mem_range_of_isOverImage {X : NUpleSimplicialSpace.{0} 3} (f : X ⟶ A.obj (1 : ℕ))
    {C D : FinTensorCat.{0, 0, 1} k} {M N : FinBimodCat k C D} (φ : M ⟶ N)
    (h : IsOverImage P.complete f
      ((Dualizable.arrFunctor P.complete (P.obj C) (P.obj D)).map (twoClass P φ))) :
    SSet.mapπ₀ (((Dualizable.pairPins (n := 1) (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).app
          (op ⦋1⦌)) ≫
        ((Bridge.pinnedι ((A.obj (1 : ℕ)).cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌))
        (Dualizable.zeroArrow (P.two φ)).edgeClass ∈
      Set.range (SSet.mapπ₀ (((Bridge.cellsMap 1 f).app (op ⦋1⦌)).app (op ⦋1⦌))) := by
  refine (Eq.mp (congrArg (· ∈ _) ?_) h :)
  rw [SSet.mapπ₀_comp_apply]
  refine congrArg (SSet.mapπ₀ _) ?_
  exact (congrArg HoArrow.edgeClass ((HoPoint.arrow_map _ _).trans (congrArg _
    (Dualizable.arrow_zeroFunctor_map_homMk _ (P.two φ))))).trans (edgeClass_map _ _)

/-- A 2-morphism over the image of a part with adjoints for 2-morphisms has a right adjoint in the
homotopy bicategory of the space of 1-morphisms. -/
theorem exists_adjunction_oneHom_of_mem_range {n : ℕ} {X' X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {f : X' ⟶ X}
    (hf : ∀ K, CobordismLow.DualLink.IsComponentInclusion (f.app K))
    (hd : AdmitsAdjoints 2 X') {x y : X.Obj} (hH : IsCompleteNFoldSegal (X.homSpace x y))
    (hl : Converse.LoopsConnected _ (mapSpace.idPoint
      ((Functor.const SimplexCategoryᵒᵖ).obj (X.core ⊗ X.core))
      ((x, y) : (X.core ⊗ X.core) _⦋0⦌)))
    {M N : (X.homSpace x y).Obj} (p : ((X.homSpace x y).homSpace M N).Obj)
    (h : SSet.mapπ₀ ((Dualizable.pairPins X x y).app (op ⦋1⦌) ≫
        ((Bridge.pinnedι (X.cells 1)).app (op ⦋1⦌)).app (op ⦋1⦌))
        (Dualizable.zeroArrow (Y := X.homSpace x y) p).edgeClass ∈
      Set.range (SSet.mapπ₀ (((Bridge.cellsMap 1 f).app (op ⦋1⦌)).app (op ⦋1⦌)))) :
    ∃ g : Dualizable.pt hH N ⟶ Dualizable.pt hH M, Nonempty (Bicategory.Adjunction
      ((Dualizable.arrFunctor hH M N).obj (hoCat.mk p) :
        Dualizable.pt hH M ⟶ Dualizable.pt hH N) g) :=
  exists_adjunction_arrFunctor_of_isAdjointPair hH p
    (exists_isAdjointPair_homSpace_of_mem_range hX hf hd hl p h)

/-- **A fully dualizable finite tensor category is separable.** -/
theorem isSeparable_of_isFullyDualizable (C : FinTensorCat.{0, 0, 1} k)
    (hx : IsFullyDualizable A (P.obj C)) : IsSeparable k C.carrier := by
  obtain ⟨D, ι, hι, hD, hd, -, hland⟩ := TwoDim.exists_dualPart A P.monoidal
  obtain ⟨d, hd₀⟩ := hland _ hx
  obtain ⟨y, p, hp, hq⟩ := exists_exactPairing_of_hasDuals P.monoidal hD.1 hd ι d
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal P.complete _ _).2 hd₀)
  have hproj : ∀ {GF : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)}
      (η : FinBimodCat.regular (FinTensorCat.vect k) ⟶ GF),
      IsOverImage P.complete (ι.app (1 : ℕ))
        ((Dualizable.arrFunctor P.complete _ _).map (twoClass P η)) →
      Projective (η.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier)) := by
    intro GF η h
    have hH := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect k) (FinTensorCat.vect k)
    have hd₂ : AdmitsAdjoints 2 (D.obj (1 : ℕ)) := hd.2 2 two_pos (by norm_num)
    have key := @exists_adjunction_oneHom_of_mem_range 0 (D.obj (1 : ℕ)) (A.obj (1 : ℕ))
    dsimp only [Nat.reduceAdd] at key
    obtain ⟨g, ⟨adj⟩⟩ := key P.complete (hι _) hd₂ (x := P.obj (FinTensorCat.vect k))
      (y := P.obj (FinTensorCat.vect k)) hH (Converse.loopsConnected_idPoint_pairs_vect P)
      (M := P.one (FinBimodCat.regular (FinTensorCat.vect k))) (N := P.one GF) (P.two η)
      (mem_range_of_isOverImage P (ι.app (1 : ℕ)) η h)
    exact (Dualizable.twoTransfer P ![FinBimodCat.regular (FinTensorCat.vect k), GF]
      ).projective_unit_of_adjunction η adj
  have hj : AdmitsAdjoints 1 (D.obj (1 : ℕ)) := hd.2 1 one_pos (by norm_num)
  refine isSeparable_of_universal P (ι.app (1 : ℕ)) (fun M hM => ?_) (fun N hN => ?_) C y p hp hq
  · obtain ⟨L, GF, c, η, hη, hU⟩ :=
      exists_isUniversal_of_isImageClass_right P (hD.2 _) (hι _) hj M hM
    exact ⟨L, GF, c, _, hproj η hη, hU⟩
  · obtain ⟨M, GF, c, η, hη, hU⟩ :=
      exists_isUniversal_of_isImageClass_left P (hD.2 _) (hι _) hj N hN
    exact isSemisimple_left (hproj η hη) hU

end FusionFieldTheory

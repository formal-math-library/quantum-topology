/-
An exact endomorphism of the right adjoint of one of two strict adjunctions with one monad gives
one of the right adjoint of the other.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ExactSplitting
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.MultiplicationReading
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.SharedLetter
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RetractReadings

/-!
# Exact endomorphisms over a shared monad

Let two strict adjunctions have one monad. A class of a retract of the identity of the right
adjoint of the first gives the letter of the monad an endomorphism; some class of a retract of
the identity of the right adjoint of the second gives it the same one.

## Main results

* `HigherFusion.SplitColimits.exists_idRetract_of_letter`
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

namespace HigherFusion

/-- A class of a retract of an identity, between a section and a retraction, is again one. -/
theorem IsIdRetractClass.compress {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {a b : Y.Obj} {φ : hoCat.mk a ⟶ hoCat.mk a}
    (h : IsIdRetractClass φ) {s : hoCat.mk b ⟶ hoCat.mk a} {c : hoCat.mk a ⟶ hoCat.mk b}
    (hsc : s ≫ c = 𝟙 _) : IsIdRetractClass (s ≫ φ ≫ c) := by
  obtain ⟨e, rfl, ⟨R⟩⟩ := h
  obtain ⟨Φ, -, hΦ⟩ := exists_conjFunctor hY s c
  have hid : hoCat.homMk (Φ.obj (hoCat.mk (Y.idHom a))).as = hoCat.homMk (Y.idHom b) := by
    refine (hΦ _).trans (Eq.trans ?_ (hoCat.homMk_idHom b).symm)
    refine (congrArg (fun f => s ≫ f ≫ c) (hoCat.homMk_idHom a)).trans ?_
    exact (congrArg (s ≫ ·) (Category.id_comp _)).trans hsc
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hY hid
  exact ⟨_, hΦ (hoCat.mk e), ⟨(R.map Φ).trans (Retract.ofIso i)⟩⟩

namespace SplitColimits

open AdjunctionCells (one two)

variable {X : NUpleSimplicialSpace.{0} 3}

/-- Reading classes through the identity keeps and detects classes of retracts of identities. -/
theorem readsIdRetract_readHom (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {q : (X.homSpace x y).Obj} :
    (∀ φ : hoCat.mk q ⟶ hoCat.mk q, IsIdRetractClass φ →
        ReadsIdRetract hX ((readHom hX (𝟙 X) x y).map φ)) ∧
      ∀ θ : (readHom hX (𝟙 X) x y).obj (hoCat.mk q) ⟶ (readHom hX (𝟙 X) x y).obj (hoCat.mk q),
        ReadsIdRetract hX θ → ∃ φ, IsIdRetractClass φ ∧ θ = (readHom hX (𝟙 X) x y).map φ := by
  have key : ∀ (Φ : hoCat (X.homSpace x y) ⥤ hoCat (X.homSpace x y)) (_ : Φ = 𝟭 _),
      (∀ φ : hoCat.mk q ⟶ hoCat.mk q, IsIdRetractClass φ →
        ReadsIdRetract hX ((Φ ⋙ arrowHom hX x y).map φ)) ∧
      ∀ θ : (Φ ⋙ arrowHom hX x y).obj (hoCat.mk q) ⟶ (Φ ⋙ arrowHom hX x y).obj (hoCat.mk q),
        ReadsIdRetract hX θ → ∃ φ, IsIdRetractClass φ ∧ θ = (Φ ⋙ arrowHom hX x y).map φ := by
    rintro Φ rfl
    refine ⟨fun φ h => readsIdRetract_map h, fun θ h => ?_⟩
    obtain ⟨φ, hφ, e⟩ := h.exists_class (Iso.refl _)
    exact ⟨φ, hφ, e.trans (by simp)⟩
  exact key _ ((congrArg hoCat.map (homSpaceMap_id X x y)).trans (hoCat.map_id _))

/-- **An exact endomorphism over a shared monad.** Some class of a retract of the identity of the
right adjoint of the second adjunction gives the letter the endomorphism that a given one of the
first gives. -/
theorem exists_idRetract_of_letter (hX : IsCompleteNFoldSegal X) (aL aP : adjunctionShape ⟶ X)
    (hμ : monadToAdjunction ≫ aL = monadToAdjunction ≫ aP) {z P u : X.Obj}
    (hzL : objMap aL two = z) (huL : objMap aL one = u) (hP : objMap aP two = P)
    (huP : objMap aP one = u)
    (E : hoCat.mk (rightArrow aL huL hzL) ⟶ hoCat.mk (rightArrow aL huL hzL))
    (hE : IsIdRetractClass E) :
    ∃ b : hoCat.mk (rightArrow aP huP hP) ⟶ hoCat.mk (rightArrow aP huP hP),
      IsIdRetractClass b ∧
      (readIso₃ hX (letterWitness aP huP hP) (compFirst_triWitness aP 0 1 2 _ _ huP hP huP)
          (compSecond_triWitness aP 0 1 2 _ _ huP hP huP)
          ((compComposite_triWitness aP 0 1 2 _ _ huP hP huP).trans
            (letterArrow_eq hμ huL huP))).hom ≫
        _ ◁ (readHom hX (𝟙 X) P u).map b ≫
          (readIso₃ hX (letterWitness aP huP hP) (compFirst_triWitness aP 0 1 2 _ _ huP hP huP)
            (compSecond_triWitness aP 0 1 2 _ _ huP hP huP)
            ((compComposite_triWitness aP 0 1 2 _ _ huP hP huP).trans
              (letterArrow_eq hμ huL huP))).inv =
      (readIso₃ hX (letterWitness aL huL hzL) (compFirst_triWitness aL 0 1 2 _ _ huL hzL huL)
          (compSecond_triWitness aL 0 1 2 _ _ huL hzL huL)
          (compComposite_triWitness aL 0 1 2 _ _ huL hzL huL)).hom ≫
        _ ◁ (readHom hX (𝟙 X) z u).map E ≫
          (readIso₃ hX (letterWitness aL huL hzL) (compFirst_triWitness aL 0 1 2 _ _ huL hzL huL)
            (compSecond_triWitness aL 0 1 2 _ _ huL hzL huL)
            (compComposite_triWitness aL 0 1 2 _ _ huL hzL huL)).inv := by
  obtain ⟨-, hN, hw⟩ := shared_points huL hμ huP
  have hTP := letterArrow_eq hμ huL huP
  have t₁a := compFirst_triWitness aL 0 2 4 (by decide) (by decide) huL huL huL
  have t₁b : objMap (X.compSecond u u u)
      (triWitness aL 0 2 4 (by decide) (by decide) huL huL huL) = letterArrow aL huL :=
    (compSecond_triWitness aL 0 2 4 _ _ huL huL huL).trans (segArrow_congr aL
      (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)) _ _ _ _)
  have t₁d := compComposite_triWitness aL 0 2 4 (by decide) (by decide) huL huL huL
  have L₂a := compFirst_triWitness aL 1 2 4 (by decide) (by decide) hzL huL huL
  have L₂d := compComposite_triWitness aL 1 2 4 (by decide) (by decide) hzL huL huL
  have L₀a := compFirst_triWitness aL 0 1 2 (by decide) (by decide) huL hzL huL
  have L₀b := compSecond_triWitness aL 0 1 2 (by decide) (by decide) huL hzL huL
  have L₀d := compComposite_triWitness aL 0 1 2 (by decide) (by decide) huL hzL huL
  have P₂a := compFirst_triWitness aP 1 2 4 (by decide) (by decide) hP huP huP
  have P₂b := (compSecond_wordWitness aP huP hP).trans hTP
  have P₂d := compComposite_triWitness aP 1 2 4 (by decide) (by decide) hP huP huP
  have P₀a := compFirst_triWitness aP 0 1 2 (by decide) (by decide) huP hP huP
  have P₀b := compSecond_triWitness aP 0 1 2 (by decide) (by decide) huP hP huP
  have P₀d := (compComposite_triWitness aP 0 1 2 (by decide) (by decide) huP hP huP).trans hTP
  refine Exists.elim (exists_multiplication_reading aL huL hzL hX rfl rfl rfl rfl rfl rfl rfl rfl
    L₂a (compSecond_wordWitness aL huL hzL) L₂d L₀a L₀b L₀d t₁a t₁b t₁d
    (f := counitHom aL huL hzL) (by simp)) fun θL hL => ?_
  refine Exists.elim (exists_multiplication_reading aP huP hP hX rfl rfl hTP rfl hN.symm rfl rfl
    hw.symm P₂a P₂b P₂d P₀a P₀b P₀d t₁a t₁b t₁d
    (f := counitHom aP huP hP) (by simp)) fun θP hP' => ?_
  rw [← multiplicationHom_eq huL hμ huP rfl rfl hN.symm hTP] at hP'
  refine Exists.elim (exists_conj_of_counit aL huL hzL hX rfl rfl rfl rfl rfl rfl L₂a
    (compSecond_wordWitness aL huL hzL) L₂d L₀a L₀b L₀d
    (f := counitHom aL huL hzL) (by simp)) fun θ hθ => ?_
  let EE := (readHom hX (𝟙 X) z u).map E
  let e := θ.inv ≫ EE ≫ θ.hom
  have he : θ.hom ≫ e ≫ θ.inv = EE := by simp [e]
  have key := comp_multiplication_eq _ _ θL _ hL.1 hL.2 ((hθ e).trans (congrArg (_ ≫ ·) he))
  have he' : ReadsIdRetract hX e := ((readsIdRetract_readHom hX).1 E hE).conj θ.symm
  have hφ := (he'.whiskerLeft
    ((readHom hX (𝟙 X) u z).obj (hoCat.mk (leftArrow aL huL hzL)))).conj
      (readIso₃ hX (letterWitness aL huL hzL) L₀a L₀b L₀d)
  have hW := (hφ.whiskerLeft ((readHom hX (𝟙 X) P u).obj (hoCat.mk (rightArrow aP huP hP)))).conj
    (readIso₃ hX (wordWitness aP huP hP) P₂a P₂b P₂d)
  refine Exists.elim ((readsIdRetract_readHom hX (x := P) (y := u)
    (q := wordArrow aP huP hP)).2 _ hW) ?_
  rintro φ' ⟨hφ', eφ'⟩
  refine Exists.elim (exists_section_counitHom aP huP hP) fun s hs => ?_
  refine ⟨s ≫ φ' ≫ counitHom aP huP hP,
    hφ'.compress (isCompleteNFoldSegal_homSpace hX P u) hs, ?_⟩
  have hs' : (readHom hX (𝟙 X) P u).map s ≫ (readHom hX (𝟙 X) P u).map (counitHom aP huP hP) =
      𝟙 _ := by rw [← CategoryTheory.Functor.map_comp, hs, CategoryTheory.Functor.map_id]
  have hb := ((readHom hX (𝟙 X) P u).map_comp s (φ' ≫ counitHom aP huP hP)).trans
    (congrArg (_ ≫ ·) (((readHom hX (𝟙 X) P u).map_comp φ' (counitHom aP huP hP)).trans
      (congrArg (· ≫ _) eφ'.symm)))
  refine Eq.trans (congrArg (fun q => _ ≫ _ ◁ q ≫ _) hb) ?_
  exact letter_eq_of_section _ _ θP _ hP'.1 hP'.2 hs' key

end SplitColimits

end HigherFusion

end

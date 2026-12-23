/-
Diagrams between labelled points moved along a path of the plane with layered lanes.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.PlanePath
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RowLayers

/-!
# Moves that reorder labelled points in layers

A path of the plane that carries labelled points of the middle line to points of the middle line,
two of them meeting across only at different depths and then the one of smaller depth behind,
carries a diagram between these points to one whose value is conjugate to its own by the layered
reordering of the labels.

## Main results

* `FieldTheoryResults.Orbifold.IsPlanePath.exists_labelsMoved`: the moved diagram and its value.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB
open LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)
open scoped ContDiff

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {ι : Type w} [DecidableEq ι]
  {U : Set (ℝ × ℝ)} {P : ℝ → ℝ × ℝ → ℝ × ℝ}

/-- **A diagram between labelled points moved along a layered path** has the conjugate value. -/
theorem IsPlanePath.exists_labelsMoved (hθ : TensorCat.IsRibbon θ) (hP : IsPlanePath U P)
    (pt : ι → C × Bool) (d : ι → ℕ) {place place₁ : ι → ℝ} {A A₁ : Boundary C}
    (hA : A.IsCentred) (hA₁ : A₁.IsCentred)
    (hAp : A.pts = range fun i => (((1 / 2 : ℝ), place i), ((1 : ℝ), (0 : ℝ)), pt i))
    (hA₁p : A₁.pts = range fun i => (((1 / 2 : ℝ), place₁ i), ((1 : ℝ), (0 : ℝ)), pt i))
    (hmove : ∀ i, ((1 / 2 : ℝ), place i) ∈ U ∧
      (∀ t, 0 < (fderiv ℝ (P t) ((1 / 2 : ℝ), place i) (1, 0)).1) ∧
      P 1 ((1 / 2 : ℝ), place i) = (1 / 2, place₁ i) ∧
      (fderiv ℝ (P 1) ((1 / 2 : ℝ), place i) (1, 0)).2 = 0)
    (hlay : ∀ t i j, i ≠ j → (P t ((1 / 2 : ℝ), place i)).2 = (P t ((1 / 2 : ℝ), place j)).2 →
      d i ≠ d j ∧ (d i < d j →
        (P t ((1 / 2 : ℝ), place j)).1 < (P t ((1 / 2 : ℝ), place i)).1))
    {l m : List ι} (hl : l.Pairwise fun i j => place i < place j) (hlm : ∀ i, i ∈ l)
    (hm : m.Pairwise fun i j => place₁ i < place₁ j) (hmm : ∀ i, i ∈ m) (h : LayerPath d l m)
    (D : Diagram A A) (hD : ∀ p ∈ D.support, ((p.1, p.2.1) : ℝ × ℝ) ∈ U) :
    ∃ D' : Diagram A₁ A₁, D'.figure = D.figure.map (planeLift (P 1)) ∧
      ∀ (eA : A.colWord.map signedObj = l.map (labelLetter pt))
        (eA₁ : A₁.colWord.map signedObj = m.map (labelLetter pt)),
        ((Boundary.evalObjIso A ≪≫ signedIso (labelLetter pt) eA).inv ≫
            D.presentedVal hθ hA hA ≫
              (Boundary.evalObjIso A ≪≫ signedIso (labelLetter pt) eA).hom) ≫
            layerMap (labelLetter pt) h =
          layerMap (labelLetter pt) h ≫
            ((Boundary.evalObjIso A₁ ≪≫ signedIso (labelLetter pt) eA₁).inv ≫
              D'.presentedVal hθ hA₁ hA₁ ≫
              (Boundary.evalObjIso A₁ ≪≫ signedIso (labelLetter pt) eA₁).hom) := by
  classical
  have hnl : l.Nodup := hl.imp fun {i j} e => fun he => e.ne (by rw [he])
  have hnm : m.Nodup := hm.imp fun {i j} e => fun he => e.ne (by rw [he])
  let el := hnl.getEquivOfForallMemList l hlm
  let em := hnm.getEquivOfForallMemList m hmm
  have hlen : m.length = l.length := (List.perm_of_nodup_nodup_toFinset_eq hnm hnl (by
    ext i; simp [hlm, hmm])).length_eq
  let a : Fin l.length → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
    fun i => (((1 / 2 : ℝ), place (el i)), ((1 : ℝ), (0 : ℝ)), pt (el i))
  have ha : range a = A.pts := by
    rw [hAp]
    exact el.surjective.range_comp fun i => (((1 / 2 : ℝ), place i), ((1 : ℝ), (0 : ℝ)), pt i)
  have hinj : Function.Injective a := fun i j e => by
    have e' : place (el i) = place (el j) := congrArg (fun q => q.1.2) e
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with h' | h'
    · exact (List.pairwise_iff_getElem.1 hl i j i.2 j.2 h').ne e'
    · exact (List.pairwise_iff_getElem.1 hl j i j.2 i.2 h').ne e'.symm
  have hAm : MovesCentred U P A := fun x hx => by
    obtain ⟨i, rfl⟩ := (hAp ▸ hx : x ∈ range _)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hmove i
    exact ⟨h₁, fun t _ => h₂ t, by rw [h₃], h₄⟩
  have hA₁P : A₁.pts = (fun x => (P 1 x.1, x.2)) '' A.pts := by
    rw [hA₁p, hAp, ← range_comp]
    exact congrArg range (funext fun i => by rw [Function.comp_apply, (hmove i).2.2.1])
  obtain ⟨L, hL⟩ := hP.exists_track hAm hA ha hinj
  obtain ⟨-, hmem, h0, h1⟩ := time_facts
  let M := labelTracks pt L el
  have hM0 : A.pts = (M.boundary 0).pts := by
    refine ha.symm.trans (congrArg range (funext fun i => ?_))
    simp only [M, Lanes.tracks, hL, h0 0 (by norm_num), hP.zero _ (hmove (el i)).1, a]
  have hM1 : A₁.pts = (M.boundary 1).pts := by
    rw [hA₁P, ← ha, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    simp only [M, Lanes.tracks, hL, h1 1 (by norm_num), Function.comp_apply, a]
  obtain ⟨MA, hMA⟩ := M.exists_diagram A A₁ hM0 hM1
  obtain ⟨D', hD', hv⟩ := hP.exists_moved hθ hA hA hA₁ hA₁ hAm hAm hA₁P hA₁P D hD ha ha L hL L hL
    hMA hMA
  refine ⟨D', hD', fun eA eA₁ => ?_⟩
  have h₀ : HasLabels L el 0 (labelList l) := by
    refine ⟨Equiv.refl _, fun i j hij => ?_, ?_⟩
    · simp only [Equiv.refl_apply, hL, h0 0 (by norm_num), hP.zero _ (hmove _).1, a]
      exact List.pairwise_iff_getElem.1 hl i j i.2 j.2 hij
    · rw [labels_labelList]
      exact List.ofFn_getElem
  have h₁ : HasLabels L el 1 (labelList m) := by
    refine ⟨(finCongr hlen.symm).trans (em.trans el.symm), fun i j hij => ?_, ?_⟩
    · simp only [hL, h1 1 (by norm_num), a, Equiv.trans_apply, Equiv.apply_symm_apply,
        (hmove _).2.2.1]
      exact List.pairwise_iff_getElem.1 hm i j (by omega) (by omega) hij
    · rw [labels_labelList]
      refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
      simp [em]
  have key := presentedVal_layerMap (pt := pt) (d := d) hθ hnl h₀ h₁ (fun t i j hne e => by
    simp only [hL, a] at e ⊢
    exact hlay _ _ _ (fun e' => hne (el.injective e')) e) h hA hA₁ hM0 hM1 eA eA₁ hMA
  set iA := Boundary.evalObjIso A ≪≫ signedIso (labelLetter pt) eA
  set iA₁ := Boundary.evalObjIso A₁ ≪≫ signedIso (labelLetter pt) eA₁
  rw [← key]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hv]

end FieldTheoryResults.Orbifold

end

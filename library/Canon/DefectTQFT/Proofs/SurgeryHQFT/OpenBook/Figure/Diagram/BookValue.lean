/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RestPicture
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookChain
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.PassageSlabs

/-!
# The value of the diagram of a book

The front picture of a book is cut by levels between its letters and below its excursions at rest.
When the slab values are the pictures of the letters and of the excursions, and the framings pass
at most once through the back along each ribbon, the value of the diagram is the picture of the
book between the objects of the first row.

## Main results

* `DefectTQFT.BookPage.exists_presentedVal_bookPicture`: the value.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB RibbonGraphB.Diagram Set
open DefectTQFT.NeutralBraiding DefectTQFT.BookPicture
open TangleB.RibbonCat (signedObj)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} (c : ∀ g, (S.grading.component g).FullSubcategory)
  {d : ι → G} (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a)) {r : Rim G}
  [RightRigidCategory (S.grading.component 1).FullSubcategory]
  {θ : 𝟭 (S.grading.component 1).FullSubcategory ≅ 𝟭 (S.grading.component 1).FullSubcategory}
  {hθ : letI := GModular.neutralBraided S; TensorCat.IsRibbon θ}
  {A : Boundary (S.grading.component 1).FullSubcategory} {D : Diagram A A}
  {W : Finset (ℝ × ℝ)} {L : Set ℝ}

/-- **The value of the diagram of a book**: from the rows between the letters, the top row over the
excursions and the values of the slabs, the picture of the book. -/
theorem exists_presentedVal_bookPicture (hD : D.IsFrontPicture) (hA : A.IsCentred)
    (hpass : ∀ q, IsInFront (D.strand q) (D.framing q) ∨ HasPassage (D.strand q) (D.framing q))
    (hdouble : ∀ q q', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand q s).2 = (D.strand q' s').2 → (q, s) ≠ (q', s') →
        ∃ i ∈ W, (D.strand q s).2.2 ∈ Ioo i.1 i.2)
    (hL : L.Finite) (hL01 : L ⊆ Ioo 0 1) (hLW : ∀ z ∈ L, ∀ i ∈ W, z ∉ Icc i.1 i.2)
    (hreg : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand q s).2.2 ∈ L → (deriv (D.strand q) s).2.2 ≠ 0)
    (hcoupon : ∀ x, ∀ q ∈ unitSquare, (D.plaque x q).2.2 ∉ L)
    (w : List (ℕ × Bool)) (R : ℕ → Row G ι) (hR : ∀ j, IsRow d r (R j))
    (hc : ∀ j (hj : j < w.length), IsCrossing d r w[j] (R j) (R (j + 1)))
    (hend : R w.length = R 0) (P : ℕ → D.Row) (T : D.Row) (htop : T.height = 1)
    (hbot : (P w.length).height = 0) (hmid : ∀ j < w.length, (P j).height ∈ L)
    (hlt : ∀ j < w.length, (P (j + 1)).height < (P j).height)
    (hletter : letI := GModular.neutralBraided S
      ∀ j (hj : j < w.length), HasSignedValue hθ D W L (labelObj S) (P (j + 1)) (P j)
        (letterPictureMap S c d obj hobj r w[j] (R j) (R (j + 1)) (hR j) (hR (j + 1)) (hc j hj)))
    (hrest : letI := GModular.neutralBraided S
      HasSignedValue hθ D W L (labelObj S) (P 0) T
        (staticPicture S c d obj hobj r (R 0) (hR 0))) :
    letI := GModular.neutralBraided S
    ∃ e : A.evalObj ≅ pictureObj S c d obj hobj r (R 0) (hR 0),
      D.presentedVal hθ hA hA = e.hom ≫
        (eqToHom (pictureObj_congr S c d obj hobj r hend.symm (hR 0) (hR _)) ≫
          bookPicture S c d obj hobj r w R hR hc) ≫ e.inv := by
  let _ := GModular.neutralBraided S
  have h0 : (P 0).height < T.height := by
    rw [htop]
    rcases w.length.eq_zero_or_pos with h | h
    · rw [← h, hbot]
      exact one_pos
    · exact (hL01 (hmid 0 h)).2
  obtain ⟨hP, hQ, hv⟩ := hasSignedValue_wordPicture_comp c obj hobj hL01 w R hR hc P T
    (staticPicture S c d obj hobj r (R 0) (hR 0)) (Or.inl htop) (Or.inl hbot) hmid h0 hlt hletter
    hrest
  obtain ⟨eA, eB, e⟩ := presentedVal_eq_of_hasSlabValue_passage hD hA hA hpass hdouble hL hL01
    hLW hreg hcoupon hbot htop hv
  refine ⟨A.evalObjIso ≪≫ castIso signedObj eB ≪≫ signedIso (labelObj S) hQ, ?_⟩
  rw [e, bookPicture]
  have key : (castIso signedObj eA).hom ≫ (signedIso (labelObj S) hP).hom =
      (castIso signedObj eB).hom ≫ (signedIso (labelObj S) hQ).hom ≫
        eqToHom (pictureObj_congr S c d obj hobj r hend.symm (hR 0) (hR _)) := by
    simp [castIso, signedIso]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
  rw [reassoc_of% key]

end DefectTQFT.BookPage

end

import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Tensor
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CapPredicate
import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarTransfer

/-!
# Bending 1-morphisms read as bending arrows

When the endomorphisms of the first of two objects bend along a 1-morphism into their fold by an
equivalence, the morphism of that 1-morphism in the truncation is a bending arrow.

## Main results

* `CobordismProgram.Noncompact.isBendingArrow_of_bend`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory CategoryTheory.Prod

noncomputable section

namespace CobordismProgram.Noncompact

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)

/-- The image of a 1-morphism under a map of labels has the image morphism. -/
theorem Reads.map_label {m m' : SegalGamma} (g : m ⟶ m')
    {A B : hoCat ((truncation 1 1).obj (C.obj m))} {a b : LabelBicat hC m} {F : a ⟶ b}
    {f : A ⟶ B} (h : Reads (hasCompleteCells hC m) F f) :
    Reads (hasCompleteCells hC m') ((labelMap hC g).map F)
      ((hoCat.map ((C ⋙ truncation 1 1).map g)).map f) :=
  h.map (C.map g) (hasCompleteCells hC m')

/-- **Bending by an equivalence gives a bending arrow.** -/
theorem isBendingArrow_of_bend {T : hoCat ((C ⋙ truncation 1 1).obj (2 : ℕ))}
    {U : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} {w : LabelBicat hC ((2 : ℕ) : SegalGamma)}
    (hw : w.mark = cellPoint (X := C.obj (2 : ℕ)) T.as) {o : LabelBicat hC ((1 : ℕ) : SegalGamma)}
    (F : o ⟶ (labelMap hC gammaFold).obj w)
    {c : U ⟶ (foldFunctor (C ⋙ truncation 1 1)).obj T}
    (hF : Reads (hasCompleteCells hC (1 : ℕ)) F c)
    [(Bicategory.bend (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w) F).IsEquivalence] :
    IsBendingArrow (C ⋙ truncation 1 1) c := by
  let H₁ := hasCompleteCells hC ((1 : ℕ) : SegalGamma)
  let H₂ := hasCompleteCells hC ((2 : ℕ) : SegalGamma)
  let P := labelMap hC (SegalGamma.segalMorphism 2 0)
  let Q := labelMap hC (SegalGamma.segalMorphism 2 1)
  let S := P.sectionAt Q w
  let bend := Bicategory.bend (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w) F
  intro g
  obtain ⟨G, hG⟩ := exists_reads H₁ g (a := o) (b := (labelMap hC gammaFold).obj w)
    hF.src_eq hF.tgt_eq
  obtain ⟨v, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := bend) G
  obtain ⟨Φ, hΦ⟩ := exists_morphism (H := H₂) (a := w) (b := w) (S.map v) hw hw
  have hv : ∀ (v' : Pseudofunctor.EndBicat.pt (P.obj w) ⟶ Pseudofunctor.EndBicat.pt _)
      {Φ' : T ⟶ T},
      Reads H₂ (a := w) (b := w) (S.map v') Φ' →
        Reads H₁ (bend.obj v') (c ≫ (foldFunctor (C ⋙ truncation 1 1)).map Φ') :=
    fun v' Φ' h ↦ hF.comp (h.map_label hC gammaFold)
  have hsnd := hΦ.map_label hC (SegalGamma.segalMorphism 2 1)
  refine ⟨Φ, ⟨?_, ((hv v hΦ).eq_iff hG).2 ⟨i⟩⟩, fun Φ' ⟨h₁, h₂⟩ ↦ ?_⟩
  · exact (hsnd.eq_iff (reads_id H₁ hsnd.src_eq)).2
      ⟨(CategoryTheory.Prod.snd _ _).mapIso (P.sectionAtIso Q w v)⟩
  · obtain ⟨G', hG'⟩ := exists_reads H₂ Φ' (a := w) (b := w) hw hw
    let v' : Pseudofunctor.EndBicat.pt (P.obj w) ⟶ Pseudofunctor.EndBicat.pt _ :=
      Bicategory.InducedBicategory.mkHom (P.map G')
    have hs := hG'.map_label hC (SegalGamma.segalMorphism 2 1)
    obtain ⟨k⟩ := (hs.eq_iff (reads_id H₁ hs.src_eq)).1 h₁
    have hG'' : Nonempty (S.map v' ≅ G') :=
      ⟨((P.pairing Q).mapFunctor w w).preimageIso
        (P.sectionAtIso Q w v' ≪≫ (Iso.prod (Iso.refl (P.map G')) k).symm)⟩
    obtain ⟨k'⟩ := hG''
    have hΦ' : Reads H₂ (a := w) (b := w) (S.map v') Φ' := hG'.congr k'.symm
    obtain ⟨l⟩ := ((hv v' hΦ').eq_iff (hv v hΦ)).1
      (h₂.trans (((hv v hΦ).eq_iff hG).2 ⟨i⟩).symm)
    exact (hΦ'.eq_iff hΦ).2 ⟨(S.mapFunctor _ _).mapIso (bend.preimageIso l)⟩

end CobordismProgram.Noncompact

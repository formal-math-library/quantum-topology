/-
The normal form of closed sentences in a model of the modular presentation.
-/
import Canon.Lemmas.BordismPresentation.Generation.Cusp
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.Words

/-!
# The normal form of closed sentences

In the category of sentences of a model of the modular presentation up to paragraphs, the circle
is a commutative Frobenius object: the unit, associativity and commutativity laws are the
invertible generators, the Frobenius laws are the Frobeniusators, and the laws of the coproduct
follow by uniqueness of adjoints.  Hence every closed sentence is paragraph-isomorphic to a
standard closed sentence.

## Main results

* `BordismPresentation.Generation.exists_paragraphIsomorphic_closedStandard`: every closed
  sentence is paragraph-isomorphic to `closedStandard hs` for some list `hs`.
* `BordismPresentation.Generation.exists_retract_closedStandard`: hence it is a retract of one
  by values of paragraphs.
-/

universe w v u₁ u

open CategoryTheory MonoidalCategory
open CategoryTheory.Bicategory (SymMonBicat BinarySentence BinaryWord₁ RibbonGen₁ RibbonGen₂
  Paragraph ModularModel.modularRelations anomalyFreeModularPresentation)

namespace BordismPresentation.Generation

open CategoryTheory.Bicategory.RibbonGen₁ (A one a)
open CategoryTheory.Bicategory.ParagraphCalculus CategoryTheory.Bicategory.RibbonGen₂

variable {N : SymMonBicat.{w, v, u₁}} (ψ : ModularModel.modularRelations.{u}.Model N)

/-- A structure symbol and its formal inverse are adjoint by values of paragraphs. -/
theorem exists_adjunction_sym {v w : FreeMonoidalCategory PUnit.{u + 1}}
    (x : BinaryWord₁.Symbol PUnit.{u + 1} v w) :
    ∃ adj, IsParagraphAdjunction N ψ.obj ψ.hom ψ.hom₂
      (.word (.sym x)) (.word (.symInv x)) adj := by
  obtain ⟨adj, hη, hε⟩ := exists_symbol_adjunction (N := N) (o := ψ.obj) x
  exact ⟨adj, hη ▸ IsParagraphValue.sym (.unit x), hε ▸ IsParagraphValue.sym (.counit x)⟩

/-- The associator joins the two sentences by values of paragraphs. -/
theorem paragraphIsomorphic_alpha :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂
      (RibbonGen₁.m.comp (RibbonGen₁.m.tensor (one A)))
      ((RibbonGen₁.m.comp ((one A).tensor RibbonGen₁.m)).comp a) :=
  paragraphIsomorphic_of_rel ψ (.ofGen .alpha) (.ofGen .alphaInv)
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

/-- The braiding joins the two sentences by values of paragraphs. -/
theorem paragraphIsomorphic_beta :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂ RibbonGen₁.m
      (RibbonGen₁.m.comp RibbonGen₁.σ) :=
  paragraphIsomorphic_of_rel ψ (.ofGen .beta) (.ofGen .betaInv)
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

/-- The left Frobeniusator joins the two sentences by values of paragraphs. -/
theorem paragraphIsomorphic_frobeniusatorLeft :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂
      (((RibbonGen₁.m.tensor (one A)).comp (.word (.symInv (.assoc A A A)))).comp
        ((one A).tensor RibbonGen₁.Δ)) (RibbonGen₁.Δ.comp RibbonGen₁.m) :=
  paragraphIsomorphic_of_rel ψ frobeniusatorLeftPara frobeniusatorLeftInvPara
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

/-- The copants are coassociative, by uniqueness of adjoints. -/
theorem paragraphIsomorphic_coassociative :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂
      ((RibbonGen₁.Δ.tensor (one A)).comp RibbonGen₁.Δ)
      (BinarySentence.comp (.word (.symInv (.assoc A A A)))
        (((one A).tensor RibbonGen₁.Δ).comp RibbonGen₁.Δ)) := by
  obtain ⟨adjm, hm⟩ := exists_adjunction_pants ψ
  obtain ⟨adja, ha⟩ := exists_adjunction_sym ψ (.assoc A A A)
  exact ((hm.tensor (IsParagraphAdjunction.id A)).comp hm).rightAdjoint_paragraphIsomorphic
    (ha.comp (((IsParagraphAdjunction.id A).tensor hm).comp hm)) (paragraphIsomorphic_alpha ψ)

/-- The copants are cocommutative, by uniqueness of adjoints. -/
theorem paragraphIsomorphic_cocommutative :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂ RibbonGen₁.Δ
      (BinarySentence.comp (.word (.symInv (.braid A A))) RibbonGen₁.Δ) := by
  obtain ⟨adjm, hm⟩ := exists_adjunction_pants ψ
  obtain ⟨adjb, hb⟩ := exists_adjunction_sym ψ (.braid A A)
  exact hm.rightAdjoint_paragraphIsomorphic (hb.comp hm) (paragraphIsomorphic_beta ψ)

namespace SentenceCat

/-- The copants followed by the exchange are the copants. -/
theorem cls_copants_braiding :
    (cls RibbonGen₁.Δ : circ N ψ.obj ψ.hom ψ.hom₂ ⟶ circ N ψ.obj ψ.hom ψ.hom₂ ⊗ circ _ _ _ _) ≫
        (β_ (circ N ψ.obj ψ.hom ψ.hom₂) (circ _ _ _ _)).hom = cls RibbonGen₁.Δ := by
  have h : (cls RibbonGen₁.Δ : circ N ψ.obj ψ.hom ψ.hom₂ ⟶ ⟨A.tensor A⟩) =
      cls RibbonGen₁.Δ ≫ (symbolIso (.braid A A)).inv :=
    cls_congr (paragraphIsomorphic_cocommutative ψ)
  exact ((Iso.eq_comp_inv (symbolIso (.braid A A))).1 h)

/-- The copants and the cap on the second circle. -/
theorem cls_copants_cap_right :
    (cls RibbonGen₁.Δ : circ N ψ.obj ψ.hom ψ.hom₂ ⟶ circ N ψ.obj ψ.hom ψ.hom₂ ⊗ circ _ _ _ _) ≫
        circ N ψ.obj ψ.hom ψ.hom₂ ◁
          (cls RibbonGen₁.e : circ N ψ.obj ψ.hom ψ.hom₂ ⟶ 𝟙_ _) =
      (ρ_ (circ N ψ.obj ψ.hom ψ.hom₂)).inv :=
  cls_congr (paragraphIsomorphic_counit ψ)

/-- The copants and the cap on the first circle. -/
theorem cls_copants_cap_left :
    (cls RibbonGen₁.Δ : circ N ψ.obj ψ.hom ψ.hom₂ ⟶ circ N ψ.obj ψ.hom ψ.hom₂ ⊗ circ _ _ _ _) ≫
        (cls RibbonGen₁.e : circ N ψ.obj ψ.hom ψ.hom₂ ⟶ 𝟙_ _) ▷ circ N ψ.obj ψ.hom ψ.hom₂ =
      (λ_ (circ N ψ.obj ψ.hom ψ.hom₂)).inv := by
  conv_lhs => rw [← cls_copants_braiding ψ]
  rw [Category.assoc, ← BraidedCategory.braiding_naturality_right, ← Category.assoc,
    cls_copants_cap_right ψ]
  exact ((congrArg ((ρ_ (circ N ψ.obj ψ.hom ψ.hom₂)).inv ≫ ·)
    (braiding_tensorUnit_right (circ N ψ.obj ψ.hom ψ.hom₂))).trans
      (Iso.inv_hom_id_assoc _ _))

/-- The circle as a Frobenius object of the category of sentences of a model. -/
@[reducible]
def frobeniusObj : FrobeniusObj (circ N ψ.obj ψ.hom ψ.hom₂) where
  one := cls RibbonGen₁.u
  mul := cls RibbonGen₁.m
  counit := cls RibbonGen₁.e
  comul := cls RibbonGen₁.Δ
  one_mul := cls_congr (paragraphIsomorphic_lam ψ)
  mul_one := cls_congr (paragraphIsomorphic_rho ψ)
  mul_assoc := cls_congr (paragraphIsomorphic_alpha ψ)
  counit_comul := cls_copants_cap_left ψ
  comul_counit := cls_copants_cap_right ψ
  comul_assoc := by
    have h : (cls RibbonGen₁.Δ ≫ cls (RibbonGen₁.Δ.tensor (one A)) :
        circ N ψ.obj ψ.hom ψ.hom₂ ⟶ _) =
      cls (((one A).tensor RibbonGen₁.Δ).comp RibbonGen₁.Δ) ≫
        (symbolIso (.assoc A A A)).inv := cls_congr (paragraphIsomorphic_coassociative ψ)
    exact ((Iso.eq_comp_inv _).1 h).symm.trans
      (Category.assoc (cls RibbonGen₁.Δ : circ N ψ.obj ψ.hom ψ.hom₂ ⟶ _) _ _)
  mul_comul := cls_congr (paragraphIsomorphic_frobeniusatorRight ψ).symm
  mul_comul' := cls_congr (paragraphIsomorphic_frobeniusatorLeft ψ).symm

/-- The normal form of closed sentences, as an equation of classes. -/
theorem exists_cls_closedStandard (f : BinarySentence RibbonGen₁.{u} .unit .unit) :
    ∃ hs : List ℕ, (cls f : 𝟙_ (SentenceCat N ψ.obj ψ.hom ψ.hom₂) ⟶ 𝟙_ _) =
      cls (closedStandard hs) := by
  let _ := frobeniusObj ψ
  have : IsCommComonObj (circ N ψ.obj ψ.hom ψ.hom₂) := ⟨cls_copants_braiding ψ⟩
  exact exists_cls_eq_cls_closedStandard rfl rfl rfl rfl f

end SentenceCat

/-- In a model of the anomaly-free modular presentation every closed sentence is
paragraph-isomorphic to a standard closed sentence. -/
theorem exists_paragraphIsomorphic_closedStandard
    (φ : anomalyFreeModularPresentation.{u}.Model N)
    (k : BinarySentence RibbonGen₁.{u} .unit .unit) :
    ∃ hs : List ℕ, ParagraphIsomorphic N φ.obj φ.hom φ.hom₂ k (closedStandard hs) :=
  (SentenceCat.exists_cls_closedStandard
    (ψ := { obj := φ.obj, hom := φ.hom, hom₂ := φ.hom₂,
            rel_eq := fun p q h => φ.rel_eq p q (Bicategory.anomalyFree_rel_of_modular h) }) k).imp
    fun _ h => SentenceCat.paragraphIsomorphic_of_cls_eq h

/-- In a model of the anomaly-free modular presentation every closed sentence is a retract, by
values of paragraphs, of a standard closed sentence. -/
theorem exists_retract_closedStandard (φ : anomalyFreeModularPresentation.{u}.Model N)
    (k : BinarySentence RibbonGen₁.{u} .unit .unit) :
    ∃ (hs : List ℕ)
      (q : N.evalSentence φ.obj φ.hom k ⟶ N.evalSentence φ.obj φ.hom (closedStandard hs))
      (r : N.evalSentence φ.obj φ.hom (closedStandard hs) ⟶ N.evalSentence φ.obj φ.hom k),
      IsParagraphValue N φ.obj φ.hom φ.hom₂ k (closedStandard hs) q ∧
        IsParagraphValue N φ.obj φ.hom φ.hom₂ (closedStandard hs) k r ∧ q ≫ r = 𝟙 _ :=
  let ⟨hs, e, he⟩ := exists_paragraphIsomorphic_closedStandard φ k
  ⟨hs, e.hom, e.inv, he.1, he.2, e.hom_inv_id⟩

end BordismPresentation.Generation

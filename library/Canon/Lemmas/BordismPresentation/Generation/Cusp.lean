/-
The cusp of the circle and bending for models of the modular presentation.
-/
import Canon.Lemmas.Bicategory.ModularModelData
import Canon.Lemmas.BordismPresentation.Generation.Bending

/-!
# Bending for models of the modular presentations

In a model of the modular presentation every generator has an adjoint by values of paragraphs,
by the Biadjoint relations, and the circle is dual to itself by `Δ ∘ u` and `e ∘ m`: the cusp is
paragraph-isomorphic to the identity by the right Frobeniusator, the left unitor and, through the
uniqueness of adjoints, the right unitor.  So every 2-cell between values of sentences is the
value of a paragraph as soon as those into closed sentences out of the identity of the unit are.

## Main results

* `BordismPresentation.Generation.isParagraphValue_of_closed`: the reduction for a model of the
  anomaly-free modular presentation.
-/

universe w v u₁ u

open CategoryTheory Bicategory ParagraphCalculus RibbonGen₁ RibbonGen₂

namespace BordismPresentation.Generation

/-- Adjunctions between identities are values of paragraphs. -/
theorem IsParagraphAdjunction.id {N : SymMonBicat.{w, v, u₁}} {G₀ : Type u} {o : G₀ → N.carrier}
    {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
    {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b)}
    {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
      BinarySentence G₁ a b → Type u}
    {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
      (N.evalSentence o m f ⟶ N.evalSentence o m g)}
    (a : FreeMonoidalCategory G₀) :
    IsParagraphAdjunction N o m t (.id a) (.id a)
      (Bicategory.Adjunction.id (N.evalWord o a)) :=
  ⟨(IsParagraphIso.rightUnitor (.id a)).2, (IsParagraphIso.rightUnitor (.id a)).1⟩

variable {N : SymMonBicat.{w, v, u₁}} (ψ : ModularModel.modularRelations.{u}.Model N)

/-- Two generators related by the zigzags of the Biadjoint relations are adjoint. -/
theorem exists_adjunction_of_zigzags {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (f : BinarySentence RibbonGen₁.{u} a b) (g : BinarySentence RibbonGen₁.{u} b a)
    (η : RibbonGen₂ (one a) (g.comp f)) (ε : RibbonGen₂ (f.comp g) (one b))
    (hl : modularPresentation.{u}.rel (leftZigzagPara f g (.ofGen η) (.ofGen ε)) (unitSwapPara f))
    (hr : modularPresentation.{u}.rel (rightZigzagPara f g (.ofGen η) (.ofGen ε))
      (unitSwapPara' g)) :
    ∃ adj, IsParagraphAdjunction N ψ.obj ψ.hom ψ.hom₂ f g adj := by
  let j := fun c : FreeMonoidalCategory PUnit.{u + 1} => 𝟙 (N.evalWord ψ.obj c)
  let θ := fun c : FreeMonoidalCategory PUnit.{u + 1} => Iso.refl (𝟙 (N.evalWord ψ.obj c))
  refine ⟨⟨ψ.hom₂ η, ψ.hom₂ ε, ?_, ?_⟩, IsParagraphValue.gen η, IsParagraphValue.gen ε⟩
  · exact (evalParagraph_leftZigzagPara N ψ.obj j θ ψ.hom ψ.hom₂ f g (.ofGen η)
      (.ofGen ε)).symm.trans
      ((ψ.rel_eq _ _ hl).trans
        (evalParagraph_unitSwapPara N ψ.obj j θ ψ.hom ψ.hom₂ f g).1)
  · exact (evalParagraph_rightZigzagPara N ψ.obj j θ ψ.hom ψ.hom₂ f g (.ofGen η)
      (.ofGen ε)).symm.trans
      ((ψ.rel_eq _ _ hr).trans
        (evalParagraph_unitSwapPara N ψ.obj j θ ψ.hom ψ.hom₂ f g).2)

/-- The pants are left adjoint to the copants. -/
theorem exists_adjunction_pants :
    ∃ adj, IsParagraphAdjunction N ψ.obj ψ.hom ψ.hom₂ RibbonGen₁.m Δ adj :=
  exists_adjunction_of_zigzags ψ _ _ eta epsilon
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

/-- The cup is left adjoint to the cap. -/
theorem exists_adjunction_cup :
    ∃ adj, IsParagraphAdjunction N ψ.obj ψ.hom ψ.hom₂ RibbonGen₁.u e adj :=
  exists_adjunction_of_zigzags ψ _ _ nu mu
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

/-- Every generating 1-morphism has an adjoint by values of paragraphs. -/
theorem hasParagraphAdjoint_gen {a b : FreeMonoidalCategory PUnit.{u + 1}}
    (x : RibbonGen₁.{u} a b) :
    HasParagraphAdjoint N ψ.obj ψ.hom ψ.hom₂ (.word (.gen x)) := by
  cases x with
  | pants => exact ⟨Δ, exists_adjunction_pants ψ⟩
  | copants =>
    exact ⟨RibbonGen₁.m, exists_adjunction_of_zigzags ψ _ _ epsilonDagger etaDagger
      (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))⟩
  | cup => exact ⟨e, exists_adjunction_cup ψ⟩
  | cap =>
    exact ⟨RibbonGen₁.u, exists_adjunction_of_zigzags ψ _ _ muDagger nuDagger
      (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
      (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))⟩

/-- Two paragraphs whose two composites are related to identities give an isomorphism by values
of paragraphs. -/
theorem paragraphIsomorphic_of_rel {a b : FreeMonoidalCategory PUnit.{u + 1}}
    {f g : BinarySentence RibbonGen₁.{u} a b} (p : Paragraph RibbonGen₂.{u} f g)
    (q : Paragraph RibbonGen₂.{u} g f)
    (h : modularPresentation.{u}.rel (seq p q) (.idCell f))
    (h' : modularPresentation.{u}.rel (seq q p) (.idCell g)) :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂ f g :=
  ⟨⟨_, _, (N.evalParagraph_append ψ.obj ψ.hom ψ.hom₂ q p).symm.trans (ψ.rel_eq _ _ h),
      (N.evalParagraph_append ψ.obj ψ.hom ψ.hom₂ p q).symm.trans (ψ.rel_eq _ _ h')⟩,
    ⟨p, rfl⟩, ⟨q, rfl⟩⟩

/-- The right Frobeniusator joins the two sentences by values of paragraphs. -/
theorem paragraphIsomorphic_frobeniusatorRight :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂
      ((((one A).tensor RibbonGen₁.m).comp a).comp (Δ.tensor (one A))) (Δ.comp RibbonGen₁.m) :=
  paragraphIsomorphic_of_rel ψ frobeniusatorRightPara frobeniusatorRightInvPara
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

/-- The left unitor joins the two sentences by values of paragraphs. -/
theorem paragraphIsomorphic_lam :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂
      (RibbonGen₁.m.comp (RibbonGen₁.u.tensor (one A))) l :=
  paragraphIsomorphic_of_rel ψ (.ofGen lam) (.ofGen lamInv)
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

/-- The right unitor joins the two sentences by values of paragraphs. -/
theorem paragraphIsomorphic_rho :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂
      (RibbonGen₁.m.comp ((one A).tensor RibbonGen₁.u)) rInv :=
  paragraphIsomorphic_of_rel ψ (.ofGen rho) (.ofGen rhoInv)
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))
    (.inl (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)))

/-- The counit law: the copants with a cap on the second circle is the right unit. -/
theorem paragraphIsomorphic_counit :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂ (((one A).tensor e).comp Δ) rUnit := by
  obtain ⟨adjm, hm⟩ := exists_adjunction_pants ψ
  obtain ⟨adju, hu⟩ := exists_adjunction_cup ψ
  obtain ⟨adjr, hη, hε⟩ := exists_symbol_adjunction (N := N) (o := ψ.obj)
    (BinaryWord₁.Symbol.rightUnitor (RibbonGen₁.A.{u}))
  obtain ⟨adjr', hη', hε'⟩ := exists_reversed_adjunction _ _ adjr hη hε
  have hr : IsParagraphAdjunction N ψ.obj ψ.hom ψ.hom₂ rInv rUnit adjr' :=
    ⟨hη' ▸ IsParagraphValue.symInv (.counit _), hε' ▸ IsParagraphValue.symInv (.unit _)⟩
  exact (((IsParagraphAdjunction.id A).tensor hu).comp hm).rightAdjoint_paragraphIsomorphic hr
    (paragraphIsomorphic_rho ψ)

open ParagraphIsomorphic in
/-- The cusp of the circle is paragraph-isomorphic to the identity. -/
theorem paragraphIsomorphic_cusp :
    ParagraphIsomorphic N ψ.obj ψ.hom ψ.hom₂
      (rInv.comp (((one A).tensor (e.comp RibbonGen₁.m)).comp
        (RibbonGen₁.a.comp (((Δ.comp RibbonGen₁.u).tensor (one A)).comp
          (.word (.symInv (.leftUnitor A))))))) (one A) := by
  refine ((refl _).comp ((tensorLeft_comp A RibbonGen₁.m e).comp
    ((refl _).comp ((tensorRight_comp RibbonGen₁.u Δ A).comp (refl _))))).trans ?_
  refine ((refl _).comp ((assoc _ _ _).trans ((refl _).comp
    (((refl _).comp ((refl _).comp (assoc _ _ _))).trans
      ((assoc _ _ _).symm.trans (assoc _ _ _).symm))))).trans ?_
  refine ((refl _).comp ((refl _).comp (((paragraphIsomorphic_frobeniusatorRight ψ).comp
    (refl _)).trans ((assoc _ _ _).trans (((refl _).comp (((assoc _ _ _).symm.trans
      ((paragraphIsomorphic_lam ψ).comp (refl _))).trans
        (ParagraphIsomorphic.ofSymbol (.counit (.leftUnitor A))))).trans (comp_id _)))))).trans ?_
  exact ((refl _).comp (paragraphIsomorphic_counit ψ)).trans
    (ParagraphIsomorphic.ofSymbol (.unit (.rightUnitor A))).symm

/-- In a model of the modular presentation every 2-cell between values of sentences is the value
of a paragraph if every 2-cell from the identity of the unit into a closed sentence is. -/
theorem allParagraphValues_model
    (hclosed : ∀ (k : BinarySentence RibbonGen₁.{u} .unit .unit)
      (x : N.evalSentence ψ.obj ψ.hom (one .unit) ⟶ N.evalSentence ψ.obj ψ.hom k),
      IsParagraphValue N ψ.obj ψ.hom ψ.hom₂ (one .unit) k x)
    (a b : FreeMonoidalCategory PUnit.{u + 1}) :
    AllParagraphValues N ψ.obj ψ.hom ψ.hom₂ a b :=
  allParagraphValues_of_closed (hasParagraphAdjoint_gen ψ)
    (fun _ => bendable_of_cusp (Δ.comp RibbonGen₁.u) (e.comp RibbonGen₁.m)
      (paragraphIsomorphic_cusp ψ)) hclosed a b

/-- In a model of the anomaly-free modular presentation every 2-cell between values of sentences
is the value of a paragraph if every 2-cell from the identity of the unit into a closed sentence
is. -/
theorem isParagraphValue_of_closed {φ : anomalyFreeModularPresentation.{u}.Model N}
    (hclosed : ∀ (k : BinarySentence RibbonGen₁.{u} .unit .unit)
      (x : N.evalSentence φ.obj φ.hom (one .unit) ⟶ N.evalSentence φ.obj φ.hom k),
      IsParagraphValue N φ.obj φ.hom φ.hom₂ (one .unit) k x)
    {a b : FreeMonoidalCategory PUnit.{u + 1}} (f g : BinarySentence RibbonGen₁.{u} a b)
    (x : N.evalSentence φ.obj φ.hom f ⟶ N.evalSentence φ.obj φ.hom g) :
    IsParagraphValue N φ.obj φ.hom φ.hom₂ f g x :=
  allParagraphValues_model
    { obj := φ.obj, hom := φ.hom, hom₂ := φ.hom₂,
      rel_eq := fun p q h => φ.rel_eq p q (anomalyFree_rel_of_modular h) } hclosed a b f g x

end BordismPresentation.Generation

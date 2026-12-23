/-
Universal functors of two variables.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Multilinear.Universal

/-!
# Universal functors of two variables

A family of categories with the two indices `a` and `b` has the product `C a × C b`, and a functor
of this family is right exact and linear in each variable if the functor `C a ⥤ C b ⥤ E` is.  So a
functor `C a ⥤ C b ⥤ P` with the universal property for functors of two variables gives a universal
functor of several variables.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.TCPresentation

open PrTensor (single single_comp_eval_self single_comp_eval_of_ne)
open TensorCat (rexFunctors rexBifunctors restrictRex)

variable {I : Type} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)] {a b : I}

omit [DecidableEq I] in
variable (C a b) in
/-- The values of a family at two indices. -/
abbrev evalPair : (∀ i, C i) ⥤ C a × C b :=
  (Pi.eval C a).prod' (Pi.eval C b)

omit [DecidableEq I] in
/-- A family with two indices is the pair of its values. -/
theorem isEquivalence_evalPair (hab : a ≠ b) (h : ∀ i, i = a ∨ i = b) :
    (evalPair C a b).IsEquivalence := by
  classical
  have hne : ∀ i, i ≠ a → b = i := fun i hi => ((h i).resolve_left hi).symm
  refine
    { faithful := ⟨fun {x y f g} e => ?_⟩
      full := ⟨fun {x y} f => ?_⟩
      essSurj := ⟨fun z => ?_⟩ }
  · funext i
    rcases h i with rfl | rfl
    · exact congrArg (fun p : (evalPair C i b).obj x ⟶ (evalPair C i b).obj y => p.1) e
    · exact congrArg (fun p : (evalPair C a i).obj x ⟶ (evalPair C a i).obj y => p.2) e
  · refine ⟨fun i => if hi : a = i then hi ▸ f.1 else (hne i fun h => hi h.symm) ▸ f.2, ?_⟩
    refine Prod.ext (dif_pos rfl) (dif_neg hab)
  · refine ⟨fun i => if hi : a = i then hi ▸ z.1 else (hne i fun h => hi h.symm) ▸ z.2, ⟨?_⟩⟩
    exact eqToIso (Prod.ext (dif_pos rfl) (dif_neg hab))

/-- The pair of two variables as a functor of the first one. -/
theorem single_comp_evalPair_fst (hab : a ≠ b) (x : ∀ i, C i) :
    single x a ⋙ evalPair C a b = (𝟭 (C a)).prod' ((Functor.const (C a)).obj (x b)) := by
  change (single x a ⋙ Pi.eval C a).prod' (single x a ⋙ Pi.eval C b) = _
  rw [single_comp_eval_self, single_comp_eval_of_ne x hab]

/-- The pair of two variables as a functor of the second one. -/
theorem single_comp_evalPair_snd (hab : a ≠ b) (x : ∀ i, C i) :
    single x b ⋙ evalPair C a b = ((Functor.const (C b)).obj (x a)).prod' (𝟭 (C b)) := by
  change (single x b ⋙ Pi.eval C a).prod' (single x b ⋙ Pi.eval C b) = _
  rw [single_comp_eval_self, single_comp_eval_of_ne x hab.symm]

variable (k : Type w) [CommRing k] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]

/-- A functor of the pair of values is right exact and linear in each variable if the functor of two
variables is. -/
theorem isRightExactMultilinear_evalPair_comp (hab : a ≠ b) (h : ∀ i, i = a ∨ i = b)
    {F : C a × C b ⥤ E} (hF : rexBifunctors k (C a) (C b) E (Functor.curry.obj F)) :
    IsRightExactMultilinear k (evalPair C a b ⋙ F) := by
  intro i x
  rcases h i with rfl | rfl
  · rw [← Functor.assoc, single_comp_evalPair_fst hab]
    exact hF.2 (x b)
  · rw [← Functor.assoc, single_comp_evalPair_snd hab]
    exact hF.1 (x a)

/-- The functor of two variables is right exact and linear in each variable if the functor of the
family is. -/
theorem rexBifunctors_of_isRightExactMultilinear (hab : a ≠ b) (h : ∀ i, i = a ∨ i = b)
    [Nonempty (C a)] [Nonempty (C b)] {F : C a × C b ⥤ E}
    (hF : IsRightExactMultilinear k (evalPair C a b ⋙ F)) :
    rexBifunctors k (C a) (C b) E (Functor.curry.obj F) := by
  classical
  have key : ∀ z : C a × C b, ∃ x : ∀ i, C i, x a = z.1 ∧ x b = z.2 := fun z =>
    ⟨fun i => if hi : a = i then hi ▸ z.1 else ((h i).resolve_left fun h => hi h.symm).symm ▸ z.2,
      dif_pos rfl, dif_neg hab⟩
  refine ⟨fun c => ?_, fun d => ?_⟩
  · obtain ⟨x, rfl, -⟩ := key (c, Classical.arbitrary _)
    have := hF b x
    rw [← Functor.assoc, single_comp_evalPair_snd hab] at this
    exact this
  · obtain ⟨x, -, rfl⟩ := key (Classical.arbitrary _, d)
    have := hF a x
    rw [← Functor.assoc, single_comp_evalPair_fst hab] at this
    exact this

/-- Composition of a functor of pairs with a functor, in the two forms. -/
def curryCompIso {A B P E : Type*} [Category A] [Category B] [Category P] [Category E]
    (T : A ⥤ B ⥤ P) (G : P ⥤ E) : Functor.curry.obj (Functor.uncurry.obj T ⋙ G) ≅
      T ⋙ (Functor.whiskeringRight B P E).obj G :=
  NatIso.ofComponents fun x => NatIso.ofComponents fun y => Iso.refl _

variable {k} {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A functor of two variables with the universal property for all essentially small targets with
finite colimits gives a universal functor of the family of the two categories. -/
theorem isUniversalMultilinear_evalPair_comp (hab : a ≠ b) (h : ∀ i, i = a ∨ i = b)
    [Nonempty (C a)] [Nonempty (C b)] {T : C a ⥤ C b ⥤ P} (hT : rexBifunctors k (C a) (C b) P T)
    (hT' : ∀ E : RexCat.{w, v, u} k, (restrictRex k E T hT).IsEquivalence) :
    IsUniversalMultilinear k (evalPair C a b ⋙ Functor.uncurry.obj T) := by
  have := isEquivalence_evalPair (C := C) hab h
  refine ⟨isRightExactMultilinear_evalPair_comp k hab h (by rwa [Functor.curry_obj_uncurry_obj]),
    fun E F hF => ?_, fun E G G' hG hG' => ?_⟩
  · let F' : C a × C b ⥤ E := (evalPair C a b).inv ⋙ F
    let i : evalPair C a b ⋙ F' ≅ F :=
      Functor.isoWhiskerRight (evalPair C a b).asEquivalence.unitIso.symm F ≪≫ F.leftUnitor
    have hF' := rexBifunctors_of_isRightExactMultilinear k hab h (hF.of_iso i.symm)
    have := hT' E
    let G := (restrictRex k E T hT).objPreimage ⟨Functor.curry.obj F', hF'⟩
    let j : T ⋙ (Functor.whiskeringRight (C b) P E).obj G.obj ≅ Functor.curry.obj F' :=
      (ObjectProperty.ι _).mapIso ((restrictRex k E T hT).objObjPreimageIso _)
    exact ⟨G.obj, G.property, ⟨Functor.isoWhiskerLeft (evalPair C a b)
      (Functor.currying.fullyFaithfulInverse.preimageIso (curryCompIso T G.obj ≪≫ j)) ≪≫ i⟩⟩
  · refine Function.Bijective.comp (g := fun θ => Functor.whiskerLeft (evalPair C a b) θ)
      (f := fun θ : G ⟶ G' => Functor.whiskerLeft (Functor.uncurry.obj T) θ)
      ((Functor.FullyFaithful.ofFullyFaithful
        ((Functor.whiskeringLeft _ _ E).obj (evalPair C a b))).map_bijective _ _) ?_
    have := hT' E
    let Φ := restrictRex k E T hT
    let g : (rexFunctors k P E).FullSubcategory := ⟨G, hG⟩
    let g' : (rexFunctors k P E).FullSubcategory := ⟨G', hG'⟩
    refine ⟨fun θ θ' e => ?_, fun β => ?_⟩
    · have e' : (ObjectProperty.homMk θ : g ⟶ g') = ObjectProperty.homMk θ' :=
        Φ.map_injective (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x =>
          NatTrans.ext (funext fun y => congrArg (fun t => t.app (x, y)) e))))
      exact congrArg (fun t : g ⟶ g' => t.hom) e'
    · obtain ⟨θ, hθ⟩ := Φ.map_surjective (X := g) (Y := g') (ObjectProperty.homMk
        ((curryCompIso T G).inv ≫ Functor.curry.map β ≫ (curryCompIso T G').hom))
      refine ⟨θ.hom, ?_⟩
      ext z
      refine (congrArg (fun t => (t.hom.app z.1).app z.2) hθ).trans ?_
      change 𝟙 _ ≫ β.app z ≫ 𝟙 _ = β.app z
      rw [Category.comp_id, Category.id_comp]

end ComparisonTheorems.TCPresentation

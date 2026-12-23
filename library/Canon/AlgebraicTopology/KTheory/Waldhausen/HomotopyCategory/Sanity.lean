import Canon.AlgebraicTopology.KTheory.Waldhausen.HomotopyCategory
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

universe v u

open CategoryTheory Limits ZeroObject

namespace HomotopicalAlgebra

namespace CylinderData

variable {C : Type u} [Category.{v} C]

/-- The trivial cylinder data `IX = X`, `i₁ = i₂ = p = 1`. -/
abbrev unitCylinderData (C : Type u) [Category.{v} C] : CylinderData C where
  I := 𝟭 C
  i₁ := 𝟙 _
  i₂ := 𝟙 _
  p := 𝟙 _
  i₁_p _ := by simp
  i₂_p _ := by simp

/-- For the trivial cylinder the two ends of every generalized cylinder object agree. -/
lemma unitCylinderData_ends_eq {X : C} {P : Precylinder X}
    (h : (unitCylinderData C).IsGeneralizedCylinder P) : P.i₀ = P.i₁ := by
  induction h with
  | cylinder e h₀ h₁ _ => rw [← h₀, ← h₁]
  | cylinderSymm e h₀ h₁ _ => rw [← h₀, ← h₁]
  | glue _ _ po h₀ h₁ _ _ ih ih' => rw [← h₀, ← h₁, ih, po.w, ih']

/-- Every map is homotopic to itself, through the cylinder `IX` and `φ = f ∘ p`. -/
lemma homotopic_self (c : CylinderData C) {X Y : C} (f : X ⟶ Y) : c.Homotopic f f :=
  ⟨⟨c.I.obj X, c.i₁.app X, c.i₂.app X, c.p.app X, c.i₁_p X, c.i₂_p X⟩,
    .cylinder (Iso.refl _) (Category.comp_id _) (Category.comp_id _) (Category.id_comp _),
    c.p.app X ≫ f, by rw [← Category.assoc, c.i₁_p, Category.id_comp],
    by rw [← Category.assoc, c.i₂_p, Category.id_comp]⟩

/-- Agreement: for the trivial cylinder `IX = X` (homotopy is equality) the homotopy
equivalences are exactly the isomorphisms. -/
theorem unitCylinderData_homotopyEquivalences_iff {X Y : C} (f : X ⟶ Y) :
    (unitCylinderData C).homotopyEquivalences f ↔ IsIso f := by
  have key : ∀ {X Y : C} (a b : X ⟶ Y), (unitCylinderData C).Homotopic a b ↔ a = b := by
    intro X Y a b
    constructor
    · rintro ⟨P, hP, φ, h₀, h₁⟩
      rw [← h₀, ← h₁, unitCylinderData_ends_eq hP]
    · rintro rfl
      exact homotopic_self _ a
  dsimp only [CylinderData.homotopyEquivalences]
  constructor
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨g, (key _ _).1 h₁, (key _ _).1 h₂⟩
  · intro hf
    exact ⟨inv f, (key _ _).2 (by simp), (key _ _).2 (by simp)⟩

end CylinderData

namespace CylinderFunctor

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences C] [HasZeroObject C] (T : CylinderFunctor C)

/-- Degenerate case `f = (* → B)`: the collapse `p : T(* → B) → B` is an isomorphism, i.e.
`T(* → B) = B` (EKMM's axiom (iii)). -/
theorem isIso_p_zero (B : C) : IsIso (T.p.app (Arrow.mk ((isZero_zero C).to_ B))) := by
  have := T.isIso_i₂_zero B
  refine ⟨⟨T.i₂.app _, ?_, T.i₂_p _⟩⟩
  rw [← cancel_epi (T.i₂.app (Arrow.mk ((isZero_zero C).to_ B))), ← Category.assoc, T.i₂_p]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The second face map `i₂ : B → Tf` is a w-cofibration: `B → A ∪ B` is the cobase change of the
w-cofibration `* → A`, followed by the w-cofibration `i₁ ∪ i₂` (axiom (i)). -/
theorem cofibration_i₂ [IsCategoryWithWCofibrations C] (f : Arrow C) :
    cofibrations C (T.i₂.app f) := by
  have := IsCategoryWithWCofibrations.isStableUnderCobaseChange (C := C)
  have hA : cofibrations C ((isZero_zero C).isInitial.to (Arrow.leftFunc.obj f)) := by
    rw [(isZero_zero C).eq_of_src ((isZero_zero C).isInitial.to (Arrow.leftFunc.obj f))
      ((isZero_zero C).to_ (Arrow.leftFunc.obj f))]
    exact IsCategoryWithWCofibrations.cofibrations_from_zero _
  have hinr : cofibrations C
      (coprod.inr : Arrow.rightFunc.obj f ⟶ Arrow.leftFunc.obj f ⨿ Arrow.rightFunc.obj f) :=
    MorphismProperty.IsStableUnderCobaseChange.of_isPushout
      (IsPushout.of_isColimit_binaryCofan_of_isInitial
        (coprodIsCoprod (Arrow.leftFunc.obj f) (Arrow.rightFunc.obj f))
        (isZero_zero C).isInitial) hA
  rw [← coprod.inr_desc (T.i₁.app f) (T.i₂.app f)]
  exact (cofibrations C).comp_mem _ _ hinr (T.cofibration_ends f)

/-- `T : MOR V → V` is homotopical: a map of arrows that is a weak equivalence on source and
target is sent to a weak equivalence of cylinders (exactness (ii), weak-equivalence clause). -/
theorem weakEquivalence_map {f g : Arrow C} (φ : f ⟶ g) (hφ : (weakEquivalences C).arrow φ) :
    weakEquivalences C (T.T.map φ) := by
  obtain ⟨-, h⟩ := T.map_weakEquivalences φ hφ
  exact h

/-- Under the cylinder axiom, in a saturated Waldhausen category, every second face map
`i₂ : B → Tf` is a weak equivalence (two out of three on `p ∘ i₂ = 1`), for every `f`. -/
theorem weakEquivalence_i₂ [IsSaturatedWaldhausenCategory C] (hT : T.CylinderAxiom)
    (f : Arrow C) : weakEquivalences C (T.i₂.app f) := by
  have := IsSaturatedWaldhausenCategory.twoOutOfThree (C := C)
  refine (weakEquivalences C).of_postcomp _ (T.p.app f) (hT f) ?_
  rw [T.i₂_p]
  exact (weakEquivalences C).id_mem _

section WH

variable [hT : IsWaldhausenHomotopyCategory T]

/-- In a WH category every collapse map `p : Tf → B` is a homotopy equivalence. -/
theorem homotopyEquivalence_p (f : Arrow C) :
    T.toCylinderData.homotopyEquivalences (T.p.app f) := by
  rw [← hT.weakEquivalences_eq]
  exact hT.cylinderAxiom f

/-- In a WH category the homotopy equivalences satisfy two out of three: if `f` and `g ∘ f` are
homotopy equivalences, so is `g`. -/
theorem homotopyEquivalence_of_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : T.toCylinderData.homotopyEquivalences f)
    (hfg : T.toCylinderData.homotopyEquivalences (f ≫ g)) :
    T.toCylinderData.homotopyEquivalences g := by
  have := hT.toIsSaturatedWaldhausenCategory.twoOutOfThree
  rw [← hT.weakEquivalences_eq] at hf hfg ⊢
  exact (weakEquivalences C).of_precomp f g hf hfg

/-- The functor to the derived category inverts the weak equivalences of a WH category. -/
theorem isIso_toDerivedCategory_map {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences C f) :
    IsIso (T.toDerivedCategory.map f) := by
  rw [hT.weakEquivalences_eq] at hf
  exact MorphismProperty.Q_inverts _ f hf

/-- In the derived category the two ends `i₁, i₂ : X → IX` of the standard cylinder agree. -/
theorem toDerivedCategory_map_i₁_eq_i₂ (X : C) :
    T.toDerivedCategory.map (T.toCylinderData.i₁.app X) =
      T.toDerivedCategory.map (T.toCylinderData.i₂.app X) := by
  have : IsIso (T.toDerivedCategory.map (T.toCylinderData.p.app X)) := by
    have h := hT.cylinderAxiom (Arrow.mk (𝟙 X))
    rw [hT.weakEquivalences_eq] at h
    exact MorphismProperty.Q_inverts _ _ h
  rw [← cancel_mono (T.toDerivedCategory.map (T.toCylinderData.p.app X)),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    T.toCylinderData.i₁_p, T.toCylinderData.i₂_p]

end WH

end CylinderFunctor

namespace CylinderFunctor

/-- On the one-point category every map is a w-cofibration. -/
abbrev pointCof : CategoryWithCofibrations (Discrete PUnit.{1}) := ⟨⊤⟩

/-- On the one-point category every map is a weak equivalence. -/
abbrev pointWE : CategoryWithWeakEquivalences (Discrete PUnit.{1}) := ⟨⊤⟩

attribute [local instance] pointCof pointWE

/-- The unique map between two objects of the one-point category. -/
def pointHom (X Y : Discrete PUnit.{1}) : X ⟶ Y := eqToHom (Subsingleton.elim _ _)

/-- The unique map between two objects of `CofibrationArrow` of the one-point category. -/
def pointArrowHom (X Y : CofibrationArrow (Discrete PUnit.{1})) : X ⟶ Y :=
  ObjectProperty.homMk (Arrow.homMk (pointHom _ _) (pointHom _ _) (Subsingleton.elim _ _))

/-- Maps of `CofibrationArrow` of the one-point category are unique. -/
lemma pointArrow_hom_ext {X Y : CofibrationArrow (Discrete PUnit.{1})} (φ ψ : X ⟶ Y) :
    φ = ψ :=
  ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- Every map of `CofibrationArrow` of the one-point category is an isomorphism. -/
lemma pointArrow_isIso {X Y : CofibrationArrow (Discrete PUnit.{1})} (φ : X ⟶ Y) : IsIso φ :=
  ⟨⟨pointArrowHom _ _, pointArrow_hom_ext _ _, pointArrow_hom_ext _ _⟩⟩

/-- Every object of `CofibrationArrow` of the one-point category is a zero object. -/
lemma pointArrow_isZero (X : CofibrationArrow (Discrete PUnit.{1})) : IsZero X :=
  ⟨fun _ ↦ ⟨⟨⟨pointArrowHom _ _⟩, fun _ ↦ pointArrow_hom_ext _ _⟩⟩,
    fun _ ↦ ⟨⟨⟨pointArrowHom _ _⟩, fun _ ↦ pointArrow_hom_ext _ _⟩⟩⟩

/-- In the one-point category every square is a pushout. -/
lemma point_isPushout {A B B' P : Discrete PUnit.{1}} (f : A ⟶ B') (i : A ⟶ B) (u' : B' ⟶ P)
    (u : B ⟶ P) : IsPushout f i u' u :=
  IsPushout.of_isColimit (c := PushoutCocone.mk u' u (Subsingleton.elim _ _)) punitCoconeIsColimit

/-- Degenerate witness: the trivial cylinder functor `Tf = B`, `i₁ = f`, `i₂ = p = 1`, on the
one-point category `Discrete PUnit` with every map a w-cofibration and a weak equivalence. -/
def pointCylinderFunctor : CylinderFunctor (Discrete PUnit.{1}) where
  T := Arrow.rightFunc
  i₁ := Arrow.leftToRight
  i₂ := 𝟙 _
  p := 𝟙 _
  i₁_p _ := Subsingleton.elim _ _
  i₂_p _ := Subsingleton.elim _ _
  cofibration_ends _ := trivial
  map_cofibrations _ _ _ _ := ⟨trivial, ⟨PUnit.unit⟩, pointHom _ _, pointHom _ _,
    point_isPushout _ _ _ _, trivial⟩
  map_weakEquivalences _ _ _ _ := ⟨trivial, trivial⟩
  isZero_obj _ _ := pointArrow_isZero _
  isPushout_map _ _ := by
    have (X Y : CofibrationArrow (Discrete PUnit.{1})) (φ : X ⟶ Y) : IsIso φ :=
      pointArrow_isIso φ
    exact IsPushout.of_vert_isIso ⟨pointArrow_hom_ext _ _⟩
  isIso_i₂_zero _ := by dsimp only [NatTrans.id_app]; infer_instance

/-- Degenerate witness: the trivial cylinder functor on the one-point category is a WH structure
(homotopy is equality there, and every map is an isomorphism). -/
theorem pointWH :
    IsWaldhausenHomotopyCategory pointCylinderFunctor where
  isMultiplicative := inferInstanceAs (⊤ : MorphismProperty (Discrete PUnit.{1})).IsMultiplicative
  isomorphisms_le _ _ _ _ := trivial
  cofibrations_from_zero _ := trivial
  hasPushout _ _ _ := inferInstance
  isStableUnderCobaseChange := ⟨fun _ _ ↦ trivial⟩
  isMultiplicative_weakEquivalences :=
    inferInstanceAs (⊤ : MorphismProperty (Discrete PUnit.{1})).IsMultiplicative
  isomorphisms_le_weakEquivalences _ _ _ _ := trivial
  gluing _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  twoOutOfThree :=
    inferInstanceAs (⊤ : MorphismProperty (Discrete PUnit.{1})).HasTwoOutOfThreeProperty
  cylinderAxiom _ := trivial
  weakEquivalences_eq := by
    ext X Y f
    refine ⟨fun _ ↦ ⟨pointHom _ _, ?_, ?_⟩, fun _ ↦ trivial⟩ <;>
      rw [Subsingleton.elim (_ ≫ _) (𝟙 _)] <;> exact CylinderData.homotopic_self _ _

end CylinderFunctor

namespace DiscreteWH

section General

variable (C : Type u) [Category.{v} C]

/-- Every map is a w-cofibration. -/
abbrev allCofibrations : CategoryWithCofibrations C := ⟨⊤⟩

/-- The weak equivalences are the isomorphisms. -/
abbrev isoWeakEquivalences : CategoryWithWeakEquivalences C := ⟨MorphismProperty.isomorphisms C⟩

attribute [local instance] allCofibrations isoWeakEquivalences

variable {C}

/-- The coproduct of two pushout squares is a pushout square. -/
lemma isPushout_coprodMap [HasBinaryCoproducts C] {A B B' P A₂ B₂ B₂' P₂ : C}
    {f : A ⟶ B'} {i : A ⟶ B} {u' : B' ⟶ P} {u : B ⟶ P}
    {f₂ : A₂ ⟶ B₂'} {i₂ : A₂ ⟶ B₂} {v' : B₂' ⟶ P₂} {v : B₂ ⟶ P₂}
    (h : IsPushout f i u' u) (h₂ : IsPushout f₂ i₂ v' v) :
    IsPushout (coprod.map f f₂) (coprod.map i i₂) (coprod.map u' v') (coprod.map u v) := by
  have w : coprod.map f f₂ ≫ coprod.map u' v' = coprod.map i i₂ ≫ coprod.map u v := by
    rw [coprod.map_map, coprod.map_map, h.w, h₂.w]
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w) <|
    PushoutCocone.IsColimit.mk w
      (fun s ↦ coprod.desc
        (h.desc (coprod.inl ≫ s.inl) (coprod.inl ≫ s.inr)
          (by simpa using coprod.inl ≫= s.condition))
        (h₂.desc (coprod.inr ≫ s.inl) (coprod.inr ≫ s.inr)
          (by simpa using coprod.inr ≫= s.condition)))
      (fun s ↦ coprod.hom_ext (by rw [coprod.inl_map_assoc, coprod.inl_desc, h.inl_desc])
        (by rw [coprod.inr_map_assoc, coprod.inr_desc, h₂.inl_desc]))
      (fun s ↦ coprod.hom_ext (by rw [coprod.inl_map_assoc, coprod.inl_desc, h.inr_desc])
        (by rw [coprod.inr_map_assoc, coprod.inr_desc, h₂.inr_desc]))
      (fun s m hl hr ↦ by
        ext
        · simp only [coprod.inl_desc]
          refine h.hom_ext ?_ ?_
          · simpa using coprod.inl ≫= hl
          · simpa using coprod.inl ≫= hr
        · simp only [coprod.inr_desc]
          refine h₂.hom_ext ?_ ?_
          · simpa using coprod.inr ≫= hl
          · simpa using coprod.inr ≫= hr)

/-- The gluing lemma for isomorphisms — a map of pushout diagrams that is an isomorphism
on each vertex induces an isomorphism of pushouts. -/
lemma isIso_desc_of_isIso {A B B' P A₁ B₁ B₁' P₁ : C} {i : A ⟶ B} {f : A ⟶ B'} {u : B ⟶ P}
    {u' : B' ⟶ P} {i₁ : A₁ ⟶ B₁} {f₁ : A₁ ⟶ B₁'} {v : B₁ ⟶ P₁} {v' : B₁' ⟶ P₁}
    (sq : IsPushout f i u' u) (sq₁ : IsPushout f₁ i₁ v' v) (a : A ⟶ A₁) (b : B ⟶ B₁)
    (c : B' ⟶ B₁') (hb : i ≫ b = a ≫ i₁) (hc : f ≫ c = a ≫ f₁) [IsIso a] [IsIso b] [IsIso c] :
    IsIso (sq.desc (c ≫ v') (b ≫ v) (by rw [reassoc_of% hc, sq₁.w, reassoc_of% hb])) := by
  have hb' : i₁ ≫ inv b = inv a ≫ i := by
    rw [IsIso.eq_inv_comp, ← reassoc_of% hb, IsIso.hom_inv_id, Category.comp_id]
  have hc' : f₁ ≫ inv c = inv a ≫ f := by
    rw [IsIso.eq_inv_comp, ← reassoc_of% hc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨sq₁.desc (inv c ≫ u') (inv b ≫ u) (by rw [reassoc_of% hc', sq.w, reassoc_of% hb']),
    sq.hom_ext ?_ ?_, sq₁.hom_ext ?_ ?_⟩ <;> simp

/-- An object of `CofibrationArrow C` with zero source and target is a zero object. -/
lemma isZero_cofibrationArrow (X : CofibrationArrow C) (hl : IsZero X.obj.left)
    (hr : IsZero X.obj.right) : IsZero X :=
  ⟨fun _ ↦ ⟨⟨⟨ObjectProperty.homMk (Arrow.homMk (hl.to_ _) (hr.to_ _) (hl.eq_of_src _ _))⟩,
      fun _ ↦ ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (hl.eq_of_src _ _)
        (hr.eq_of_src _ _))⟩⟩,
    fun _ ↦ ⟨⟨⟨ObjectProperty.homMk (Arrow.homMk (hl.from_ _) (hr.from_ _) (hr.eq_of_tgt _ _))⟩,
      fun _ ↦ ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (hl.eq_of_tgt _ _)
        (hr.eq_of_tgt _ _))⟩⟩⟩

variable [HasZeroObject C]

/-- An object with a unique map to every object is a zero object (given a zero object). -/
lemma isZero_of_eq_of_src {X : C} (h : ∀ {Y : C} (g₁ g₂ : X ⟶ Y), g₁ = g₂) : IsZero X :=
  (isZero_zero C).of_iso ⟨(isZero_zero C).from_ X, (isZero_zero C).to_ X, h _ _,
    (isZero_zero C).eq_of_src _ _⟩

/-- The source of a zero object of `Arrow C` is a zero object. -/
lemma isZero_left {f : Arrow C} (hf : IsZero f) : IsZero f.left :=
  isZero_of_eq_of_src fun {Y} g₁ g₂ ↦ congrArg CommaMorphism.left
    (hf.eq_of_src (Arrow.homMk g₁ ((isZero_zero C).from_ f.right) ((isZero_zero C).eq_of_tgt _ _) :
        f ⟶ Arrow.mk ((isZero_zero C).from_ Y))
      (Arrow.homMk g₂ ((isZero_zero C).from_ f.right) ((isZero_zero C).eq_of_tgt _ _)))

/-- The target of a zero object of `Arrow C` is a zero object. -/
lemma isZero_right {f : Arrow C} (hf : IsZero f) : IsZero f.right :=
  isZero_of_eq_of_src fun {Y} g₁ g₂ ↦ congrArg CommaMorphism.right
    (hf.eq_of_src (Arrow.homMk (f.hom ≫ g₁) g₁ (by simp) : f ⟶ Arrow.mk (𝟙 Y))
      (Arrow.homMk (f.hom ≫ g₂) g₂ (by simp)))

variable [HasBinaryCoproducts C] [HasPushouts C]

omit [HasPushouts C] in
/-- The coproduct of two zero objects is a zero object. -/
lemma isZero_coprod {A B : C} (hA : IsZero A) (hB : IsZero B) : IsZero (A ⨿ B) :=
  isZero_of_eq_of_src fun _ _ ↦ coprod.hom_ext (hA.eq_of_src _ _) (hB.eq_of_src _ _)

omit [HasZeroObject C] in
/-- `f ↦ ((f, 1) : A ⨿ B → B)` sends pushout squares of `Arrow C` to pushout squares
(componentwise: the coproduct of the source and target squares, and the target square). -/
lemma isPushout_collapsedEnds {a b b' q : Arrow C} {ι : a ⟶ b} {φ : a ⟶ b'} {u : b ⟶ q}
    {u' : b' ⟶ q} (sq : IsPushout φ ι u' u) :
    letI G := cylinderEnds Arrow.rightFunc Arrow.leftToRight (𝟙 _)
    IsPushout (G.map φ) (G.map ι) (G.map u') (G.map u) := by
  let G := cylinderEnds (C := C) Arrow.rightFunc Arrow.leftToRight (𝟙 _)
  have sqL := sq.map (Comma.fst (𝟭 C) (𝟭 C))
  have sqR := sq.map (Comma.snd (𝟭 C) (𝟭 C))
  have h₁ := isPushout_coprodMap sqL sqR
  refine IsPushout.of_isColimit (c := PushoutCocone.mk (G.map u') (G.map u)
    (by rw [← G.map_comp, ← G.map_comp, sq.w])) (Comma.fstSndJointlyReflectColimit ?_ ?_)
  · refine (isColimitMapCoconePushoutCoconeEquiv (Comma.fst (𝟭 C) (𝟭 C)) _).symm ?_
    exact h₁.isColimit
  · refine (isColimitMapCoconePushoutCoconeEquiv (Comma.snd (𝟭 C) (𝟭 C)) _).symm ?_
    exact sqR.isColimit

/-- The collapsed cylinder functor `Tf = B`, `i₁ = f`, `i₂ = p = 1`, on a category with pushouts,
binary coproducts and a zero object, every map a w-cofibration and the isomorphisms as weak
equivalences. -/
noncomputable def discreteCylinderFunctor : CylinderFunctor C where
  T := Arrow.rightFunc
  i₁ := Arrow.leftToRight
  i₂ := 𝟙 _
  p := 𝟙 _
  i₁_p _ := Category.comp_id _
  i₂_p _ := Category.id_comp _
  cofibration_ends _ := trivial
  map_cofibrations _ _ _ _ := ⟨trivial, _, _, _, IsPushout.of_hasPushout _ _, trivial⟩
  map_weakEquivalences _ _ φ hφ := by
    have : IsIso φ.left := hφ.1
    have : IsIso φ.right := hφ.2
    exact ⟨(MorphismProperty.isomorphisms.iff _).2
      (inferInstanceAs (IsIso (coprod.map φ.left φ.right))),
      (MorphismProperty.isomorphisms.iff _).2 (inferInstanceAs (IsIso φ.right))⟩
  isZero_obj f hf := by
    have h₁ := isZero_left hf
    have h₂ := isZero_right hf
    exact isZero_cofibrationArrow _ (isZero_coprod h₁ h₂) h₂
  isPushout_map {a b b' q ι φ u u'} sq _ := by
    refine IsPushout.of_map (ObjectProperty.ι _) ?_ ?_
    · rw [← Functor.map_comp, ← Functor.map_comp, sq.w]
    · exact isPushout_collapsedEnds sq
  isIso_i₂_zero _ := by dsimp only [NatTrans.id_app]; infer_instance

/-- The collapsed cylinder functor makes `C` a WH category: homotopy is equality, so the
homotopy equivalences are exactly the isomorphisms, the weak equivalences. -/
theorem discreteWH : IsWaldhausenHomotopyCategory (discreteCylinderFunctor (C := C)) where
  isMultiplicative := inferInstanceAs (⊤ : MorphismProperty C).IsMultiplicative
  isomorphisms_le _ _ _ _ := trivial
  cofibrations_from_zero _ := trivial
  hasPushout _ _ _ := inferInstance
  isStableUnderCobaseChange := ⟨fun _ _ ↦ trivial⟩
  isMultiplicative_weakEquivalences :=
    inferInstanceAs (MorphismProperty.isomorphisms C).IsMultiplicative
  isomorphisms_le_weakEquivalences _ _ _ h := h
  gluing sq sq₁ a b c hb hc _ _ wa wb wc := by
    have : IsIso a := wa
    have : IsIso b := wb
    have : IsIso c := wc
    exact isIso_desc_of_isIso sq sq₁ a b c hb hc
  twoOutOfThree := inferInstanceAs (MorphismProperty.isomorphisms C).HasTwoOutOfThreeProperty
  cylinderAxiom _ := (MorphismProperty.isomorphisms.iff _).2 (by
    dsimp [discreteCylinderFunctor]; infer_instance)
  weakEquivalences_eq := by
    have e : (discreteCylinderFunctor (C := C)).toCylinderData =
        CylinderData.unitCylinderData C := rfl
    ext X Y f
    rw [e]
    exact (CylinderData.unitCylinderData_homotopyEquivalences_iff (C := C) f).symm

end General

end DiscreteWH

section AbelianGroups

attribute [local instance] DiscreteWH.allCofibrations DiscreteWH.isoWeakEquivalences

/-- The collapsed cylinder functor `Tf = B` on abelian groups (`ModuleCat ℤ`), every map a
w-cofibration, the isomorphisms the weak equivalences (discrete homotopy theory). Degenerate:
`T = Arrow.rightFunc` with `i₂ = p = 1`; not a model of the source's notion. -/
noncomputable def abelianGroupCylinder : CylinderFunctor (ModuleCat.{0} ℤ) :=
  DiscreteWH.discreteCylinderFunctor

/-- Abelian groups with every map a w-cofibration, the isomorphisms as weak equivalences and the
collapsed cylinder functor form a WH category (homotopy is equality). Degenerate: the identity
cylinder with discrete homotopy theory; not a model of the source's notion. -/
theorem abelianGroupWH : IsWaldhausenHomotopyCategory abelianGroupCylinder :=
  DiscreteWH.discreteWH

end AbelianGroups

end HomotopicalAlgebra

namespace HomotopicalAlgebra.ChCyl

open HomologicalComplex

/-- Cochain complexes of abelian groups. -/
abbrev Ch := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- Every degree receives a differential. -/
lemma hc : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j := fun j ↦ ⟨j - 1, by simp⟩

/-- The w-cofibrations, the degreewise split monomorphisms. -/
def splitMonos : MorphismProperty Ch := fun _ _ f ↦ ∀ n, IsSplitMono (f.f n)

/-- Degreewise split monomorphisms as w-cofibrations. -/
abbrev chCofibrations : CategoryWithCofibrations Ch := ⟨splitMonos⟩

/-- Chain homotopy equivalences as weak equivalences. -/
abbrev chWeakEquivalences : CategoryWithWeakEquivalences Ch :=
  ⟨HomologicalComplex.homotopyEquivalences _ _⟩

attribute [local instance] chCofibrations chWeakEquivalences

/-- `n` is related to `n + 1` in `ComplexShape.up ℤ`. -/
lemma rel (n : ℤ) : (ComplexShape.up ℤ).Rel n (n + 1) := rfl

/-- The map `(1, -f) : A ⟶ A ⊞ B` whose homotopy cofiber is the mapping cylinder. -/
noncomputable abbrev cylMap (f : Arrow Ch) : f.left ⟶ f.left ⊞ f.right :=
  biprod.lift (𝟙 _) (-f.hom)

/-- A map of arrows induces a map of the arrows `(1, -f)`. -/
noncomputable def cylMapHom {f g : Arrow Ch} (φ : f ⟶ g) :
    Arrow.mk (cylMap f) ⟶ Arrow.mk (cylMap g) :=
  Arrow.homMk φ.left (biprod.map φ.left φ.right) (by
    apply biprod.hom_ext <;> simp [cylMap])

/-- The mapping cylinder functor `MOR V ⥤ V`. -/
noncomputable abbrev cylFunctor : Arrow Ch ⥤ Ch where
  obj f := homotopyCofiber (cylMap f)
  map φ := homotopyCofiber.mapArrowHom _ _ hc (cylMapHom φ)
  map_id f := by
    rw [show cylMapHom (𝟙 f) = 𝟙 _ from
      Arrow.hom_ext _ _ (by simp [cylMapHom]) (by apply biprod.hom_ext' <;> simp [cylMapHom])]
    exact homotopyCofiber.mapArrowHom_id _ _
  map_comp φ ψ := by
    rw [show cylMapHom (φ ≫ ψ) = cylMapHom φ ≫ cylMapHom ψ from
      Arrow.hom_ext _ _ (by simp [cylMapHom]) (by apply biprod.hom_ext' <;> simp [cylMapHom])]
    exact homotopyCofiber.mapArrowHom_comp _ _ _ _ _ _

@[reassoc (attr := simp)]
lemma inr_cylFunctor_map {f g : Arrow Ch} (φ : f ⟶ g) :
    homotopyCofiber.inr _ ≫ cylFunctor.map φ =
      biprod.map φ.left φ.right ≫ homotopyCofiber.inr _ := by
  simp [cylFunctor, homotopyCofiber.mapArrowHom, cylMapHom]

@[reassoc (attr := simp)]
lemma inlX_cylFunctor_map_f {f g : Arrow Ch} (φ : f ⟶ g) (n : ℤ) :
    homotopyCofiber.inlX (cylMap f) (n + 1) n (rel n) ≫ (cylFunctor.map φ).f n =
      φ.left.f (n + 1) ≫ homotopyCofiber.inlX (cylMap g) (n + 1) n (rel n) := by
  dsimp [cylFunctor, homotopyCofiber.mapArrowHom]
  rw [homotopyCofiber.inlX_desc_f]
  simp [cylMapHom, homotopyCofiber.inrCompHomotopy_hom _ hc, Homotopy.ofEq]

@[reassoc (attr := simp)]
lemma inrX_cylFunctor_map_f {f g : Arrow Ch} (φ : f ⟶ g) (n : ℤ) :
    homotopyCofiber.inrX (cylMap f) n ≫ (cylFunctor.map φ).f n =
      (biprod.map φ.left φ.right).f n ≫ homotopyCofiber.inrX (cylMap g) n := by
  simpa using congr_arg (fun x ↦ x.f n) (inr_cylFunctor_map φ)

/-- The first face map `i₁ : A ⟶ Tf`, one component. -/
noncomputable def cylI₁App (f : Arrow Ch) : f.left ⟶ cylFunctor.obj f :=
  biprod.inl ≫ homotopyCofiber.inr (cylMap f)

/-- The second face map `i₂ : B ⟶ Tf`, one component. -/
noncomputable def cylI₂App (f : Arrow Ch) : f.right ⟶ cylFunctor.obj f :=
  biprod.inr ≫ homotopyCofiber.inr (cylMap f)

/-- The first face map `i₁ : A ⟶ Tf`. -/
noncomputable def cylI₁ : Arrow.leftFunc ⟶ cylFunctor where
  app f := cylI₁App f
  naturality f g φ := by
    change φ.left ≫ cylI₁App g = cylI₁App f ≫ cylFunctor.map φ
    rw [cylI₁App, cylI₁App, Category.assoc, inr_cylFunctor_map, biprod.inl_map_assoc]

/-- The second face map `i₂ : B ⟶ Tf`. -/
noncomputable def cylI₂ : Arrow.rightFunc ⟶ cylFunctor where
  app f := cylI₂App f
  naturality f g φ := by
    change φ.right ≫ cylI₂App g = cylI₂App f ≫ cylFunctor.map φ
    rw [cylI₂App, cylI₂App, Category.assoc, inr_cylFunctor_map, biprod.inr_map_assoc]

/-- The collapse `p : Tf ⟶ B`, `(a', a, b) ↦ f a + b`. -/
noncomputable def cylPApp (f : Arrow Ch) : cylFunctor.obj f ⟶ f.right :=
  homotopyCofiber.desc _ (biprod.desc f.hom (𝟙 _)) (Homotopy.ofEq (by simp [cylMap]))

@[reassoc (attr := simp)]
lemma inr_cylPApp (f : Arrow Ch) :
    homotopyCofiber.inr _ ≫ cylPApp f = biprod.desc f.hom (𝟙 _) :=
  homotopyCofiber.inr_desc _ _ _

@[reassoc (attr := simp)]
lemma inlX_cylPApp_f (f : Arrow Ch) (n : ℤ) :
    homotopyCofiber.inlX (cylMap f) (n + 1) n (rel n) ≫ (cylPApp f).f n = 0 := by
  rw [cylPApp, homotopyCofiber.inlX_desc_f]
  simp

@[reassoc (attr := simp)]
lemma inrX_cylPApp_f (f : Arrow Ch) (n : ℤ) :
    homotopyCofiber.inrX (cylMap f) n ≫ (cylPApp f).f n = (biprod.desc f.hom (𝟙 _)).f n := by
  simp [cylPApp]

/-- The collapse `p : Tf ⟶ B` as a natural transformation. -/
noncomputable def cylP : cylFunctor ⟶ Arrow.rightFunc where
  app f := cylPApp f
  naturality f g φ := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    change (cylFunctor.map φ).f n ≫ (cylPApp g).f n = (cylPApp f).f n ≫ φ.right.f n
    apply homotopyCofiber.ext_from_X (cylMap f) (n + 1) n (rel n)
    · rw [inlX_cylFunctor_map_f_assoc, inlX_cylPApp_f, comp_zero, inlX_cylPApp_f_assoc,
        zero_comp]
    · rw [inrX_cylFunctor_map_f_assoc, inrX_cylPApp_f, inrX_cylPApp_f_assoc, ← comp_f, ← comp_f]
      congr 1
      apply biprod.hom_ext' <;> simp

/-- `n - 1` is related to `n` in `ComplexShape.up ℤ`. -/
lemma rel' (n : ℤ) : (ComplexShape.up ℤ).Rel (n - 1) n := by simp

/-- The null-homotopic map `h d + d h` on `Tf`, `h (a', a, b) = (a, 0, 0)`. -/
noncomputable def cylNull (f : Arrow Ch) : cylFunctor.obj f ⟶ cylFunctor.obj f :=
  Homotopy.nullHomotopicMap' (fun i j hij ↦ homotopyCofiber.sndX (cylMap f) i ≫
    (biprod.fst : f.left ⊞ f.right ⟶ f.left).f i ≫ homotopyCofiber.inlX (cylMap f) i j hij)

/-- `fst ≫ (1, -f) + (f, 1) ≫ inr = 1` on `A ⊞ B`. -/
lemma cylMap_key (f : Arrow Ch) :
    (biprod.fst ≫ cylMap f + biprod.desc f.hom (𝟙 _) ≫ biprod.inr : f.left ⊞ f.right ⟶ _) =
      𝟙 _ := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [cylMap]

/-- The null-homotopic map is `1 - i₂ ∘ p`. -/
lemma cylNull_eq (f : Arrow Ch) : cylNull f = 𝟙 _ - cylPApp f ≫ cylI₂App f := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  apply homotopyCofiber.ext_from_X (cylMap f) (n + 1) n (rel n)
  · simp only [cylNull, Homotopy.nullHomotopicMap'_f (rel' n) (rel n), homotopyCofiber_d,
      Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
      homotopyCofiber.d_sndX_assoc _ _ _ (rel n), homotopyCofiber.inlX_fstX_assoc,
      homotopyCofiber.inlX_sndX_assoc, zero_comp, add_zero, sub_f_apply, id_f,
      Preadditive.comp_sub, comp_f, inlX_cylPApp_f_assoc, sub_zero]
    rw [← comp_f_assoc, biprod.lift_fst, id_f, Category.id_comp]
    exact (Category.comp_id _).symm
  · have := congr_arg (fun x ↦ x.f n ≫ homotopyCofiber.inrX (cylMap f) n) (cylMap_key f)
    simp only [add_f_apply, comp_f, Preadditive.add_comp, Category.assoc, id_f,
      Category.id_comp] at this
    simp only [cylNull, Homotopy.nullHomotopicMap'_f (rel' n) (rel n), homotopyCofiber_d,
      Preadditive.comp_add, homotopyCofiber.inrX_d_assoc, homotopyCofiber.inrX_sndX_assoc,
      Category.assoc, homotopyCofiber.inlX_d (cylMap f) (n - 1) n (n + 1) (rel' n) (rel n),
      sub_f_apply, id_f, comp_f, Preadditive.comp_sub, inrX_cylPApp_f_assoc,
      cylI₂App, homotopyCofiber.inr_f, Preadditive.comp_neg, ← Hom.comm_assoc]
    rw [eq_sub_iff_add_eq]
    refine Eq.trans ?_ (this.trans (Category.comp_id _).symm)
    abel

/-- The collapse `p : Tf ⟶ B` is a chain homotopy equivalence, with inverse `i₂`. -/
noncomputable def cylPHomotopyEquiv (f : Arrow Ch) :
    HomotopyEquiv (cylFunctor.obj f) f.right where
  hom := cylPApp f
  inv := cylI₂App f
  homotopyHomInvId := (Homotopy.equivSubZero.symm ((Homotopy.ofEq (by
      rw [← cylNull_eq]; abel)).trans (Homotopy.nullHomotopy' _))).symm
  homotopyInvHomId := Homotopy.ofEq (by simp [cylI₂App])

/-- The collapse is a chain homotopy equivalence. -/
lemma cylP_homotopyEquivalence (f : Arrow Ch) :
    HomologicalComplex.homotopyEquivalences _ _ (cylPApp f) :=
  ⟨cylPHomotopyEquiv f, rfl⟩

/-- The comparison `A ⨿ B ⟶ A ⊞ B`. -/
noncomputable abbrev cpb (A B : Ch) : A ⨿ B ⟶ A ⊞ B := coprod.desc biprod.inl biprod.inr

/-- The comparison `A ⊞ B ⟶ A ⨿ B`. -/
noncomputable abbrev bpc (A B : Ch) : A ⊞ B ⟶ A ⨿ B := biprod.desc coprod.inl coprod.inr

@[reassoc (attr := simp)]
lemma cpb_bpc (A B : Ch) : cpb A B ≫ bpc A B = 𝟙 _ := by
  apply coprod.hom_ext <;> simp [cpb, bpc]

@[reassoc (attr := simp)]
lemma bpc_cpb (A B : Ch) : bpc A B ≫ cpb A B = 𝟙 _ := by
  apply biprod.hom_ext'
  · simp only [cpb, bpc, biprod.inl_desc_assoc, Category.comp_id]
    exact coprod.inl_desc _ _
  · simp only [cpb, bpc, biprod.inr_desc_assoc, Category.comp_id]
    exact coprod.inr_desc _ _

@[reassoc (attr := simp)]
lemma cpb_bpc_f (A B : Ch) (n : ℤ) : (cpb A B).f n ≫ (bpc A B).f n = 𝟙 _ := by
  rw [← comp_f, cpb_bpc, id_f]

/-- The ends `i₁ ∪ i₂ : A ⨿ B ⟶ Tf` are `A ⨿ B ≅ A ⊞ B` followed by `inr`. -/
lemma ends_eq (f : Arrow Ch) :
    coprod.desc (cylI₁App f) (cylI₂App f) = cpb _ _ ≫ homotopyCofiber.inr (cylMap f) := by
  apply coprod.hom_ext
  · rw [coprod.inl_desc, coprod.inl_desc_assoc]; rfl
  · rw [coprod.inr_desc, coprod.inr_desc_assoc]; rfl

/-- `coprod.map` through the comparisons. -/
lemma coprodMap_eq {A B A' B' : Ch} (a : A ⟶ A') (b : B ⟶ B') :
    coprod.map a b = cpb _ _ ≫ biprod.map a b ≫ bpc _ _ := by
  apply coprod.hom_ext <;> simp [cpb, bpc]

/-- `bpc ≫ coprod.map = biprod.map ≫ bpc`. -/
@[reassoc]
lemma bpc_coprodMap {A B A' B' : Ch} (a : A ⟶ A') (b : B ⟶ B') :
    bpc _ _ ≫ coprod.map a b = biprod.map a b ≫ bpc _ _ := by
  apply biprod.hom_ext' <;> simp [bpc]

/-- `biprod.map` of degreewise split monos is a degreewise split mono. -/
lemma isSplitMono_biprodMap_f {A B A' B' : Ch} (a : A ⟶ A') (b : B ⟶ B') (n : ℤ)
    [IsSplitMono (a.f n)] [IsSplitMono (b.f n)] : IsSplitMono ((biprod.map a b).f n) :=
  IsSplitMono.mk' ⟨(biprod.fst : A' ⊞ B' ⟶ A').f n ≫ retraction (a.f n) ≫
      (biprod.inl : A ⟶ A ⊞ B).f n + (biprod.snd : A' ⊞ B' ⟶ B').f n ≫ retraction (b.f n) ≫
      (biprod.inr : B ⟶ A ⊞ B).f n, by
    apply biprodX_ext_from
    · rw [← Category.assoc, ← comp_f, biprod.inl_map]
      simp
    · rw [← Category.assoc, ← comp_f, biprod.inr_map]
      simp⟩

/-- A degreewise isomorphism of complexes gives degreewise split monos. -/
lemma isSplitMono_f_of_retraction {A B : Ch} (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 _)
    (n : ℤ) : IsSplitMono (i.f n) :=
  IsSplitMono.mk' ⟨r.f n, by rw [← comp_f, h, id_f]⟩

/-- `biprod.map` of homotopies. -/
noncomputable def homotopyBiprodMap {A B A' B' : Ch} {a a' : A ⟶ A'} {b b' : B ⟶ B'}
    (h : Homotopy a a') (k : Homotopy b b') : Homotopy (biprod.map a b) (biprod.map a' b') :=
  (Homotopy.ofEq (by apply biprod.hom_ext' <;> simp)).trans
    ((((h.compLeft biprod.fst).compRight biprod.inl).add
      ((k.compLeft biprod.snd).compRight biprod.inr)).trans
    (Homotopy.ofEq (by apply biprod.hom_ext' <;> simp)))

/-- `biprod.map` of homotopy equivalences is one. -/
lemma homotopyEquivalences_biprodMap {A B A' B' : Ch} {a : A ⟶ A'} {b : B ⟶ B'}
    (ha : HomologicalComplex.homotopyEquivalences _ _ a)
    (hb : HomologicalComplex.homotopyEquivalences _ _ b) :
    HomologicalComplex.homotopyEquivalences _ _ (biprod.map a b) := by
  obtain ⟨e₁, rfl⟩ := ha
  obtain ⟨e₂, rfl⟩ := hb
  exact ⟨{ hom := biprod.map e₁.hom e₂.hom
           inv := biprod.map e₁.inv e₂.inv
           homotopyHomInvId := (Homotopy.ofEq (by apply biprod.hom_ext' <;> simp)).trans
             ((homotopyBiprodMap e₁.homotopyHomInvId e₂.homotopyHomInvId).trans
               (Homotopy.ofEq (by apply biprod.hom_ext' <;> simp)))
           homotopyInvHomId := (Homotopy.ofEq (by apply biprod.hom_ext' <;> simp)).trans
             ((homotopyBiprodMap e₁.homotopyInvHomId e₂.homotopyInvHomId).trans
               (Homotopy.ofEq (by apply biprod.hom_ext' <;> simp))) }, rfl⟩

/-- `coprod.map` of homotopy equivalences is one. -/
lemma homotopyEquivalences_coprodMap {A B A' B' : Ch} {a : A ⟶ A'} {b : B ⟶ B'}
    (ha : HomologicalComplex.homotopyEquivalences _ _ a)
    (hb : HomologicalComplex.homotopyEquivalences _ _ b) :
    HomologicalComplex.homotopyEquivalences _ _ (coprod.map a b) := by
  have : IsIso (cpb A B) := ⟨⟨bpc A B, by simp, by simp⟩⟩
  have : IsIso (bpc A' B') := ⟨⟨cpb A' B', by simp, by simp⟩⟩
  rw [coprodMap_eq]
  exact MorphismProperty.comp_mem _ _ _ (homotopyEquivalences.of_isIso _)
    (MorphismProperty.comp_mem _ _ _ (homotopyEquivalences_biprodMap ha hb)
      (homotopyEquivalences.of_isIso _))

/-- The biproduct of two pushout squares is a pushout square. -/
lemma isPushout_biprodMap {C : Type*} [Category C] [Preadditive C]
    {A B B' P A₂ B₂ B₂' P₂ : C} [HasBinaryBiproduct A A₂] [HasBinaryBiproduct B B₂]
    [HasBinaryBiproduct B' B₂'] [HasBinaryBiproduct P P₂]
    {f : A ⟶ B'} {i : A ⟶ B} {u' : B' ⟶ P} {u : B ⟶ P}
    {f₂ : A₂ ⟶ B₂'} {i₂ : A₂ ⟶ B₂} {v' : B₂' ⟶ P₂} {v : B₂ ⟶ P₂}
    (h : IsPushout f i u' u) (h₂ : IsPushout f₂ i₂ v' v) :
    IsPushout (biprod.map f f₂) (biprod.map i i₂) (biprod.map u' v') (biprod.map u v) := by
  have w : biprod.map f f₂ ≫ biprod.map u' v' = biprod.map i i₂ ≫ biprod.map u v := by
    apply biprod.hom_ext' <;> simp [reassoc_of% h.w, reassoc_of% h₂.w]
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w) <|
    PushoutCocone.IsColimit.mk w
      (fun s ↦ biprod.desc
        (h.desc (biprod.inl ≫ s.inl) (biprod.inl ≫ s.inr)
          (by simpa using biprod.inl ≫= s.condition))
        (h₂.desc (biprod.inr ≫ s.inl) (biprod.inr ≫ s.inr)
          (by simpa using biprod.inr ≫= s.condition)))
      (fun s ↦ biprod.hom_ext' _ _ (by simp) (by simp))
      (fun s ↦ biprod.hom_ext' _ _ (by simp) (by simp))
      (fun s m hl hr ↦ by
        apply biprod.hom_ext'
        · simp only [biprod.inl_desc]
          refine h.hom_ext ?_ ?_
          · simpa using biprod.inl ≫= hl
          · simpa using biprod.inl ≫= hr
        · simp only [biprod.inr_desc]
          refine h₂.hom_ext ?_ ?_
          · simpa using biprod.inr ≫= hl
          · simpa using biprod.inr ≫= hr)

/-- A commutative square of complexes that is a pushout in every degree is a pushout. -/
lemma isPushout_of_eval {A B B' P : Ch} {f : A ⟶ B'} {i : A ⟶ B} {u' : B' ⟶ P} {u : B ⟶ P}
    (w : f ≫ u' = i ≫ u) (h : ∀ n, IsPushout (f.f n) (i.f n) (u'.f n) (u.f n)) :
    IsPushout f i u' u :=
  IsPushout.of_isColimit (c := PushoutCocone.mk u' u w)
    (HomologicalComplex.isColimitOfEval _ _ fun n ↦
      (isColimitMapCoconePushoutCoconeEquiv (HomologicalComplex.eval _ _ n) w).symm
        (h n).isColimit)

/-- The component of `Tφ` in degree `n`, through `(Tf)ⁿ ≅ Aⁿ⁺¹ ⊞ (A ⊞ B)ⁿ`. -/
lemma cylFunctor_map_f_XIsoBiprod {f g : Arrow Ch} (φ : f ⟶ g) (n : ℤ) :
    (cylFunctor.map φ).f n ≫ (homotopyCofiber.XIsoBiprod (cylMap g) n (n + 1) (rel n)).hom =
      (homotopyCofiber.XIsoBiprod (cylMap f) n (n + 1) (rel n)).hom ≫
        biprod.map (φ.left.f (n + 1)) ((biprod.map φ.left φ.right).f n) := by
  apply homotopyCofiber.ext_from_X (cylMap f) (n + 1) n (rel n)
  · rw [inlX_cylFunctor_map_f_assoc, homotopyCofiber.inlX_XIsoBiprod_hom,
      homotopyCofiber.inlX_XIsoBiprod_hom_assoc, biprod.inl_map]
  · rw [inrX_cylFunctor_map_f_assoc, homotopyCofiber.inrX_XIsoBiprod_hom,
      homotopyCofiber.inrX_XIsoBiprod_hom_assoc, biprod.inr_map]

/-- The mapping cylinder functor preserves pushouts of `MOR V`. -/
lemma isPushout_cylFunctor {a b b' q : Arrow Ch} {ι : a ⟶ b} {φ : a ⟶ b'} {u : b ⟶ q}
    {u' : b' ⟶ q} (sq : IsPushout φ ι u' u) :
    IsPushout (cylFunctor.map φ) (cylFunctor.map ι) (cylFunctor.map u') (cylFunctor.map u) := by
  have sqL := sq.map (Comma.fst (𝟭 Ch) (𝟭 Ch))
  have sqR := sq.map (Comma.snd (𝟭 Ch) (𝟭 Ch))
  have sqB := isPushout_biprodMap sqL sqR
  refine isPushout_of_eval (by rw [← Functor.map_comp, ← Functor.map_comp, sq.w]) fun n ↦ ?_
  have h := isPushout_biprodMap (sqL.map (HomologicalComplex.eval _ _ (n + 1)))
    (sqB.map (HomologicalComplex.eval _ _ n))
  exact h.of_iso' (homotopyCofiber.XIsoBiprod _ n (n + 1) (rel n))
    (homotopyCofiber.XIsoBiprod _ n (n + 1) (rel n))
    (homotopyCofiber.XIsoBiprod _ n (n + 1) (rel n))
    (homotopyCofiber.XIsoBiprod _ n (n + 1) (rel n))
    (cylFunctor_map_f_XIsoBiprod _ n).symm (cylFunctor_map_f_XIsoBiprod _ n).symm
    (cylFunctor_map_f_XIsoBiprod _ n).symm (cylFunctor_map_f_XIsoBiprod _ n).symm

/-- `i₁ ∪ i₂ : A ⨿ B ⟶ Tf` is a degreewise split monomorphism. -/
lemma splitMonos_ends (f : Arrow Ch) : splitMonos (coprod.desc (cylI₁App f) (cylI₂App f)) := by
  intro n
  rw [ends_eq, comp_f]
  exact IsSplitMono.mk' ⟨homotopyCofiber.sndX (cylMap f) n ≫ (bpc _ _).f n, by
    simp only [homotopyCofiber.inr_f, Category.assoc, homotopyCofiber.inrX_sndX_assoc,
      cpb_bpc_f]⟩

/-- `coprod.map` of degreewise split monos is a degreewise split mono. -/
lemma splitMonos_coprodMap {A B A' B' : Ch} {a : A ⟶ A'} {b : B ⟶ B'} (ha : splitMonos a)
    (hb : splitMonos b) : splitMonos (coprod.map a b) := by
  intro n
  have := ha n
  have := hb n
  have := isSplitMono_biprodMap_f a b n
  have := isSplitMono_f_of_retraction (cpb A B) (bpc A B) (by simp) n
  have := isSplitMono_f_of_retraction (bpc A' B') (cpb A' B') (by simp) n
  rw [coprodMap_eq, comp_f, comp_f]
  infer_instance

/-- The relative ends `Tf ⊔_{A ⨿ B} (A' ⨿ B') ⟶ Tg` of a map of arrows whose source
component is a degreewise split mono form a degreewise split mono. -/
lemma splitMonos_desc {f g : Arrow Ch} (φ : f ⟶ g) (hl : splitMonos φ.left) {P : Ch}
    {inl : cylFunctor.obj f ⟶ P} {inr : g.left ⨿ g.right ⟶ P}
    (sq : IsPushout (coprod.desc (cylI₁App f) (cylI₂App f)) (coprod.map φ.left φ.right) inl inr)
    (w : coprod.desc (cylI₁App f) (cylI₂App f) ≫ cylFunctor.map φ =
      coprod.map φ.left φ.right ≫ coprod.desc (cylI₁App g) (cylI₂App g)) :
    splitMonos (sq.desc (cylFunctor.map φ) (coprod.desc (cylI₁App g) (cylI₂App g)) w) := by
  intro n
  have sqn := sq.map (HomologicalComplex.eval _ _ n)
  have := hl (n + 1)
  have key : homotopyCofiber.inr (cylMap f) ≫ inl =
      biprod.map φ.left φ.right ≫ bpc _ _ ≫ inr := by
    have := bpc _ _ ≫= sq.w
    simpa only [ends_eq, Category.assoc, bpc_cpb_assoc, bpc_coprodMap_assoc] using this
  refine IsSplitMono.mk' ⟨homotopyCofiber.fstX (cylMap g) n (n + 1) (rel n) ≫
    retraction (φ.left.f (n + 1)) ≫ homotopyCofiber.inlX (cylMap f) (n + 1) n (rel n) ≫ inl.f n +
    homotopyCofiber.sndX (cylMap g) n ≫ (bpc _ _).f n ≫ inr.f n, ?_⟩
  apply sqn.hom_ext
  · change inl.f n ≫ _ = inl.f n ≫ 𝟙 _
    rw [← Category.assoc, ← comp_f, sq.inl_desc, Category.comp_id]
    apply homotopyCofiber.ext_from_X (cylMap f) (n + 1) n (rel n)
    · simp only [Preadditive.comp_add, inlX_cylFunctor_map_f_assoc,
        homotopyCofiber.inlX_fstX_assoc, homotopyCofiber.inlX_sndX_assoc, zero_comp, add_zero,
        IsSplitMono.id_assoc, comp_zero]
    · have := congr_arg (fun x ↦ x.f n) key
      simp only [comp_f, homotopyCofiber.inr_f] at this
      simp only [Preadditive.comp_add, inrX_cylFunctor_map_f_assoc,
        homotopyCofiber.inrX_fstX_assoc, homotopyCofiber.inrX_sndX_assoc, zero_comp, comp_zero,
        zero_add, this]
  · change inr.f n ≫ _ = inr.f n ≫ 𝟙 _
    rw [← Category.assoc, ← comp_f, sq.inr_desc, Category.comp_id, ends_eq, comp_f]
    simp only [homotopyCofiber.inr_f, Category.assoc, Preadditive.comp_add,
      homotopyCofiber.inrX_fstX_assoc, homotopyCofiber.inrX_sndX_assoc, zero_comp, comp_zero,
      zero_add, cpb_bpc_f_assoc]

/-- A zero object of `MOR V` has a zero mapping cylinder. -/
lemma isZero_cylFunctor_obj {f : Arrow Ch} (hl : IsZero f.left) (hr : IsZero f.right) :
    IsZero (cylFunctor.obj f) := by
  have hX : ∀ i, IsZero ((cylFunctor.obj f).X i) := fun i ↦
    homotopyCofiber.isZero_X (cylMap f) i
      (Functor.map_isZero (HomologicalComplex.eval _ _ i) (biprod_isZero_iff _ _ |>.2 ⟨hl, hr⟩))
      (fun j _ ↦ Functor.map_isZero (HomologicalComplex.eval _ _ j) hl)
  exact (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun i ↦ (hX i).eq_of_src _ _)

/-- `i₂ : B ⟶ T(0 ⟶ B)` is an isomorphism, with inverse `p`. -/
lemma isIso_cylI₂_zero (B : Ch) : IsIso (cylI₂App (Arrow.mk ((isZero_zero Ch).to_ B))) := by
  refine ⟨cylPApp _, by simp [cylI₂App], ?_⟩
  have key : (biprod.desc ((isZero_zero Ch).to_ B) (𝟙 B) ≫ biprod.inr : (0 : Ch) ⊞ B ⟶ _) =
      𝟙 _ := biprod.hom_ext' _ _ ((isZero_zero Ch).eq_of_src _ _) (by simp)
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [comp_f, id_f]
  apply homotopyCofiber.ext_from_X (cylMap (Arrow.mk ((isZero_zero Ch).to_ B))) (n + 1) n (rel n)
  · exact (Functor.map_isZero (HomologicalComplex.eval _ _ (n + 1)) (isZero_zero Ch)).eq_of_src _ _
  · have := congr_arg (fun x ↦ x.f n ≫
      homotopyCofiber.inrX (cylMap (Arrow.mk ((isZero_zero Ch).to_ B))) n) key
    simp only [comp_f, Category.assoc, id_f, Category.id_comp] at this
    simp only [inrX_cylPApp_f_assoc, cylI₂App, comp_f, homotopyCofiber.inr_f]
    exact this.trans (Category.comp_id _).symm

/-- An object of `CMOR V` with zero source and target is a zero object. -/
lemma isZero_cofibrationArrow (X : CofibrationArrow Ch) (hl : IsZero X.obj.left)
    (hr : IsZero X.obj.right) : IsZero X :=
  ⟨fun _ ↦ ⟨⟨⟨ObjectProperty.homMk (Arrow.homMk (hl.to_ _) (hr.to_ _) (hl.eq_of_src _ _))⟩,
      fun _ ↦ ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (hl.eq_of_src _ _)
        (hr.eq_of_src _ _))⟩⟩,
    fun _ ↦ ⟨⟨⟨ObjectProperty.homMk (Arrow.homMk (hl.from_ _) (hr.from_ _) (hr.eq_of_tgt _ _))⟩,
      fun _ ↦ ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (hl.eq_of_tgt _ _)
        (hr.eq_of_tgt _ _))⟩⟩⟩

/-- `G = (f ↦ (A ⨿ B ⟶ Tf))` preserves pushouts of `MOR V`. -/
lemma isPushout_cylEnds {a b b' q : Arrow Ch} {ι : a ⟶ b} {φ : a ⟶ b'} {u : b ⟶ q}
    {u' : b' ⟶ q} (sq : IsPushout φ ι u' u) :
    letI G := cylinderEnds cylFunctor cylI₁ cylI₂
    IsPushout (G.map φ) (G.map ι) (G.map u') (G.map u) := by
  let G := cylinderEnds cylFunctor cylI₁ cylI₂
  have sqL := sq.map (Comma.fst (𝟭 Ch) (𝟭 Ch))
  have sqR := sq.map (Comma.snd (𝟭 Ch) (𝟭 Ch))
  have h₁ := DiscreteWH.isPushout_coprodMap sqL sqR
  refine IsPushout.of_isColimit (c := PushoutCocone.mk (G.map u') (G.map u)
    (by rw [← G.map_comp, ← G.map_comp, sq.w])) (Comma.fstSndJointlyReflectColimit ?_ ?_)
  · exact (isColimitMapCoconePushoutCoconeEquiv (Comma.fst (𝟭 Ch) (𝟭 Ch)) _).symm h₁.isColimit
  · exact (isColimitMapCoconePushoutCoconeEquiv (Comma.snd (𝟭 Ch) (𝟭 Ch)) _).symm
      (isPushout_cylFunctor sq).isColimit

/-- Non-degenerate example: the mapping cylinder on cochain complexes of abelian groups (EKMM VI,
proof of Thm. 4.3, citing Weibel; the cell-module form is EKMM VI, Prop. 3.1):
`V = CochainComplex (ModuleCat ℤ) ℤ` with the degreewise split monomorphisms as w-cofibrations;
for `f : A ⟶ B`, `Tf` is the homotopy cofiber of `(1, -f) : A ⟶ A ⊞ B`
(`(Tf)ⁿ = Aⁿ⁺¹ ⊕ Aⁿ ⊕ Bⁿ`), `i₁, i₂` are the end inclusions and `p = (0, f, 1)` the collapse.
The source's category is finite free complexes with quasi-isomorphisms; the cylinder functor
is the same.
Catalogue: ht-def-cylinder-functor-waldhausen. -/
noncomputable def cylinder_prepWitness : CylinderFunctor Ch where
  T := cylFunctor
  i₁ := cylI₁
  i₂ := cylI₂
  p := cylP
  i₁_p f := by
    change (biprod.inl ≫ homotopyCofiber.inr _) ≫ cylPApp f = f.hom
    rw [Category.assoc, inr_cylPApp, biprod.inl_desc]
  i₂_p f := by
    change (biprod.inr ≫ homotopyCofiber.inr _) ≫ cylPApp f = 𝟙 _
    rw [Category.assoc, inr_cylPApp, biprod.inr_desc]
  cofibration_ends f := splitMonos_ends f
  map_cofibrations f g φ hφ :=
    ⟨splitMonos_coprodMap hφ.1 hφ.2, _, _, _, IsPushout.of_hasPushout _ _,
      splitMonos_desc φ hφ.1 _ _⟩
  map_weakEquivalences f g φ hφ := by
    refine ⟨homotopyEquivalences_coprodMap hφ.1 hφ.2, ?_⟩
    change HomologicalComplex.homotopyEquivalences _ _ (cylFunctor.map φ)
    refine (HomologicalComplex.homotopyEquivalences _ _).of_postcomp _ (cylPApp g)
      (cylP_homotopyEquivalence g) ?_
    rw [show cylFunctor.map φ ≫ cylPApp g = cylPApp f ≫ φ.right from cylP.naturality φ]
    exact MorphismProperty.comp_mem _ _ _ (cylP_homotopyEquivalence f) hφ.2
  isZero_obj f hf :=
    isZero_cofibrationArrow _
      (DiscreteWH.isZero_coprod (DiscreteWH.isZero_left hf) (DiscreteWH.isZero_right hf))
      (isZero_cylFunctor_obj (DiscreteWH.isZero_left hf) (DiscreteWH.isZero_right hf))
  isPushout_map {a b b' q ι φ u u'} sq _ := by
    refine IsPushout.of_map (ObjectProperty.ι _) ?_ ?_
    · rw [← Functor.map_comp, ← Functor.map_comp, sq.w]
    · exact isPushout_cylEnds sq
  isIso_i₂_zero B := isIso_cylI₂_zero B

/-- The mapping cylinder satisfies the cylinder axiom: `p : Tf ⟶ B` is a chain homotopy
equivalence (with homotopy inverse `i₂`).
Catalogue: ht-def-cylinder-functor-waldhausen. -/
theorem cylinder_prepWitness_cylinderAxiom :
    cylinder_prepWitness.CylinderAxiom :=
  fun f ↦ cylP_homotopyEquivalence f

section DegreewiseSplit

open CochainComplex HomComplex

variable (S : ShortComplex Ch)
  (σ : ∀ n, (S.map (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) n)).Splitting)

/-- The sections `s : X₃ ⟶ X₂` in degree `p`. -/
noncomputable def sS (p : ℤ) : S.X₃.X p ⟶ S.X₂.X p := (σ p).s

/-- The retractions `r : X₂ ⟶ X₁` in degree `p`. -/
noncomputable def rS (p : ℤ) : S.X₂.X p ⟶ S.X₁.X p := (σ p).r

@[reassoc (attr := simp)]
lemma sS_g (p : ℤ) : sS S σ p ≫ S.g.f p = 𝟙 _ := (σ p).s_g

@[reassoc (attr := simp)]
lemma f_rS (p : ℤ) : S.f.f p ≫ rS S σ p = 𝟙 _ := (σ p).f_r

lemma rS_f_add (p : ℤ) : rS S σ p ≫ S.f.f p + S.g.f p ≫ sS S σ p = 𝟙 _ := (σ p).id

lemma cocycle_v (p q : ℤ) (h : p + 1 = q) :
    (cocycleOfDegreewiseSplit S σ : Cochain S.X₃ S.X₁ 1).v p q h =
      sS S σ p ≫ S.X₂.d p q ≫ rS S σ q := by
  simp [cocycleOfDegreewiseSplit, sS, rS]
  rfl

/-- `s ≫ d = c ≫ f + d ≫ s` for the sections `s` and `c = s ≫ d ≫ r`. -/
lemma split_s_d (p q : ℤ) :
    sS S σ p ≫ S.X₂.d p q = (sS S σ p ≫ S.X₂.d p q ≫ rS S σ q) ≫ S.f.f q +
      S.X₃.d p q ≫ sS S σ q := by
  conv_lhs => rw [← Category.comp_id (S.X₂.d p q), ← rS_f_add S σ q]
  rw [Preadditive.comp_add, Preadditive.comp_add, ← S.g.comm_assoc, sS_g_assoc]
  simp only [Category.assoc]

/-- `d ≫ r - r ≫ d = g ≫ s ≫ d ≫ r`. -/
lemma split_d_r (p q : ℤ) :
    S.X₂.d p q ≫ rS S σ q =
      rS S σ p ≫ S.X₁.d p q + S.g.f p ≫ sS S σ p ≫ S.X₂.d p q ≫ rS S σ q := by
  conv_lhs => rw [← Category.id_comp (S.X₂.d p q), ← rS_f_add S σ p]
  rw [Preadditive.add_comp, Preadditive.add_comp, Category.assoc, Category.assoc, S.f.comm_assoc,
    f_rS, Category.comp_id]
  simp only [Category.assoc]

/-- The homotopy inverse `S.X₃ ⟶ cone S.f`, `z ↦ (-r d s z, s z)`. -/
noncomputable def splitInv : S.X₃ ⟶ mappingCone S.f :=
  mappingCone.lift S.f (-(cocycleOfDegreewiseSplit S σ)) (Cochain.ofHoms (sS S σ)) (by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    have := split_s_d S σ p q
    simp only [δ_v 0 1 (zero_add 1) _ p q hpq p q (by lia) hpq, Cochain.add_v, Cochain.ofHoms_v,
      Cochain.comp_v _ _ (add_zero 1) p q q hpq (by lia), Cochain.ofHom_v, Cochain.zero_v,
      Cochain.neg_v, this, Cocycle.coe_neg, cocycle_v]
    simp)

lemma splitInv_desc : splitInv S σ ≫ mappingCone.descShortComplex S = 𝟙 _ := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  simp [splitInv, mappingCone.descShortComplex,
    mappingCone.lift_desc_f _ _ _ _ _ _ _ n (n + 1) rfl]

lemma descShortComplex_f (p : ℤ) : (mappingCone.descShortComplex S).f p =
    (mappingCone.snd S.f).v p p (add_zero p) ≫ S.g.f p := by
  simp [mappingCone.descShortComplex, mappingCone.desc_f _ _ _ _ p (p + 1) rfl]

@[reassoc (attr := simp)]
lemma splitInv_f_fst (p q : ℤ) (hpq : p + 1 = q) :
    (splitInv S σ).f p ≫ (mappingCone.fst S.f).1.v p q hpq =
      -(sS S σ p ≫ S.X₂.d p q ≫ rS S σ q) := by
  rw [splitInv, mappingCone.lift_f_fst_v, Cocycle.coe_neg, Cochain.neg_v, cocycle_v]

@[reassoc (attr := simp)]
lemma splitInv_f_snd (p : ℤ) :
    (splitInv S σ).f p ≫ (mappingCone.snd S.f).v p p (add_zero p) = sS S σ p := by
  rw [splitInv, mappingCone.lift_f_snd_v, Cochain.ofHoms_v]

/-- `descShortComplex ≫ splitInv` is homotopic to the identity. -/
noncomputable def splitHomotopy :
    Homotopy (𝟙 (mappingCone S.f)) (mappingCone.descShortComplex S ≫ splitInv S σ) :=
  mappingCone.liftHomotopy _ _ _ ((mappingCone.snd S.f).comp (Cochain.ofHoms (rS S σ))
    (zero_add 0)) 0 (by
      rw [δ_comp_zero_cochain _ _ _ (zero_add 1), mappingCone.δ_snd]
      refine Cochain.ext _ _ fun p q hpq ↦ ?_
      have h := (mappingCone.snd S.f).v p p (add_zero p) ≫= split_d_r S σ p q
      simp only [Preadditive.comp_add] at h
      simp only [Cochain.add_v, Cochain.neg_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
        Cochain.zero_cochain_comp_v, one_smul,
        Cochain.ofHoms_v, δ_v 0 1 (zero_add 1) _ p q hpq p q (by lia) hpq, id_f, comp_f,
        Category.id_comp, Category.assoc, splitInv_f_fst, descShortComplex_f,
        Int.negOnePow_one, Units.neg_smul, one_smul, Preadditive.comp_add, Preadditive.comp_neg,
        Preadditive.neg_comp, f_rS, Category.comp_id]
      rw [h]
      abel) (by
      refine Cochain.ext _ _ fun p q hpq ↦ ?_
      obtain rfl : q = p := by lia
      simp only [Cochain.add_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
        Cochain.ofHoms_v, id_f, comp_f, Category.id_comp, Category.assoc, splitInv_f_snd,
        descShortComplex_f, δ_zero, zero_add, ← Preadditive.comp_add]
      rw [rS_f_add, Category.comp_id])

include σ in
lemma homotopyEquivalences_descShortComplex :
    HomologicalComplex.homotopyEquivalences _ _ (mappingCone.descShortComplex S) :=
  ⟨{ hom := mappingCone.descShortComplex S
     inv := splitInv S σ
     homotopyHomInvId := (splitHomotopy S σ).symm
     homotopyInvHomId := Homotopy.ofEq (splitInv_desc S σ) }, rfl⟩

end DegreewiseSplit

/-- The map of mapping cones induced by a square of homotopy equivalences is one. -/
lemma homotopyEquivalences_mappingConeMap {K L K' L' : Ch} (φ : K ⟶ L) (φ' : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (comm : φ ≫ b = a ≫ φ')
    (ha : HomologicalComplex.homotopyEquivalences _ _ a)
    (hb : HomologicalComplex.homotopyEquivalences _ _ b) :
    HomologicalComplex.homotopyEquivalences _ _
      (CochainComplex.mappingCone.map φ φ' a b comm) := by
  rw [← HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences] at ha hb ⊢
  exact Pretriangulated.isIso₃_of_isIso₁₂
    ((HomotopyCategory.quotient _ _).mapTriangle.map
      (CochainComplex.mappingCone.triangleMap φ φ' a b comm))
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)
    (HomotopyCategory.mappingCone_triangleh_distinguished φ') ha hb

section Gluing

variable {A B B' P : Ch} {i : A ⟶ B} {f : A ⟶ B'} {u : B ⟶ P} {u' : B' ⟶ P}

/-- The short complex `A ⟶ B ⊞ B' ⟶ P` of a pushout square. -/
@[simps]
noncomputable def poSC (sq : IsPushout f i u' u) : ShortComplex Ch :=
  ShortComplex.mk (biprod.lift i (-f)) (biprod.desc u u') (by simp [sq.w])

/-- A retraction of `i` in degree `n`. -/
noncomputable def ret (hi : splitMonos i) (n : ℤ) : B.X n ⟶ A.X n :=
  (hi n).exists_splitMono.some.retraction

@[reassoc (attr := simp)]
lemma f_ret (hi : splitMonos i) (n : ℤ) : i.f n ≫ ret hi n = 𝟙 _ :=
  (hi n).exists_splitMono.some.id

/-- The degreewise pushout square. -/
lemma sq_eval (sq : IsPushout f i u' u) (n : ℤ) : IsPushout (f.f n) (i.f n) (u'.f n) (u.f n) :=
  sq.map (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) n)

/-- The section `P ⟶ B ⊞ B'` in degree `n`: `u' b' ↦ (0, b')`,
`u b ↦ (b - i r b, f r b)`. -/
noncomputable def poS (sq : IsPushout f i u' u) (hi : splitMonos i) (n : ℤ) :
    P.X n ⟶ (B ⊞ B').X n :=
  (sq_eval sq n).desc ((biprod.inr : B' ⟶ B ⊞ B').f n)
    ((𝟙 _ - ret hi n ≫ i.f n) ≫ (biprod.inl : B ⟶ B ⊞ B').f n +
      ret hi n ≫ f.f n ≫ (biprod.inr : B' ⟶ B ⊞ B').f n) (by
    simp [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.sub_comp])

@[reassoc (attr := simp)]
lemma u'_poS (sq : IsPushout f i u' u) (hi : splitMonos i) (n : ℤ) :
    u'.f n ≫ poS sq hi n = (biprod.inr : B' ⟶ B ⊞ B').f n :=
  (sq_eval sq n).inl_desc _ _ _

@[reassoc (attr := simp)]
lemma u_poS (sq : IsPushout f i u' u) (hi : splitMonos i) (n : ℤ) :
    u.f n ≫ poS sq hi n = (𝟙 _ - ret hi n ≫ i.f n) ≫ (biprod.inl : B ⟶ B ⊞ B').f n +
      ret hi n ≫ f.f n ≫ (biprod.inr : B' ⟶ B ⊞ B').f n :=
  (sq_eval sq n).inr_desc _ _ _

lemma po_f_r (hi : splitMonos i) (n : ℤ) :
    (biprod.lift i (-f)).f n ≫ (biprod.fst : B ⊞ B' ⟶ B).f n ≫ ret hi n = 𝟙 _ := by
  rw [← comp_f_assoc, biprod.lift_fst, f_ret]

lemma po_s_g (sq : IsPushout f i u' u) (hi : splitMonos i) (n : ℤ) :
    poS sq hi n ≫ (biprod.desc u u').f n = 𝟙 _ := by
  apply (sq_eval sq n).hom_ext
  · rw [u'_poS_assoc, ← comp_f, biprod.inr_desc, Category.comp_id]
  · rw [u_poS_assoc]
    simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, ← comp_f,
      biprod.inl_desc, biprod.inr_desc, Category.id_comp, Category.comp_id]
    rw [sq.w]
    abel

lemma po_id (sq : IsPushout f i u' u) (hi : splitMonos i) (n : ℤ) :
    ((biprod.fst : B ⊞ B' ⟶ B).f n ≫ ret hi n) ≫ (biprod.lift i (-f)).f n +
      (biprod.desc u u').f n ≫ poS sq hi n = 𝟙 _ := by
  apply HomologicalComplex.biprodX_ext_from
  · simp only [Preadditive.comp_add, ← Category.assoc, ← comp_f, biprod.inl_fst, biprod.inl_desc,
      id_f, Category.id_comp, Category.comp_id, u_poS]
    have e : (biprod.lift i (-f)).f n = i.f n ≫ (biprod.inl : B ⟶ B ⊞ B').f n -
        f.f n ≫ (biprod.inr : B' ⟶ B ⊞ B').f n := by
      rw [← comp_f, ← comp_f, ← sub_f_apply]
      congr 1
      apply biprod.hom_ext <;> simp
    rw [e]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, Category.id_comp,
      comp_f]
    abel
  · simp only [Preadditive.comp_add, ← Category.assoc, ← comp_f, biprod.inr_fst, biprod.inr_desc,
      zero_f, zero_comp, zero_add, u'_poS, Category.comp_id]

/-- The pushout of a degreewise split monomorphism gives a degreewise split short exact
sequence `A ⟶ B ⊞ B' ⟶ P`. -/
noncomputable def poSplitting (sq : IsPushout f i u' u) (hi : splitMonos i) (n : ℤ) :
    ((poSC sq).map (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) n)).Splitting
    where
  r := (biprod.fst : B ⊞ B' ⟶ B).f n ≫ ret hi n
  s := poS sq hi n
  f_r := po_f_r hi n
  s_g := po_s_g sq hi n
  id := po_id sq hi n

end Gluing

/-- The gluing lemma for chain homotopy equivalences along degreewise split monos. -/
lemma gluing_ch {A B B' P A₁ B₁ B₁' P₁ : Ch} {i : A ⟶ B} {f : A ⟶ B'} {u : B ⟶ P}
    {u' : B' ⟶ P} {i₁ : A₁ ⟶ B₁} {f₁ : A₁ ⟶ B₁'} {v : B₁ ⟶ P₁} {v' : B₁' ⟶ P₁}
    (sq : IsPushout f i u' u) (sq₁ : IsPushout f₁ i₁ v' v) (a : A ⟶ A₁) (b : B ⟶ B₁)
    (c : B' ⟶ B₁') (hb : i ≫ b = a ≫ i₁) (hc : f ≫ c = a ≫ f₁) (hi : splitMonos i)
    (hi₁ : splitMonos i₁) (wa : HomologicalComplex.homotopyEquivalences _ _ a)
    (wb : HomologicalComplex.homotopyEquivalences _ _ b)
    (wc : HomologicalComplex.homotopyEquivalences _ _ c)
    (w : f ≫ c ≫ v' = i ≫ b ≫ v) :
    HomologicalComplex.homotopyEquivalences _ _ (sq.desc (c ≫ v') (b ≫ v) w) := by
  have c₁₂ : a ≫ biprod.lift i₁ (-f₁) = biprod.lift i (-f) ≫ biprod.map b c := by
    apply biprod.hom_ext
    · rw [Category.assoc, Category.assoc, biprod.lift_fst, biprod.map_fst,
        biprod.lift_fst_assoc, hb]
    · rw [Category.assoc, Category.assoc, biprod.lift_snd, biprod.map_snd,
        biprod.lift_snd_assoc, Preadditive.comp_neg, Preadditive.neg_comp, hc]
  have c₂₃ : biprod.desc u u' ≫ sq.desc (c ≫ v') (b ≫ v) w =
      biprod.map b c ≫ biprod.desc v v' := by
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, sq.inr_desc]
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc, sq.inl_desc]
  let φ : poSC sq ⟶ poSC sq₁ :=
    { τ₁ := a
      τ₂ := biprod.map b c
      τ₃ := sq.desc (c ≫ v') (b ≫ v) w
      comm₁₂ := c₁₂
      comm₂₃ := c₂₃.symm }
  have key := CochainComplex.mappingCone.map_descShortComplex _ _ φ
  have h₁ : HomologicalComplex.homotopyEquivalences _ _
      (CochainComplex.mappingCone.map (poSC sq).f (poSC sq₁).f φ.τ₁ φ.τ₂ φ.comm₁₂.symm ≫
        CochainComplex.mappingCone.descShortComplex (poSC sq₁)) :=
    MorphismProperty.comp_mem _ _ _
      (homotopyEquivalences_mappingConeMap _ _ _ _ _ wa (homotopyEquivalences_biprodMap wb wc))
      (homotopyEquivalences_descShortComplex _ (poSplitting sq₁ hi₁))
  rw [key] at h₁
  exact (HomologicalComplex.homotopyEquivalences _ _).of_precomp _ _
    (homotopyEquivalences_descShortComplex _ (poSplitting sq hi)) h₁

/-- Degreewise split monos are stable under cobase change. -/
lemma splitMonos_cobaseChange {A A' B B' : Ch} {f : A ⟶ A'} {g : A ⟶ B} {f' : B ⟶ B'}
    {g' : A' ⟶ B'} (sq : IsPushout g f f' g') (hf : splitMonos f) : splitMonos f' := fun n ↦
  IsSplitMono.mk' ⟨(sq_eval sq n).desc (𝟙 _) (ret hf n ≫ g.f n) (by simp),
    (sq_eval sq n).inl_desc _ _ _⟩

/-- The two ends `i₁, i₂ : X ⟶ IX` of the cylinder are chain homotopic. -/
noncomputable def cylEndsHomotopy (X : Ch) :
    Homotopy (cylI₁App (Arrow.mk (𝟙 X))) (cylI₂App (Arrow.mk (𝟙 X))) :=
  Homotopy.equivSubZero.symm ((Homotopy.ofEq (by
    rw [cylI₁App, cylI₂App, ← Preadditive.sub_comp]
    congr 1
    apply biprod.hom_ext <;> simp [cylMap])).trans (homotopyCofiber.inrCompHomotopy _ hc))

/-- The two ends of a generalized cylinder of the mapping cylinder are chain homotopic
after any map out of it. -/
lemma homotopy_of_isGeneralizedCylinder {X : Ch} {P : Precylinder X}
    (hP : cylinder_prepWitness.toCylinderData.IsGeneralizedCylinder P) :
    ∀ {Y : Ch} (φ : P.I ⟶ Y), Nonempty (Homotopy (P.i₀ ≫ φ) (P.i₁ ≫ φ)) := by
  induction hP with
  | cylinder e h₀ h₁ _ =>
    intro Y φ
    rw [← h₀, ← h₁, Category.assoc, Category.assoc]
    exact ⟨(cylEndsHomotopy X).compRight _⟩
  | cylinderSymm e h₀ h₁ _ =>
    intro Y φ
    rw [← h₀, ← h₁, Category.assoc, Category.assoc]
    exact ⟨((cylEndsHomotopy X).compRight _).symm⟩
  | glue _ _ po h₀ h₁ _ _ ih ih' =>
    intro Y φ
    obtain ⟨H⟩ := ih (_ ≫ φ)
    obtain ⟨H'⟩ := ih' (_ ≫ φ)
    rw [← h₀, ← h₁, Category.assoc, Category.assoc]
    exact ⟨H.trans ((Homotopy.ofEq (by rw [← Category.assoc, po.w, Category.assoc])).trans H')⟩

/-- Homotopy through generalized cylinders of the mapping cylinder gives a chain
homotopy. -/
lemma homotopy_of_homotopic {X Y : Ch} {f₁ f₂ : X ⟶ Y}
    (h : cylinder_prepWitness.toCylinderData.Homotopic f₁ f₂) :
    Nonempty (Homotopy f₁ f₂) := by
  obtain ⟨P, hP, φ, rfl, rfl⟩ := h
  exact homotopy_of_isGeneralizedCylinder hP φ

/-- A chain homotopy gives a homotopy through the mapping cylinder `I X = T(1_X)`. -/
lemma homotopic_of_homotopy {X Y : Ch} {f₁ f₂ : X ⟶ Y} (h : Homotopy f₁ f₂) :
    cylinder_prepWitness.toCylinderData.Homotopic f₁ f₂ :=
  ⟨{ I := cylFunctor.obj (Arrow.mk (𝟙 X))
     i₀ := cylI₁App (Arrow.mk (𝟙 X))
     i₁ := cylI₂App (Arrow.mk (𝟙 X))
     π := cylPApp (Arrow.mk (𝟙 X))
     i₀_π := cylinder_prepWitness.i₁_p (Arrow.mk (𝟙 X))
     i₁_π := cylinder_prepWitness.i₂_p (Arrow.mk (𝟙 X)) },
    CylinderData.IsGeneralizedCylinder.cylinder (Iso.refl _) (by exact Category.comp_id _)
      (by exact Category.comp_id _) (by exact Category.id_comp _),
    homotopyCofiber.desc _ (biprod.desc f₁ f₂) ((Homotopy.ofEq (by
      simp [cylMap, sub_eq_add_neg])).trans
      (Homotopy.equivSubZero h)),
    by simp [cylI₁App], by simp [cylI₂App]⟩

/-- Non-degenerate example: the WH category of cochain complexes of abelian groups (EKMM VI,
proof of Thm. 4.3, citing Weibel; cf. Prop. 3.1): degreewise split monomorphisms as
w-cofibrations, chain homotopy equivalences as weak equivalences, and the mapping cylinder
`cylinder_prepWitness`; the weak equivalences are exactly the homotopy equivalences for
homotopy through generalized cylinders.
Catalogue: ht-def-waldhausen-homotopy-category-wh-category. -/
theorem isWH_prepWitness :
    IsWaldhausenHomotopyCategory cylinder_prepWitness where
  isMultiplicative :=
    { id_mem := fun X n ↦ by rw [id_f]; infer_instance
      comp_mem := fun f g hf hg n ↦ by
        have := hf n
        have := hg n
        rw [comp_f]
        infer_instance }
  isomorphisms_le X Y f hf n := by
    have : IsIso f := hf
    exact IsSplitMono.mk' ⟨(inv f).f n, by rw [← comp_f, IsIso.hom_inv_id, id_f]⟩
  cofibrations_from_zero A n := IsSplitMono.mk' ⟨0,
    (Functor.map_isZero (HomologicalComplex.eval _ _ n) (isZero_zero Ch)).eq_of_src _ _⟩
  hasPushout _ _ _ := inferInstance
  isStableUnderCobaseChange := ⟨fun sq hf ↦ splitMonos_cobaseChange sq hf⟩
  isMultiplicative_weakEquivalences :=
    inferInstanceAs (HomologicalComplex.homotopyEquivalences _ _).IsMultiplicative
  isomorphisms_le_weakEquivalences X Y f hf := by
    have : IsIso f := hf
    exact HomologicalComplex.homotopyEquivalences.of_isIso f
  gluing sq sq₁ a b c hb hc hi hi₁ wa wb wc :=
    gluing_ch sq sq₁ a b c hb hc hi hi₁ wa wb wc _
  twoOutOfThree :=
    inferInstanceAs (HomologicalComplex.homotopyEquivalences _ _).HasTwoOutOfThreeProperty
  cylinderAxiom := cylinder_prepWitness_cylinderAxiom
  weakEquivalences_eq := by
    ext X Y f
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.inv, homotopic_of_homotopy e.homotopyHomInvId,
        homotopic_of_homotopy e.homotopyInvHomId⟩
    · rintro ⟨g, h₁, h₂⟩
      exact ⟨{ hom := f
               inv := g
               homotopyHomInvId := (homotopy_of_homotopic h₁).some
               homotopyInvHomId := (homotopy_of_homotopic h₂).some }, rfl⟩

end HomotopicalAlgebra.ChCyl


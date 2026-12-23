import Canon.CategoryTheory.Monoidal.Fusion.Examples.GroupoidGraded

universe u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Groupoid

variable {k : Type u} [Field k] {G : Type} [Groupoid.{0} G]

/-- Off the identity arrows the counit of the unit object is zero (there `𝟙_a = 0`).
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convolutionUnitCounit_eq_zero (a : Arrows G)
    (ha : a ∉ Set.range fun x : G => (⟨x, x, 𝟙 x⟩ : Arrows G)) :
    convolutionUnitCounit (k := k) a = 0 := by
  rw [convolutionUnitCounit, dif_neg ha]

/-- In the degree of an identity arrow the counit is the identification `𝟙_{id_x} = k`.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convolutionUnitCounit_id (x : G) :
    convolutionUnitCounit (k := k) ⟨x, x, 𝟙 x⟩ = (convolutionUnitIso ⟨x, x, 𝟙 x⟩ ⟨x, rfl⟩).hom := by
  rw [convolutionUnitCounit, dif_pos ⟨x, rfl⟩]

/-- The unit object vanishes on arrows between distinct objects.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convolutionUnit_isZero_of_ne {x y : G} (hxy : x ≠ y) (f : x ⟶ y) :
    IsZero (convolutionUnit (k := k) ⟨x, y, f⟩) := by
  rw [convolutionUnit, if_neg (by rintro ⟨w, hw⟩; exact hxy (by cases hw; rfl))]
  exact initialIsInitial.isZero

/-- Between distinct objects the counit is zero because its source `𝟙_f` is zero.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convolutionUnitCounit_eq_zero_of_ne {x y : G} (hxy : x ≠ y) (f : x ⟶ y) :
    convolutionUnitCounit (k := k) ⟨x, y, f⟩ = 0 :=
  (convolutionUnit_isZero_of_ne hxy f).eq_of_src _ _

/-- In the degree of an identity arrow the counit is an isomorphism.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convolutionUnitCounit_id_isIso (x : G) :
    IsIso (convolutionUnitCounit (k := k) ⟨x, x, 𝟙 x⟩) := by
  rw [convolutionUnitCounit_id]
  infer_instance

/-- Through `convolutionUnitIso`, the unit object is a line in the degree of each identity arrow.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem finrank_convolutionUnit_id (x : G) :
    Module.finrank k ((convolutionUnit : GradedVec k G) ⟨x, x, 𝟙 x⟩) = 1 :=
  (FGModuleCat.isoToLinearEquiv (convolutionUnitIso ⟨x, x, 𝟙 x⟩ ⟨x, rfl⟩)).finrank_eq.trans
    (Module.finrank_self k)

/-- `convolutionUnitIso` is not the zero map: the unit is nonzero in identity degrees.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convolutionUnitIso_hom_ne_zero (x : G) :
    (convolutionUnitIso (k := k) ⟨x, x, 𝟙 x⟩ ⟨x, rfl⟩).hom ≠ 0 := fun h => by
  have h1 := (convolutionUnitIso (k := k) ⟨x, x, 𝟙 x⟩ ⟨x, rfl⟩).inv_hom_id
  rw [h, comp_zero] at h1
  exact one_ne_zero (α := k) (congrArg (fun g => g.hom.hom (1 : k)) h1).symm

/-- The summand of `(V ⊛ W)_{h ≫ g}` indexed by `(h, g)` is `V_g ⊗ W_h`: the factor of `V`
carries the later arrow (classical order `g ∘ h = h ≫ g`).
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convSummand_order (V W : GradedVec k G) {x y z : G} (g : y ⟶ z) (h : x ⟶ y) :
    convSummand V W (h ≫ g) ⟨⟨y, h, g⟩, rfl⟩ = V ⟨y, z, g⟩ ⊗ W ⟨x, y, h⟩ :=
  rfl

/-- A summand `𝟙_g ⊗ W_h` of `𝟙 ⊛ W` whose left arrow `g` joins distinct objects is zero.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convSummand_convolutionUnit_isZero (W : GradedVec k G) {x y z : G} (hyz : y ≠ z)
    (g : y ⟶ z) (h : x ⟶ y) :
    IsZero (convSummand convolutionUnit W (h ≫ g) ⟨⟨y, h, g⟩, rfl⟩) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  change 𝟙 (convolutionUnit ⟨y, z, g⟩ ⊗ W ⟨x, y, h⟩) = 0
  rw [← id_whiskerRight, (convolutionUnit_isZero_of_ne hyz g).eq_of_src (𝟙 _) 0,
    MonoidalPreadditive.zero_whiskerRight]

section Finite

variable [Finite G] [∀ x y : G, Finite (x ⟶ y)]

/-- On the carrier `GradedVec`, the `convolution` in degree `f` is the
coproduct of the family `convSummand`.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convSummand_agree (V W : GradedVec k G) {x z : G} (f : x ⟶ z) :
    convolution V W ⟨x, z, f⟩ = ∐ convSummand V W f :=
  rfl

/-- Each summand inclusion into the convolution is a (split) monomorphism.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem ιConv_mono (V W : GradedVec k G) {x y z : G} (g : y ⟶ z) (h : x ⟶ y) (f : x ⟶ z)
    (hf : h ≫ g = f) : Mono (ιConv V W g h f hf) := by
  classical
  exact IsSplitMono.mono _ (hf := IsSplitMono.mk'
    { retraction := Sigma.desc (f := convSummand V W f) (Pi.single ⟨⟨y, (h, g)⟩, hf⟩ (𝟙 _))
      id := (Sigma.ι_desc _ _).trans (Pi.single_eq_same _ _) })

/-- Maps out of `(V ⊛ W)_f` are determined on the summands `V_g ⊗ W_h`, `h ≫ g = f`.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convolution_hom_ext (V W : GradedVec k G) {x z : G} (f : x ⟶ z) {T : FGModuleCat.{u} k}
    (a b : convolution V W ⟨x, z, f⟩ ⟶ T)
    (H : ∀ (y : G) (g : y ⟶ z) (h : x ⟶ y) (hf : h ≫ g = f),
      ιConv V W g h f hf ≫ a = ιConv V W g h f hf ≫ b) : a = b :=
  Sigma.hom_ext _ _ fun ⟨⟨y, h, g⟩, hf⟩ => H y g h hf

/-- Distinct summand inclusions are orthogonal: the retraction onto one kills the others.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem ιConv_desc_single_of_ne (V W : GradedVec k G) {x y y' z : G} (g : y ⟶ z) (h : x ⟶ y)
    (g' : y' ⟶ z) (h' : x ⟶ y') (f : x ⟶ z) (hf : h ≫ g = f) (hf' : h' ≫ g' = f)
    (hne : (⟨⟨y, (h, g)⟩, hf⟩ : {p : Σ y : G, (x ⟶ y) × (y ⟶ z) // p.2.1 ≫ p.2.2 = f}) ≠
      ⟨⟨y', (h', g')⟩, hf'⟩) [DecidableEq {p : Σ y : G, (x ⟶ y) × (y ⟶ z) // p.2.1 ≫ p.2.2 = f}] :
    ιConv V W g h f hf ≫ Sigma.desc (f := convSummand V W f) (Pi.single
      (M := fun p => convSummand V W f p ⟶ V ⟨y', z, g'⟩ ⊗ W ⟨x, y', h'⟩)
      ⟨⟨y', (h', g')⟩, hf'⟩ (𝟙 _)) = 0 :=
  (Sigma.ι_desc _ _).trans (Pi.single_eq_of_ne hne _)

/-- The trivial group as a one-object groupoid.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
abbrev TrivialGpd := SingleObj PUnit.{1}

/-- For the trivial group the only composable pair over `𝟙` is `(𝟙, 𝟙)`, so its inclusion `ιConv`
into `(𝟙 ⊛ 𝟙)_1` is an isomorphism, and with `convolutionUnitIso` this gives `(𝟙 ⊛ 𝟙)_1 ≅ k`.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convolution_unit_unit_trivial :
    Nonempty (convolution (convolutionUnit (k := k) (G := TrivialGpd)) convolutionUnit
      ⟨SingleObj.star _, SingleObj.star _, 𝟙 _⟩ ≅ 𝟙_ (FGModuleCat.{u} k)) := by
  let p0 : {p : Σ y : TrivialGpd, (SingleObj.star _ ⟶ y) × (y ⟶ SingleObj.star _) //
      p.2.1 ≫ p.2.2 = 𝟙 _} := ⟨⟨SingleObj.star _, 𝟙 _, 𝟙 _⟩, Category.comp_id _⟩
  let : Unique {p : Σ y : TrivialGpd, (SingleObj.star _ ⟶ y) × (y ⟶ SingleObj.star _) //
      p.2.1 ≫ p.2.2 = 𝟙 _} := ⟨⟨p0⟩, fun _ => Subtype.ext rfl⟩
  have : IsIso (ιConv (convolutionUnit (k := k) (G := TrivialGpd)) convolutionUnit
      (𝟙 (SingleObj.star _)) (𝟙 _) (𝟙 _) (Category.comp_id _)) :=
    (coproductUniqueIso (convSummand convolutionUnit convolutionUnit _)).isIso_inv
  exact ⟨(asIso (ιConv _ _ (𝟙 (SingleObj.star _)) (𝟙 _) (𝟙 _) (Category.comp_id _))).symm ≪≫
    tensorIso (convolutionUnitIso _ ⟨_, rfl⟩) (convolutionUnitIso _ ⟨_, rfl⟩) ≪≫ λ_ _⟩

/-- Agreement: on the hub carrier `GradedVec`, the associator of the monoidal structure is the
module's `convolutionAssociator`.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem convolutionAssociator_agree (V W X : GradedVec k G) :
    α_ V W X = convolutionAssociator V W X :=
  rfl

/-- The tensor product and unit of the monoidal structure are `convolution` and
`convolutionUnit`.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem tensorObj_tensorUnit_eq (V W : GradedVec k G) :
    V ⊗ W = convolution V W ∧ 𝟙_ (GradedVec k G) = convolutionUnit :=
  ⟨rfl, rfl⟩

/-- On the identity summand `𝟙_{id_z} ⊗ X_f` the left unitor is `𝟙_{id_z} = k` followed by the
left unitor of `FGModuleCat`.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem ιConv_leftUnitor_hom_id (X : GradedVec k G) {x z : G} (f : x ⟶ z) :
    ιConv convolutionUnit X (𝟙 z) f f (Category.comp_id f) ≫ (λ_ X).hom ⟨x, z, f⟩ =
      (convolutionUnitIso ⟨z, z, 𝟙 z⟩ ⟨z, rfl⟩).hom ▷ X ⟨x, z, f⟩ ≫ (λ_ _).hom :=
  (ιConv_leftUnitorHomApp X (𝟙 z) f f _).trans (leftUnitorSummand_id X f _)

/-- On the identity summand `X_f ⊗ 𝟙_{id_x}` the right unitor is `𝟙_{id_x} = k` followed by the
right unitor of `FGModuleCat`.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem ιConv_rightUnitor_hom_id (X : GradedVec k G) {x z : G} (f : x ⟶ z) :
    ιConv X convolutionUnit f (𝟙 x) f (Category.id_comp f) ≫ (ρ_ X).hom ⟨x, z, f⟩ =
      X ⟨x, z, f⟩ ◁ (convolutionUnitIso ⟨x, x, 𝟙 x⟩ ⟨x, rfl⟩).hom ≫ (ρ_ _).hom :=
  (ιConv_rightUnitorHomApp X f (𝟙 x) f _).trans (rightUnitorSummand_id X f _)

/-- The left unitor kills the summands `𝟙_g ⊗ X_h` whose arrow `g` joins distinct objects.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem ιConv_leftUnitor_hom_of_ne (X : GradedVec k G) {x y z : G} (hyz : y ≠ z) (g : y ⟶ z)
    (h : x ⟶ y) : ιConv convolutionUnit X g h (h ≫ g) rfl ≫ (λ_ X).hom ⟨x, z, h ≫ g⟩ = 0 :=
  (convSummand_convolutionUnit_isZero X hyz g h).eq_of_src _ _

/-- The associator is an isomorphism whose inverse undoes it on every triple summand.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem ιConv₃_associator_hom_inv (V W X : GradedVec k G) {x w y z : G} (a : y ⟶ z) (b : w ⟶ y)
    (c : x ⟶ w) :
    ιConv₃ V W X a b c (b ≫ a) rfl (c ≫ b ≫ a) rfl ≫ (α_ V W X).hom ⟨x, z, c ≫ b ≫ a⟩ ≫
        (α_ V W X).inv ⟨x, z, c ≫ b ≫ a⟩ = ιConv₃ V W X a b c (b ≫ a) rfl (c ≫ b ≫ a) rfl := by
  rw [← GradedObject.categoryOfGradedObjects_comp, Iso.hom_inv_id,
    GradedObject.categoryOfGradedObjects_id]
  exact Category.comp_id _

/-- Degenerate case: the unit of the groupoid category is zero exactly when the groupoid is empty,
so the empty groupoid gives the zero monoidal category and no other does.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem isZero_tensorUnit_iff_isEmpty : IsZero (𝟙_ (GradedVec k G)) ↔ IsEmpty G := by
  constructor
  · intro h
    refine ⟨fun x => convolutionUnitIso_hom_ne_zero (k := k) x ?_⟩
    have h0 : 𝟙 ((convolutionUnit : GradedVec k G) ⟨x, x, 𝟙 x⟩) = 0 :=
      congrFun ((IsZero.iff_id_eq_zero _).1 h) ⟨x, x, 𝟙 x⟩
    exact ((IsZero.iff_id_eq_zero _).2 h0).eq_of_src _ _
  · intro _
    exact (IsZero.iff_id_eq_zero _).2 (GradedObject.hom_ext _ _ fun a => isEmptyElim a.1)

/-- For the empty groupoid every object, in particular every tensor product, is zero.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem isZero_tensorObj_of_isEmpty [IsEmpty G] (V W : GradedVec k G) : IsZero (V ⊗ W) :=
  (IsZero.iff_id_eq_zero _).2 (GradedObject.hom_ext _ _ fun a => isEmptyElim a.1)

/-- The associator on the triple summand `(V_a ⊗ W_b) ⊗ X_c` of `((V ⊛ W) ⊛ X)_{c ≫ b ≫ a}` is the
associator of `FGModuleCat` onto the summand `V_a ⊗ (W_b ⊗ X_c)` of `(V ⊛ (W ⊛ X))_{c ≫ b ≫ a}`.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem ιConv₃_associator_hom_eq (V W X : GradedVec k G) {x w y z : G} (a : y ⟶ z) (b : w ⟶ y)
    (c : x ⟶ w) :
    ιConv₃ V W X a b c (b ≫ a) rfl (c ≫ b ≫ a) rfl ≫ (α_ V W X).hom ⟨x, z, c ≫ b ≫ a⟩ =
      (α_ _ _ _).hom ≫ ιConv₃' V W X a b c (c ≫ b) rfl (c ≫ b ≫ a) (Category.assoc _ _ _) :=
  ιConv₃_associatorHomApp V W X a b c _ rfl _ rfl _ rfl _

/-- Fusion rule, non-composable case: `δ_g ⊗ δ_h = 0` when the target of `h` is not the source
of `g`.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem isZero_simple_tensor_simple {x y y' z : G} (g : y ⟶ z) (h : x ⟶ y') (hy : y' ≠ y) :
    IsZero (simple k ⟨y, z, g⟩ ⊗ simple k ⟨x, y', h⟩) := by
  classical
  refine (IsZero.iff_id_eq_zero _).2 (GradedObject.hom_ext _ _ fun ⟨x₀, z₀, f⟩ => ?_)
  refine convolution_ext fun w g' h' hf => IsZero.eq_of_src ?_ _ _
  by_cases h1 : (⟨w, z₀, g'⟩ : Arrows G) = ⟨y, z, g⟩
  · have h2 : (⟨x₀, w, h'⟩ : Arrows G) ≠ ⟨x, y', h⟩ := fun h2 =>
      hy ((congrArg (fun a : Arrows G => a.2.1) h2).symm.trans (congrArg Sigma.fst h1))
    exact isZero_tensor_of_right _ (GradedObject.isInitialSingleObjApply _ _ _ h2).isZero
  · exact isZero_tensor_of_left (GradedObject.isInitialSingleObjApply _ _ _ h1).isZero _

/-- Fusion rule, composable case: `δ_g ⊗ δ_h ≅ δ_{h ≫ g}` (`δ_a ⊗ δ_b = δ_{a∘b}`).
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem simple_tensor_simple {x y z : G} (g : y ⟶ z) (h : x ⟶ y) :
    Nonempty (simple k ⟨y, z, g⟩ ⊗ simple k ⟨x, y, h⟩ ≅ simple k ⟨x, z, h ≫ g⟩) := by
  classical
  have hz : ∀ {x₀ w z₀ : G} (g' : w ⟶ z₀) (h' : x₀ ⟶ w),
      ¬ ((⟨w, z₀, g'⟩ : Arrows G) = ⟨y, z, g⟩ ∧ (⟨x₀, w, h'⟩ : Arrows G) = ⟨x, y, h⟩) →
      IsZero (simple k ⟨y, z, g⟩ ⟨w, z₀, g'⟩ ⊗ simple k ⟨x, y, h⟩ ⟨x₀, w, h'⟩) := by
    intro x₀ w z₀ g' h' hn
    by_cases h1 : (⟨w, z₀, g'⟩ : Arrows G) = ⟨y, z, g⟩
    · exact isZero_tensor_of_right _
        (GradedObject.isInitialSingleObjApply _ _ _ fun h2 => hn ⟨h1, h2⟩).isZero
    · exact isZero_tensor_of_left (GradedObject.isInitialSingleObjApply _ _ _ h1).isZero _
  refine ⟨GradedObject.isoMk _ _ fun ⟨x₀, z₀, f⟩ => ?_⟩
  by_cases hc : (⟨x, z, h ≫ g⟩ : Arrows G) = ⟨x₀, z₀, f⟩
  · obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 hc
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hc)
    obtain rfl := eq_of_heq hc
    haveI := ιConv_mono (simple k ⟨y, z, g⟩) (simple k ⟨x, y, h⟩) g h (h ≫ g) rfl
    haveI : Epi (ιConv (simple k ⟨y, z, g⟩) (simple k ⟨x, y, h⟩) g h (h ≫ g) rfl) :=
      ⟨fun {T} a b hab => convolution_ext fun w g' h' hf => by
        by_cases hw : (⟨w, z, g'⟩ : Arrows G) = ⟨y, z, g⟩ ∧ (⟨x, w, h'⟩ : Arrows G) = ⟨x, y, h⟩
        · obtain ⟨h1, -⟩ := hw
          obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
          obtain ⟨-, h1⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h1)
          obtain rfl := eq_of_heq h1
          obtain rfl : h' = h := (cancel_mono g').1 hf
          exact hab
        · exact (hz g' h' hw).eq_of_src _ _⟩
    haveI := isIso_of_mono_of_epi (ιConv (simple k ⟨y, z, g⟩) (simple k ⟨x, y, h⟩) g h (h ≫ g) rfl)
    exact (asIso (ιConv (simple k ⟨y, z, g⟩) (simple k ⟨x, y, h⟩) g h (h ≫ g) rfl)).symm ≪≫
      tensorIso (GradedObject.singleObjApplyIso _ _) (GradedObject.singleObjApplyIso _ _) ≪≫
      λ_ _ ≪≫ (GradedObject.singleObjApplyIso _ _).symm
  · refine IsZero.iso ?_ (GradedObject.isInitialSingleObjApply _ _ _ fun e => hc e.symm).isZero
    refine (IsZero.iff_id_eq_zero _).2 (convolution_ext fun w g' h' hf =>
      (hz g' h' fun ⟨h1, h2⟩ => hc ?_).eq_of_src _ _)
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h1)
    obtain rfl := eq_of_heq h1
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h2
    obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
    obtain rfl := eq_of_heq h2
    rw [hf]

/-- The unit of the groupoid category is simple exactly when the groupoid has one object.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem simple_tensorUnit_iff : Simple (𝟙_ (GradedVec k G)) ↔ Nonempty (Unique G) := by
  classical
  constructor
  · intro hs
    obtain ⟨x⟩ : Nonempty G := not_isEmpty_iff.1 fun h =>
      Simple.not_isZero _ ((isZero_tensorUnit_iff_isEmpty (k := k)).2 h)
    refine ⟨@uniqueOfSubsingleton _ ⟨fun a b => ?_⟩ x⟩
    by_contra hab
    let φ : simple k ⟨a, a, 𝟙 a⟩ ⟶ 𝟙_ (GradedVec k G) :=
      singleDesc (T := convolutionUnit) (convolutionUnitIso ⟨a, a, 𝟙 a⟩ ⟨a, rfl⟩).inv
    have hφ : φ ≠ 0 := fun h0 => by
      have h1 := congrFun h0 ⟨a, a, 𝟙 a⟩
      simp only [φ, singleDesc_self, GradedObject.zero_apply] at h1
      refine not_isZero_unit (k := k) ((IsZero.iff_id_eq_zero _).2 ?_)
      have e1 : (GradedObject.singleObjApplyIso (⟨a, a, 𝟙 a⟩ : Arrows G)
          (𝟙_ (FGModuleCat.{u} k))).inv ≫ ((GradedObject.singleObjApplyIso _ _).hom ≫
            (convolutionUnitIso (k := k) ⟨a, a, 𝟙 a⟩ ⟨a, rfl⟩).inv) ≫
          (convolutionUnitIso (k := k) ⟨a, a, 𝟙 a⟩ ⟨a, rfl⟩).hom = 𝟙 _ := by
        simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
      rw [← e1, h1, zero_comp, comp_zero]
    haveI := mono_of_nonzero_from_simple hφ
    haveI := isIso_of_mono_of_nonzero hφ
    have hb : ¬ IsZero ((convolutionUnit : GradedVec k G) ⟨b, b, 𝟙 b⟩) := fun h =>
      not_isZero_unit (k := k) (h.of_iso (convolutionUnitIso ⟨b, b, 𝟙 b⟩ ⟨b, rfl⟩).symm)
    have hzero : IsZero ((simple k ⟨a, a, 𝟙 a⟩) ⟨b, b, 𝟙 b⟩) :=
      (GradedObject.isInitialSingleObjApply _ _ _ fun e => hab (congrArg Sigma.fst e).symm).isZero
    exact hb (hzero.of_iso ((GradedObject.eval (⟨b, b, 𝟙 b⟩ : Arrows G)).mapIso (asIso φ)).symm)
  · intro hu
    have hsub : ∀ a b : G, a = b := fun a b => by
      obtain ⟨hu⟩ := hu
      exact Subsingleton.elim a b
    let o : G := Classical.choice (hu.map fun u => u.default)
    have e : 𝟙_ (GradedVec k G) ≅ simple k ⟨o, o, 𝟙 o⟩ := GradedObject.isoMk _ _ fun ⟨a, b, f⟩ => by
      by_cases hc : (⟨a, b, f⟩ : Arrows G) ∈ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G)
      · have hc' : (⟨a, b, f⟩ : Arrows G) = ⟨o, o, 𝟙 o⟩ := by
          obtain ⟨t, ht⟩ := hc
          rw [← ht, hsub t o]
        exact convolutionUnitIso _ hc ≪≫
          (GradedObject.singleObjApplyIsoOfEq _ (𝟙_ (FGModuleCat.{u} k)) _ hc').symm
      · refine IsZero.iso (isZero_convolutionUnit f hc)
          (GradedObject.isInitialSingleObjApply _ _ _ fun h => hc ?_).isZero
        rw [h]
        exact ⟨o, rfl⟩
    exact Simple.of_iso e

/-- The dual of an isomorphism of finite-dimensional spaces.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
noncomputable def rightDualIsoOfIso {A B : FGModuleCat.{u} k} (i : A ≅ B) : Aᘁ ≅ Bᘁ :=
  letI : ExactPairing A Bᘁ := exactPairingCongrLeft i
  rightDualIso (X := A) inferInstance this

/-- The dual of a zero space is zero.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem isZero_rightDual {A : FGModuleCat.{u} k} (h : IsZero A) : IsZero Aᘁ := by
  have e := ExactPairing.coevaluation_evaluation A Aᘁ
  rw [(isZero_tensor_of_left h _).eq_of_tgt (η_ A Aᘁ) 0, MonoidalPreadditive.whiskerLeft_zero,
    zero_comp] at e
  refine (IsZero.iff_id_eq_zero _).2 ?_
  calc 𝟙 Aᘁ = (ρ_ _).inv ≫ ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (λ_ _).hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc]
    _ = 0 := by rw [← e, zero_comp, comp_zero]

/-- Duals on a simple: the dual of `δ_g` is `δ_{g⁻¹}` (in each degree `(X*)_f = (X_{f⁻¹})ᘁ`).
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem rightDual_simple {y z : G} (g : y ⟶ z) :
    Nonempty ((simple k ⟨y, z, g⟩)ᘁ ≅ simple k ⟨z, y, CategoryTheory.inv g⟩) := by
  classical
  refine ⟨GradedObject.isoMk _ _ fun ⟨a, b, f⟩ => ?_⟩
  change (simple k ⟨y, z, g⟩ ⟨b, a, CategoryTheory.inv f⟩)ᘁ ≅ _
  by_cases hc : (⟨b, a, CategoryTheory.inv f⟩ : Arrows G) = ⟨y, z, g⟩
  · have hc' : (⟨a, b, f⟩ : Arrows G) = ⟨z, y, CategoryTheory.inv g⟩ := by
      obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 hc
      obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hc)
      obtain rfl := eq_of_heq hc
      rw [IsIso.inv_inv]
    exact rightDualIsoOfIso (GradedObject.singleObjApplyIsoOfEq _ _ _ hc) ≪≫
      rightDualIso (X := 𝟙_ (FGModuleCat.{u} k)) inferInstance inferInstance ≪≫
      (GradedObject.singleObjApplyIsoOfEq _ _ _ hc').symm
  · refine IsZero.iso (isZero_rightDual (GradedObject.isInitialSingleObjApply _ _ _ hc).isZero)
      (GradedObject.isInitialSingleObjApply _ _ _ fun h => hc ?_).isZero
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
    obtain rfl := eq_of_heq h
    rw [IsIso.inv_inv]

end Finite

section OneObject

variable (H : Type) [Group H] [Finite H]

/-- One-object groupoid, fusion rule: on `SingleObj H` the simples multiply as in
`Vec_H`, `δ_a ⊗ δ_b ≅ δ_{a * b}` (the composite `b ≫ a` of `SingleObj H` is `a * b`).
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of multi-fusion categories,
item 2.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem singleObj_simple_tensor_simple (a b : H) :
    Nonempty (simple k (⟨SingleObj.star H, SingleObj.star H, a⟩ : Arrows (SingleObj H)) ⊗
      simple k ⟨SingleObj.star H, SingleObj.star H, b⟩ ≅
        simple k ⟨SingleObj.star H, SingleObj.star H, a * b⟩) :=
  simple_tensor_simple (k := k) (G := SingleObj H) a b

/-- For a groupoid with at most one object `o`, the unit is `δ_{𝟙 o}`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of multi-fusion categories,
item 2.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem tensorUnit_iso_simple_of_forall_eq {G : Type} [Groupoid.{0} G] [Finite G]
    [∀ x y : G, Finite (x ⟶ y)] (hG : ∀ a b : G, a = b) (o : G) :
    Nonempty (𝟙_ (GradedVec k G) ≅ simple k ⟨o, o, 𝟙 o⟩) := by
  classical
  refine ⟨GradedObject.isoMk _ _ fun ⟨a, b, f⟩ => ?_⟩
  by_cases hc : (⟨a, b, f⟩ : Arrows G) ∈ Set.range fun t : G => (⟨t, t, 𝟙 t⟩ : Arrows G)
  · have hc' : (⟨a, b, f⟩ : Arrows G) = ⟨o, o, 𝟙 o⟩ := by
      obtain ⟨t, ht⟩ := hc
      rw [← ht, hG t o]
    exact convolutionUnitIso _ hc ≪≫
      (GradedObject.singleObjApplyIsoOfEq _ (𝟙_ (FGModuleCat.{u} k)) _ hc').symm
  · refine IsZero.iso (isZero_convolutionUnit f hc)
      (GradedObject.isInitialSingleObjApply _ _ _ fun h => hc ?_).isZero
    rw [h]
    exact ⟨o, rfl⟩

/-- Example (one-object groupoid), unit: on `SingleObj H` the unit is `δ_1`, the line `k` in the
degree of `1 = 𝟙 ⋆`.
See more: Etingof–Nikshych–Ostrik, On fusion categories, §2, Examples of multi-fusion categories,
item 2.
Catalogue: qt-con-multi-fusion-category-of-a-finite-groupoid. -/
theorem singleObj_tensorUnit_iso_simple_one :
    Nonempty (𝟙_ (GradedVec k (SingleObj H)) ≅
      simple k (⟨SingleObj.star H, SingleObj.star H, 1⟩ : Arrows (SingleObj H))) :=
  tensorUnit_iso_simple_of_forall_eq (k := k) (fun _ _ => rfl) (SingleObj.star H)

end OneObject

end CategoryTheory.Groupoid

import Canon.AlgebraicTopology.TQFT.Extended.Family.Sum
import Canon.Lemmas.CobordismGeneral.Localisation.Components
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PrLDuality.FamilySimplices
import Canon.Lemmas.InfinityCat.SegalOfLocalization
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.FurtherNotions.MathlibLinks.InfinityCatEquivalence
import Mathlib.Analysis.Convex.Contractible

universe u

namespace SSet.FamilySumSanity

open CategoryTheory Simplicial MonoidalClosed CartesianMonoidalCategory

/-- The hom-categories of the homotopy 2-category `QCat`.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
local instance homCategoryQCatSumSanity (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C : QCat.{u}}

/-- The singular simplicial set of the one-point space.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
noncomputable abbrev singPoint : SSet.{u} := TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})

open MonoidalCategory in
/-- Evaluating a curried map at a vertex `v`.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
theorem curry_comp_evAt {K Y Z : SSet.{u}} (g : K ⊗ Y ⟶ Z) (v : K _⦋0⦌) :
    curry g ≫ lift (const v) (𝟙 _) ≫ (ihom.ev K).app Z = lift (const v) (𝟙 Y) ≫ g := by
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, ← Category.id_comp (curry g),
    ← lift_whiskerLeft, Category.assoc, whiskerLeft_curry_ihom_ev_app]

/-- Evaluating the constant local system returns its value, `δ ≫ ev_x = 𝟙`.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
theorem const_comp_eval (X : SSet.{u}) (C : QCat.{u}) (x : X _⦋0⦌) :
    constLocalSystem X C ≫ localSystemEval X C x = 𝟙 C := by
  apply ObjectProperty.hom_ext
  change curry (snd X C.obj) ≫ lift (const x) (𝟙 _) ≫ (ihom.ev X).app C.obj = 𝟙 _
  rw [curry_comp_evAt, lift_snd]

/-- On the one-point space, evaluation at the vertex is a left inverse of `δ`.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
theorem eval_comp_const_singPoint (C : QCat.{u}) (v : singPoint.{u} _⦋0⦌) :
    localSystemEval singPoint C v ≫ constLocalSystem singPoint C = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  change (lift (const v) (𝟙 _) ≫ (ihom.ev singPoint).app C.obj) ≫ curry (snd singPoint C.obj) =
    𝟙 _
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
  erw [whiskerLeft_snd]
  rw [comp_lift_assoc, comp_const, Category.comp_id]
  conv_rhs => rw [← Category.id_comp ((ihom.ev singPoint).app C.obj)]
  congr 1

/-- In a strict bicategory, mutually inverse 1-cells are adjoint.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
def adjunctionOfEq {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (h₁ : f ≫ g = 𝟙 a) (h₂ : g ≫ f = 𝟙 b) : Bicategory.Adjunction f g where
  unit := eqToHom h₁.symm
  counit := eqToHom h₂
  left_triangle := by
    simp [Bicategory.leftZigzag, bicategoricalComp, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso]
  right_triangle := by
    simp [Bicategory.rightZigzag, bicategoricalComp, Bicategory.Strict.leftUnitor_eqToIso,
      Bicategory.Strict.rightUnitor_eqToIso, Bicategory.Strict.associator_eqToIso]

/-- `C_*(pt; -)` and `C^*(pt; -)` on the one-point space: both are evaluation at the vertex.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
noncomputable def pointHomology (C : QCat.{u}) (v : singPoint.{u} _⦋0⦌) :
    LocalSystemHomology singPoint C where
  homology := localSystemEval singPoint C v
  cohomology := localSystemEval singPoint C v
  homologyAdj := adjunctionOfEq (eval_comp_const_singPoint C v) (const_comp_eval _ C v)
  cohomologyAdj := adjunctionOfEq (const_comp_eval _ C v) (eval_comp_const_singPoint C v)

/-- The one-point family `(pt, χ)` for a local system `χ` on the point.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
def pointFamily (χ : singPoint.{u} ⟶ C.obj) : Family C := ⟨TopCat.of PUnit.{u + 1}, χ⟩

/-- The object `χ` of `C^X`, evaluated at a point `x`, is the constant functor at `χ(x)`.
See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
theorem localSystemObj_comp_eval (A : Family C) (x : (TopCat.toSSet.obj A.space) _⦋0⦌) :
    (A.localSystemObj ≫ localSystemEval _ C x).hom = const (A.localSystem.app _ x) := by
  change curry (fst _ _ ≫ A.localSystem) ≫ lift (const x) (𝟙 _) ≫ (ihom.ev _).app C.obj = _
  rw [curry_comp_evAt, lift_fst_assoc, const_comp]

/-- On the one-point family `(pt, χ)`, with `C_*(pt; -)` the evaluation at the vertex, the
finite path integral is the value `χ(pt)`.
See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
theorem sumObj_pointFamily (χ : singPoint.{u} ⟶ C.obj) (v : singPoint.{u} _⦋0⦌) :
    ((pointFamily χ).sumObj (pointHomology C v)).hom = const (χ.app _ v) :=
  localSystemObj_comp_eval (pointFamily χ) v

/-- On the one-point family `(pt, χ)`, for every choice `H` of `C_*(pt; -)`, the finite path
integral is isomorphic to the functor constant at `χ(pt)` (uniqueness of the left adjoint).
See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
theorem sumObj_pointFamily_iso (χ : singPoint.{u} ⟶ C.obj) (v : singPoint.{u} _⦋0⦌)
    (H : LocalSystemHomology singPoint C) :
    ∃ F : QCat.discretePoint.{u} ⟶ C,
      F.hom = const (χ.app _ v) ∧ Nonempty ((pointFamily χ).sumObj H ≅ F) := by
  let H' := pointHomology C v
  refine ⟨(pointFamily χ).sumObj H', sumObj_pointFamily χ v, ⟨?_⟩⟩
  exact Bicategory.whiskerLeftIso (pointFamily χ).localSystemObj
    (Iso.mk ((Bicategory.conjugateEquiv H'.homologyAdj H.homologyAdj).symm (𝟙 _))
      ((Bicategory.conjugateEquiv H.homologyAdj H'.homologyAdj).symm (𝟙 _))
      (Bicategory.conjugateEquiv_symm_comm _ _ (Category.comp_id _))
      (Bicategory.conjugateEquiv_symm_comm _ _ (Category.comp_id _)))

section Targets

/-! ### Targets, equivalences and 1-morphisms up to homotopy -/

open MonoidalCategory InfinityCat

/-- A path of functors between `f` and `g`, written as a homotopy of maps from a space `P` with a
point, is a homotopy between them. -/
theorem ι_comp_uncurry {X Y P : SSet.{u}} (p : P _⦋0⦌) {f g : X ⟶ Y}
    {H : P ⊗ Δ[1] ⟶ (ihom X).obj Y} (h₀ : ι₀ ≫ H = curry (fst X P ≫ f))
    (h₁ : ι₁ ≫ H = curry (fst X P ≫ g)) :
    ι₀ ≫ X ◁ lift (const p) (𝟙 _) ≫ uncurry H = f ∧
      ι₁ ≫ X ◁ lift (const p) (𝟙 _) ≫ uncurry H = g := by
  have key (i : X ⟶ X ⊗ Δ[1]) (j : P ⟶ P ⊗ Δ[1]) (k : X ⟶ Y) (hk : j ≫ H = curry (fst X P ≫ k))
      (hij : i ≫ X ◁ lift (const p) (𝟙 _) = lift (𝟙 X) (const p) ≫ X ◁ j) :
      i ≫ X ◁ lift (const p) (𝟙 _) ≫ uncurry H = k := by
    rw [← Category.assoc, hij, Category.assoc, ← uncurry_natural_left, hk, uncurry_curry,
      lift_fst_assoc, Category.id_comp]
  refine ⟨key _ _ _ h₀ ?_, key _ _ _ h₁ ?_⟩ <;>
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [ι₀, ι₁])
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [ι₀, ι₁]) (by simp [ι₀, ι₁]))

/-- Two functors `X ⟶ C` are isomorphic objects of `Fun(X, C)` exactly when they are naturally
equivalent. -/
theorem nonempty_vertexObj_iso_iff {X : SSet.{u}} (f g : X ⟶ C.obj) :
    Nonempty (vertexObj f ≅ vertexObj g) ↔ AreNaturallyEquivalent f g := by
  have : Quasicategory C.obj := C.property
  have : Quasicategory ((ihom X).obj C.obj) := (localSystems X C).property
  refine (FurtherNotions.MathlibLinks.areNaturallyEquivalent_iff _ _).symm.trans ?_
  obtain ⟨p⟩ : Nonempty (QCat.discretePoint.{u}.obj _⦋0⦌) :=
    ⟨ComposableArrows.mk₀ (Discrete.mk PUnit.unit)⟩
  change AreNaturallyEquivalent (Y := (ihom X).obj C.obj) (curry (fst X _ ≫ f))
    (curry (fst X _ ≫ g)) ↔ _
  generalize QCat.discretePoint.{u}.obj = P at p
  refine ⟨fun ⟨H, h₀, h₁, hH⟩ => ⟨X ◁ lift (const p) (𝟙 _) ≫ uncurry H, (ι_comp_uncurry p h₀ h₁).1,
    (ι_comp_uncurry p h₀ h₁).2, fun k => ?_⟩, ?_⟩
  · obtain ⟨I⟩ := (hH p).nonempty_invStruct
    have e := LocalizationExistence.isInvertibleEdge_app (evalAt C.obj k) ⟨I.ofEq rfl⟩
    refine CobordismGeneral.Localisation.isInvertibleEdge_mk' (cast (congrArg _ ?_) e)
    refine (yonedaEquiv_comp _ _).symm.trans (congrArg _ ?_)
    rw [evalAt, uncurry_eq]
    simp only [← Category.assoc, comp_lift, lift_whiskerLeft, Category.comp_id, Category.id_comp]
    simp
  · rintro ⟨h, rfl, rfl, hh⟩
    refine ⟨curry (X ◁ snd _ _ ≫ h), ?_, ?_, fun k => ?_⟩
    · rw [← curry_natural_left, ← Category.assoc, ← Category.assoc]
      exact congrArg (curry <| · ≫ h)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp [ι₀]) (by simp [ι₀]))
    · rw [← curry_natural_left, ← Category.assoc, ← Category.assoc]
      exact congrArg (curry <| · ≫ h)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp [ι₁]) (by simp [ι₁]))
    · rw [← curry_natural_left, ← whiskerLeft_comp_assoc, lift_snd, whiskerLeft_id,
        Category.id_comp]
      exact CobordismGeneral.Localisation.isInvertibleEdge_mk' hh.isInvertibleEdge_curry

/-- A product and a unit make up a target exactly when they are associative, unital and commutative
up to natural equivalence. -/
theorem exists_tensorTarget_iff (μ : C.obj ⊗ C.obj ⟶ C.obj) (e : C.obj _⦋0⦌) :
    (∃ M : TensorTarget C, M.tensor = μ ∧ M.one = e) ↔
      AreNaturallyEquivalent ((α_ C.obj C.obj C.obj).hom ≫ C.obj ◁ μ ≫ μ) (μ ▷ C.obj ≫ μ) ∧
      AreNaturallyEquivalent (lift (const e) (𝟙 C.obj) ≫ μ) (𝟙 C.obj) ∧
      AreNaturallyEquivalent ((β_ C.obj C.obj).hom ≫ μ) μ := by
  simp only [← nonempty_vertexObj_iso_iff]
  constructor
  · rintro ⟨M, rfl, rfl⟩
    exact ⟨M.tensor_assoc, M.tensor_unit, M.tensor_comm⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨μ, e, h₁, h₂, h₃⟩, rfl, rfl⟩

/-- The nerve of a symmetric monoidal category, such as that of vector spaces, is a target. -/
theorem exists_tensorTarget_nerve (D : Type u) [SmallCategory D] [MonoidalCategory D]
    [BraidedCategory D] :
    ∃ M : TensorTarget ⟨nerve D, inferInstance⟩, M.one = nerveEquiv.symm (𝟙_ D) ∧
      M.tensor = (nerveProdIso D D).inv ≫ nerveMap (tensor D) := by
  refine ((exists_tensorTarget_iff (C := ⟨nerve D, inferInstance⟩) _ _).2 ⟨?_, ?_, ?_⟩).imp
    fun M h => h.symm
  · let P : (nerve D ⊗ nerve D) ⊗ nerve D ⟶ nerve ((D × D) × D) :=
      (nerveProdIso D D).inv ▷ nerve D ≫ (nerveProdIso (D × D) D).inv
    exact (CoherentNerve.areNaturallyEquivalent_nerveMap (NatIso.ofComponents
      (F := ((tensor D).prod (𝟭 D) ⋙ tensor D : (D × D) × D ⥤ D))
      (G := CategoryTheory.prod.associator D D D ⋙ (𝟭 D).prod (tensor D) ⋙ tensor D)
      (fun X => α_ X.1.1 X.1.2 X.2)
      fun f => associator_naturality f.1.1 f.1.2 f.2).symm).comp_left P
  · exact CoherentNerve.areNaturallyEquivalent_nerveMap (NatIso.ofComponents
      (F := ((Functor.const D).obj (𝟙_ D)).prod' (𝟭 D) ⋙ tensor D) (G := 𝟭 D)
      (fun X => λ_ X) (by simp))
  · exact (CoherentNerve.areNaturallyEquivalent_nerveMap (NatIso.ofComponents
      (F := CategoryTheory.Prod.swap D D ⋙ tensor D) (G := tensor D)
      (fun X => β_ X.2 X.1) (by simp))).comp_left (nerveProdIso D D).inv

/-- The unit of a target is also one on the right. -/
theorem areNaturallyEquivalent_tensor_one (M : TensorTarget C) :
    AreNaturallyEquivalent (lift (𝟙 C.obj) (const M.one) ≫ M.tensor) (𝟙 C.obj) := by
  have : Quasicategory C.obj := C.property
  have h := (((nonempty_vertexObj_iso_iff _ _).1 M.tensor_comm).comp_left
    (lift (const M.one) (𝟙 C.obj))).trans ((nonempty_vertexObj_iso_iff _ _).1 M.tensor_unit)
  rwa [← Category.assoc, show lift (const M.one) (𝟙 C.obj) ≫ (β_ C.obj C.obj).hom =
    lift (𝟙 C.obj) (const M.one) from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)] at h

/-- Naturally equivalent functors to a category have values with morphisms both ways. -/
theorem nonempty_hom_of_areNaturallyEquivalent {D : Type u} [SmallCategory D] {X : SSet.{u}}
    {f g : X ⟶ nerve D} (h : AreNaturallyEquivalent f g) (x : X _⦋0⦌) :
    Nonempty ((f.app _ x).obj 0 ⟶ (g.app _ x).obj 0) ∧
      Nonempty ((g.app _ x).obj 0 ⟶ (f.app _ x).obj 0) := by
  have key {a b : (nerve D) _⦋0⦌} (e : Edge a b) : Nonempty (a.obj 0 ⟶ b.obj 0) := by
    have h₀ := e.src_eq
    have h₁ := e.tgt_eq
    generalize e.edge = d at h₀ h₁
    subst h₀ h₁
    exact ⟨ComposableArrows.hom d⟩
  obtain ⟨e, e', -⟩ := h.exists_edge x
  exact ⟨key e, key e'⟩

/-- Functors to a set are naturally equivalent exactly when they agree on objects. -/
theorem areNaturallyEquivalent_discrete_iff {S : Type u} {X : SSet.{u}}
    {f g : X ⟶ nerve (Discrete S)} : AreNaturallyEquivalent f g ↔
      ∀ x : X _⦋0⦌, ((f.app _ x).obj 0).as = ((g.app _ x).obj 0).as := by
  refine ⟨fun h x => Discrete.eq_of_hom (nonempty_hom_of_areNaturallyEquivalent h x).1.some,
    fun h => ?_⟩
  convert areNaturallyEquivalent_refl f
  symm
  ext d x i
  have hi := h (X.map (SimplexCategory.const ⦋0⦌ d.unop i).op x)
  have hf := NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ d.unop i).op x
  have hg := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ d.unop i).op x
  rw [hf, hg] at hi
  exact hi

/-- The targets on a set are its structures of a commutative monoid. -/
theorem exists_tensorTarget_discrete_iff {S : Type} (m : S → S → S) (e : S) :
    (∃ M : TensorTarget ⟨nerve (Discrete S), inferInstance⟩,
      M.one = ComposableArrows.mk₀ (Discrete.mk e) ∧ ∀ a b : (nerve (Discrete S)) _⦋0⦌,
        ((M.tensor.app _ (a, b) : ComposableArrows (Discrete S) 0).obj 0).as =
          m (a.obj 0).as (b.obj 0).as) ↔
      (∀ a b c, m a (m b c) = m (m a b) c) ∧ (∀ a, m e a = a) ∧ ∀ a b, m a b = m b a := by
  let v (a : S) : (nerve (Discrete S)) _⦋0⦌ := ComposableArrows.mk₀ (Discrete.mk a)
  constructor
  · rintro ⟨M, h₁, h⟩
    have key {X : SSet.{0}} {f g : X ⟶ nerve (Discrete S)}
        (i : Nonempty (vertexObj (C := ⟨nerve (Discrete S), inferInstance⟩) f ≅ vertexObj g)) :=
      areNaturallyEquivalent_discrete_iff.1 ((nonempty_vertexObj_iso_iff _ _).1 i)
    refine ⟨fun a b c => ?_, fun a => ?_, fun a b => ?_⟩
    · exact (congrArg (m a) (h (v b) (v c)).symm).trans ((h (v a) _).symm.trans
        ((key M.tensor_assoc ((v a, v b), v c)).trans
          ((h _ (v c)).trans (congrArg (m · c) (h (v a) (v b))))))
    · exact (congrArg (fun x => m (((const x : nerve (Discrete S) ⟶ nerve (Discrete S)).app _
        (v a)).obj 0).as a) h₁.symm).trans ((h _ (v a)).symm.trans (key M.tensor_unit (v a)))
    · exact (h (v a) (v b)).symm.trans ((key M.tensor_comm (v b, v a)).trans (h (v b) (v a)))
  · let μ : Discrete S × Discrete S ⥤ Discrete S :=
      { obj p := ⟨m p.1.as p.2.as⟩
        map f := Discrete.eqToHom (congrArg₂ m (Discrete.eq_of_hom f.1) (Discrete.eq_of_hom f.2)) }
    rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨M, h, h'⟩ := (exists_tensorTarget_iff (C := ⟨nerve (Discrete S), inferInstance⟩)
      ((nerveProdIso _ _).inv ≫ nerveMap μ) (v e)).2
      ⟨areNaturallyEquivalent_discrete_iff.2 fun x => h₁ _ _ _,
        areNaturallyEquivalent_discrete_iff.2 fun x => h₂ _,
        areNaturallyEquivalent_discrete_iff.2 fun x => h₃ _ _⟩
    exact ⟨M, h', fun a b => h ▸ rfl⟩

/-- The quasicategory of two truth values, `false ≤ true`. -/
abbrev truthValues : QCat.{0} := ⟨nerve Bool, inferInstance⟩

/-- Families are equivalent exactly when their spaces are homotopy equivalent and the local systems
agree along the equivalence, up to natural equivalence. -/
theorem nonempty_equiv_iff (A B : Family C) :
    Nonempty (A.Equiv B) ↔ ∃ e : ContinuousMap.HomotopyEquiv A.space B.space,
      AreNaturallyEquivalent A.localSystem
        (TopCat.toSSet.map (TopCat.ofHom e.toFun) ≫ B.localSystem) := by
  have key (e : ContinuousMap.HomotopyEquiv A.space B.space) :
      Nonempty (A.pullbackObj (ContinuousMap.id _) ≅ B.pullbackObj e.toFun) ↔
        AreNaturallyEquivalent A.localSystem
          (TopCat.toSSet.map (TopCat.ofHom e.toFun) ≫ B.localSystem) := by
    have h : A.pullbackObj (ContinuousMap.id _) = vertexObj A.localSystem :=
      ObjectProperty.hom_ext _ (Family.localSystemObj_pullback_hom _)
    have h' : B.pullbackObj e.toFun =
      vertexObj (TopCat.toSSet.map (TopCat.ofHom e.toFun) ≫ B.localSystem) :=
      ObjectProperty.hom_ext _ (Family.localSystemObj_pullback_hom _)
    rw [h, h', nonempty_vertexObj_iso_iff]
  simp only [← key]
  exact ⟨fun ⟨E⟩ => ⟨E.toHomotopyEquiv, ⟨E.cell⟩⟩, fun ⟨e, ⟨i⟩⟩ => ⟨⟨e, i⟩⟩⟩

/-- Example: the unit interval with a constant local system is equivalent to the point with its
value. -/
theorem nonempty_equiv_interval {C : QCat.{0}} (c : C.obj _⦋0⦌) :
    Nonempty (Family.Equiv (C := C) ⟨TopCat.of unitInterval, const c⟩ (Family.unit c)) := by
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (Set.nonempty_Icc.2 zero_le_one)
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit unitInterval
  exact (nonempty_equiv_iff _ _).2 ⟨e, areNaturallyEquivalent_refl _⟩

/-- Non-example: points with different truth values are not equivalent. -/
theorem not_nonempty_equiv_point :
    ¬ Nonempty ((Family.unit (C := truthValues) (nerveEquiv.symm false)).Equiv
      (Family.unit (nerveEquiv.symm true))) := fun h => by
  obtain ⟨e, he⟩ := (nonempty_equiv_iff _ _).1 h
  exact absurd (leOfHom (nonempty_hom_of_areNaturallyEquivalent he
    (TopCat.toSSetObj₀Equiv.symm PUnit.unit)).2.some) (by decide : ¬ true ≤ false)

/-- The 2-cell of a homotopy is its class. -/
theorem twoCellOfHomotopy_eq {A B : QCat.{u}} {f g : A ⟶ B} (T : A.obj ⊗ Δ[1] ⟶ B.obj)
    (h₀ : ι₀ ≫ T = f.hom) (h₁ : ι₁ ≫ T = g.hom) :
    QCat.twoCellOfHomotopy T h₀ h₁ = TwoCells.twoCell T h₀ h₁ :=
  CatEnrichedOrdinary.Hom.ext _ _ (congrArg (fun d => Truncated.HomotopyCategory.homMk d)
    (Truncated.Edge.ext (funSimplex_eq_transpose T).symm))

/-- Non-example: two points are not equivalent to one. -/
theorem not_nonempty_equiv_bool {C : QCat.{0}} (c : C.obj _⦋0⦌) :
    ¬ Nonempty (Family.Equiv (C := C) ⟨TopCat.of Bool, const c⟩ (Family.unit c)) := fun ⟨E⟩ => by
  have : ContractibleSpace Bool := ⟨⟨E.toHomotopyEquiv⟩⟩
  exact Bool.false_ne_true
    (isPreconnected_univ.subsingleton (Set.mem_univ false) (Set.mem_univ true))

/-- Every 1-morphism with its label up to homotopy is a span with a natural transformation. -/
theorem toCell_surjective {A B : Family C} :
    Function.Surjective (Family.Hom.toCell : A.Hom B → Family.Cell A B) := by
  rintro ⟨⟨Z, p⟩, m⟩
  obtain ⟨H, h₀, h₁, rfl⟩ := TwoCells.exists_twoCell_eq m
  have hP {K : SSet.{u}} (f g : K ⟶ QCat.discretePoint.obj) : f = g := by
    ext d x
    exact Functor.punit_ext' _ _
  let v : QCat.discretePoint.{u}.obj _⦋0⦌ := ComposableArrows.mk₀ (Discrete.mk PUnit.unit)
  obtain ⟨t₀, t₁⟩ := ι_comp_uncurry (X := TopCat.toSSet.obj Z) (Y := C.obj) v
    (H := H) (h₀.trans (Family.localSystemObj_pullback_hom _))
    (h₁.trans (Family.localSystemObj_pullback_hom _))
  let φ : A.Hom B := ⟨Z, p, _, t₀, t₁⟩
  refine ⟨φ, congrArg (Family.Cell.mk _) ?_⟩
  refine (twoCellOfHomotopy_eq _ _ _).trans ?_
  congr 1
  change curry (TopCat.toSSet.obj Z ◁ snd QCat.discretePoint.obj _ ≫
    TopCat.toSSet.obj Z ◁ lift (const v) (𝟙 _) ≫ uncurry (X := C.obj) H) = H
  rw [← whiskerLeft_comp_assoc, comp_lift, Category.comp_id, hP (snd _ _ ≫ const v) (fst _ _),
    lift_fst_snd, whiskerLeft_id, Category.id_comp]
  exact curry_uncurry _

end Targets

open Bicategory

/-- The leg of a left adjoint `l ⊣ r`, read through `r ≫ ev ≅ 𝟙`, followed by the counit, is
that isomorphism.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
theorem whiskerLeft_leg_comp_counit_aux {B : Type*} [Bicategory B] {a b : B} {l : a ⟶ b}
    {r : b ⟶ a} (adj : Bicategory.Adjunction l r) {ev : a ⟶ b} (e : r ≫ ev ≅ 𝟙 b) :
    r ◁ ((λ_ ev).inv ≫ adj.unit ▷ ev ≫ (α_ _ _ _).hom ≫ l ◁ e.hom ≫ (ρ_ l).hom) ≫
      adj.counit = e.hom := by
  calc _ = 𝟙 _ ⊗≫ r ◁ adj.unit ▷ ev ⊗≫
        ((r ≫ l) ◁ e.hom ≫ adj.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r ◁ adj.unit ▷ ev ⊗≫ (adj.counit ▷ (r ≫ ev) ≫ 𝟙 b ◁ e.hom) ⊗≫ 𝟙 _ := by
        rw [Bicategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (Bicategory.rightZigzag adj.unit adj.counit) ▷ ev ⊗≫ e.hom := by bicategory
    _ = e.hom := by rw [adj.right_triangle]; bicategory

/-- The colimit leg at `x`, sent by `δ` and followed by the counit, is `δ ≫ ev_x ≅ 𝟙`.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
theorem whiskerLeft_leg_comp_counit {X : SSet.{u}} (H : LocalSystemHomology X C)
    (x : X _⦋0⦌) :
    constLocalSystem X C ◁ H.leg x ≫ H.homologyAdj.counit =
      (constLocalSystemEvalIso X C x).hom :=
  whiskerLeft_leg_comp_counit_aux H.homologyAdj (constLocalSystemEvalIso X C x)

/-- A 2-cell into `l`, whiskered and followed by the map `homEquiv₂.symm γ` out of `L ≫ l`, is
`γ` followed by the 2-cell sent by `r` and the counit.

See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
theorem whiskerLeft_comp_homEquiv₂_symm {B : Type*} [Bicategory B] {a b z : B} {l : a ⟶ b}
    {r : b ⟶ a} (adj : Bicategory.Adjunction l r) (L : z ⟶ a) (c : z ⟶ b) {ev : a ⟶ b}
    (β : ev ⟶ l) (γ : L ⟶ c ≫ r) :
    L ◁ β ≫ (adj.homEquiv₂ (g := L) (h := c)).symm γ =
      γ ▷ ev ≫ (α_ _ _ _).hom ≫ c ◁ (r ◁ β ≫ adj.counit) ≫ (ρ_ c).hom := by
  simp only [Adjunction.homEquiv₂, Equiv.coe_fn_symm_mk]
  rw [whisker_exchange_assoc]
  bicategory

/-- The universal property of `Sum_n(X, χ) = colim_{x ∈ X} χ(x)`: for a map `γ : χ ⟶ δ c` of
local systems, the leg `χ(x) ⟶ Sum_n(X, χ)` followed by the induced map `Sum_n(X, χ) ⟶ c` is the
component `γ_x : χ(x) ⟶ c`. A bare map `C^X ⟶ C` with no adjunction would not satisfy this.
See more: Freed–Hopkins–Lurie–Teleman, Topological quantum field theories from compact Lie
groups, §3, (3.8), pdf p. 12.
Catalogue: qt-con-finite-path-integral-finite-sum-quantization-functor. -/
theorem sumLeg_comp_sumDesc (A : Family C)
    (H : LocalSystemHomology (TopCat.toSSet.obj A.space) C) (c : QCat.discretePoint.{u} ⟶ C)
    (γ : A.localSystemObj ⟶ c ≫ constLocalSystem _ C) (x : (TopCat.toSSet.obj A.space) _⦋0⦌) :
    A.sumLeg H x ≫ A.sumDesc H c γ =
      γ ▷ localSystemEval _ C x ≫ (α_ _ _ _).hom ≫
        c ◁ (constLocalSystemEvalIso _ C x).hom ≫ (ρ_ c).hom := by
  rw [← whiskerLeft_leg_comp_counit]
  exact whiskerLeft_comp_homEquiv₂_symm H.homologyAdj A.localSystemObj c (H.leg x) γ

end SSet.FamilySumSanity

import Canon.AlgebraicGeometry.Stack.Representable
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.PUnit
import Mathlib.Data.ZMod.Defs

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry

namespace CategoryTheory.Pseudofunctor.StrongTrans.RepresentableSanity

/-- A subsingleton-indexed family in which each fibre has exactly one element satisfying `Q` has
exactly one such pair. -/
theorem nonempty_unique_sigma {ι : Type*} [Subsingleton ι] (i₀ : ι) {B : ι → Type*}
    (Q : ∀ i, B i → Prop) (hQ : ∀ i, ∃! b, Q i b) : Nonempty (Unique (Σ i, {b // Q i b})) := by
  obtain ⟨b₀, hb₀, -⟩ := hQ i₀
  refine ⟨⟨⟨⟨i₀, b₀, hb₀⟩⟩, ?_⟩⟩
  rintro ⟨i, b, hb⟩
  obtain rfl := Subsingleton.elim i i₀
  obtain rfl := (hQ i).unique hb hb₀
  rfl

/-- Composition with a chain of three isomorphisms is a bijection on isomorphisms `X ≅ Z`. -/
theorem existsUnique_iso_comp₃ {C : Type*} [Category C] {X Z Z₁ Z₂ W : C} (α : X ≅ W)
    (e₁ : Z ≅ Z₁) (e₂ : Z₁ ≅ Z₂) (e₃ : Z₂ ≅ W) :
    ∃! β : X ≅ Z, α.hom = β.hom ≫ e₁.hom ≫ e₂.hom ≫ e₃.hom :=
  ⟨α ≪≫ (e₁ ≪≫ e₂ ≪≫ e₃).symm,
    (by simp only [Iso.trans_symm, Iso.trans_assoc, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]),
    fun β hβ => Iso.ext (by
      simp only [Iso.trans_symm, Iso.trans_assoc, Iso.trans_hom, hβ, Iso.symm_hom, Category.assoc,
        Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id])⟩

section Identity

variable {Y : Scheme.{0}} {N : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{0, 0}}

/-- For the identity of any `N`, the 2-fibre product `U ×_N N` is represented by `U` itself with
the universal object `u` itself.
Catalogue: ht-def-representable-morphism-of-stacks. -/
theorem isFiberProductRepresentation_id {U : Over Y} (u : N.obj (.mk (op U))) :
    (StrongTrans.id N).IsFiberProductRepresentation u (Over.mk (𝟙 U)) u
      ((Cat.Hom.toNatIso (N.mapId (.mk (op U)))).app u).symm := by
  intro T n α
  have : Subsingleton (T ⟶ Over.mk (𝟙 U)) := ⟨fun _ _ => Over.mkIdTerminal.hom_ext _ _⟩
  exact nonempty_unique_sigma (Over.mkIdTerminal.from T) _ fun h => existsUnique_iso_comp₃ α
    ((Cat.Hom.toNatIso ((StrongTrans.id N).naturality h.left.op.toLoc)).app u)
    ((N.map h.left.op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (N.mapId (.mk (op U)))).app u).symm)
    ((Cat.Hom.toNatIso (N.mapComp' (Over.mk (𝟙 U)).hom.op.toLoc h.left.op.toLoc T.hom.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Over.w]))).symm.app u)

/-- The identity of any pseudofunctor is representable.
Catalogue: ht-def-representable-morphism-of-stacks. -/
theorem isRepresentable_id : (StrongTrans.id N).IsRepresentable :=
  fun _ _ u => ⟨_, _, _, isFiberProductRepresentation_id u⟩

/-- The identity of any pseudofunctor is representable with property ⸢isomorphism⸣: the
projection `U ×_N N → U` is invertible.
Catalogue: ht-def-representable-morphism-having-a-property-p-of-schemes. -/
theorem isRepresentableWith_isomorphisms_id :
    (StrongTrans.id N).IsRepresentableWith (MorphismProperty.isomorphisms _) :=
  fun U _ u => ⟨_, _, _, isFiberProductRepresentation_id u,
    (MorphismProperty.isomorphisms.iff _).2 (show IsIso (𝟙 U.left) from inferInstance)⟩

end Identity

variable {Y : Scheme.{0}}

/-- The constant pseudofunctor on `Over Y` with fibre `C`. -/
abbrev constStack (Y : Scheme.{0}) (C : Cat.{0, 0}) : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const (Over Y)ᵒᵖ).obj C).toPseudofunctor'

/-- The point stack over `Y`. -/
abbrev pointStack (Y : Scheme.{0}) := constStack Y (Cat.of (Discrete PUnit.{1}))

/-- Morphisms in `Discrete PUnit` are unique. -/
theorem punitHom_ext {a b : Discrete PUnit.{1}} (f g : a ⟶ b) : f = g := by
  rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl

/-- The isomorphism between two objects of `Discrete PUnit`. -/
def punitIso (a b : Discrete PUnit.{1}) : a ≅ b :=
  eqToIso (Discrete.ext (Subsingleton.elim _ _))

/-- The morphism from a constant prestack to the point stack. -/
def toPoint (C : Cat.{0, 0}) : StrongTrans (constStack Y C) (pointStack Y) where
  app _ := (Functor.star C).toCatHom
  naturality _ := Cat.Hom.isoMk (Functor.punitExt _ _)
  naturality_naturality _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => punitHom_ext _ _))
  naturality_id _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => punitHom_ext _ _))
  naturality_comp _ _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => punitHom_ext _ _))

/-- The empty scheme over `Y`, an affine test scheme. -/
noncomputable abbrev emptyOver (Y : Scheme.{0}) : Over Y := Over.mk (Scheme.emptyTo Y)

/-- The empty scheme is affine. -/
theorem isAffine_emptyOver : IsAffine (emptyOver Y).left :=
  show IsAffine (∅ : Scheme) from inferInstance

/-- The non-trivial automorphism of the object of `B(ℤ/2)`. -/
def flipIso : SingleObj.star (Multiplicative (ZMod 2)) ≅ SingleObj.star _ :=
  ⟨Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2), rfl, rfl⟩

/-- The identity automorphism of the object of `B(ℤ/2)`, written as the unit of the group. -/
def oneIso : SingleObj.star (Multiplicative (ZMod 2)) ≅ SingleObj.star _ :=
  ⟨(1 : Multiplicative (ZMod 2)), (1 : Multiplicative (ZMod 2)), rfl, rfl⟩

/-- No triple represents the 2-fibre product `U ×_pt B(ℤ/2)`. The universal object has two
factorisations through itself, by the identity and by the non-trivial automorphism.
Catalogue: ht-def-representable-morphism-of-stacks. -/
theorem not_isFiberProductRepresentation_classifyingStack {U : Over Y}
    (u : (pointStack Y).obj (.mk (op U))) (W : Over U)
    (n₀ : (constStack Y (Cat.of (SingleObj (Multiplicative (ZMod 2))))).obj (.mk (op W.left)))
    (α₀ : ((toPoint _).app _).toFunctor.obj n₀ ≅
      ((pointStack Y).map W.hom.op.toLoc).toFunctor.obj u) :
    ¬ (toPoint _).IsFiberProductRepresentation u W n₀ α₀ := by
  intro h
  obtain ⟨hu⟩ := h W n₀ α₀
  have e := (hu.uniq ⟨𝟙 W, ⟨flipIso, punitHom_ext _ _⟩⟩).trans
    (hu.uniq ⟨𝟙 W, ⟨oneIso, punitHom_ext _ _⟩⟩).symm
  have e' : Multiplicative.ofAdd (1 : ZMod 2) = 1 :=
    congrArg (fun s => (s.2.1.hom : Multiplicative (ZMod 2))) e
  exact absurd e' (by decide)

/-- The morphism `B(ℤ/2) → pt` is not representable.
Catalogue: ht-def-representable-morphism-of-stacks. -/
theorem not_isRepresentable_classifyingStack :
    ¬ (toPoint (Y := Y) (Cat.of (SingleObj (Multiplicative (ZMod 2))))).IsRepresentable := by
  intro h
  obtain ⟨W, n₀, α₀, hW⟩ := h (emptyOver Y) isAffine_emptyOver (Discrete.mk PUnit.unit)
  exact not_isFiberProductRepresentation_classifyingStack _ W n₀ α₀ hW

/-- The morphism `pt ⊔ pt → pt` from the constant two-point prestack is not representable, although
it is faithful on fibres: both points would have to be isomorphic to the universal object.
Catalogue: ht-def-representable-morphism-of-stacks. -/
theorem not_isRepresentable_twoPointStack :
    ¬ (toPoint (Y := Y) (Cat.of (Discrete Bool))).IsRepresentable := by
  intro h
  obtain ⟨W, n₀, α₀, hW⟩ := h (emptyOver Y) isAffine_emptyOver (Discrete.mk PUnit.unit)
  obtain ⟨⟨⟨_, βa, -⟩⟩, -⟩ := hW W (Discrete.mk false) (punitIso _ _)
  obtain ⟨⟨⟨_, βb, -⟩⟩, -⟩ := hW W (Discrete.mk true) (punitIso _ _)
  exact Bool.false_ne_true ((Discrete.eq_of_hom βa.hom).trans (Discrete.eq_of_hom βb.hom).symm)

/-- The morphism `B(ℤ/2) → pt` does not have even the trivial property `⊤`: having a property
includes being representable.
Catalogue: ht-def-representable-morphism-having-a-property-p-of-schemes. -/
theorem not_isRepresentableWith_top_classifyingStack :
    ¬ (toPoint (Y := Y) (Cat.of (SingleObj (Multiplicative (ZMod 2))))).IsRepresentableWith ⊤ := by
  intro h
  obtain ⟨W, n₀, α₀, hW, -⟩ := h (emptyOver Y) isAffine_emptyOver (Discrete.mk PUnit.unit)
  exact not_isFiberProductRepresentation_classifyingStack _ W n₀ α₀ hW

/-- The identity of the point stack is representable but does not have the empty property `⊥`:
having `P` asks the projection `W → U` of a representation to satisfy `P`, and no morphism
satisfies `⊥`.
Catalogue: ht-def-representable-morphism-having-a-property-p-of-schemes. -/
theorem not_isRepresentableWith_bot_id :
    ¬ (StrongTrans.id (pointStack Y)).IsRepresentableWith ⊥ := by
  intro h
  obtain ⟨W, n₀, α₀, -, hP⟩ := h (emptyOver Y) isAffine_emptyOver (Discrete.mk PUnit.unit)
  exact hP

end CategoryTheory.Pseudofunctor.StrongTrans.RepresentableSanity

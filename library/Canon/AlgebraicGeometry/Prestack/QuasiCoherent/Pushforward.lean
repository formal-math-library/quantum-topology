import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.Pullback
import Canon.AlgebraicGeometry.Prestack.Passable

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet

noncomputable section
namespace AlgebraicGeometry.Prestack

/-- `f : Y₁ → Y₂` is *schematic with property `P`*: each fibre `T ×_{Y₂} Y₁` (`y ∈ Y₂(T)`,
`T` affine) is represented on affines by `p : X → T` with `P p`: `x : X → Y₁` is natural and
`h ↦ (h ≫ p, x h)` is a bijection from `X(T')` onto `{(g : T' → T, s ∈ Y₁(T')) | f s = g^* y}`:
every `h` lands in the fibre (`f (x h) = (h ≫ p)^* y`), and each fibre pair has one preimage.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §2.2.4, unnumbered.
Catalogue: ht-def-the-1-subcategory-of-prestk-with-schematic-quasi-compact-mor. -/
def schematic (P : MorphismProperty Scheme.{u}) : MorphismProperty (AffineScheme.{u}ᵒᵖ ⥤ Type u) :=
  fun Y₁ Y₂ f => ∀ (T : AffineScheme.{u}) (y : Y₂.obj (op T)), ∃ (X : Scheme.{u}) (p : X ⟶ T.obj)
    (x : ∀ T' : AffineScheme.{u}, (T'.obj ⟶ X) → Y₁.obj (op T')), P p ∧
    (∀ (T' T'' : AffineScheme.{u}) (g : T'' ⟶ T') (h : T'.obj ⟶ X),
      x T'' (AffineScheme.forgetToScheme.map g ≫ h) = Y₁.map g.op (x T' h)) ∧
    (∀ (T' : AffineScheme.{u}) (h : T'.obj ⟶ X), ∃ g : T' ⟶ T,
      AffineScheme.forgetToScheme.map g = h ≫ p ∧ f.app _ (x T' h) = Y₂.map g.op y) ∧
    ∀ (T' : AffineScheme.{u}) (g : T' ⟶ T) (s : Y₁.obj (op T')), f.app _ s = Y₂.map g.op y ↔
      ∃! h : T'.obj ⟶ X, h ≫ p = AffineScheme.forgetToScheme.map g ∧ x T' h = s

/-- `PreStk^{sch,qc}`: the 1-full subcategory of prestacks with all objects and the schematic
quasi-compact morphisms, recorded by its morphisms.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §2.2.4, unnumbered.
Catalogue: ht-def-the-1-subcategory-of-prestk-with-schematic-quasi-compact-mor. -/
def schematicQuasiCompact : MorphismProperty (AffineScheme.{u}ᵒᵖ ⥤ Type u) :=
  schematic @QuasiCompact

/-- `PreStk^{sch,qc-qs}`: the schematic quasi-compact quasi-separated morphisms of prestacks.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §2.2.4, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §2.2.4.
Catalogue: ht-con-direct-image-functor-qcoh-on-schematic-quasi-compact-quasi-s. -/
def schematicQCQS : MorphismProperty (AffineScheme.{u}ᵒᵖ ⥤ Type u) :=
  schematic (@QuasiCompact ⊓ @QuasiSeparated)

end AlgebraicGeometry.Prestack

namespace AlgebraicGeometry.AffineQCoh

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} (Q : AffineQCoh.{w} V μ)

/-- `QCoh(Y)` as an object of Mathlib's bicategory `SSet.QCat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §2.1.1, unnumbered.
Catalogue: ht-def-pushforward-of-quasi-coherent-sheaves. -/
abbrev qcohQCat (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) [h : (Q.qcoh Y).Quasicategory] : QCat :=
  ⟨Q.qcoh Y, h⟩

/-- The direct image `f_* : QCoh(Y₁) → QCoh(Y₂)` of a map `f : Y₁ → Y₂` of prestacks: a right
adjoint of the pullback `f^*` in `SSet.QCat` (unique up to isomorphism; discontinuous in general).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §2.1.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §0.2.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.3, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §2.1.1.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §0.2.1.
Catalogue: ht-def-pushforward-of-quasi-coherent-sheaves. -/
structure Pushforward {Y₁ Y₂ : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y₁ ⟶ Y₂)
    [(Q.qcoh Y₁).Quasicategory] [(Q.qcoh Y₂).Quasicategory] where
  push : Q.qcoh Y₁ ⟶ Q.qcoh Y₂
  adj : Bicategory.Adjunction (ObjectProperty.homMk (Q.pullbackPrestack f) :
    Q.qcohQCat Y₂ ⟶ Q.qcohQCat Y₁) (ObjectProperty.homMk push)

/-- `F ⊗ - : QCoh(Y) → QCoh(Y)` as a 1-cell of `SSet.QCat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.2.3, (3.5).
Catalogue: ht-def-projection-formula. -/
abbrev tensorLeftQ (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) [(Q.qcoh Y).Quasicategory]
    (F : Q.qcoh Y _⦋0⦌) : Q.qcohQCat Y ⟶ Q.qcohQCat Y :=
  ObjectProperty.homMk (lift (const F) (𝟙 _) ≫ Q.tensor Y)

variable {Q} in
/-- The projection formula map `F ⊗ f_*(F') → f_*(f^*F ⊗ F')`, natural in `F'`: the mate under
`f^* ⊣ f_*` of the identification `f^*(F ⊗ -) = f^*F ⊗ f^*(-)` (`f^*` is strictly monoidal).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.2.3, (3.5).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.2.3.
Catalogue: ht-def-projection-formula. -/
def Pushforward.projectionFormula {Y' Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} {f : Y' ⟶ Y}
    [(Q.qcoh Y').Quasicategory] [(Q.qcoh Y).Quasicategory] (P : Q.Pushforward f)
    (F : Q.qcoh Y _⦋0⦌) :
    (ObjectProperty.homMk P.push : Q.qcohQCat Y' ⟶ Q.qcohQCat Y) ≫ Q.tensorLeftQ Y F ⟶
      Q.tensorLeftQ Y' ((Q.pullbackPrestack f).app _ F) ≫ ObjectProperty.homMk P.push :=
  Bicategory.mateEquiv P.adj P.adj <| eqToHom (show Q.tensorLeftQ Y F ≫
      (ObjectProperty.homMk (Q.pullbackPrestack f) : Q.qcohQCat Y ⟶ Q.qcohQCat Y') =
      ObjectProperty.homMk (Q.pullbackPrestack f) ≫
        Q.tensorLeftQ Y' ((Q.pullbackPrestack f).app _ F) from
    congrArg ObjectProperty.homMk (by
      have E : Q.tensor Y ≫ Q.pullbackPrestack f = lift (fst _ _ ≫ Q.pullbackPrestack f)
          (snd _ _ ≫ Q.pullbackPrestack f) ≫ Q.tensor Y' := by
        ext n : 3; funext p
        exact Subtype.ext (NatTrans.ext (funext fun i => comp_lift_assoc _ _ _ _))
      simp only [tensorLeftQ, ObjectProperty.homMk_hom, Category.assoc, E, comp_lift_assoc,
        lift_fst_assoc, lift_snd_assoc, Category.id_comp, const_comp, comp_const,
        Category.comp_id]))

variable (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)
/-- `F ∈ QCoh(Y)` is *perfect*: each `y^*F` (`y : S → Y`, `S` affine) is compact in `QCoh(S)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.6.1, (3.8).
Catalogue: ht-con-the-perfect-subcategory-functor-y-qcoh-y-perf. -/
def IsPerfect (F : Q.qcoh Y _⦋0⦌) : Prop :=
  ∀ i : Y.Elements, IsCompactObject.{w} ((Q.restrict Y i).app _ F)

/-- `QCoh(Y)^perf ⊂ QCoh(Y)`, the full sub-∞-category on the perfect objects.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.6.1, (3.8).
Catalogue: ht-con-the-perfect-subcategory-functor-y-qcoh-y-perf. -/
def perfect : (Q.qcoh Y).Subcomplex := fullSubcomplex _ (Q.IsPerfect Y)

/-- The functor (3.8) `PreStkᵒᵖ → 1-Cat`, `Y ↦ QCoh(Y)^perf`, `f ↦ f^*` (`f^*` preserves Perf).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.6.1, (3.8).
Catalogue: ht-con-the-perfect-subcategory-functor-y-qcoh-y-perf. -/
def perfectFunctor : (AffineScheme.{u}ᵒᵖ ⥤ Type u)ᵒᵖ ⥤ SSet.{u + 1} where
  obj Y := (Q.perfect Y.unop).toSSet
  map f := Subcomplex.lift ((Q.perfect _).ι ≫ Q.pullbackPrestack f.unop) (by
    rintro n _ ⟨σ, rfl⟩
    refine fun g i => ?_
    show IsCompactObject.{w} ((Q.restrict _ i).app _ ((Q.qcoh _).map g.op
      ((Q.pullbackPrestack f.unop).app _ σ.1)))
    rw [← NatTrans.naturality_apply (Q.pullbackPrestack f.unop)]
    exact σ.2 g ((CategoryOfElements.map f.unop).obj i))
  map_id Y := (cancel_mono (Q.perfect _).ι).1 <| (congrArg (_ ≫ ·) (Q.qcohFunctor.map_id Y)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  map_comp f g := (cancel_mono (Q.perfect _).ι).1 <|
    (congrArg (_ ≫ ·) (Q.qcohFunctor.map_comp f g)).trans (Category.assoc _ _ _).symm

/-- `Y` is a *perfect stack*: `Δ_Y` is affine and `Ind(QCoh(Y)^perf) ≃ QCoh(Y)`: perfect objects are
compact and generate (`c` with `Map(s[-i], c) ≃ *` for all perfect `s`, `i ≥ 0` is zero).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.7.1.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in DAG, Definition 3.2.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers in DAG, §1.1, unnumbered.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.3.1, unnumbered.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 3, §3.7.1.
Catalogue: ht-def-perfect-stack. -/
def IsPerfectStack : Prop :=
  HasRepresentableDiagonal (IsAffine ·) Y ∧ (∀ F, Q.IsPerfect Y F → IsCompactObject.{w} F) ∧
    ∀ c : Q.qcoh Y _⦋0⦌, (∀ s, Q.IsPerfect Y s → ∀ t, Relation.ReflTransGen (IsLoop _) s t →
      trivialFibrations (toUnit (homSpace (Q.qcoh Y) t c))) → IsZeroObject (Q.qcoh Y) c

end AlgebraicGeometry.AffineQCoh
end

import Canon.AlgebraicTopology.Quasicategory.Coalgebra
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic

universe u

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed Simplicial
open CartesianMonoidalCategory

noncomputable section

set_option hygiene false in
local notation "N(Fin∗)ᵒᵖ" => nerve (AsSmall.{u} FinBasedSet.Skel)ᵒᵖ

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}}

/-- The *discrete adic `E∞`-ring* of an `E∞`-ring `A` (with its ring `π₀A`): `A` with the
discrete topology on `π₀A`, which is the `(0)`-adic topology. This is the object part of the
embedding `CAlg ↪ CAlg^ad_cpl` by which an `E∞`-ring is regarded as a complete adic `E∞`-ring.
See more: Lurie, Elliptic Cohomology II, §3.4, p. 150, prose.
Catalogue: ht-not-embedding-of-e-rings-into-complete-adic-e-rings-via-the-disc. -/
def discreteAdic (A : EInfinityRingSpace P) (R : A.Pi0Ring) : AdicEInfinityRing P where
  ring := A
  pi0 := R
  top := ⊥
  isAdicTopology := by
    let _ : TopologicalSpace R.ring := ⊥
    have : DiscreteTopology R.ring := ⟨rfl⟩
    have : IsTopologicalRing R.ring := {}
    exact ⟨⊥, Submodule.fg_bot, is_bot_adic_iff.2 inferInstance⟩

/-- The embedding `CAlg ↪ CAlg^ad_cpl` on maps: a map `f : A → B` of `E∞`-rings is a map of the
discrete adic `E∞`-rings, since `π₀f` is continuous for the discrete topology on `π₀A`.
See more: Lurie, Elliptic Cohomology II, §3.4, p. 150, prose.
Catalogue: ht-not-embedding-of-e-rings-into-complete-adic-e-rings-via-the-disc. -/
def Hom.discreteAdic {A B : EInfinityRingSpace P} (f : Hom A B) (R : A.Pi0Ring) (S : B.Pi0Ring) :
    (A.discreteAdic R).Hom (B.discreteAdic S) :=
  ⟨f, continuous_bot⟩

end EInfinityRingSpace

namespace SSet

variable {E : SSet.{u}}

/-- The vertex `⟨1⟩` of `N(Fin∗)ᵒᵖ`, over which the fibre of `q : C^∨ ⟶ N(Fin∗)ᵒᵖ` is the
underlying ∞-category `C`.
See more: Lurie, Elliptic Cohomology I, Remark 3.1.6.
Catalogue: ht-con-cofree-coalgebra. -/
def finBasedOneVertex : N(Fin∗)ᵒᵖ _⦋0⦌ :=
  nerveEquiv.symm (op (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))

/-- The *forgetful functor* `cCAlg(C) → C`, `A ↦ A⟨1⟩`: a coalgebra object, a section of `q`,
is evaluated at `⟨1⟩`; it lands in the fibre `C` of `q` over `⟨1⟩` because the section lies
over the identity of `N(Fin∗)ᵒᵖ`.
See more: Lurie, Elliptic Cohomology I, Remark 3.1.6.
Catalogue: ht-con-cofree-coalgebra. -/
def commCoalgebraForget (q : E ⟶ N(Fin∗)ᵒᵖ) :
    (commCoalgebraObjects q : SSet.{u}) ⟶ fiber q finBasedOneVertex :=
  pullback.lift ((commCoalgebraObjects q).ι ≫ pullback.fst _ _ ≫ evalAt E finBasedOneVertex)
    ((commCoalgebraObjects q).ι ≫ pullback.snd _ _) (by
      have h₁ : evalAt E finBasedOneVertex ≫ q =
          (ihom N(Fin∗)ᵒᵖ).map q ≫ evalAt N(Fin∗)ᵒᵖ finBasedOneVertex := by
        simp only [evalAt, Category.assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
          comp_lift_assoc, comp_const, Category.comp_id, Category.id_comp]
      have h₂ : const (X := Δ[0]) (diagramVertex (𝟙 N(Fin∗)ᵒᵖ)) ≫
          evalAt N(Fin∗)ᵒᵖ finBasedOneVertex = const finBasedOneVertex := by
        rw [diagramVertex, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply, evalAt,
          ← Category.assoc, comp_lift, comp_const, Category.comp_id,
          show lift (const finBasedOneVertex) (curry (fst N(Fin∗)ᵒᵖ Δ[0] ≫ 𝟙 _)) =
            lift (const finBasedOneVertex) (𝟙 Δ[0]) ≫ _ ◁ curry (fst N(Fin∗)ᵒᵖ Δ[0] ≫ 𝟙 _) by
              rw [lift_whiskerLeft, Category.id_comp],
          Category.assoc, ← uncurry_eq, uncurry_curry, lift_fst_assoc, Category.comp_id]
      simp only [Category.assoc, h₁, pullback.condition_assoc, h₂, comp_const])

variable (q : E ⟶ N(Fin∗)ᵒᵖ) [InnerFibration q] [(commCoalgebraObjects q : SSet.{u}).Quasicategory]

/-- The forgetful functor `cCAlg(C) → C` as a 1-morphism of the homotopy 2-category of
quasi-categories.
See more: Lurie, Elliptic Cohomology I, Remark 3.1.6.
Catalogue: ht-con-cofree-coalgebra. -/
def commCoalgebraForgetQCat :
    (⟨commCoalgebraObjects q, inferInstance⟩ : QCat.{u}) ⟶ fiberQCat q finBasedOneVertex :=
  ObjectProperty.homMk (commCoalgebraForget q)

/-- A *cofree coalgebra functor* `V : C → cCAlg(C)`: a right adjoint of the forgetful functor
`cCAlg(C) → C`, i.e. a functor `V` with an adjunction `forget ⊣ V` (unit, counit, triangle
identities) in the homotopy 2-category of quasi-categories. It is unique up to equivalence. No
explicit description of `V` is given here.
See more: Lurie, Elliptic Cohomology I, Remark 3.1.6.
Catalogue: ht-con-cofree-coalgebra. -/
abbrev CofreeCoalgebraFunctor :=
  Bicategory.RightAdjoint (commCoalgebraForgetQCat q)

end SSet

import Canon.LanglandsStatement.HalfTwist
import Canon.LanglandsStatement.Hecke.Projections
import Canon.LanglandsStatement.StackLine.Operations

/-!
# The twists on the Hecke stack

Let `L` be a line on the stack of bundles and `ρ` a line on a prestack `H` under the Hecke stack,
by `r`, with an isomorphism `φ` from the product of `h^*L` and `r^*ρ` to `h'^*L`, as for the
determinant line and the relative determinant.  The gerbe of pairs of square roots of `h^*L` and
of `r^*ρ` on the Hecke stack then maps to the gerbes of square roots of `L` along `h`, of `ρ`
along `r`, and, by multiplying the roots, of `L` along `h'`.  For a prestack `T` over the tuples
of points all of this has a base change to `T`.

## Main definitions

* `LanglandsStatement.heckeGerbe`: the pairs of roots, base changed to `T`.
* `LanglandsStatement.heckeGerbeSource`, `LanglandsStatement.heckeGerbeTarget`,
  `LanglandsStatement.heckeGerbeLocal`: the three maps.
* `LanglandsStatement.halfTwistedProd L T`: half-twisted D-modules on `Bun_G × T`, and
  `LanglandsStatement.heckeTwisted`: those on the base-changed Hecke stack, twisted by both.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open DerivedGeometry SSet
open scoped TensorProduct

namespace LanglandsStatement

section Loops

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k}

/-- The loops of dg points of the de Rham prestack given by automorphisms of points: over a point
the edge of its automorphism, constant on the animated algebra and on the dg algebra presenting
it. -/
def automorphismLoops (ν : ∀ P : W.obj, P ⟶ P) :
    Set ((Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋1⦌) :=
  {e | ∃ (P : W.obj) (a : (animatedAlgebras k) _⦋0⦌) (R : (DGAlgebra k) _⦋0⦌),
    e.1.1.1 = (ComposableArrows.mk₁ (ν P), (animatedAlgebras k).σ 0 a) ∧
    e.1.2 = (DGAlgebra k).σ 0 R}

/-- The morphism `-1` of a point of a gerbe of square roots. -/
abbrev negHom {L : StackLine W} (P : SquareRootPoint L) : P ⟶ P :=
  (gerbeNeg L).hom.app P

theorem negHom_point {L : StackLine W} (P : SquareRootPoint L) :
    (negHom P).point = 𝟙 P.point :=
  rfl

/-- Negation of the first factor of a product of a gerbe of square roots with a prestack. -/
def prodNeg (L : StackLine W) (T : ClassicalPrestack k) (P : ((squareRootGerbe L).prod T).obj) :
    P ⟶ P where
  fst := negHom P.fst
  snd := 𝟙 P.snd
  w := by
    have h₁ : (squareRootGerbe L).toFinal.toFunctor.map (negHom P.fst) = 𝟙 _ := W.p.map_id _
    have h₂ : T.toFinal.toFunctor.map (𝟙 P.snd) = 𝟙 _ := T.p.map_id _
    exact (congrArg (· ≫ P.iso.hom) h₁).trans ((Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg (P.iso.hom ≫ ·) h₂.symm)))

/-- Negation of the first of a pair of square roots. -/
def rootPairs.negFst {L M : StackLine W} (P : (rootPairs L M).obj) : P ⟶ P where
  fst := negHom P.fst
  snd := 𝟙 P.snd
  w := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Negation of the second of a pair of square roots. -/
def rootPairs.negSnd {L M : StackLine W} (P : (rootPairs L M).obj) : P ⟶ P where
  fst := 𝟙 P.fst
  snd := negHom P.snd
  w := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Sheaves negated by the images of loops pull back to sheaves negated by the loops. -/
theorem range_dmodPullback_negatedSheaves_le [Algebra ℚ k] {W W' : ClassicalPrestack k}
    (F : W.toBasedCategory ⥤ᵇ W'.toBasedCategory)
    {l : Set ((Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋1⦌)}
    {l' : Set ((Prestack.dgPoints W'.deRham : SSet.{u + 1}) _⦋1⦌)}
    (h : ∀ e ∈ l, (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F)).app _ e ∈ l') :
    Subcomplex.range ((Prestack.negatedSheaves W'.deRham l').ι ≫
      ClassicalPrestack.dmodPullback F) ≤ Prestack.negatedSheaves W.deRham l := by
  rintro Δ _ ⟨⟨x, hx⟩, rfl⟩ v e he
  have key : ∀ S : (Prestack.QCoh W'.deRham : SSet.{u + 1}) _⦋0⦌,
      Prestack.IsNegatedBy W'.deRham S
          ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F)).app _ e) →
        Prestack.IsNegatedBy W.deRham ((ClassicalPrestack.dmodPullback F).app _ S) e :=
    fun _ hS => hS
  have hv := key _ ((hx v) _ (h e he))
  have hn := NatTrans.naturality_apply (ClassicalPrestack.dmodPullback F) v.op x
  exact Eq.mp (congrArg (fun S => Prestack.IsNegatedBy W.deRham S e) hn) hv

/-- The image of the loop of an automorphism is the loop of its image. -/
theorem automorphismLoops_image {W W' : ClassicalPrestack k}
    (F : W.toBasedCategory ⥤ᵇ W'.toBasedCategory) {ν : ∀ P : W.obj, P ⟶ P}
    {μ : ∀ Q : W'.obj, Q ⟶ Q} (hνμ : ∀ P, F.map (ν P) = μ (F.obj P))
    {e : (Prestack.dgPoints W.deRham : SSet.{u + 1}) _⦋1⦌} (he : e ∈ automorphismLoops ν) :
    (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F)).app _ e ∈ automorphismLoops μ := by
  obtain ⟨P, a, R, h1, h2⟩ := he
  refine ⟨F.obj P, a, R, ?_, h2⟩
  obtain ⟨⟨⟨⟨p, b⟩, hpb⟩, S⟩, hS⟩ := e
  obtain ⟨rfl, rfl⟩ : p = ComposableArrows.mk₁ (ν P) ∧ b = (animatedAlgebras k).σ 0 a :=
    Prod.ext_iff.1 h1
  exact Prod.ext (ComposableArrows.ext₁ rfl rfl (by
    change F.map (ν P) = 𝟙 _ ≫ μ (F.obj P) ≫ 𝟙 _
    rw [hνμ, Category.id_comp, Category.comp_id])) rfl

/-- Negation of either root of a pair negates their product. -/
theorem rootPairs.productRoot_neg {W : ClassicalPrestack k} {L M : StackLine W} {P : (rootPairs L M).obj}
    (m : P ⟶ P)
    (h : ((∀ a, (rootPairs.homFst m).root a = -a) ∧ ∀ c, (rootPairs.homSnd m).root c = c) ∨
      (∀ a, (rootPairs.homFst m).root a = a) ∧ ∀ c, (rootPairs.homSnd m).root c = -c)
    (z : (rootPairs.fstRoot P).root ⊗[W.p.obj (rootPairs.fstRoot P).point]
      transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root) :
    rootPairs.productRoot m z = -z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, neg_zero]
  | add u v hu hv => simp only [map_add, hu, hv, neg_add]
  | tmul a c =>
    let c' : transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root := c
    change (rootPairs.homFst m).root a ⊗ₜ[W.p.obj (rootPairs.fstRoot P).point]
        (show transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root from
          (rootPairs.homSnd m).root c) = _
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁]
    · exact (congrArg (fun t : transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root =>
        (-a) ⊗ₜ[W.p.obj (rootPairs.fstRoot P).point] t) (h₂ c)).trans (TensorProduct.neg_tmul _ _)
    · exact (congrArg (fun t : transportModule (rootPairs.base_eq P) (rootPairs.sndRoot P).root =>
        a ⊗ₜ[W.p.obj (rootPairs.fstRoot P).point] t) (h₂ c)).trans (TensorProduct.tmul_neg _ _)

variable [Algebra ℚ k]

/-- The D-modules on the product of `W` and `T` half-twisted by a line on `W`: those on the
product of the gerbe of square roots with `T` on which `-1` acts by `-1`.

See more: glc-i-construction-functor p.9
Convention: the gerbe of square roots of the inverse image of a line to a product is taken as the product of the gerbe with the other factor. -/
def halfTwistedProd (L : StackLine W) (T : ClassicalPrestack k) :
    (Prestack.QCoh ((squareRootGerbe L).prod T).deRham : SSet.{u + 1}).Subcomplex :=
  Prestack.negatedSheaves ((squareRootGerbe L).prod T).deRham (automorphismLoops (prodNeg L T))

end Loops

section Gerbe

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G)) {H : ClassicalPrestack k}
  (ρ : StackLine H) (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory)
  {T : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)

/-- The pairs, at a point of the Hecke stack, of a square root of `h^*L` and one of `r^*ρ`. -/
abbrev heckeRoots : ClassicalPrestack k :=
  rootPairs (L.pullback (heckeSource X G ι)) (ρ.pullback r)

/-- The tuple of points of a pair of roots. -/
def heckeRootsPoints :
    (heckeRoots L ρ r).toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory :=
  (ClassicalPrestack.fiberProductFst _ _).comp
    ((squareRootGerbeProj _).comp (heckePoints X G ι))

/-- The gerbe on the base change of the Hecke stack to `T` of pairs of square roots of the two
lines whose product is `h'^*L`.

See more: glc-i-construction-functor p.9 -/
def heckeGerbe : ClassicalPrestack k :=
  ClassicalPrestack.fiberProduct (heckeRootsPoints L ρ r) g

/-- The pair of roots of a point of the base-changed gerbe. -/
abbrev heckeGerbeRoots :
    (heckeGerbe L ρ r g).toBasedCategory ⥤ᵇ (heckeRoots L ρ r).toBasedCategory :=
  ClassicalPrestack.fiberProductFst _ _

/-- The map over `h` to the gerbe of `L` times `T`. -/
def heckeGerbeSource : (heckeGerbe L ρ r g).toBasedCategory ⥤ᵇ
    ((squareRootGerbe L).prod T).toBasedCategory :=
  ClassicalPrestack.prodLift
    ((heckeGerbeRoots L ρ r g).comp ((ClassicalPrestack.fiberProductFst _ _).comp
      (squareRootGerbeMap (heckeSource X G ι) (StackLine.Iso.refl _))))
    (ClassicalPrestack.fiberProductSnd _ _)

/-- The map over `r` to the gerbe of `ρ`. -/
def heckeGerbeLocal :
    (heckeGerbe L ρ r g).toBasedCategory ⥤ᵇ (squareRootGerbe ρ).toBasedCategory :=
  (heckeGerbeRoots L ρ r g).comp ((ClassicalPrestack.fiberProductSnd _ _).comp
    (squareRootGerbeMap r (StackLine.Iso.refl _)))

variable (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
  (L.pullback (heckeModified X G ι)))

/-- The map over `h'` to the gerbe of `L` times `T`: the product of the two roots, by `φ` a root
of `h'^*L`.

See more: glc-i-construction-functor p.9 ; gaitsgory-outline-gl2 p.34 -/
def heckeGerbeTarget : (heckeGerbe L ρ r g).toBasedCategory ⥤ᵇ
    ((squareRootGerbe L).prod T).toBasedCategory :=
  ClassicalPrestack.prodLift
    ((heckeGerbeRoots L ρ r g).comp ((squareRootGerbeTensor _ _).comp
      (squareRootGerbeMap (heckeModified X G ι) φ)))
    (ClassicalPrestack.fiberProductSnd _ _)

/-- Negation of the first root of a point of the base-changed gerbe. -/
def heckeGerbeNegFst (P : (heckeGerbe L ρ r g).obj) : P ⟶ P where
  fst := rootPairs.negFst P.fst
  snd := 𝟙 P.snd
  w := (congrArg (· ≫ P.iso.hom) (CategoryTheory.Functor.map_id _ _)).trans
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (P.iso.hom ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)))

/-- Negation of the second root of a point of the base-changed gerbe. -/
def heckeGerbeNegSnd (P : (heckeGerbe L ρ r g).obj) : P ⟶ P where
  fst := rootPairs.negSnd P.fst
  snd := 𝟙 P.snd
  w := (congrArg (· ≫ P.iso.hom) (CategoryTheory.Functor.map_id _ _)).trans
    ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
      (congrArg (P.iso.hom ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)))

/-- Over `h'`, negation of the first root is negation of the product. -/
theorem heckeGerbeTarget_map_negFst (P : (heckeGerbe L ρ r g).obj) :
    (heckeGerbeTarget L ρ r g φ).map (heckeGerbeNegFst L ρ r g P) =
      prodNeg L T ((heckeGerbeTarget L ρ r g φ).obj P) := by
  refine ClassicalPrestack.FiberProductPoint.Hom.ext ?_ rfl
  refine SquareRootPoint.Hom.ext ((heckeModified X G ι).map_id _) (AddMonoidHom.ext fun z => ?_)
  exact rootPairs.productRoot_neg (rootPairs.negFst P.fst) (Or.inl ⟨fun _ => rfl, fun _ => rfl⟩) z

/-- Over `h'`, negation of the second root is negation of the product. -/
theorem heckeGerbeTarget_map_negSnd (P : (heckeGerbe L ρ r g).obj) :
    (heckeGerbeTarget L ρ r g φ).map (heckeGerbeNegSnd L ρ r g P) =
      prodNeg L T ((heckeGerbeTarget L ρ r g φ).obj P) := by
  refine ClassicalPrestack.FiberProductPoint.Hom.ext ?_ rfl
  refine SquareRootPoint.Hom.ext ((heckeModified X G ι).map_id _) (AddMonoidHom.ext fun z => ?_)
  exact rootPairs.productRoot_neg (rootPairs.negSnd P.fst) (Or.inr ⟨fun _ => rfl, fun _ => rfl⟩) z

variable [Algebra ℚ k]

/-- The D-modules on the base change of the Hecke stack to `T` twisted by both lines: those on
the gerbe of pairs of roots on which the negation of either root acts by `-1`.

See more: glc-i-construction-functor p.9
Convention: these are the half-twisted D-modules for the product of the two lines, read on the gerbe of pairs of roots, whose antidiagonal sign acts trivially on them. -/
def heckeTwisted : (Prestack.QCoh (heckeGerbe L ρ r g).deRham : SSet.{u + 1}).Subcomplex :=
  Prestack.negatedSheaves (heckeGerbe L ρ r g).deRham
    (automorphismLoops (heckeGerbeNegFst L ρ r g) ∪ automorphismLoops (heckeGerbeNegSnd L ρ r g))

/-- The inverse image along the map over `h'` of sheaves half-twisted by `L` is twisted by both
lines. -/
theorem range_dmodPullback_heckeGerbeTarget_le :
    Subcomplex.range ((halfTwistedProd L T).ι ≫
      ClassicalPrestack.dmodPullback (heckeGerbeTarget L ρ r g φ)) ≤ heckeTwisted L ρ r g :=
  range_dmodPullback_negatedSheaves_le _ fun _ he =>
    he.elim (automorphismLoops_image _ (heckeGerbeTarget_map_negFst L ρ r g φ))
      (automorphismLoops_image _ (heckeGerbeTarget_map_negSnd L ρ r g φ))

/-- The pullback along the map over `h'` from the sheaves half-twisted by `L` to those twisted by
both lines. -/
def heckePullback :
    (halfTwistedProd L T : SSet.{u + 1}) ⟶ heckeTwisted L ρ r g :=
  Subcomplex.lift ((halfTwistedProd L T).ι ≫
    ClassicalPrestack.dmodPullback (heckeGerbeTarget L ρ r g φ))
    (range_dmodPullback_heckeGerbeTarget_le L ρ r g φ)

end Gerbe

end LanglandsStatement

end

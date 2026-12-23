import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.LeadingFamilyBlocks

/-!
# Levels beside a leading block

When the leading block has lengths at most one and relative tensor products are good, the levels of
the stage of the block are, naturally in the other indices, the levels of the algebras of the
shape of the maps into the block.

## Main definitions

* `HigherCat.Bridge.leadingLevelsIso`

## Main results

* `HigherCat.Bridge.leadingJoin_leadingLevelsMap`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open CartesianMonoidalCategory (fst snd lift)
open Canon (MultiSimplex NerveSection IsStablyCompositeLevel)
open Canon.MultiSimplex (joinLeadingOp)
open Canon.NerveSection (pairMap)
open Canon.SymmetricMonoidalQuasicategory (leadingShape)

namespace HigherCat.Bridge

variable {r m : ℕ} {a : MultiSimplex r} {v : MultiSimplex (m + 1)} {P : SSet.{0}}
  (S : Canon.SymmetricMonoidalQuasicategory.{u}) {j : Canon.SegalGamma}
  {T : NerveSection (fst ((levelBase (r + m)).obj ((leadingIndex a m).obj v)) P ≫
    baseProjection ((leadingIndex a m).obj v)) ((S.gridDiagram (r + m)).obj j)}

/-- A pairing with a third factor is natural in the first. -/
theorem lift_pairing_natural {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {K K' D D' P X : C} {u : K ⊗ X ⟶ D} {u' : K' ⊗ X ⟶ D'} (f : K' ⟶ K) (g : D' ⟶ D)
    (h : f ▷ X ≫ u = u' ≫ g) :
    (f ▷ P) ▷ X ≫ lift (lift (fst _ _ ≫ fst K P) (snd _ _) ≫ u) (fst _ _ ≫ snd K P) =
      lift (lift (fst _ _ ≫ fst K' P) (snd _ _) ≫ u') (fst _ _ ≫ snd K' P) ≫ g ▷ P := by
  rw [CartesianMonoidalCategory.lift_whiskerRight, Category.assoc, ← h]
  ext
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    ext <;> simp
  · simp

/-- Pulling back along the two ways around a commuting square gives the same section. -/
theorem pullback_pullback_heq {I : Type} [SmallCategory I] {F : I ⥤ SSet.{u}}
    {X X' Y Y' : SSet.{0}} {p : Y ⟶ nerve I} (T : NerveSection p F) {J : X ⟶ Y} {J' : X' ⟶ Y'}
    {μ : Y' ⟶ Y} {ν : X' ⟶ X} (e : ν ≫ J = J' ≫ μ) :
    HEq ((T.pullback μ).pullback J') ((T.pullback J).pullback ν) := by
  have key : ∀ φ φ' : X' ⟶ Y, φ = φ' → HEq (T.pullback φ) (T.pullback φ') := by
    rintro φ _ rfl
    rfl
  exact key _ _ e.symm

/-- The pairs of bases with parameters are natural in the other block. -/
theorem leadingParamMap_natural (P : SSet.{0}) {v' : MultiSimplex (m + 1)} (g : v' ⟶ v) :
    ((levelBase m).map g ▷ P) ▷ nerve (Over a)ᵒᵖ ≫ leadingParamMap a v P =
      leadingParamMap a v' P ≫ (levelBase (r + m)).map ((leadingIndex a m).map g) ▷ P :=
  lift_pairing_natural _ _ (leadingBaseMap_natural a v g)

/-- The pairs of bases of a family moved along a map of parameters. -/
theorem leadingFamilyBlocks_along {P' : SSet.{0}} (ψ : P' ⟶ P) :
    leadingFamilyBlocks S (T.along ψ) =
      (leadingFamilyBlocks S T).pullback (((levelBase m).obj v ◁ ψ) ▷ _) :=
  NerveSection.ext (funext fun _ => funext fun _ => rfl)

/-- The pairs of bases of a family restricted along a map of the other block. -/
theorem leadingFamilyBlocks_restrictBase {v' : MultiSimplex (m + 1)} (g : v' ⟶ v) :
    leadingFamilyBlocks (a := a) (v := v') S
        (T.restrictBase ((levelBase (r + m)).map ((leadingIndex a m).map g))) =
      (leadingFamilyBlocks S T).pullback (((levelBase m).map g ▷ P) ▷ _) :=
  eq_of_heq (pullback_pullback_heq T (leadingParamMap_natural P g))

/-- Splitting beside a block commutes with restriction of the base. -/
theorem leadingSplit_pullback {k : ℕ} {K K' X : SSet.{0}} {q : K ⟶ nerve (MultiSimplex k)ᵒᵖ}
    {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ} (ψ : K' ⟶ K)
    {U : NerveSection (pairMap q p ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j)}
    {U' : NerveSection (pairMap (ψ ≫ q) p ≫ nerveMap (joinLeadingOp k r))
      ((S.gridDiagram (r + k)).obj j)}
    (hU : S.InvertsLeading U) (hU' : S.InvertsLeading U') (e : U' = U.pullback (ψ ▷ X)) :
    S.leadingSplit U' hU' = (S.leadingSplit U hU).pullback ψ :=
  S.leadingJoin_injective ((S.leadingJoin_leadingSplit _ hU').trans
    (e.trans (congrArg (fun R => NerveSection.pullback R (ψ ▷ X))
      (S.leadingJoin_leadingSplit _ hU)).symm))

/-- Splitting beside the block commutes with maps of parameters. -/
theorem leadingSplit_along {P' : SSet.{0}} (ψ : P' ⟶ P)
    (h : S.InvertsLeading (leadingFamilyBlocks S T))
    (h' : S.InvertsLeading (leadingFamilyBlocks S (T.along ψ))) :
    S.leadingSplit (leadingFamilyBlocks S (T.along ψ)) h' =
      (S.leadingSplit (leadingFamilyBlocks S T) h).along ψ :=
  leadingSplit_pullback S ((levelBase m).obj v ◁ ψ) h h' (leadingFamilyBlocks_along S ψ)

/-- Splitting beside the block commutes with maps of the other block. -/
theorem leadingSplit_restrictBase {v' : MultiSimplex (m + 1)} (g : v' ⟶ v)
    (h : S.InvertsLeading (leadingFamilyBlocks S T))
    (h' : S.InvertsLeading (leadingFamilyBlocks (a := a) (v := v') S
      (T.restrictBase ((levelBase (r + m)).map ((leadingIndex a m).map g))))) :
    S.leadingSplit (leadingFamilyBlocks (a := a) (v := v') S
        (T.restrictBase ((levelBase (r + m)).map ((leadingIndex a m).map g)))) h' =
      (S.leadingSplit (leadingFamilyBlocks S T) h).restrictBase ((levelBase m).map g) :=
  leadingSplit_pullback S ((levelBase m).map g ▷ P) h h' (leadingFamilyBlocks_restrictBase S g)

variable (ha : ∀ i, (a i).len ≤ 1) (hm : 1 ≤ m)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 1))

include ha hm hgood

variable (a v j) in
/-- Split beside the block, a level of its stage as one of algebras of its shape. -/
noncomputable def leadingLevelsMap :
    (levelsSpace ((S.gridDiagram (r + m)).obj j)).obj (op ((leadingIndex a m).obj v)) ⟶
      (levelsSpace (((S.shapeAlgebras (leadingShape a)).gridDiagram m).obj j)).obj (op v) where
  app _ := ↾fun t => ⟨S.leadingSplit _ (invertsLeading_leadingFamilyBlocks S t.2),
    (isFamily_leadingFamilyBlocks_iff S (S.leadingJoin_leadingSplit _ _) ha hm hgood).1 t.2⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun t => Subtype.ext
    (leadingSplit_along S (T := t.1) (SSet.stdSimplex.map g.unop)
      (invertsLeading_leadingFamilyBlocks S t.2)
      (invertsLeading_leadingFamilyBlocks S (t.2.along (SSet.stdSimplex.map g.unop))))

/-- Joined again, the split level is the level on the pairs of bases. -/
theorem leadingJoin_leadingLevelsMap {q : SimplexCategoryᵒᵖ}
    (t : ((levelsSpace ((S.gridDiagram (r + m)).obj j)).obj
      (op ((leadingIndex a m).obj v))).obj q) :
    S.leadingJoin ((leadingLevelsMap a v S j ha hm hgood).app q t).1 =
      leadingFamilyBlocks S t.1 :=
  S.leadingJoin_leadingSplit _ (invertsLeading_leadingFamilyBlocks S t.2)

theorem isIso_leadingLevelsMap : IsIso (leadingLevelsMap a v S j ha hm hgood) := by
  have : ∀ q, IsIso ((leadingLevelsMap a v S j ha hm hgood).app q) := fun q => by
    refine (isIso_iff_bijective _).2 ⟨fun t t' h => Subtype.ext ?_, fun s => ?_⟩
    · refine leadingFamilyBlocks_injective S ?_
      rw [← leadingJoin_leadingLevelsMap S ha hm hgood t, h, leadingJoin_leadingLevelsMap]
    · obtain ⟨T, hT⟩ := exists_leadingFamilyBlocks_eq S (S.leadingJoin s.1)
      exact ⟨⟨T, (isFamily_leadingFamilyBlocks_iff S hT.symm ha hm hgood).2 s.2⟩,
        Subtype.ext (S.leadingJoin_injective
          ((leadingJoin_leadingLevelsMap S ha hm hgood _).trans hT))⟩
  exact NatIso.isIso_of_isIso_app _

/-- The split levels are natural in the other indices. -/
theorem leadingLevelsMap_natural {v' : MultiSimplex (m + 1)} (g : v' ⟶ v) :
    (levelsSpace ((S.gridDiagram (r + m)).obj j)).map ((leadingIndex a m).map g).op ≫
        leadingLevelsMap a v' S j ha hm hgood =
      leadingLevelsMap a v S j ha hm hgood ≫
        (levelsSpace (((S.shapeAlgebras (leadingShape a)).gridDiagram m).obj j)).map g.op := by
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_
  have hT := t.2.restrictBase ((levelBase (r + m)).map ((leadingIndex a m).map g))
    (P' := IsStablyCompositeLevel (F := (S.gridDiagram (r + m)).obj j))
    fun _ hs => hs.pullback _ _
  exact leadingSplit_restrictBase S (T := t.1) g (invertsLeading_leadingFamilyBlocks S t.2)
    (invertsLeading_leadingFamilyBlocks S hT)

variable (a m j) in
/-- Beside a block of lengths at most one the levels of its stage are, naturally in the other
indices, the levels of algebras of its shape. -/
noncomputable def leadingLevelsIso :
    (leadingIndex a m).op ⋙ levelsSpace ((S.gridDiagram (r + m)).obj j) ≅
      levelsSpace (((S.shapeAlgebras (leadingShape a)).gridDiagram m).obj j) :=
  NatIso.ofComponents
    (fun v => @asIso _ _ _ _ (leadingLevelsMap a v.unop S j ha hm hgood)
      (isIso_leadingLevelsMap S ha hm hgood))
    fun g => leadingLevelsMap_natural S ha hm hgood g.unop

end HigherCat.Bridge

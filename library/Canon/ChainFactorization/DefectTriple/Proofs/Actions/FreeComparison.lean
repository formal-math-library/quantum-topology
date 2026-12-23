/-
Universal arrows to pairs through a factorisation of the comparison.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.FreePairs

/-!
# Free pairs through an intermediate category

Let the comparison to actions factor as `rF` followed by a functor on an intermediate category,
and let a free object be reached from a vertex `x'` there by an arrow which that functor inverts.
Then the free object is universal to the pairs as soon as the arrows at the image of `x'` whose
module component is the one of the unit, followed by the comparison at `x'`, are universal to
the restriction of actions (Lurie, *Higher algebra*, Corollary 4.7.3.16).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isUniversalArrow_pairs_of_factor`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- Two composable transformations have a composite with the composite components. -/
theorem exists_transformation_comp {K D : SSet.{u}} [Quasicategory D] {f g j : K ⟶ D}
    (a b : K ⊗ Δ[1] ⟶ D) (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g)
    (b₁ : ι₁ ≫ b = j) :
    ∃ (c : K ⊗ Δ[1] ⟶ D) (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = j), ∀ k,
      HomotopyCategory.homMk (component a a₀ a₁ k).toTruncated ≫
          HomotopyCategory.homMk (component b b₀ b₁ k).toTruncated =
        HomotopyCategory.homMk (component c c₀ c₁ k).toTruncated := by
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls a a₀ a₁ ≫ MapEdge.cls b b₀ b₁)
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 hc.symm
  refine ⟨c, c₀, c₁, fun k => ?_⟩
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀)
    (b₁ := b₁) (c₀ := c₀) (c₁ := c₁) h₂ h₀ h₁ k
  exact Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated

variable {M T An Ad A₁ Act : SSet.{u}} {fd : Act ⟶ Ad} {rA : Act ⟶ A₁} {g : An ⟶ A₁}
  {rn : M ⟶ An} {rd : M ⟶ Ad} {rF : M ⟶ T} {PT : T ⟶ Act} {sp mk : T ⟶ Ad}

/-- **Universal arrows to pairs through an intermediate category**: `sp` stands for the split
values, `mk` for the values without tags, which `a` compares and the comparison `PT` keeps. -/
theorem exists_isUniversalArrow_pairs_of_factor [Quasicategory M] [Quasicategory T]
    [Quasicategory An] [Quasicategory Ad] [Quasicategory A₁] [Quasicategory Act]
    (hI : InfinityCat.IsIsofibration (lift fd rA))
    (a : T ⊗ Δ[1] ⟶ Ad) (a₀ : ι₀ ≫ a = sp) (a₁ : ι₁ ≫ a = mk)
    (ha : ∀ y, IsIso (HomotopyCategory.homMk (component a a₀ a₁ (rF.app _ y)).toTruncated))
    (b : T ⊗ Δ[1] ⟶ Ad) (b₀ : ι₀ ≫ b = mk) (b₁ : ι₁ ≫ b = PT ≫ fd)
    (hb : IsInvertibleTransformation b)
    (c : M ⊗ Δ[1] ⟶ Ad) (c₀ : ι₀ ≫ c = rd) (c₁ : ι₁ ≫ c = rF ≫ sp)
    (hc : IsInvertibleTransformation c)
    {Φ : M ⟶ pullback rA g} (hΦ : Φ ≫ pairsForget fd rA g = lift rn rd)
    (hω : AreNaturallyEquivalent (rF ≫ PT) (Φ ≫ pullback.fst rA g))
    {x : (An ⊗ Ad : SSet.{u}) _⦋0⦌} {y : M _⦋0⦌} {e : Edge x ((lift rn rd).app _ y)}
    (he : IsUniversalArrow (lift rn rd) e) (hA : IsInvertibleEdge (e.map (fst An Ad)))
    {x' : T _⦋0⦌} (e₂ : Edge x' (rF.app _ y)) (he₂ : IsInvertibleEdge (e₂.map PT))
    (i : Edge ((snd An Ad).app _ x) (sp.app _ x'))
    (hi : HomotopyCategory.homMk (e.map (snd An Ad)).toTruncated ≫
        HomotopyCategory.homMk (component c c₀ c₁ y).toTruncated =
      HomotopyCategory.homMk i.toTruncated ≫ HomotopyCategory.homMk (e₂.map sp).toTruncated)
    (hu : ∀ u : Edge ((pairsBase g).app _ x) ((lift fd rA).app _ (PT.app _ x')),
      IsInvertibleEdge (u.map (snd Ad A₁)) →
      HomotopyCategory.homMk i.toTruncated ≫
          HomotopyCategory.homMk (component a a₀ a₁ x').toTruncated ≫
          HomotopyCategory.homMk (component b b₀ b₁ x').toTruncated =
        HomotopyCategory.homMk (u.map (fst Ad A₁)).toTruncated →
      IsUniversalArrow (lift fd rA) u) :
    ∃ (y : M _⦋0⦌) (e' : Edge x ((Φ ≫ pairsForget fd rA g).app _ y)),
      IsUniversalArrow (Φ ≫ pairsForget fd rA g) e' ∧
        IsUniversalArrow (pairsForget fd rA g) (d := Φ.app _ y) e' := by
  -- the comparison of the second restriction with the one of the actions
  obtain ⟨n, n₀, n₁, hn⟩ := exists_transformation_comp a b a₀ a₁ b₀ b₁
  obtain ⟨h, h₀, h₁, hh⟩ := exists_transformation_comp c (rF ▷ Δ[1] ≫ n) c₀ c₁
    (show ι₀ ≫ rF ▷ Δ[1] ≫ n = rF ≫ sp by rw [← n₀]; rfl)
    (show ι₁ ≫ rF ▷ Δ[1] ≫ n = (rF ≫ PT) ≫ fd by rw [Category.assoc, ← n₁]; rfl)
  have hrn : ∀ k, component (rF ▷ Δ[1] ≫ n) (f := rF ≫ sp) (g := (rF ≫ PT) ≫ fd)
      (by rw [← n₀]; rfl) (by rw [Category.assoc, ← n₁]; rfl) k =
        component n n₀ n₁ (rF.app _ k) := fun k => by
    refine Edge.ext (congrArg SSet.yonedaEquiv ?_)
    rw [lift_whiskerRight_assoc, const_comp]
  have hna : ∀ y, IsIso (HomotopyCategory.homMk
      (component n n₀ n₁ (rF.app _ y)).toTruncated) := fun y => by
    rw [← hn]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (ha y)
      ((MapEdge.isInvertibleTransformation_iff b b₀ b₁).1 hb _)
  have hhi : IsInvertibleTransformation h :=
    (MapEdge.isInvertibleTransformation_iff h h₀ h₁).2 fun k => by
      rw [← hh, hrn]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        ((MapEdge.isInvertibleTransformation_iff c c₀ c₁).1 hc k) (hna k)
  refine exists_isUniversalArrow_pairs hI h h₀ h₁ hhi hΦ hω he hA fun u huA huB => ?_
  -- move to the image of `x'` along the inverted arrow
  have := hI.2.1
  let π := lift fd rA
  let w := e₂.map PT
  have hw : IsIso (HomotopyCategory.homMk w.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class _).1 he₂
  obtain ⟨γ, hγ⟩ := TwoCells.exists_homMk_eq (inv (HomotopyCategory.homMk w.toTruncated))
  have : IsIso (HomotopyCategory.homMk γ.toTruncated) := by
    rw [hγ]
    exact IsIso.inv_isIso
  obtain ⟨u', hu'⟩ := TwoCells.exists_homMk_eq (E := (Ad ⊗ A₁ : SSet.{u}))
    (x := (pairsBase g).app _ x) (y := π.app _ (PT.app _ x'))
    (HomotopyCategory.homMk u.toTruncated ≫
      (mapHomotopyCategory ((truncation 2).map π)).map (HomotopyCategory.homMk γ.toTruncated))
  have hwγ : HomotopyCategory.homMk (γ.map π).toTruncated ≫
      HomotopyCategory.homMk (w.map π).toTruncated = 𝟙 _ :=
    ((Functor.map_comp (mapHomotopyCategory ((truncation 2).map π)) _ _).symm.trans
      (congrArg (mapHomotopyCategory ((truncation 2).map π)).map
        ((congrArg (· ≫ _) hγ).trans (IsIso.inv_hom_id _)))).trans
      (CategoryTheory.Functor.map_id _ _)
  have key : ∀ (e' : Edge ((pairsBase g).app _ x) (π.app _ (PT.app _ (rF.app _ y)))),
      HomotopyCategory.homMk u'.toTruncated ≫ HomotopyCategory.homMk (w.map π).toTruncated =
        HomotopyCategory.homMk e'.toTruncated →
      IsUniversalArrow π u' → IsUniversalArrow π e' := fun e' hue hu'' =>
    hu''.of_homMk_eq w hue
  refine key u ?_ (hu u' ?_ ?_)
  rotate_left
  · refine (isInvertibleEdge_iff_isIso_class _).2 ?_
    have := (isInvertibleEdge_iff_isIso_class _).1 huA
    let Ps := mapHomotopyCategory ((truncation 2).map (snd Ad A₁))
    change IsIso (Ps.map (HomotopyCategory.homMk u'.toTruncated))
    exact (congrArg IsIso ((congrArg Ps.map hu').trans (Functor.map_comp Ps _ _))).mpr
      (@IsIso.comp_isIso _ _ _ _ _ _ _ this (@Functor.map_isIso _ _ _ _ _ _ Ps _
        (@Functor.map_isIso _ _ _ _ _ _ (mapHomotopyCategory ((truncation 2).map π)) _ ‹_›)))
  · let P₁ := mapHomotopyCategory ((truncation 2).map (fst Ad A₁))
    let Pd := mapHomotopyCategory ((truncation 2).map fd)
    let b' := HomotopyCategory.homMk (component b b₀ b₁ x').toTruncated
    let a' := HomotopyCategory.homMk (component a a₀ a₁ x').toTruncated
    have hBc : HomotopyCategory.homMk (component h h₀ h₁ y).toTruncated =
        HomotopyCategory.homMk (component c c₀ c₁ y).toTruncated ≫
          HomotopyCategory.homMk (component a a₀ a₁ (rF.app _ y)).toTruncated ≫
          HomotopyCategory.homMk (component b b₀ b₁ (rF.app _ y)).toTruncated :=
      (hh y).symm.trans (congrArg (_ ≫ ·)
        ((congrArg (fun E => HomotopyCategory.homMk (Edge.toTruncated E)) (hrn y)).trans
          (hn _).symm))
    have hsa := homMk_component_square a a₀ a₁ e₂
    have hsb := homMk_component_square b b₀ b₁ e₂
    have hB : HomotopyCategory.homMk (u.map (fst Ad A₁)).toTruncated =
        HomotopyCategory.homMk i.toTruncated ≫ a' ≫ b' ≫
          HomotopyCategory.homMk (e₂.map (PT ≫ fd)).toTruncated :=
      huB.symm.trans ((congrArg (_ ≫ ·) hBc).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hi).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hsa.symm).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hsb.symm)))))))))
    have hwd : HomotopyCategory.homMk (e₂.map (PT ≫ fd)).toTruncated ≫
        Pd.map (HomotopyCategory.homMk γ.toTruncated) = 𝟙 _ :=
      ((Functor.map_comp Pd _ _).symm.trans (congrArg Pd.map
        ((congrArg (_ ≫ ·) hγ).trans (IsIso.hom_inv_id _)))).trans
          (CategoryTheory.Functor.map_id _ _)
    exact ((congrArg P₁.map hu').trans ((Functor.map_comp P₁ _ _).trans
      ((congrArg (· ≫ _) hB).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) hwd).trans (Category.comp_id _)))))))))).symm
  · exact ((congrArg (· ≫ _) hu').trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) hwγ).trans (Category.comp_id _))

end FieldTheoryResults.DefectTriple

end

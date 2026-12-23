/-
Universal arrows to pairs from a universal component at the module.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.PairUniversalArrows
import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Free pairs

Let a comparison to actions agree with a second restriction up to a natural equivalence `h`, and
let `e` be a universal arrow to the two restrictions, invertible at the first.  The image of `e` is
universal to the pairs, for every lift of the comparison to them, as soon as the arrows with
invertible algebra component and with module component that of `e` followed by `h` are universal
to the restriction of actions: a change of the lift moves the module component by an automorphism
of the restriction, which an automorphism of the free object absorbs (Lurie, *Higher algebra*,
Corollary 4.7.3.16).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isUniversalArrow_pairs`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {M An Ad A₁ Act : SSet.{u}} {fd : Act ⟶ Ad} {rA : Act ⟶ A₁} {g : An ⟶ A₁}
  {rn : M ⟶ An} {rd : M ⟶ Ad} {Ψ : M ⟶ Act}

/-- **A universal arrow to the two restrictions is universal to the pairs** when the arrows with
the same module component, moved along the comparison, are universal to the restriction of
actions. -/
theorem exists_isUniversalArrow_pairs [Quasicategory M] [Quasicategory An] [Quasicategory Ad]
    [Quasicategory A₁] (hI : InfinityCat.IsIsofibration (lift fd rA)) (h : M ⊗ Δ[1] ⟶ Ad)
    (h₀ : ι₀ ≫ h = rd) (h₁ : ι₁ ≫ h = Ψ ≫ fd) (hh : IsInvertibleTransformation h)
    {Φ : M ⟶ pullback rA g} (hΦ : Φ ≫ pairsForget fd rA g = lift rn rd)
    (hω : AreNaturallyEquivalent Ψ (Φ ≫ pullback.fst rA g)) {x : (An ⊗ Ad : SSet.{u}) _⦋0⦌}
    {y : M _⦋0⦌} {e : Edge x ((lift rn rd).app _ y)} (he : IsUniversalArrow (lift rn rd) e)
    (hA : IsInvertibleEdge (e.map (fst An Ad)))
    (hu : ∀ u : Edge ((pairsBase g).app _ x) ((lift fd rA).app _ (Ψ.app _ y)),
      IsInvertibleEdge (u.map (snd Ad A₁)) →
      HomotopyCategory.homMk (e.map (snd An Ad)).toTruncated ≫
          HomotopyCategory.homMk (component h h₀ h₁ y).toTruncated =
        HomotopyCategory.homMk (u.map (fst Ad A₁)).toTruncated →
      IsUniversalArrow (lift fd rA) u) :
    ∃ (y : M _⦋0⦌) (e' : Edge x ((Φ ≫ pairsForget fd rA g).app _ y)),
      IsUniversalArrow (Φ ≫ pairsForget fd rA g) e' ∧
        IsUniversalArrow (pairsForget fd rA g) (d := Φ.app _ y) e' := by
  have hd' : (Φ ≫ pullback.fst rA g) ≫ fd = rd := by
    simpa using congrArg (· ≫ snd An Ad) hΦ
  subst hd'
  have := hI.1
  have : Quasicategory (An ⊗ Ad : SSet.{u}) := quasicategory_tensorObj _ _
  have : Quasicategory (Ad ⊗ A₁ : SSet.{u}) := hI.2.1
  let e' : Edge x ((Φ ≫ pairsForget fd rA g).app _ y) :=
    e.ofEq rfl (congrArg (fun φ : M ⟶ An ⊗ Ad => φ.app _ y) hΦ.symm)
  have key : ∀ {F' : M ⟶ An ⊗ Ad} (hF : lift rn ((Φ ≫ pullback.fst rA g) ≫ fd) = F'),
      IsUniversalArrow F' (e.ofEq rfl (congrArg (fun φ : M ⟶ An ⊗ Ad => φ.app _ y) hF)) := by
    rintro _ rfl
    exact he
  refine ⟨y, e', key hΦ.symm, ?_⟩
  -- the lift of the comparison and its twist of the module
  let Φ' : M ⟶ Act := Φ ≫ pullback.fst rA g
  let π := lift fd rA
  obtain ⟨k, k₀, k₁, hk⟩ := hω
  let w : Edge (Ψ.app _ y) (Φ'.app _ y) := component k k₀ k₁ y
  have hw : IsInvertibleEdge w :=
    (isInvertibleEdge_iff_isIso_class w).2 ((MapEdge.isInvertibleTransformation_iff k k₀ k₁).1 hk y)
  let T₁ : M ⊗ Δ[1] ⟶ An ⊗ Ad := lift (fst _ _ ≫ rn) h
  let T₂ : M ⊗ Δ[1] ⟶ An ⊗ Ad := lift (fst _ _ ≫ rn) (k ≫ fd)
  have hT₁₀ : ι₀ ≫ T₁ = lift rn (Φ' ≫ fd) := by
    rw [comp_lift, ι₀_fst_assoc, h₀]
  have hT₁₁ : ι₁ ≫ T₁ = lift rn (Ψ ≫ fd) := by
    rw [comp_lift, ι₁_fst_assoc, h₁]
  have hT₂₀ : ι₀ ≫ T₂ = lift rn (Ψ ≫ fd) := by
    rw [comp_lift, ι₀_fst_assoc, ← Category.assoc, k₀]
  have hT₂₁ : ι₁ ≫ T₂ = lift rn (Φ' ≫ fd) := by
    rw [comp_lift, ι₁_fst_assoc, ← Category.assoc, k₁]
  obtain ⟨v₁, hv₁⟩ := TwoCells.exists_homMk_eq (E := (An ⊗ Ad : SSet.{u}))
    (x := x) (y := (lift rn (Ψ ≫ fd)).app _ y) (HomotopyCategory.homMk e.toTruncated ≫
    HomotopyCategory.homMk (component T₁ hT₁₀ hT₁₁ y).toTruncated)
  have huv₁ : IsUniversalArrow (lift rn (Ψ ≫ fd)) v₁ :=
    he.of_isInvertibleTransformation hT₁₀ hT₁₁ (hh.lift rn)
      (η := component T₁ hT₁₀ hT₁₁ y) rfl hv₁.symm
  obtain ⟨v₂, hv₂⟩ := TwoCells.exists_homMk_eq (E := (An ⊗ Ad : SSet.{u}))
    (x := x) (y := (lift rn (Φ' ≫ fd)).app _ y) (HomotopyCategory.homMk v₁.toTruncated ≫
    HomotopyCategory.homMk (component T₂ hT₂₀ hT₂₁ y).toTruncated)
  have huv₂ : IsUniversalArrow (lift rn (Φ' ≫ fd)) v₂ :=
    huv₁.of_isInvertibleTransformation hT₂₀ hT₂₁ ((hk.image fd).lift rn)
      (η := component T₂ hT₂₀ hT₂₁ y) rfl hv₂.symm
  obtain ⟨γ, hγi, hγ⟩ := he.exists_iso huv₂
  -- the arrow at the value of the comparison
  let e'' : Edge ((pairsBase g).app _ x) (π.app _ (Φ'.app _ y)) :=
    (e'.map (pairsBase g)).ofEq rfl
      (congrArg (fun φ : pullback rA g ⟶ Ad ⊗ A₁ => φ.app _ (Φ.app _ y))
        (isPullback_pairsForget fd rA g).w.symm)
  refine isUniversalArrow_pairsForget hI e'
    (isInvertibleEdge_of_edge_eq (f := e.map (fst An Ad)) rfl hA) (e' := e'') rfl ?_
  have := (isInvertibleEdge_iff_isIso_class w).1 hw
  have : IsIso (HomotopyCategory.homMk (γ.map Φ').toTruncated) := isIso_homMk_map Φ' γ
  obtain ⟨γ₀, hγ₀⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk (γ.map Φ').toTruncated ≫
    inv (HomotopyCategory.homMk w.toTruncated))
  have : IsIso (HomotopyCategory.homMk γ₀.toTruncated) := hγ₀ ▸ inferInstance
  obtain ⟨u, hu'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e''.toTruncated ≫
    (mapHomotopyCategory ((truncation 2).map π)).map (HomotopyCategory.homMk γ₀.toTruncated))
  obtain ⟨γ₁, hγ₁⟩ := TwoCells.exists_homMk_eq (inv (HomotopyCategory.homMk γ₀.toTruncated))
  have hγ₁i : IsIso (HomotopyCategory.homMk γ₁.toTruncated) := by
    rw [hγ₁]
    exact IsIso.inv_isIso
  refine IsUniversalArrow.of_homMk_eq (e' := e'') (e := u) (hu u ?_ ?_) γ₁ ?_
  · refine (isInvertibleEdge_iff_isIso_class _).2 ?_
    have : IsIso (HomotopyCategory.homMk (e''.map (snd Ad A₁)).toTruncated) :=
      (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_of_edge_eq
        (f := (e.map (fst An Ad)).map g) rfl (hA.map g))
    change IsIso ((mapHomotopyCategory ((truncation 2).map (snd Ad A₁))).map
      (HomotopyCategory.homMk u.toTruncated))
    exact (congrArg IsIso ((congrArg (mapHomotopyCategory ((truncation 2).map (snd Ad A₁))).map
      hu').trans (Functor.map_comp _ _ _))).mpr
        (@IsIso.comp_isIso _ _ _ _ _ _ _ this
          (Functor.map_isIso _ ((mapHomotopyCategory ((truncation 2).map π)).map
            (HomotopyCategory.homMk γ₀.toTruncated))))
  · let Pd := mapHomotopyCategory ((truncation 2).map fd)
    let Ps := mapHomotopyCategory ((truncation 2).map (snd An Ad))
    have key : HomotopyCategory.homMk (e.map (snd An Ad)).toTruncated ≫
        HomotopyCategory.homMk (component h h₀ h₁ y).toTruncated ≫
          Pd.map (HomotopyCategory.homMk w.toTruncated) =
        HomotopyCategory.homMk (e.map (snd An Ad)).toTruncated ≫
          Pd.map (HomotopyCategory.homMk (γ.map Φ').toTruncated) := by
      have h₂ := (Functor.map_comp Ps _ _).symm.trans ((congrArg Ps.map
        (hγ.trans (hv₂.trans (congrArg (· ≫ _) hv₁)))).trans ((Functor.map_comp Ps _ _).trans
          (congrArg (· ≫ _) (Functor.map_comp Ps _ _))))
      exact (h₂.trans (Category.assoc _ _ _)).symm
    have := Functor.map_isIso Pd (HomotopyCategory.homMk w.toTruncated)
    refine Eq.trans ?_ ((congrArg (mapHomotopyCategory ((truncation 2).map (fst Ad A₁))).map
      hu').trans (Functor.map_comp _ _ _)).symm
    refine Eq.trans ?_ (congrArg (HomotopyCategory.homMk (e.map (snd An Ad)).toTruncated ≫ ·)
      ((congrArg Pd.map hγ₀).trans ((Functor.map_comp _ _ _).trans
        (congrArg (_ ≫ ·) (Functor.map_inv Pd _)))).symm :)
    exact ((@IsIso.eq_comp_inv _ _ _ _ _ _ this _ _).2
      ((Category.assoc _ _ _).trans key)).trans (Category.assoc _ _ _)
  · refine ((congrArg (· ≫ (mapHomotopyCategory ((truncation 2).map π)).map
      (HomotopyCategory.homMk γ₁.toTruncated)) hu').trans (Category.assoc _ _ _)).trans ?_
    refine (congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
      (congrArg (mapHomotopyCategory ((truncation 2).map π)).map
        ((congrArg (_ ≫ ·) hγ₁).trans (IsIso.hom_inv_id _))))).trans ?_
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

end FieldTheoryResults.DefectTriple

end

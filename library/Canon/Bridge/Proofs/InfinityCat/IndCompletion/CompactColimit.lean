import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.Filtered.CompactCriterion
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.MappingSpaces.FatSliceFibre
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Mapping spaces from a compact object into a filtered colimit

Let a functor `F` carry a colimit cocone of a small filtered diagram `p` to a colimit cocone and
let `x` and `F x` be compact.  If `F` is a homotopy equivalence on the mapping spaces from `x` to
every value of `p`, it is one on the mapping space to the apex: both arrow families over the
cocone are weakly equivalent to their parts over the diagram and over the apex.

See more: Lurie, *Higher topos theory*, proof of Proposition 5.3.5.11.

## Main results

* `InfinityCat.isHomotopyEquivalence_mapSpaceMap_of_isCardinalCompact`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits Cardinal
open SSet hiding Homotopy

namespace InfinityCat

variable {X Y K : SSet.{u}}

/-- A map carries comma objects to comma objects, composing their cylinders with it. -/
theorem exists_commaMap {A W : SSet.{u}} (F : X ⟶ Y) {p : A ⟶ X} {q : W ⟶ X} {p' : A ⟶ Y}
    {q' : W ⟶ Y} (hp : p ≫ F = p') (hq : q ≫ F = q') :
    ∃ m : comma p q ⟶ comma p' q', m ≫ comma.toProd p' q' = comma.toProd p q ∧
      ∀ {T : SSet.{u}} (k : T ⟶ comma p q), commaCylinder (k ≫ m) = commaCylinder k ≫ F := by
  obtain ⟨m, hm, hmp⟩ := exists_commaCylinder_eq (p := p') (q := q') (comma.toProd p q)
    (commaCylinder (𝟙 _) ≫ F)
    (by rw [← Category.assoc, ι₀_commaCylinder, Category.id_comp, Category.assoc, Category.assoc,
      hp])
    (by rw [← Category.assoc, ι₁_commaCylinder, Category.id_comp, Category.assoc, Category.assoc,
      hq])
  refine ⟨m, hmp, fun k ↦ ?_⟩
  rw [commaCylinder_comp, hm, ← Category.assoc, ← commaCylinder_comp, Category.comp_id]

/-- The mapping space from `x` to `q w` is the fibre over `w` of the comma object of `x` and
`q`. -/
theorem exists_isPullback_homSpace_comma {W : SSet.{u}} (x : X _⦋0⦌) (q : W ⟶ X) (w : W _⦋0⦌)
    {y : X _⦋0⦌} (hy : q.app _ w = y) :
    ∃ J : homSpace X x y ⟶ comma (SSet.const (X := (Δ[0] : SSet.{u})) x) q,
      IsPullback J (stdSimplex.isTerminalObj₀.from _) (comma.toProd _ q ≫ snd _ _)
          (SSet.const w : (Δ[0] : SSet.{u}) ⟶ W) ∧
        ∀ {T : SSet.{u}} (k : T ⟶ homSpace X x y),
          commaCylinder (k ≫ J) = (β_ _ _).hom ≫ homSpaceCylinder k := by
  have hc : ∀ T : SSet.{u}, (SSet.const w : T ⟶ W) ≫ q = SSet.const y := fun T ↦ by
    rw [SSet.const_comp, hy]
  obtain ⟨J, hJ, hJp⟩ := exists_commaCylinder_eq (p := SSet.const (X := (Δ[0] : SSet.{u})) x)
    (q := q) (CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from (homSpace X x y))
      (SSet.const w))
    ((β_ _ _).hom ≫ homSpaceCylinder (𝟙 (homSpace X x y)))
    (by rw [reassoc_of% altSliceOver.ι₀_braiding, lift_const_zero_homSpaceCylinder,
      SSet.comp_const, SSet.comp_const])
    (by rw [reassoc_of% altSliceOver.ι₁_braiding, lift_const_one_homSpaceCylinder,
      lift_snd_assoc, hc])
  have hJk : ∀ {T : SSet.{u}} (k : T ⟶ homSpace X x y),
      commaCylinder (k ≫ J) = (β_ _ _).hom ≫ homSpaceCylinder k := fun k ↦ by
    rw [commaCylinder_comp, hJ, BraidedCategory.braiding_naturality_left_assoc,
      ← homSpaceCylinder_comp, Category.comp_id]
  have hw : J ≫ comma.toProd _ q ≫ snd _ _ = SSet.const w := by
    rw [reassoc_of% hJp, lift_snd]
  have hsurj : ∀ {T : SSet.{u}} (z : T ⟶ comma (SSet.const (X := (Δ[0] : SSet.{u})) x) q),
      z ≫ comma.toProd _ q ≫ snd _ _ = SSet.const w → ∃ k : T ⟶ homSpace X x y, k ≫ J = z := by
    intro T z hz
    obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq ((β_ _ _).hom ≫ commaCylinder z)
      (by rw [← altSliceOver.ι₀_braiding, Category.assoc, SymmetricCategory.symmetry_assoc,
        ι₀_commaCylinder, SSet.comp_const, SSet.comp_const, SSet.comp_const])
      (by rw [← altSliceOver.ι₁_braiding, Category.assoc, SymmetricCategory.symmetry_assoc,
        ι₁_commaCylinder, reassoc_of% hz, hc])
    refine ⟨k, comma_hom_ext ((hJk k).trans (by rw [hk, SymmetricCategory.symmetry_assoc]))
      (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)⟩
    rw [Category.assoc, Category.assoc, Category.assoc, hz, hw, SSet.comp_const]
  have hinj : ∀ {T : SSet.{u}} (k k' : T ⟶ homSpace X x y), k ≫ J = k' ≫ J → k = k' := by
    intro T k k' e
    refine homSpaceCylinder_injective ((cancel_epi (β_ T Δ[1]).hom).1 ?_)
    rw [← hJk, e, hJk]
  refine ⟨J, IsPullback.of_isLimit' ⟨by rw [hw, SSet.comp_const]⟩
    (PullbackCone.IsLimit.mk _
      (fun s ↦ (hsurj s.fst (by rw [s.condition, SSet.comp_const])).choose)
      (fun s ↦ (hsurj s.fst (by rw [s.condition, SSet.comp_const])).choose_spec)
      (fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) fun s n hn _ ↦ hinj _ _ (hn.trans
        (hsurj s.fst (by rw [s.condition, SSet.comp_const])).choose_spec.symm)),
    fun k ↦ hJk k⟩

/-- On the fibres of comma objects a map is its map of mapping spaces. -/
theorem exists_fibre_comma_map {W : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌) {q : W ⟶ X} {q' : W ⟶ Y}
    (m : comma (SSet.const (X := (Δ[0] : SSet.{u})) x) q ⟶
      comma (SSet.const (X := (Δ[0] : SSet.{u})) (F.app _ x)) q')
    (hmp : m ≫ comma.toProd _ q' = comma.toProd _ q)
    (hm : ∀ {T : SSet.{u}} (k : T ⟶ comma (SSet.const (X := (Δ[0] : SSet.{u})) x) q),
      commaCylinder (k ≫ m) = commaCylinder k ≫ F)
    (w : W _⦋0⦌) {y : X _⦋0⦌} (hy : q.app _ w = y) (hy' : q'.app _ w = F.app _ y) :
    ∃ (J : homSpace X x y ⟶ comma (SSet.const (X := (Δ[0] : SSet.{u})) x) q)
      (J' : homSpace Y (F.app _ x) (F.app _ y) ⟶
        comma (SSet.const (X := (Δ[0] : SSet.{u})) (F.app _ x)) q'),
      IsPullback J (stdSimplex.isTerminalObj₀.from _) (comma.toProd _ q ≫ snd _ _)
          (SSet.const w : (Δ[0] : SSet.{u}) ⟶ W) ∧
        IsPullback J' (stdSimplex.isTerminalObj₀.from _) (comma.toProd _ q' ≫ snd _ _)
          (SSet.const w : (Δ[0] : SSet.{u}) ⟶ W) ∧
        J ≫ m = mapSpaceMap F x y ≫ J' := by
  obtain ⟨J, hJ, hJk⟩ := exists_isPullback_homSpace_comma x q w hy
  obtain ⟨J', hJ', hJk'⟩ := exists_isPullback_homSpace_comma (F.app _ x) q' w hy'
  let M : homSpace X x y ⟶ homSpace Y (F.app _ x) (F.app _ y) := mapSpaceMap F x y
  refine ⟨J, J', hJ, hJ', comma_hom_ext ?_ ?_⟩
  · have e := hJk (𝟙 _)
    rw [Category.id_comp] at e
    refine Eq.trans ?_ (hJk' M).symm
    rw [hm, e, Category.assoc]
    refine congrArg ((β_ _ _).hom ≫ ·) (Eq.symm ?_)
    refine Eq.trans (congrArg MonoidalClosed.uncurry ?_)
      (MonoidalClosed.uncurry_natural_right _ _)
    exact (pullback.lift_fst _ _ _).trans (congrArg (· ≫ _) (Category.id_comp _).symm)
  · refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp only [Category.assoc]
    rw [reassoc_of% hmp, hJ.w, SSet.comp_const]
    exact ((congrArg (M ≫ ·) (hJ'.w.trans (SSet.comp_const _ _))).trans
      (SSet.comp_const _ _)).symm

/-- The ends of a cylinder have the same class. -/
theorem homotopyClass_mk_eq {A B : SSet.{u}} {f g : A ⟶ B} (H : A ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = f)
    (h₁ : ι₁ ≫ H = g) : HigherCat.HomotopyClass.mk f = HigherCat.HomotopyClass.mk g := by
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy (RelativeMorphism.Homotopy.mk H h₀ h₁ ?_)
  ext n ⟨⟨x, hx⟩, _⟩
  exact hx.elim

/-- A map of left fibrations that is a weak equivalence on the fibres over the values of `ι` is
one on the base changes along `ι`. -/
theorem isWeakEquivalence_map_of_fibres {A A' S T : SSet.{u}} {z : A ⟶ S} {z' : A' ⟶ S}
    (hz : leftFibrations z) (hz' : leftFibrations z') (m : A ⟶ A') (hm : m ≫ z' = z) (ι : T ⟶ S)
    (h : ∀ b : T _⦋0⦌, ∃ (H H' : SSet.{u}) (J : H ⟶ A) (J' : H' ⟶ A') (M : H ⟶ H'),
      IsPullback J (stdSimplex.isTerminalObj₀.from _) z
          (SSet.const (ι.app _ b) : (Δ[0] : SSet.{u}) ⟶ S) ∧
        IsPullback J' (stdSimplex.isTerminalObj₀.from _) z'
          (SSet.const (ι.app _ b) : (Δ[0] : SSet.{u}) ⟶ S) ∧
        HigherCat.IsWeakEquivalence M ∧ J ≫ m = M ≫ J') :
    HigherCat.IsWeakEquivalence (pullback.map z ι z' ι m (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hm.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  set m₀ := pullback.map z ι z' ι m (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hm.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) with hm₀
  obtain ⟨g, -, ⟨Φ, hΦ₀, hΦ₁, -⟩, Ψ, hΨ₀, hΨ₁, -⟩ :=
    SSet.leftFibrations.exists_inverse_over
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback z ι) hz)
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback z' ι) hz')
      m₀ ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) fun b ↦ by
    obtain ⟨H, H', J, J', M, hJ, hJ', hM, hJm⟩ := h b
    have h₁ := (IsPullback.of_hasPullback (pullback.snd z ι)
      (SSet.const b : (Δ[0] : SSet.{u}) ⟶ T)).paste_horiz (IsPullback.of_hasPullback z ι)
    have h₂ := (IsPullback.of_hasPullback (pullback.snd z' ι)
      (SSet.const b : (Δ[0] : SSet.{u}) ⟶ T)).paste_horiz (IsPullback.of_hasPullback z' ι)
    rw [SSet.const_comp] at h₁ h₂
    refine (HigherCat.isWeakEquivalence_of_isIso (hJ.isoIsPullback _ _ h₁).hom).of_comp_left ?_
    convert hM.comp (HigherCat.isWeakEquivalence_of_isIso (hJ'.isoIsPullback _ _ h₂).hom) using 1
    refine h₂.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc]
    rw [IsPullback.isoIsPullback_hom_fst, pullback.lift_fst_assoc, Category.assoc, hm₀,
      pullback.lift_fst, ← Category.assoc (pullback.fst (pullback.snd z ι) _) (pullback.fst z ι) m,
      IsPullback.isoIsPullback_hom_fst_assoc, hJm]
  exact HigherCat.isWeakEquivalence_of_homotopyInverse m₀ g
    (homotopyClass_mk_eq Φ hΦ₀ hΦ₁) (homotopyClass_mk_eq Ψ hΨ₀ hΨ₁).symm

variable [Quasicategory X] [Quasicategory Y]

/-- A functor that keeps a small filtered colimit and is a homotopy equivalence on the mapping
spaces from a compact object with compact image to the values of the diagram is one on the
mapping space to the apex. -/
theorem isHomotopyEquivalence_mapSpaceMap_of_isCardinalCompact (F : X ⟶ Y) (x : X _⦋0⦌)
    (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) (hFx : SSet.IsCardinalCompact.{w} ℵ₀ (F.app _ x))
    (hKs : ∀ n, Small.{w} (K.obj n)) (hK : SSet.IsCardinalFiltered.{w} ℵ₀ K) {p : K ⟶ X}
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c) (hF : MapsToColimit F c)
    (h : ∀ k : K _⦋0⦌,
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x (p.app _ k))) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap F x (coconeApex c)) := by
  -- compactness: the arrows over the diagram are all the arrows over the cocone
  have key : ∀ {Z : SSet.{u}} [Quasicategory Z] (z : Z _⦋0⦌) (g : K ⊗ Δ[1] ⟶ Z) (r : K ⟶ Z)
      (d : (coconeSpace r) _⦋0⦌), coconeCylinder d = g → SSet.IsColimitCocone d →
      SSet.IsCardinalCompact.{w} ℵ₀ z →
        HigherCat.IsWeakEquivalence (pullback.fst (legProj z g) ι₀) := by
    intro Z _ z g r d hg hd hz
    obtain rfl : ι₀ ≫ g = r := by rw [← hg, ι₀_coconeCylinder]
    exact (isWeakEquivalence_legArrows_iff z g d hg).1 (hz K hKs _ d hK hd)
  let a := coconeApex c
  let h₁ := coconeCylinder c
  let h₂ := h₁ ≫ F
  have hy₁ : ι₁ ≫ h₁ = SSet.const a := ι₁_coconeCylinder c
  have hy₂ : ι₁ ≫ h₂ = SSet.const (F.app _ a) := ι₁_comp_comp_eq_const F hy₁
  have hw₁ := key x h₁ p c rfl hc hx
  have hw₂ := key (F.app _ x) h₂ _ _ (coconeCylinder_coconeSpaceMap F p c)
    ((mapsToColimit_iff F c).1 hF) hFx
  obtain ⟨m, hmp, hm⟩ := exists_commaMap F (q := legMap h₁) (q' := legMap h₂)
    (SSet.const_comp (X := (Δ[0] : SSet.{u})) x F) (Category.assoc _ _ _)
  have hmz : m ≫ legProj (F.app _ x) h₂ = legProj x h₁ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) hmp)
  let T : SSet.{u} := (Δ[0] : SSet.{u}) ⊗ K
  -- over the diagram the map is a weak equivalence, fibre by fibre
  let m₀ := pullback.map (legProj x h₁) (ι₀ : T ⟶ _) (legProj (F.app _ x) h₂) ι₀ m (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans hmz.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hm₀ : HigherCat.IsWeakEquivalence m₀ :=
    isWeakEquivalence_map_of_fibres (leftFibrations_comma_const_snd _ _)
      (leftFibrations_comma_const_snd _ _) m hmz ι₀ fun b ↦ by
    have e₁ : (ι₀ : T ⟶ _) ≫ legMap h₁ = snd _ _ ≫ p := by
      rw [legMap, ι₀_comp_assoc, ι₀_coconeCylinder]
    have e₂ : (ι₀ : T ⟶ _) ≫ legMap h₂ = snd _ _ ≫ p ≫ F := by
      exact ((congrArg ((ι₀ : T ⟶ _) ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ F) e₁).trans (Category.assoc _ _ _))
    obtain ⟨J, J', hJ, hJ', hJm⟩ := exists_fibre_comma_map F x m hmp hm
      ((ι₀ : T ⟶ _).app _ b) (y := p.app _ b.2)
      (congrArg (fun φ : T ⟶ X ↦ φ.app (op ⦋0⦌) b) e₁)
      (congrArg (fun φ : T ⟶ Y ↦ φ.app (op ⦋0⦌) b) e₂)
    refine ⟨_, _, J, J', _, hJ, hJ', ?_, hJm⟩
    obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := h b.2
    exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Canon.IsWeakEquivalence.of_homotopy_inverse _ g H₁ H₂)
  have hm' : HigherCat.IsWeakEquivalence m := by
    refine hw₁.of_comp_left (Eq.subst (motive := HigherCat.IsWeakEquivalence) ?_ (hm₀.comp hw₂))
    exact pullback.lift_fst _ _ _
  -- over the apex the arrows are the product with the index
  obtain ⟨ma, hmap, hma⟩ := exists_commaMap F (SSet.const_comp (X := (Δ[0] : SSet.{u})) x F)
    (SSet.const_comp (X := (Δ[0] : SSet.{u})) a F)
  have hsq : apexIncl x hy₁ ≫ m = ma ▷ K ≫ apexIncl (F.app _ x) hy₂ := by
    refine comma_hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    · rw [hm, commaCylinder_apexIncl, commaCylinder_comp, commaCylinder_apexIncl,
        ← comp_whiskerRight_assoc, whiskerRight_fst, comp_whiskerRight]
      simp only [Category.assoc]
      rw [← commaCylinder_comp, Category.comp_id]
      have e := hma (𝟙 _)
      rw [Category.id_comp] at e
      rw [e]
    · simp only [Category.assoc]
      rw [reassoc_of% hmp, show apexIncl x hy₁ ≫ legProj x h₁ = _ from
        (isPullback_apexIncl x hy₁).w, show apexIncl (F.app _ x) hy₂ ≫ legProj (F.app _ x) h₂ = _
          from (isPullback_apexIncl (F.app _ x) hy₂).w, ← comp_whiskerRight_assoc]
      exact congrArg (· ▷ K ≫ ι₁) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hend : ∀ {Z : SSet.{u}} [Quasicategory Z] (z : Z _⦋0⦌) {g : K ⊗ Δ[1] ⟶ Z} {y : Z _⦋0⦌}
      (hy : ι₁ ≫ g = SSet.const y), HigherCat.IsWeakEquivalence (apexIncl z hy) := by
    intro Z _ z g y hy
    obtain ⟨r, hr, H, hH₀, hH₁⟩ := Eventual.exists_retraction_end
      (leftFibrations_comma_const_snd z _) (isPullback_apexIncl z hy)
    refine HigherCat.isWeakEquivalence_of_homotopyInverse _ r (by rw [hr]) ?_
    exact (homotopyClass_mk_eq H hH₀ hH₁).symm
  have hmaK : HigherCat.IsWeakEquivalence (ma ▷ K) :=
    (hend (F.app _ x) hy₂).of_comp_right (hsq ▸ (hend x hy₁).comp hm')
  obtain ⟨k⟩ := hK.nonempty_vertex le_rfl
  have hma' : SSet.IsWeakEquivalence ma :=
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 hmaK).of_retract
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const k))
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const k)) (fst _ _) (fst _ _)
      (by ext d z <;> rfl) (whiskerRight_fst _ _).symm
      (fst _ _) (by rw [lift_fst, ι₀_fst]) (ι₁_fst _)
      (fst _ _) (by rw [lift_fst, ι₀_fst]) (ι₁_fst _)
  -- the arrows to the apex are the mapping space
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨J, J', hJ, hJ', hJm⟩ := exists_fibre_comma_map F x ma hmap hma pt
    (SSet.const_app_vertex a pt) (SSet.const_app_vertex _ pt)
  have : IsIso (SSet.const pt : (Δ[0] : SSet.{u}) ⟶ Δ[0]) := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const pt) (𝟙 _)]
    infer_instance
  have : IsIso J := hJ.isIso_fst_of_isIso
  have : IsIso J' := hJ'.isIso_fst_of_isIso
  let M : homSpace X x a ⟶ homSpace Y (F.app _ x) (F.app _ a) := mapSpaceMap F x a
  have hM : HigherCat.IsWeakEquivalence M := by
    refine (HigherCat.isWeakEquivalence_of_isIso J').of_comp_right ?_
    rw [show M ≫ J' = J ≫ ma from hJm.symm]
    exact (HigherCat.isWeakEquivalence_of_isIso J).comp
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 hma')
  have := kanComplex_homSpace_of_quasicategory x a
  have := kanComplex_homSpace_of_quasicategory (F.app _ x) (F.app _ a)
  exact Export.isHomotopyEquivalence_of_isWeakEquivalence (f := M)
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hM)

end InfinityCat

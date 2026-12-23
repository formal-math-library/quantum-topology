import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.PantsHomology
import Canon.AlgebraicTopology.TQFT.ModularFunctor.BasicData

/-!
# The sphere with four holes as a gluing of two pairs of pants

## Main definitions

* `ComplementaryLemmas.TwoPants`: a disjoint union of two copies of a pair of pants.
* `ComplementaryLemmas.pantsPairGluing`: the sphere with four holes, glued from two pairs of pants along
  their circles `0`, with any labels.
-/

open Set Topology Complex ExtendedSurface ModularFunctor StandardSurfaceConstruction
open ModularFunctor.LabelSet

noncomputable section

namespace ComplementaryLemmas

/-- A disjoint union of two copies of a realised pair of pants. -/
structure TwoPants (P : StdS 3) where
  /-- The surface. -/
  surface : ExtendedSurface
  /-- Its circles are those of the two copies. -/
  circle : P.Q.boundaryIndex ⊕ P.Q.boundaryIndex ≃ surface.boundaryIndex
  /-- Its splitting into the two copies. -/
  split : surface.carrier ≃ₜ P.Q.carrier ⊕ P.Q.carrier
  form_eq_zero : surface.form = 0
  lagrangian_eq_top : surface.lagrangian = ⊤
  split_param : ∀ i t, split (surface.param (circle i) t) = i.map (P.Q.param · t) (P.Q.param · t)
  subchart : ∀ c, surface.IsPositiveSubchart c →
    (∃ c₁, P.Q.IsPositiveSubchart c₁ ∧ ∀ x, split (c x) = .inl (c₁ x)) ∨
      ∃ c₂, P.Q.IsPositiveSubchart c₂ ∧ ∀ x, split (c x) = .inr (c₂ x)
  isDisjointUnionVia : ∀ (L : Type) [ModularFunctor.LabelSet L] (a : L),
    LabeledExtendedSurface.IsDisjointUnionVia (P.Q.labeled fun _ => a) (P.Q.labeled fun _ => a)
      ⟨surface, fun _ => a⟩ split

/-- There is a disjoint union of two copies of a realised pair of pants. -/
theorem nonempty_twoPants (P : StdS 3) : Nonempty (TwoPants P) := by
  obtain ⟨U, R, e, hf, hl, hp, hp', hs, hd⟩ := disjEx RealEx_h RealFacts_h sumGood
    (sumEx RealFacts_h sumGood Shrink_h) KnGood_h (h1Sum Homology.loopSpan) 3 3 P P three_pos
    three_pos
  refine ⟨⟨U, (P.Q.numbering.symm.sumCongr P.Q.numbering.symm).trans R.idx, e, hf, hl,
    fun i t => ?_, hs, hd⟩⟩
  rcases i with i | i
  · exact (hp _ t).trans (by rw [Equiv.apply_symm_apply]; rfl)
  · exact (hp' _ t).trans (by rw [Equiv.apply_symm_apply]; rfl)

namespace TwoPants

variable {P : StdS 3} (T : TwoPants P) {ρ : Auto P} (W : StdS 4)

/-- The circles of the two copies, numbered. -/
abbrev num (k : Fin 3 ⊕ Fin 3) : T.surface.boundaryIndex :=
  T.circle (k.map P.Q.numbering P.Q.numbering)

/-- The numbering of the circles is injective. -/
theorem num_injective : Function.Injective T.num :=
  T.circle.injective.comp (P.Q.numbering.injective.sumMap P.Q.numbering.injective)

open scoped Classical in
/-- The exchange of the glued circles. -/
abbrev glueSwap : Equiv.Perm T.surface.boundaryIndex :=
  Equiv.swap (T.num (.inl 0)) (T.num (.inr 0))

/-- The map from the disjoint union to the sphere with four holes. -/
def glue (ρ : Auto P) : C(T.surface.carrier, W.Q.carrier) :=
  (pantsGlue P ρ W).comp ⟨T.split, T.split.continuous⟩

/-- The two glued circles are different. -/
theorem circle_inl_ne_inr : T.num (.inl 0) ≠ T.num (.inr 0) :=
  T.num_injective.ne Sum.inl_ne_inr

/-- The parametrisations of the circles are those of the two copies. -/
theorem split_num (k : Fin 3 ⊕ Fin 3) (t : stdPLCircle) : T.split (T.surface.param (T.num k) t) =
    k.map (fun j => P.Q.param (P.Q.numbering j) t) fun j => P.Q.param (P.Q.numbering j) t := by
  rw [T.split_param]
  rcases k with k | k <;> rfl

/-- The parametrisations of the circles in the disjoint union. -/
theorem param_eq (i : Fin 3 ⊕ Fin 3) (t : stdPLCircle) : T.surface.param (T.num i) t =
    T.split.symm (i.map (fun j => P.Q.param (P.Q.numbering j) t)
      fun j => P.Q.param (P.Q.numbering j) t) := by
  rw [← T.split_num, Homeomorph.symm_apply_apply]

/-- The disjoint union covers the sphere with four holes. -/
theorem glue_surjective : Function.Surjective (T.glue W ρ) :=
  (pantsGlue_surjective P ρ W).comp T.split.surjective

open scoped Classical in
/-- Two points have the same image if and only if they are identified by the gluing. -/
theorem glue_eq_iff (hρ : IsRot P ρ) (z z' : T.surface.carrier) : T.glue W ρ z = T.glue W ρ z' ↔
    Relation.EqvGen (T.surface.GluingRel T.glueSwap) z z' := by
  have hne := T.circle_inl_ne_inr
  have hrel : ∀ t, T.surface.GluingRel T.glueSwap (T.surface.param (T.num (.inl 0)) t)
      (T.surface.param (T.num (.inr 0)) (stdPLCircle.reflect t)) := fun t =>
    ⟨T.num (.inl 0), ⟨by rw [Equiv.swap_apply_left]; exact hne.symm, Equiv.swap_apply_self ..⟩,
      t, _, stdPLCircle.reflectLinear_apply _, rfl, by rw [Equiv.swap_apply_left]⟩
  constructor
  · intro h
    rcases (pantsGlue_eq_iff_exists P W hρ _ _).1 h with h | ⟨t, h, h'⟩ | ⟨t, h, h'⟩
    · rw [T.split.injective h]
      exact .refl _
    · have h1 := (T.param_eq (.inl 0) t).trans
        ((congrArg _ h.symm).trans (T.split.symm_apply_apply z))
      have h2 := (T.param_eq (.inr 0) (stdPLCircle.reflect t)).trans
        ((congrArg _ h'.symm).trans (T.split.symm_apply_apply z'))
      exact h1 ▸ h2 ▸ .rel _ _ (hrel t)
    · have h1 := (T.param_eq (.inl 0) t).trans
        ((congrArg _ h'.symm).trans (T.split.symm_apply_apply z'))
      have h2 := (T.param_eq (.inr 0) (stdPLCircle.reflect t)).trans
        ((congrArg _ h.symm).trans (T.split.symm_apply_apply z))
      exact h1 ▸ h2 ▸ .symm _ _ (.rel _ _ (hrel t))
  · intro h
    have key : ∀ t, T.glue W ρ (T.surface.param (T.num (.inl 0)) t) =
        T.glue W ρ (T.surface.param (T.num (.inr 0)) (stdPLCircle.reflect t)) := fun t => by
      refine (pantsGlue_eq_iff_exists P W hρ _ _).2 (.inr (.inl ⟨t, ?_, ?_⟩))
      · exact T.split_num (.inl 0) t
      · exact T.split_num (.inr 0) _
    induction h with
    | rel x y hr =>
      obtain ⟨i, hi, s, t, hst, rfl, rfl⟩ := hr
      obtain rfl : t = stdPLCircle.reflect s :=
        Subtype.ext (hst.trans (stdPLCircle.reflectLinear_apply _).symm)
      by_cases h1 : i = T.num (.inl 0)
      · subst h1
        rw [Equiv.swap_apply_left]
        exact key s
      by_cases h2 : i = T.num (.inr 0)
      · subst h2
        rw [Equiv.swap_apply_right, key, stdPLCircle.reflect_reflect]
      exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) hi.1
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The sphere with four holes is the glued space. -/
theorem exists_glueEquiv (hρ : IsRot P ρ) : ∃ e : W.Q.carrier ≃ₜ T.surface.GluedSpace T.glueSwap,
    ∀ z, e (T.glue W ρ z) = T.surface.gluingMap T.glueSwap z :=
  glueOfMap IsoLaws_h T.surface W.Q.toExtendedSurface _ (T.glue W ρ) (T.glue_surjective W)
    (T.glue_eq_iff W hρ)

/-- The identification of the sphere with four holes with the glued space. -/
def glueEquiv (hρ : IsRot P ρ) : W.Q.carrier ≃ₜ T.surface.GluedSpace T.glueSwap :=
  (T.exists_glueEquiv W hρ).choose

/-- The identification is compatible with the maps from the disjoint union. -/
theorem glueEquiv_glue (hρ : IsRot P ρ) (z : T.surface.carrier) :
    T.glueEquiv W hρ (T.glue W ρ z) = T.surface.gluingMap T.glueSwap z :=
  (T.exists_glueEquiv W hρ).choose_spec z

/-- The inverse identification is compatible with the maps from the disjoint union. -/
theorem glueEquiv_symm_gluingMap (hρ : IsRot P ρ) (z : T.surface.carrier) :
    (T.glueEquiv W hρ).symm (T.surface.gluingMap T.glueSwap z) = T.glue W ρ z := by
  rw [← T.glueEquiv_glue W hρ, Homeomorph.symm_apply_apply]

/-- The outer circles of the two pairs of pants go to those of the sphere with four holes. -/
theorem glue_param (hρ : IsRot P ρ) (k : Fin 3 ⊕ Fin 3) (h1 : k ≠ .inl 0) (h2 : k ≠ .inr 0)
    (t : stdPLCircle) : T.glue W ρ (T.surface.param (T.num k) t) =
      W.Q.param (W.Q.numbering (pantsOuterCircle k)) t :=
  (congrArg (pantsGlue P ρ W) (T.split_num k t)).trans (pantsGlue_param P W hρ k h1 h2 t)

/-- The circles of the sphere with four holes. -/
theorem glueEquiv_param (hρ : IsRot P ρ) (k : Fin 3 ⊕ Fin 3) (h1 : k ≠ .inl 0) (h2 : k ≠ .inr 0)
    (t : stdPLCircle) : T.glueEquiv W hρ (W.Q.param (W.Q.numbering (pantsOuterCircle k)) t) =
      T.surface.gluingMap T.glueSwap (T.surface.param (T.num k) t) := by
  rw [← T.glue_param W hρ k h1 h2, glueEquiv_glue]

omit T W in
/-- Every circle of the sphere with four holes comes from an outer circle of the pairs of pants. -/
theorem exists_pantsOuterCircle_eq (k : Fin 4) :
    ∃ i, i ≠ .inl 0 ∧ i ≠ .inr 0 ∧ pantsOuterCircle i = k := by
  fin_cases k
  exacts [⟨.inl 1, by simp, by simp, rfl⟩, ⟨.inl 2, by simp, by simp, rfl⟩,
    ⟨.inr 1, by simp, by simp, rfl⟩, ⟨.inr 2, by simp, by simp, rfl⟩]

open scoped Classical in
/-- An outer circle is left alone by the gluing. -/
theorem glueSwap_apply {i : Fin 3 ⊕ Fin 3} (h1 : i ≠ .inl 0) (h2 : i ≠ .inr 0) :
    T.glueSwap (T.num i) = T.num i :=
  Equiv.swap_apply_of_ne_of_ne (T.num_injective.ne h1) (T.num_injective.ne h2)

open scoped Classical in
/-- **The sphere with four holes is glued from two pairs of pants.** -/
theorem isGluingVia (hρ : IsRot P ρ) :
    T.surface.IsGluingVia T.glueSwap W.Q.toExtendedSurface (T.glueEquiv W hρ) := by
  have hq := T.glueEquiv_symm_gluingMap W hρ
  refine ⟨fun x => Equiv.swap_apply_self _ _ x, ?_, fun x y => ?_, fun c hc hinj => ?_, fun j => ?_⟩
  · have h1 : T.surface.gluingMap T.glueSwap =
        (⟨T.glueEquiv W hρ, (T.glueEquiv W hρ).continuous⟩ : C(_, _)).comp (T.glue W ρ) := by
      ext z
      exact (T.glueEquiv_glue W hρ z).symm
    have h2 : LinearMap.range (realH1Map (T.glue W ρ)) = ⊤ := by
      rw [glue, realH1Map_comp, LinearMap.range_comp, CapGlue.range_homeo, Submodule.map_top,
        range_realH1Map_pantsGlue W hρ]
    unfold realH1MapHomeomorph
    rw [W.lag, Submodule.map_top, CapGlue.range_homeo, gluingLagrangian, T.lagrangian_eq_top,
      Submodule.map_top, h1, realH1Map_comp, LinearMap.range_comp, h2, Submodule.map_top,
      CapGlue.range_homeo]
  · rw [W.Q.form_eq_zero, T.form_eq_zero]
    rfl
  · have hcomp : ((⟨(T.glueEquiv W hρ).symm, (T.glueEquiv W hρ).symm.continuous⟩ : C(_, _)).comp
        (T.surface.gluingMap T.glueSwap)).comp c = (T.glue W ρ).comp c := by
      ext x
      exact hq (c x)
    rw [hcomp]
    have hinj' : Function.Injective fun x => T.glue W ρ (c x) := by simpa only [hq] using hinj
    rcases T.subchart c hc with ⟨c₁, hc₁, h⟩ | ⟨c₁, hc₁, h⟩
    · have e : (T.glue W ρ).comp c =
          ((pantsGlue P ρ W).comp ⟨Sum.inl, continuous_inl⟩).comp c₁ := by
        ext x
        exact congrArg (pantsGlue P ρ W) (h x)
      rw [e]
      exact chartClause_pantsGlue_inl P W hρ c₁ hc₁ fun x y hxy => hinj'
        ((DFunLike.congr_fun e x).trans (hxy.trans (DFunLike.congr_fun e y).symm))
    · have e : (T.glue W ρ).comp c =
          ((pantsGlue P ρ W).comp ⟨Sum.inr, continuous_inr⟩).comp c₁ := by
        ext x
        exact congrArg (pantsGlue P ρ W) (h x)
      rw [e]
      exact chartClause_pantsGlue_inr P W hρ c₁ hc₁ fun x y hxy => hinj'
        ((DFunLike.congr_fun e x).trans (hxy.trans (DFunLike.congr_fun e y).symm))
  · obtain ⟨k, rfl⟩ := W.Q.numbering.surjective j
    obtain ⟨i, h1, h2, rfl⟩ := exists_pantsOuterCircle_eq k
    exact ⟨T.num i, T.glueSwap_apply h1 h2, T.glueEquiv_param W hρ i h1 h2⟩

omit T W in
/-- Circles of a surface with a common point are equal. -/
theorem circle_eq_of_param_eq (Y : ExtendedSurface) {i j : Y.boundaryIndex} {s t : stdPLCircle}
    (h : Y.param i s = Y.param j t) : i = j := by
  by_contra hij
  exact Set.disjoint_left.1 (Y.param_disjoint hij) ⟨s, rfl⟩ ⟨t, h.symm⟩

/-- The disjoint union carries all labels. -/
theorem isDisjointUnionVia_label {L : Type} [ModularFunctor.LabelSet L]
    (m : T.surface.boundaryIndex → L) : LabeledExtendedSurface.IsDisjointUnionVia
      ⟨P.Q.toExtendedSurface, m ∘ T.circle ∘ Sum.inl⟩
      ⟨P.Q.toExtendedSurface, m ∘ T.circle ∘ Sum.inr⟩ ⟨T.surface, m⟩ T.split := by
  have t := P.Q.circle.symm 1
  refine ⟨(T.isDisjointUnionVia L one).1, fun j i h => ?_, fun j i h => ?_⟩
  · exact congrArg m (circle_eq_of_param_eq T.surface
      (T.split.injective ((h t).trans (T.split_param (.inl i) t).symm)))
  · exact congrArg m (circle_eq_of_param_eq T.surface
      (T.split.injective ((h t).trans (T.split_param (.inr i) t).symm)))

/-- An outer circle is the only circle that goes to its circle of the sphere with four holes. -/
theorem eq_num_of_glueEquiv_param (hρ : IsRot P ρ) {k : Fin 3 ⊕ Fin 3} (h1 : k ≠ .inl 0)
    (h2 : k ≠ .inr 0) {i : T.surface.boundaryIndex}
    (h : ∀ t, T.glueEquiv W hρ (W.Q.param (W.Q.numbering (pantsOuterCircle k)) t) =
      T.surface.gluingMap T.glueSwap (T.surface.param i t)) : i = T.num k := by
  have t := P.Q.circle.symm 1
  have e : T.glue W ρ (T.surface.param i t) = T.glue W ρ (T.surface.param (T.num k) t) := by
    rw [T.glue_param W hρ k h1 h2, ← T.glueEquiv_symm_gluingMap W hρ, ← h t,
      Homeomorph.symm_apply_apply]
  rcases (pantsGlue_eq_iff_exists P W hρ _ _).1 e with e | ⟨s, -, e⟩ | ⟨s, -, e⟩
  · exact circle_eq_of_param_eq T.surface (T.split.injective e)
  · exact absurd (T.num_injective (circle_eq_of_param_eq T.surface
      (T.split.injective (e.trans (T.split_num (.inr 0) _).symm)))) h2
  · exact absurd (T.num_injective (circle_eq_of_param_eq T.surface
      (T.split.injective (e.trans (T.split_num (.inl 0) _).symm)))) h1

end TwoPants

variable {L : Type} [ModularFunctor.LabelSet L] {P : StdS 3} {ρ : Auto P}

/-- The sphere with four holes, glued from two pairs of pants along their circles `0`. -/
def pantsPairGluing (T : TwoPants P) (hρ : IsRot P ρ) (W : StdS 4) (a b c d : L) :
    PairGluing P.Q.toExtendedSurface P.Q.toExtendedSurface (P.Q.numbering 0) (P.Q.numbering 0)
      (Sum.elim (![one, a, b] ∘ P.Q.numbering.symm) (![one, c, d] ∘ P.Q.numbering.symm)) where
  surface := T.surface
  circle := T.circle
  split := T.split
  split_param := T.split_param
  isDisjointUnionVia := T.isDisjointUnionVia_label
  glued := W.Q.labeled ![a, b, c, d]
  equiv := T.glueEquiv W hρ
  isGluingVia := T.isGluingVia W hρ
  label_eq j i h := by
    obtain ⟨k, rfl⟩ := W.Q.numbering.surjective j
    obtain ⟨k, h1, h2, rfl⟩ := TwoPants.exists_pantsOuterCircle_eq k
    obtain rfl := T.circle.injective (T.eq_num_of_glueEquiv_param W hρ h1 h2 h)
    refine (congrArg ![a, b, c, d] (W.Q.numbering.symm_apply_apply _)).trans ?_
    rcases k with k | k <;> fin_cases k <;> simp_all [pantsOuterCircle]
  exists_param_eq i h1 h2 := by
    obtain ⟨k, rfl⟩ := (P.Q.numbering.sumCongr P.Q.numbering).surjective i
    exact ⟨W.Q.numbering (pantsOuterCircle k), T.glueEquiv_param W hρ k
      (fun h => h1 (by rw [h]; rfl)) fun h => h2 (by rw [h]; rfl)⟩

end ComplementaryLemmas

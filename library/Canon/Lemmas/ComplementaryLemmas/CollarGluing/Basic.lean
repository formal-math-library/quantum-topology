/-
A cylinder can be glued to each end of a cobordism in standard form near a collar.
-/
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction
import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Cylinder
import Canon.Lemmas.ComplementaryLemmas.CollarGluing.Stretch
import Canon.Lemmas.Manifold.MobiusBand

/-!
# Gluing a cylinder to an end of a cobordism

A cylinder on an end of a cobordism `W` can be glued to `W` so that the result is `W` again: the
cylinder becomes the first half of a collar of the end, and `W` is pushed into the rest. This holds
in every dimension, with any trivialisation of the cylinder, and for both ends.

## Main results

* `ComplementaryLemmas.CollarGluing.exists_isLeftCollarGluing`: the gluing at the incoming end.
* `ComplementaryLemmas.CollarGluing.exists_isRightCollarGluing`: the gluing at the outgoing end.
-/

noncomputable section

open Set Topology Manifold ClosedOrientedManifold BordismConstruction
open scoped Manifold ContDiff

universe u

namespace ComplementaryLemmas.CollarGluing

attribute [local instance] cyl_fact

section Orientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] {m : ℕ}

/-- A diffeomorphism followed by a smooth map preserves orientations when both do. -/
theorem isPreservedBy_comp {o : TangentOrientation I M m} {o' : TangentOrientation I N m}
    {o'' : TangentOrientation I P m} (f : Diffeomorph I I M N ∞) {g : N → P}
    (hg : ContMDiff I I ∞ g) (h : o.IsPreservedBy o' f) (h' : o'.IsPreservedBy o'' g) :
    o.IsPreservedBy o'' (g ∘ f) := by
  intro x b b'' hb
  let L := (f.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  refine (h x b (b.map L) fun i => rfl).trans (h' (f x) (b.map L) b'' fun i => ?_)
  rw [hb i, mfderiv_comp x (hg.mdifferentiableAt (by simp))
    (f.contMDiff.mdifferentiableAt (by simp))]
  rfl

end Orientation

variable {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n}

/-- **Every cylinder can be glued to the incoming end of a cobordism in standard form.** These are
the conditions of `Cobordism.IsGluingAlong` and `Cobordism.IsLeftCollarGluing`, written out. -/
theorem exists_isLeftCollarGluing (C : Cobordism Y₀ Y₀) (W : Cobordism Y₀ Y₁)
    (F : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) (Y₀ × unitInterval) C.W ∞)
    (hF : (∀ y, F (y, 0) = C.inclIn y) ∧ ∀ y, F (y, 1) = C.inclOut y) :
    ∃ (j₁ : C.W → W.W) (j₂ : W.W → W.W),
      (ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ j₁ ∧ IsClosedEmbedding j₁ ∧
        (∀ x, Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j₁ x)) ∧
        ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ j₂ ∧ IsClosedEmbedding j₂ ∧
        (∀ x, Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j₂ x)) ∧
        C.orientation.IsPreservedBy W.orientation j₁ ∧
        W.orientation.IsPreservedBy W.orientation j₂ ∧ range j₁ ∪ range j₂ = univ ∧
        range j₁ ∩ range j₂ = range (j₁ ∘ C.inclOut) ∧ j₁ ∘ C.inclOut = j₂ ∘ W.inclIn ∧
        j₁ ∘ C.inclIn = W.inclIn ∧ j₂ ∘ W.inclOut = W.inclOut) ∧
      ∃ (c : Y₀ × unitInterval → W.W) (σ ρ : unitInterval → unitInterval),
        (ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ c ∧ IsClosedEmbedding c ∧
          ∀ x, Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) c x)) ∧
        (∀ y, c (y, 0) = W.inclIn y) ∧
        Continuous σ ∧ StrictMono σ ∧ σ 0 = 0 ∧ (σ 1 : ℝ) = 1 / 2 ∧
        Continuous ρ ∧ StrictMono ρ ∧ (ρ 0 : ℝ) = 1 / 2 ∧ ρ 1 = 1 ∧
        (∃ a : unitInterval, a < 1 ∧ ∀ t, a ≤ t → ρ t = t) ∧
        j₁ ∘ F = c ∘ Prod.map id σ ∧ j₂ ∘ c = c ∘ Prod.map id ρ ∧ ∀ w ∉ range c, j₂ w = w := by
  rcases isEmpty_or_nonempty Y₀ with _ | _
  · have : IsEmpty C.W := F.toEquiv.symm.isEmpty
    obtain ⟨σ, hσ⟩ := Cylinder.exists_shift
    obtain ⟨a, b, ⟨ha, ha', ha0, ha1, -⟩, hb, hb', hb0, hb1, hbs, -⟩ := exists_halves hσ
    refine ⟨fun x => isEmptyElim x, id, ⟨fun x => isEmptyElim x, ⟨.of_subsingleton _, ?_⟩,
      fun x => isEmptyElim x, contMDiff_id, .id, empty_inj_id, fun x => isEmptyElim x,
      empty_pres_id _, ?_, ?_, funext fun y => isEmptyElim y, funext fun y => isEmptyElim y, rfl⟩,
      fun x => isEmptyElim x.1, a, b, ⟨fun x => isEmptyElim x.1, ⟨.of_subsingleton _, ?_⟩,
      fun x => isEmptyElim x.1⟩, fun y => isEmptyElim y, ha, ha', ha0, ha1, hb, hb', hb0, hb1, hbs,
      funext fun x => isEmptyElim x.1, funext fun x => isEmptyElim x.1, fun _ _ => rfl⟩
    · rw [range_eq_empty]; exact isClosed_empty
    · rw [range_id, union_univ]
    · rw [range_eq_empty, empty_inter, range_eq_empty]
    · rw [range_eq_empty]; exact isClosed_empty
  · obtain ⟨c, σ, hc, hσ, hout⟩ := cyl_exists_j₂ (collar1 (n := n) (localDiffeo n) (retract n)) W
    obtain ⟨a, b, ⟨ha, ha', ha0, ha1, has⟩, hb, hb', hb0, hb1, hbs, hbσ⟩ := exists_halves hσ
    have hcd : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ c := by
      have := c.contMDiffOn
      rw [hc.1] at this
      exact contMDiffOn_univ.1 this
    have hF1 : ∀ y, F.symm (C.inclOut y) = (y, 1) := fun y => by rw [← hF.2 y, F.symm_apply_apply]
    have hF0 : ∀ y, F.symm (C.inclIn y) = (y, 0) := fun y => by rw [← hF.1 y, F.symm_apply_apply]
    have hr : range (Cylinder.j₁ c ∘ F.symm) = range (Cylinder.j₁ c) :=
      F.symm.surjective.range_comp _
    have ho : C.orientation.IsPreservedBy (cylOr_orient Y₀) F.symm :=
      SmoothCob.SumObject.cylinderOrientation_of_in SmoothCob.SumObject.cylinderOrientationIn C
        (cyl_cyl Y₀ (cylOr_orient Y₀) (cylOr_hi Y₀) (cylOr_ho Y₀)) id F
        (Diffeomorph.refl ((𝓡 n).prod (𝓡∂ 1)) (Y₀ × unitInterval) ∞) hF.1 hF.2 (fun _ => rfl)
        fun _ => rfl
    refine ⟨Cylinder.j₁ c ∘ F.symm, Cylinder.j₂ c σ, ⟨?_, ?_, fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hout⟩, c ∘ stretchMap Y₀, a, b, ⟨?_, ?_, fun x => ?_⟩, fun y => ?_, ha,
      ha', ha0, ha1, hb, hb', hb0, hb1, hbs, ?_, ?_, fun w hw => ?_⟩
    · exact (cyl_contMDiff_j₁ c hc.1).comp F.symm.contMDiff
    · exact ((Cylinder.continuous_j₁ c hc.1).isClosedEmbedding (Cylinder.j₁_injective c hc.1)).comp
        F.symm.toHomeomorph.isClosedEmbedding
    · rw [mfderiv_comp x ((cyl_contMDiff_j₁ c hc.1).mdifferentiableAt (by simp))
        (F.symm.contMDiff.mdifferentiableAt (by simp))]
      exact (cyl_injective_mfderiv_j₁ c hc.1 _).comp
        (F.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
    · exact Cylinder.contMDiff_j₂ c hc.1 hσ
    · exact (Cylinder.continuous_j₂ c σ hc.1 hσ).isClosedEmbedding
        (Cylinder.j₂_injective c σ hc.1 hσ)
    · exact Cylinder.injective_mfderiv_j₂' c hc.1 hσ
    · exact isPreservedBy_comp F.symm (cyl_contMDiff_j₁ c hc.1) ho
        (cylOr_pres_of_ends W c hc (cylEnd_pres_bot W c hc) (cylEnd_pres_top W c hc)).1
    · exact cyl_shiftOrient _ _ W c σ hc hσ
    · rw [hr, Cylinder.range_j₁ c, Cylinder.range_j₂ c σ hc.1 hσ]
      exact Cylinder.collar_union c
    · rw [hr, Cylinder.range_j₁ c, Cylinder.range_j₂ c σ hc.1 hσ, Cylinder.collar_inter c hc.1]
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x.1, ?_⟩
        show Cylinder.j₁ c (F.symm (C.inclOut x.1)) = c x
        rw [hF1]
        show c (x.1, hp 1) = c x
        rw [← show Cylinder.tc x.2 = 1 from hx, Cylinder.hp_tc]
      · rintro ⟨y, rfl⟩
        refine ⟨(y, hp 1), by simp [Cylinder.tc_hp], ?_⟩
        show c (y, hp 1) = Cylinder.j₁ c (F.symm (C.inclOut y))
        rw [hF1]
        rfl
    · funext y
      show Cylinder.j₁ c (F.symm (C.inclOut y)) = _
      rw [hF1]
      exact Cylinder.j₁_top_eq_j₂ W hc hσ y
    · funext y
      show Cylinder.j₁ c (F.symm (C.inclIn y)) = _
      rw [hF0]
      exact Cylinder.j₁_bot W hc y
    · exact hcd.comp (contMDiff_stretchMap Y₀)
    · refine (hcd.continuous.comp (contMDiff_stretchMap Y₀).continuous).isClosedEmbedding
        ((Cylinder.c_injective c hc.1).comp fun x x' h => ?_)
      have h' := Prod.ext_iff.1 h
      refine Prod.ext h'.1 (Subtype.ext (stretch.injective ?_))
      rw [← tc_stretchPoint, ← tc_stretchPoint]
      exact congrArg Cylinder.tc h'.2
    · rw [mfderiv_comp x (c.mdifferentiableAt (by simp) (by simp [hc.1]))
        ((contMDiff_stretchMap Y₀).mdifferentiableAt (by simp))]
      exact (Cylinder.injective_mfderiv_pd c (by simp [hc.1])).comp
        (injective_mfderiv_stretchMap Y₀ x)
    · show c (y, hp (stretch 0)) = _
      rw [stretch_zero, Cylinder.hp_zero, hc.2]
    · funext x
      show Cylinder.j₁ c (F.symm (F x)) = c (x.1, hp (stretch (a x.2)))
      rw [F.symm_apply_apply, has]
      rfl
    · funext x
      show Cylinder.j₂ c σ (c (x.1, hp (stretch x.2))) = c (x.1, hp (stretch (b x.2)))
      rw [Cylinder.j₂_apply c σ hc.1, Cylinder.Φ, Cylinder.tc_hp,
        abs_of_nonneg (stretch_nonneg x.2), hbσ]
    · refine Cylinder.j₂_of_not_mem c σ hc.1 hσ fun h => hw ?_
      obtain ⟨x, hx, rfl⟩ := h
      have h5 : Cylinder.tc x.2 ≤ 5 := le_trans hx (by norm_num)
      refine ⟨(x.1, ⟨stretch.symm (Cylinder.tc x.2), ?_, ?_⟩), ?_⟩
      · exact stretch.le_symm_apply.2 (stretch_zero.le.trans (Cylinder.tc_nonneg x.2))
      · exact stretch.symm_apply_le.2 (h5.trans_eq stretch_one.symm)
      · show c (x.1, hp (stretch (stretch.symm (Cylinder.tc x.2)))) = c x
        rw [stretch.apply_symm_apply, Cylinder.hp_tc]

/-- The reflection of the cylinder. -/
def reflect (Y : ClosedOrientedManifold.{u} n) : Diffeomorph ((𝓡 n).prod (𝓡∂ 1))
    ((𝓡 n).prod (𝓡∂ 1)) (Y × unitInterval) (Y × unitInterval) ∞ :=
  have h : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
      fun x : Y × unitInterval => (x.1, unitInterval.symm x.2) :=
    (contMDiff_fst (I := 𝓡 n) (J := 𝓡∂ 1)).prodMk
      (unitInterval.contMDiff_symm.comp (contMDiff_snd (I := 𝓡 n) (J := 𝓡∂ 1)))
  { toFun := fun x => (x.1, unitInterval.symm x.2)
    invFun := fun x => (x.1, unitInterval.symm x.2)
    left_inv := fun x => Prod.ext rfl (unitInterval.symm_symm x.2)
    right_inv := fun x => Prod.ext rfl (unitInterval.symm_symm x.2)
    contMDiff_toFun := h
    contMDiff_invFun := h }

/-- **Every cylinder can be glued to the outgoing end of a cobordism in standard form.** These are
the conditions of `Cobordism.IsGluingAlong` and `Cobordism.IsRightCollarGluing`, written out. -/
theorem exists_isRightCollarGluing (W : Cobordism Y₀ Y₁) (C : Cobordism Y₁ Y₁)
    (F : Diffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) (Y₁ × unitInterval) C.W ∞)
    (hF : (∀ y, F (y, 0) = C.inclIn y) ∧ ∀ y, F (y, 1) = C.inclOut y) :
    ∃ (j₁ : W.W → W.W) (j₂ : C.W → W.W),
      (ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ j₁ ∧ IsClosedEmbedding j₁ ∧
        (∀ x, Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j₁ x)) ∧
        ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ j₂ ∧ IsClosedEmbedding j₂ ∧
        (∀ x, Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) j₂ x)) ∧
        W.orientation.IsPreservedBy W.orientation j₁ ∧
        C.orientation.IsPreservedBy W.orientation j₂ ∧ range j₁ ∪ range j₂ = univ ∧
        range j₁ ∩ range j₂ = range (j₁ ∘ W.inclOut) ∧ j₁ ∘ W.inclOut = j₂ ∘ C.inclIn ∧
        j₁ ∘ W.inclIn = W.inclIn ∧ j₂ ∘ C.inclOut = W.inclOut) ∧
      ∃ (c : Y₁ × unitInterval → W.W) (σ ρ : unitInterval → unitInterval),
        (ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ c ∧ IsClosedEmbedding c ∧
          ∀ x, Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) c x)) ∧
        (∀ y, c (y, 1) = W.inclOut y) ∧
        Continuous σ ∧ StrictMono σ ∧ (σ 0 : ℝ) = 1 / 2 ∧ σ 1 = 1 ∧
        Continuous ρ ∧ StrictMono ρ ∧ ρ 0 = 0 ∧ (ρ 1 : ℝ) = 1 / 2 ∧
        (∃ a : unitInterval, 0 < a ∧ ∀ t, t ≤ a → ρ t = t) ∧
        j₂ ∘ F = c ∘ Prod.map id σ ∧ j₁ ∘ c = c ∘ Prod.map id ρ ∧ ∀ w ∉ range c, j₁ w = w := by
  have hs : ∀ f : unitInterval → unitInterval, StrictMono f →
      StrictMono (unitInterval.symm ∘ f ∘ unitInterval.symm) := fun f hf s t h =>
    unitInterval.strictAnti_symm (hf (unitInterval.strictAnti_symm h))
  obtain ⟨j₁, j₂, h, c, σ, ρ, ⟨hc1, hc2, hc3⟩, hc0, hσ, hσ', hσ0, hσ1, hρ, hρ', hρ0, hρ1,
    ⟨a, ha, haρ⟩, h1, h2, h3⟩ := exists_isLeftCollarGluing C.dual W.dual ((reflect Y₁).trans F)
      ⟨fun y => by
        show F (y, unitInterval.symm 0) = _
        rw [unitInterval.symm_zero]
        exact hF.2 y, fun y => by
        show F (y, unitInterval.symm 1) = _
        rw [unitInterval.symm_one]
        exact hF.1 y⟩
  have hinj : ∀ x, Function.Injective
      (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) (c ∘ reflect Y₁) x) := fun x => by
    rw [mfderiv_comp x (hc1.mdifferentiableAt (by simp))
      ((reflect Y₁).contMDiff.mdifferentiableAt (by simp))]
    exact (hc3 _).comp ((reflect Y₁).mfderivToContinuousLinearEquiv (by simp) x).injective
  refine ⟨j₂, j₁, ?_, c ∘ reflect Y₁, unitInterval.symm ∘ σ ∘ unitInterval.symm,
    unitInterval.symm ∘ ρ ∘ unitInterval.symm, ⟨hc1.comp (reflect Y₁).contMDiff,
      hc2.comp (reflect Y₁).toHomeomorph.isClosedEmbedding, hinj⟩, fun y => ?_,
    unitInterval.continuous_symm.comp (hσ.comp unitInterval.continuous_symm), hs σ hσ', ?_, ?_,
    unitInterval.continuous_symm.comp (hρ.comp unitInterval.continuous_symm), hs ρ hρ', ?_, ?_,
    ⟨unitInterval.symm a, ?_, fun t ht => ?_⟩, ?_, ?_, fun w hw => h3 w fun h => hw ?_⟩
  · obtain ⟨s₁, e₁, d₁, s₂, e₂, d₂, p₁, p₂, hu, hi, hs, hin, hout⟩ := h
    refine ⟨s₂, e₂, d₂, s₁, e₁, d₁, ?_, ?_, (union_comm _ _).trans hu, ?_, hs.symm, hout, hin⟩
    · exact cyl_isPreservedBy_neg_neg.1 (cyl_isPreservedBy_neg p₂)
    · exact cyl_isPreservedBy_neg_neg.1 (cyl_isPreservedBy_neg p₁)
    · rw [inter_comm]
      exact hi.trans (congrArg range hs)
  · show c (y, unitInterval.symm 1) = _
    rw [unitInterval.symm_one]
    exact hc0 y
  · show ((unitInterval.symm (σ (unitInterval.symm 0)) : unitInterval) : ℝ) = 1 / 2
    rw [unitInterval.symm_zero, unitInterval.coe_symm_eq, hσ1]
    norm_num
  · show unitInterval.symm (σ (unitInterval.symm 1)) = 1
    rw [unitInterval.symm_one, hσ0, unitInterval.symm_zero]
  · show unitInterval.symm (ρ (unitInterval.symm 0)) = 0
    rw [unitInterval.symm_zero, hρ1, unitInterval.symm_one]
  · show ((unitInterval.symm (ρ (unitInterval.symm 1)) : unitInterval) : ℝ) = 1 / 2
    rw [unitInterval.symm_one, unitInterval.coe_symm_eq, hρ0]
    norm_num
  · exact unitInterval.symm_one.symm.trans_lt (unitInterval.strictAnti_symm ha)
  · show unitInterval.symm (ρ (unitInterval.symm t)) = t
    rw [haρ _ ?_, unitInterval.symm_symm]
    exact (unitInterval.symm_symm a).symm.le.trans (unitInterval.strictAnti_symm.antitone ht)
  · funext x
    refine (congrArg (fun z => j₁ (F z)) ((reflect Y₁).left_inv x)).symm.trans
      ((congrFun h1 (reflect Y₁ x)).trans ?_)
    exact congrArg (fun t => c (x.1, t)) (unitInterval.symm_symm _).symm
  · funext x
    exact (congrFun h2 (reflect Y₁ x)).trans
      (congrArg (fun t => c (x.1, t)) (unitInterval.symm_symm _).symm)
  · obtain ⟨x, rfl⟩ := h
    exact ⟨reflect Y₁ x, congrArg c ((reflect Y₁).left_inv x)⟩

end ComplementaryLemmas.CollarGluing

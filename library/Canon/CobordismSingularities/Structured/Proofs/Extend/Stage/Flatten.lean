import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten
import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.WallLaws
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Defs
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stages

/-!
# Flattening in a stage

Pushing one radial coordinate after the other, from the deepest to the shallowest, deforms the
bordisms with straight walls below a codimension to flat ones; straight walls stay straight.

## Main definitions

* `CobordismSingularities.Extend.flatAboveSub X m K a c e`: flat from a codimension on.

## Main results

* `CobordismSingularities.Extend.exists_flatten`: the deformation.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m' l : ℕ} (X : SingularityShape n k) (m : SegalGamma)
  (K : (Fin n → SimplexCategory)ᵒᵖ) (a : ℕ)
  (c : ∀ i : Fin k, (X.toStructured.bundle i.succ).Base → ℝ)

/-- The spaces of labels of the structured shape are discrete. -/
private theorem discrete_base : ∀ i : Fin k, DiscreteTopology (X.toStructured.bundle i.succ).Base :=
  fun i => inferInstanceAs (DiscreteTopology (WithDiscreteTopology (X.Label i.succ)))

/-- The bordisms, among those with straight walls below `a`, that are flat above the codimension
`e + 1` of the width halved once for each such codimension. -/
def flatAboveSub (e : ℕ) : (straightSub X m K a : SSet.{0}).Subcomplex where
  obj _ := {p | IsFlatAbove p.1 e (tupleWidth c p.1 / 2 ^ (k - e))}
  map f p hp :=
    haveI := discrete_base X
    (congrArg (fun T => IsFlatAbove (p.1.spatial f.unop.toOrderHom) e (T / 2 ^ (k - e)))
      (tupleWidth_spatial (c := c) f.unop.toOrderHom p.1)).mpr
      (IsFlatAbove.spatial (hp : IsFlatAbove p.1 e _) _)

variable {L : SimplexCategoryᵒᵖ}

/-- The time lies between zero and one. -/
theorem stageTime_mem (θ : Δ[1].obj L) (s : Fin (L.unop.len + 1) → ℝ) :
    stageTime θ s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The depth of pushing at a time. -/
theorem isPushDepth_stageTime {W : ℝ} (hW : 0 < W) (θ : Δ[1].obj L) :
    IsPushDepth W fun s : ExtSimplex L.unop.len => 2 * W * stageTime θ s.1 := by
  refine ⟨hW, fun s => ⟨by have := (stageTime_mem θ s.1).1; positivity,
    mul_le_of_le_one_right (by positivity) (stageTime_mem θ s.1).2⟩,
    fun x => 2 * W * stageTime θ x, contDiff_const.mul (Real.smoothTransition.contDiff.comp ?_),
    fun _ => rfl⟩
  exact (contDiff_apply ℝ ℝ 1).comp (ExtSimplex.pushforward _).contDiff

/-- At the start the time is zero. -/
theorem stageTime_ι₀ {Y : SSet.{0}} (y : Y.obj L) (s : ExtSimplex L.unop.len) :
    stageTime ((SSet.ι₀.app L y).2) s.1 = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (le_of_eq ?_)
  simp only [ExtSimplex.pushforward, ContinuousLinearMap.coe_pi', FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply]
  exact Finset.sum_eq_zero fun i hi =>
    absurd ((Finset.mem_filter.1 hi).2 : (0 : Fin 2) = 1) zero_ne_one

/-- At the end the time is one. -/
theorem stageTime_ι₁ {Y : SSet.{0}} (y : Y.obj L) (s : ExtSimplex L.unop.len) :
    stageTime ((SSet.ι₁.app L y).2) s.1 = 1 := by
  refine Real.smoothTransition.one_of_one_le (ge_of_eq ?_)
  simp only [ExtSimplex.pushforward, ContinuousLinearMap.coe_pi', FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.filter_true_of_mem fun i _ => by exact rfl]
  exact s.2

/-- Every choice over the faces of a simplex is the simplex itself for the identity. -/
theorem hasExtensions_id (Y : SSet.{0}) : HasExtensions (𝟙 Y) :=
  ⟨fun x => ⟨x, rfl⟩, fun _ x _ ht _ => ⟨x, rfl, fun i => (ht i).symm⟩⟩

variable {X} {K' : Fin n → ℕ}

/-- The width depends on the labels of the strata alone. -/
theorem tupleWidth_congr_labels {p q : X.toStructured.Tuple m' K' l}
    (h : ∀ (i : Fin k) β, (fun z : X.toStructured.Graph i.succ l => z.2.proj) '' q.strata i.succ β =
      (fun z : X.toStructured.Graph i.succ l => z.2.proj) '' p.strata i.succ β) :
    tupleWidth c q = tupleWidth c p :=
  congrArg (fun s => sInf (insert (1 : ℝ) s)) (Set.iUnion₂_congr fun i β => by rw [h i β])

variable (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
  (hc : ∀ i x, 0 < c i x ∧ IsWideLink X i x.ofTopology (c i x))

include hX hk hc in
/-- A bordism flat above a codimension can be pushed there by the fourth part of its width. -/
theorem isCorrectable_of_isFlatAbove {p : X.toStructured.Tuple m' K' l} {i₀ : Fin k} {A : ℝ}
    {d : ExtSimplex l → ℝ} (h : IsFlatAbove p ((i₀ : ℕ) + 1) A)
    (hd : IsPushDepth (tupleWidth c p / 4) d) :
    IsCorrectable p i₀ A (tupleWidth c p / 4) d :=
  have := discrete_base X
  ⟨hk, hX, h, hd, fun i _ β z hz =>
    IsWideLink.mono X (hc i z.2.proj).2 (by linarith [tupleWidth_le (c := c) p hz])⟩

/-- The widths after a step at a codimension. -/
theorem stepWidth_eq {T : ℝ} (hT : 0 ≤ T) {e : ℕ} (he : e < k) :
    min (T / 2 ^ (k - (e + 1)) / 2) (2 * (T / 4)) = T / 2 ^ (k - e) := by
  rw [show k - e = k - (e + 1) + 1 by omega, pow_succ, ← div_div, min_eq_left]
  have := div_le_self hT (one_le_pow₀ (one_le_two (α := ℝ)) (n := k - (e + 1)))
  linarith

include hX hk hc in
/-- **One step down.** -/
theorem exists_flattenStep (i₀ : Fin k) {g : (straightSub X m K a : SSet.{0}) ⟶
      (straightSub X m K a : SSet.{0})}
    (hg : Test.IsSubHomotopicId (nextSub X m K a) g)
    (hP : ∀ (L : SimplexCategoryᵒᵖ) x,
      g.app L x ∈ (flatAboveSub X m K a c ((i₀ : ℕ) + 1)).obj L) :
    ∃ g' : (straightSub X m K a : SSet.{0}) ⟶ (straightSub X m K a : SSet.{0}),
      Test.IsSubHomotopicId (nextSub X m K a) g' ∧
        ∀ (L : SimplexCategoryᵒᵖ) x, g'.app L x ∈ (flatAboveSub X m K a c i₀).obj L := by
  have := discrete_base X
  set P := flatAboveSub X m K a c ((i₀ : ℕ) + 1)
  have hW : ∀ {L : SimplexCategoryᵒᵖ} (y : (P : SSet.{0}).obj L),
      0 < tupleWidth c y.1.1 / 4 := fun y =>
    div_pos (tupleWidth_pos (fun i x => (hc i x).1) _) four_pos
  let depth : ∀ {L : SimplexCategoryᵒᵖ}, (P : SSet.{0}).obj L → Δ[1].obj L →
      ExtSimplex L.unop.len → ℝ :=
    fun {_} y θ s => 2 * (tupleWidth c y.1.1 / 4) * stageTime θ s.1
  have hcor : ∀ {L : SimplexCategoryᵒᵖ} (y : (P : SSet.{0}).obj L) (θ : Δ[1].obj L),
      IsCorrectable y.1.1 i₀ (tupleWidth c y.1.1 / 2 ^ (k - ((i₀ : ℕ) + 1)))
        (tupleWidth c y.1.1 / 4) (depth y θ) := fun y θ =>
    isCorrectable_of_isFlatAbove c hX hk hc y.2 (isPushDepth_stageTime (hW y) θ)
  choose q hq hflat hstr using fun (L : SimplexCategoryᵒᵖ) (y : (P : SSet.{0}).obj L)
    (θ : Δ[1].obj L) => exists_flatStep (hcor y θ)
  have hstr' : ∀ L y θ, IsStraightBelow X a (q L y θ) := fun L y θ => hstr L y θ a y.1.2
  let H : (P : SSet.{0}) ⊗ Δ[1] ⟶ (straightSub X m K a : SSet.{0}) :=
    { app := fun L => TypeCat.ofHom fun x => ⟨q L x.1 x.2, hstr' L x.1 x.2⟩
      naturality := fun L L' f => by
        ext x : 3
        obtain ⟨y, θ⟩ := x
        refine Subtype.ext (Subtype.ext ?_)
        show (q L' ((P : SSet.{0}).map f y) (Δ[1].map f θ)).1 =
          ((q L y θ).spatial f.unop.toOrderHom).1
        have hT : tupleWidth c ((P : SSet.{0}).map f y).1.1 = tupleWidth c y.1.1 :=
          tupleWidth_spatial (c := c) f.unop.toOrderHom y.1.1
        have hd : depth ((P : SSet.{0}).map f y) (Δ[1].map f θ) =
            fun s => depth y θ (ExtSimplex.map f.unop.toOrderHom s) := funext fun s => by
          show 2 * (_ / 4) * stageTime _ _ = 2 * (_ / 4) * stageTime _ _
          rw [hT, stageTime_map]
        rw [hq, hd, hT]
        refine Prod.ext ?_ (Prod.ext (funext fun j => funext fun β => ?_)
          (funext fun i => funext fun j => funext fun β => ?_))
        · show _ = fun d => ((q L y θ).intervals d).spatial _
          rw [StructuredShape.Tuple.intervals, hq]
          rfl
        · show _ = GraphInf.map _ ⁻¹' (q L y θ).1.2.1 j β
          rw [hq]
          exact flatStrata_spatial (hcor y θ) _ j β
        · show _ = WallGraph.map _ ⁻¹' (q L y θ).1.2.2 i j β
          rw [hq]
          exact flatWalls_spatial _ i j β }
  have hkeep : ∀ {L : SimplexCategoryᵒᵖ} (y : (P : SSet.{0}).obj L) (θ : Δ[1].obj L),
      y.1 ∈ (nextSub X m K a).obj L → H.app L (y, θ) ∈ (nextSub X m K a).obj L :=
    fun y θ hy => hstr _ y θ (a + 1) hy
  let H' : (((nextSub X m K a).preimage (𝟙 _ ≫ P.ι) : (P : SSet.{0}).Subcomplex) : SSet.{0}) ⊗
      Δ[1] ⟶ (nextSub X m K a : SSet.{0}) :=
    SSet.Subcomplex.lift (((nextSub X m K a).preimage (𝟙 _ ≫ P.ι)).ι ▷ _ ≫ H) (by
      rintro L _ ⟨⟨y, θ⟩, rfl⟩
      exact hkeep y.1 θ y.2)
  have hH' : H' ≫ (nextSub X m K a).ι = ((nextSub X m K a).preimage (𝟙 _ ≫ P.ι)).ι ▷ _ ≫ H :=
    SSet.Subcomplex.lift_ι _ _
  have h₀ : SSet.ι₀ ≫ H = 𝟙 _ ≫ P.ι := by
    ext L y : 4
    refine Subtype.ext (Subtype.ext ?_)
    show (q L y (SSet.ι₀.app L y).2).1 = y.1.1.1
    have hd : ∀ s, depth y (SSet.ι₀.app L y).2 s = 0 := fun s => by
      show _ * stageTime _ _ = 0
      rw [stageTime_ι₀, mul_zero]
    rw [hq, flatWalls_of_depth_eq_zero (hcor y _) hd,
      show flatStrata y.1.1 i₀ _ _ _ = y.1.1.strata from
        funext fun j => funext fun β => flatStrata_of_depth_eq_zero (hcor y _) hd j β]
  refine exists_subHomotopicId_stage hg hP (hasExtensions_id _) H h₀ H' ?_ ?_ fun L y => ?_
  · rw [hH', SSet.ι₀_comp_assoc, h₀]
  · rw [hH', SSet.ι₁_comp_assoc]
  · show IsFlatAbove (q L y (SSet.ι₁.app L y).2) i₀
      (tupleWidth c (q L y (SSet.ι₁.app L y).2) / 2 ^ (k - (i₀ : ℕ)))
    rw [tupleWidth_congr_labels c (p := y.1.1) fun i β => by
      rw [show (q L y (SSet.ι₁.app L y).2).strata = _ from
        congrArg (fun v => v.2.1) (hq L y (SSet.ι₁.app L y).2)]
      exact image_proj_flatStrata (hcor y _) i.succ β]
    refine stepWidth_eq (T := tupleWidth c y.1.1) (tupleWidth_pos (fun i x => (hc i x).1) _).le
      i₀.isLt ▸ hflat L y (SSet.ι₁.app L y).2 fun s => ?_
    show _ * stageTime _ _ = _
    rw [stageTime_ι₁, mul_one]

variable (X) in
include hX hk hc in
/-- **Flattening.** The bordisms with straight walls below `a` deform to flat ones, relative to
those with straight walls below `a + 1`. -/
theorem exists_flatten :
    ∃ g : (straightSub X m K a : SSet.{0}) ⟶ (straightSub X m K a : SSet.{0}),
      Test.IsSubHomotopicId (nextSub X m K a) g ∧
        ∀ (L : SimplexCategoryᵒᵖ) x, g.app L x ∈ (flatSub X m K a c).obj L := by
  suffices h : ∀ r ≤ k, ∃ g : (straightSub X m K a : SSet.{0}) ⟶ (straightSub X m K a : SSet.{0}),
      Test.IsSubHomotopicId (nextSub X m K a) g ∧
        ∀ (L : SimplexCategoryᵒᵖ) x, g.app L x ∈ (flatAboveSub X m K a c (k - r)).obj L by
    obtain ⟨g, hg, hflat⟩ := h k le_rfl
    refine ⟨g, hg, fun L x => ?_⟩
    have h0 := hflat L x
    rw [Nat.sub_self] at h0
    exact ⟨fun i j β => h0.collared i (Nat.zero_le _) j β,
      fun i i' j β => h0.nested i i' (Nat.zero_le _) j β⟩
  have := discrete_base X
  intro r hr
  induction r with
  | zero =>
    refine ⟨𝟙 _, Test.IsSubHomotopicId.id _, fun L x => ?_⟩
    exact ⟨div_pos (tupleWidth_pos (fun i y => (hc i y).1) _) (by positivity),
      fun i hi => absurd i.isLt (by omega), fun i i' hi => absurd (i'.isLt.trans i.isLt) (by omega),
      fun i i' hi => absurd i.isLt (by omega)⟩
  | succ r ih =>
    obtain ⟨g, hg, hP⟩ := ih (Nat.le_of_succ_le hr)
    have hlt : k - (r + 1) < k := by omega
    rw [show k - r = ((⟨k - (r + 1), hlt⟩ : Fin k) : ℕ) + 1 by simp only; omega] at hP
    exact exists_flattenStep m K a c hX hk hc ⟨k - (r + 1), hlt⟩ hg hP

end CobordismSingularities.Extend

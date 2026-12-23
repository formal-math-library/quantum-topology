/-
Tests for doubles and connecting manifolds of world sheets.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.DefectTQFT.FRS.Witnesses.DiscDouble
import Canon.Lemmas.CGP.UnitBall.Model.Core
import Canon.Lemmas.DefectTQFT.FRS.RoundSheets
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.SheetMaps
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Tests for doubles and connecting manifolds

The coordinate of the half-plane is a regular equation of its boundary; its square, its opposite,
its translate, a discontinuous function and one that is only once differentiable are not.  The
round sphere is the double of the disc, with marks of both signs of germs, and two round spheres
are the double of the sphere.  Every double has one point over a boundary point and two, exchanged
by `t ↦ -t`, over an inner one, and its two sheets meet along a smooth curve.  It has two marks for
a bulk and one for a boundary insertion, with the colours and framings of the construction;
orientation alone tells the colours apart, the band normals are framed alike and lie over one line,
and an annulus of the world sheet lifts to both sheets.  Its Lagrangian subspace consists of the
classes pulled back from the world sheet.  The ball is the connecting manifold of the disc; turned
upside down, or displaced by a map that is only once differentiable, it is not.
-/

noncomputable section

universe w v u

namespace DefectTQFT.FRS.DoubleSanity

open CategoryTheory MonoidalCategory MonObj Set AlgebraicTopology DiscWitness
open scoped ContDiff Manifold Topology

section BoundaryDefining

/-- The first coordinate of the half-plane. -/
def halfCoord (x : EuclideanHalfSpace 2) : ℝ :=
  x.1 0

theorem contMDiff_halfCoord : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ halfCoord :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff.comp
    (𝓡∂ 2).contMDiff

theorem halfCoord_eq_zero_iff (x : EuclideanHalfSpace 2) :
    halfCoord x = 0 ↔ x ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  change _ ↔ (𝓡∂ 2).IsBoundaryPoint x
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp [halfCoord, eq_comm, chartAt_self_eq]

/-- The coordinate of the half-plane is a regular equation of its boundary. -/
theorem isBoundaryDefining_halfCoord : IsBoundaryDefining halfCoord where
  contMDiff := contMDiff_halfCoord
  nonneg x := x.2
  eq_zero_iff := halfCoord_eq_zero_iff
  mfderiv_ne_zero x _ h := by
    have e : halfCoord = (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∘
        (𝓡∂ 2) := rfl
    have h1 := DFunLike.congr_fun ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasMFDerivAt.comp x
        ((𝓡∂ 2).hasMFDerivAt (x := x))).mfderiv
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
    rw [← e, h] at h1
    exact zero_ne_one (α := ℝ) (h1.trans (show _ = (1 : ℝ) by simp; rfl))

/-- Its square vanishes on the boundary to second order, so it is no regular equation. -/
theorem not_isBoundaryDefining_sq : ¬ IsBoundaryDefining fun x => halfCoord x ^ 2 := by
  intro hd
  let o : EuclideanHalfSpace 2 := ⟨0, le_refl _⟩
  have ho : halfCoord o = 0 := rfl
  refine hd.mfderiv_ne_zero o ((halfCoord_eq_zero_iff o).1 ho) ?_
  have h1 := ((hasDerivAt_pow 2 (halfCoord o)).hasFDerivAt.hasMFDerivAt.comp o
    ((contMDiff_halfCoord o).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  refine h1.trans (ContinuousLinearMap.ext fun v => ?_)
  simp [ho]
  rfl

/-- Its opposite is negative inside, so it is no equation of the boundary. -/
theorem not_isBoundaryDefining_neg : ¬ IsBoundaryDefining fun x => -halfCoord x := fun hd => by
  have h := hd.nonneg ⟨EuclideanSpace.single 0 1, by simp⟩
  simp [halfCoord] at h
  linarith

/-- Its translate does not vanish on the boundary. -/
theorem not_isBoundaryDefining_add_one : ¬ IsBoundaryDefining fun x => halfCoord x + 1 :=
  fun hd => by
    let o : EuclideanHalfSpace 2 := ⟨0, le_refl _⟩
    have ho : halfCoord o = 0 := rfl
    have h := (hd.eq_zero_iff o).2 ((halfCoord_eq_zero_iff o).1 ho)
    simp [ho] at h

/-- A function with a jump inside is no equation of the boundary. -/
theorem not_isBoundaryDefining_jump :
    ¬ IsBoundaryDefining fun x => if halfCoord x < 1 then halfCoord x else 5 := fun hd => by
  let c : ℝ → EuclideanHalfSpace 2 := fun t =>
    ⟨EuclideanSpace.single 0 |t|, by simp⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    by_cases hi : i = 0 <;> simp [hi] <;> fun_prop
  have hv : ∀ t, halfCoord (c t) = |t| := fun t => by simp [c, halfCoord]
  have h : Continuous fun t : ℝ => if |t| < 1 then |t| else (5 : ℝ) := by
    simpa only [Function.comp_def, hv] using hd.contMDiff.continuous.comp hc
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one h.continuousOn
    (show (2 : ℝ) ∈ Icc _ _ by norm_num)
  simp only at he
  split_ifs at he with ht1 <;> linarith

/-- The square of the positive part. -/
def posSq (t : ℝ) : ℝ :=
  max t 0 ^ 2

theorem hasDerivAt_posSq (t : ℝ) : HasDerivAt posSq (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with s hs
    simp [posSq, max_eq_right (le_of_lt hs)]
  · have h : posSq =O[𝓝 0] fun s : ℝ => ‖s - 0‖ ^ 2 := .of_norm_le fun s => by
      rw [posSq, sub_zero, norm_pow]
      gcongr
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right s 0)]
      exact max_le (le_abs_self s) (abs_nonneg s)
    simpa using (h.hasFDerivAt one_lt_two (𝕜 := ℝ)).hasDerivAt
  · rw [max_eq_left h.le]
    refine (by simpa using hasDerivAt_pow 2 t :
      HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with s hs
    simp [posSq, max_eq_left (le_of_lt hs)]

theorem contDiff_posSq : ContDiff ℝ 1 posSq :=
  contDiff_one_iff_deriv.2 ⟨fun t => (hasDerivAt_posSq t).differentiableAt, by
    rw [funext fun t => (hasDerivAt_posSq t).deriv]
    fun_prop⟩

/-- It is not twice differentiable at `0`. -/
theorem not_contDiffAt_posSq : ¬ ContDiffAt ℝ 2 posSq 0 := fun h => by
  have h1 : DifferentiableAt ℝ (deriv posSq) 0 := by
    have := (h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact this.clm_apply (differentiableAt_const _)
  rw [funext fun t => (hasDerivAt_posSq t).deriv] at h1
  have h2 : DifferentiableAt ℝ (fun t : ℝ => 2 * max t 0 - t) 0 := h1.sub differentiableAt_id
  refine not_differentiableAt_abs_zero (h2.congr_of_eventuallyEq (.of_forall fun t => ?_))
  rcases le_total t 0 with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg]
  ring

/-- A function that is once but not twice differentiable inside is no equation of the boundary. -/
theorem not_isBoundaryDefining_kink :
    ¬ IsBoundaryDefining fun x => halfCoord x + max (halfCoord x - 1) 0 ^ 2 := fun hd => by
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => EuclideanSpace.single 0 (1 + t)
  have hq : ContDiff ℝ ∞ q := by
    refine contDiff_euclidean.2 fun i => ?_
    by_cases hi : i = 0
    · simpa [q, hi] using contDiff_const.add contDiff_id
    · simpa [q, hi] using contDiff_const
  have hn : range (𝓡∂ 2) ∈ 𝓝 (q 0) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact Filter.mem_of_superset ((isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds
        (by simp [q] : (0 : ℝ) < q 0 0)) fun y (hy : 0 < y 0) => hy.le
  have h : ContDiffAt ℝ ∞ (fun t : ℝ => halfCoord ((𝓡∂ 2).symm (q t)) +
      posSq (halfCoord ((𝓡∂ 2).symm (q t)) - 1)) 0 :=
    (hd.contMDiff.contMDiffAt.comp 0 (((𝓡∂ 2).contMDiffOn_symm.contMDiffAt hn).comp 0
      hq.contMDiff.contMDiffAt)).contDiffAt
  refine not_contDiffAt_posSq (((h.of_le ENat.LEInfty.out).sub
    (contDiffAt_const (c := (1 : ℝ)) |>.add contDiffAt_id)).congr_of_eventuallyEq ?_)
  filter_upwards [hq.continuous.continuousAt.preimage_mem_nhds hn] with t ht
  have hv : halfCoord ((𝓡∂ 2).symm (q t)) = 1 + t :=
    (congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) ((𝓡∂ 2).right_inv ht)).trans (by simp [q])
  simp [hv]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- An equation of the boundary is positive exactly inside. -/
theorem pos_iff_interior {h : X → ℝ} (hd : IsBoundaryDefining h) (x : X) :
    0 < h x ↔ x ∈ (𝓡∂ 2).interior X := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← hd.eq_zero_iff]
  exact ⟨ne_of_gt, fun h0 => lt_of_le_of_ne (hd.nonneg x) (Ne.symm h0)⟩

end BoundaryDefining

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} (D : Double X)

theorem snd_sq (s : D.surface.surface.carrier) : (D.incl s).2 ^ 2 = D.height (D.incl s).1 :=
  (D.range_incl ▸ mem_range_self s : D.incl s ∈ {p : X.carrier × ℝ | p.2 ^ 2 = D.height p.1})

/-- The middle of the double lies over the boundary of the world sheet. -/
theorem snd_eq_zero_iff (s : D.surface.surface.carrier) :
    (D.incl s).2 = 0 ↔ (D.incl s).1 ∈ (𝓡∂ 2).boundary X.carrier := by
  rw [← D.isBoundaryDefining.eq_zero_iff, ← snd_sq]
  exact (pow_eq_zero_iff two_ne_zero).symm

/-- A tangent vector of the double is determined by its projection to the world sheet and its
slope. -/
theorem eq_of_projection_of_slope {s : D.surface.surface.carrier} {v w : TangentSpace (𝓡 2) s}
    (h1 : mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s v =
      mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s w)
    (h2 : rateAlong (fun y => (D.incl y).2) s v = rateAlong (fun y => (D.incl y).2) s w) : v = w := by
  have hd := D.contMDiff_incl.mdifferentiable (by simp) s
  have e1 : ∀ v, mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s v =
      (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D.incl s v).1 := fun v => by
    have h := mfderiv_comp_apply s mdifferentiableAt_fst hd v
    rw [mfderiv_fst] at h
    exact h
  have e2 : ∀ v, rateAlong (fun y => (D.incl y).2) s v =
      (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D.incl s v).2 := fun v => by
    have h := mfderiv_comp_apply s mdifferentiableAt_snd hd v
    rw [mfderiv_snd] at h
    exact h
  exact D.injective_mfderiv_incl s (Prod.ext ((e1 v).symm.trans (h1.trans (e1 w)))
    ((e2 v).symm.trans (h2.trans (e2 w))))

/-- The two sheets are glued along a smooth curve: `0` is a regular value of the height. -/
theorem contMDiff_snd_regular :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun s => (D.incl s).2) ∧
      ∀ s, (D.incl s).2 = 0 → ∃ v, rateAlong (fun y => (D.incl y).2) s v ≠ 0 := by
  refine ⟨contMDiff_snd.comp D.contMDiff_incl, fun s hs => ?_⟩
  by_contra! h
  have hinj : Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s) := fun v w hvw =>
    eq_of_projection_of_slope D hvw ((h v).trans (h w).symm)
  have hsurj : Function.Surjective (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s) :=
    LinearMap.surjective_of_injective (K := ℝ) (V := EuclideanSpace ℝ (Fin 2)) hinj
  refine D.isBoundaryDefining.mfderiv_ne_zero _ ((snd_eq_zero_iff D s).1 hs)
    (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨v, rfl⟩ := hsurj v
  have h1 := mfderiv_comp_apply s (D.isBoundaryDefining.contMDiff.mdifferentiable (by simp) _)
    ((contMDiff_fst.comp D.contMDiff_incl).mdifferentiable (by simp) s) v
  have h2 := ((hasDerivAt_pow 2 (D.incl s).2).hasFDerivAt.hasMFDerivAt.comp s
    ((contMDiff_snd.comp D.contMDiff_incl).mdifferentiable (by simp) s).hasMFDerivAt).mfderiv
  rw [show (fun t : ℝ => t ^ 2) ∘ (Prod.snd ∘ D.incl) =
    D.height ∘ (Prod.fst ∘ D.incl) from funext (snd_sq D), hs] at h2
  refine h1.symm.trans ((DFunLike.congr_fun h2 v).trans ?_)
  simp
  rfl

/-- The sphere with two insertions has a double. -/
theorem exists_double_sphere {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
    (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) :
    Nonempty (Double (RoundSheets.spherePair φ hφ)) :=
  ⟨RoundSheets.sphereDouble φ hφ⟩

/-- Over a boundary point there is one point of the double. -/
theorem existsUnique_of_boundary {x : X.carrier} (hx : x ∈ (𝓡∂ 2).boundary X.carrier) :
    ∃! s, (D.incl s).1 = x := by
  have h0 : ∀ s, (D.incl s).1 = x → D.incl s = (x, 0) := fun s hs =>
    Prod.ext hs ((snd_eq_zero_iff D s).2 (hs ▸ hx))
  obtain ⟨s, hs⟩ : ((x, 0) : X.carrier × ℝ) ∈ range D.incl := by
    rw [D.range_incl]
    simp [(D.isBoundaryDefining.eq_zero_iff x).2 hx]
  exact ⟨s, congrArg Prod.fst hs, fun s' hs' => D.injective_incl ((h0 s' hs').trans hs.symm)⟩

/-- Over an inner point there is one point of the double above and one below, and no other. -/
theorem existsUnique_of_interior {x : X.carrier} (hx : x ∈ (𝓡∂ 2).interior X.carrier) :
    (∃! s, (D.incl s).1 = x ∧ 0 < (D.incl s).2) ∧ (∃! s, (D.incl s).1 = x ∧ (D.incl s).2 < 0) ∧
      ∀ s, (D.incl s).1 = x → (D.incl s).2 ≠ 0 := by
  have hpos := (pos_iff_interior D.isBoundaryDefining x).2 hx
  have hr : 0 < Real.sqrt (D.height x) := Real.sqrt_pos.2 hpos
  have hne : ∀ s, (D.incl s).1 = x → (D.incl s).2 = Real.sqrt (D.height x) ∨
      (D.incl s).2 = -Real.sqrt (D.height x) := fun s hs => by
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    rw [Real.sq_sqrt hpos.le, snd_sq, hs]
  have hex : ∀ t : ℝ, t ^ 2 = D.height x → ∃ s, D.incl s = (x, t) := fun t ht => by
    have h : ((x, t) : X.carrier × ℝ) ∈ range D.incl := by rw [D.range_incl]; exact ht
    exact h
  obtain ⟨a, ha⟩ := hex _ (Real.sq_sqrt hpos.le)
  obtain ⟨b, hb⟩ := hex (-Real.sqrt (D.height x)) (by rw [neg_sq, Real.sq_sqrt hpos.le])
  refine ⟨⟨a, ⟨congrArg Prod.fst ha, by rw [ha]; exact hr⟩, fun s ⟨hs, hs'⟩ =>
      D.injective_incl (ha ▸ Prod.ext hs ?_)⟩,
    ⟨b, ⟨congrArg Prod.fst hb, by rw [hb]; exact neg_neg_of_pos hr⟩, fun s ⟨hs, hs'⟩ =>
      D.injective_incl (hb ▸ Prod.ext hs ?_)⟩, fun s hs h0 => ?_⟩
  · exact (hne s hs).resolve_right fun h => by linarith
  · exact (hne s hs).resolve_left fun h => by linarith
  · rcases hne s hs with h | h <;> linarith

/-- The double is two copies of the world sheet glued along the boundary. -/
theorem exists_glued_copies :
    ∃ g : C(X.carrier × Bool, D.surface.surface.carrier), Topology.IsQuotientMap g ∧
      (∀ x b, (D.incl (g (x, b))).1 = x) ∧
      (∀ x, 0 ≤ (D.incl (g (x, true))).2 ∧ (D.incl (g (x, false))).2 ≤ 0) ∧
      ∀ p q, g p = g q ↔ p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ∈ (𝓡∂ 2).boundary X.carrier) := by
  let lift : X.carrier × Bool → X.carrier × ℝ := fun p =>
    (p.1, (if p.2 then 1 else -1) * Real.sqrt (D.height p.1))
  have hr : ∀ p, lift p ∈ range D.incl := fun p => by
    rw [D.range_incl, mem_ofPred_eq, mul_pow, Real.sq_sqrt (D.isBoundaryDefining.nonneg _)]
    cases p.2 <;> simp [lift]
  choose g hg using hr
  have hl : Continuous lift := continuous_fst.prodMk
    ((((continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1))).comp
      continuous_snd).mul
        (Real.continuous_sqrt.comp (D.isBoundaryDefining.contMDiff.continuous.comp continuous_fst)))
  have hemb : Topology.IsClosedEmbedding D.incl :=
    D.incl.continuous.isClosedEmbedding D.injective_incl
  have hc : Continuous g := hemb.isInducing.continuous_iff.2 (by
    rw [show D.incl ∘ g = lift from funext hg]
    exact hl)
  have hs : Function.Surjective g := fun s => by
    refine ⟨((D.incl s).1, decide (0 ≤ (D.incl s).2)), D.injective_incl ?_⟩
    rw [hg]
    refine Prod.ext rfl ?_
    simp only [lift, ← snd_sq, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (D.incl s).2 with h | h <;> simp [h, abs_of_nonneg, abs_of_neg, not_le.2]
  refine ⟨⟨g, hc⟩, hc.isClosedMap.isQuotientMap hc hs, fun x b => by simp [hg, lift],
    fun x => ?_, fun p q => ?_⟩
  · simp [hg, lift, Real.sqrt_nonneg]
  · refine (D.injective_incl.eq_iff (a := g p) (b := g q)).symm.trans ?_
    rw [hg, hg]
    obtain ⟨x, b⟩ := p
    obtain ⟨y, c⟩ := q
    simp only [lift, Prod.ext_iff]
    refine and_congr_right fun hxy => ?_
    subst hxy
    rw [← D.isBoundaryDefining.eq_zero_iff, ← Real.sqrt_eq_zero (D.isBoundaryDefining.nonneg x)]
    generalize Real.sqrt (D.height x) = r
    cases b <;> cases c <;> simp [eq_comm (a := -r)] <;> constructor <;> intro h <;> linarith

/-- The reflection `t ↦ -t` maps the double to itself. -/
theorem existsUnique_opposite (s : D.surface.surface.carrier) :
    ∃! s', D.incl s' = ((D.incl s).1, -(D.incl s).2) := by
  obtain ⟨s', hs'⟩ : ((D.incl s).1, -(D.incl s).2) ∈ range D.incl := by
    rw [D.range_incl]
    simpa using snd_sq D s
  exact ⟨s', hs', fun t ht => D.injective_incl (ht.trans hs'.symm)⟩

/-- The sheet below does not have the orientation of the world sheet. -/
theorem not_preservesAt_below {s : D.surface.surface.carrier} (hs : (D.incl s).2 < 0) :
    ¬ D.surface.surface.orientation.PreservesAt X.orientation (fun y => (D.incl y).1) s := by
  rintro ⟨L, hL, ho⟩
  obtain ⟨L', hL', ho'⟩ := D.lower_orientation s hs
  obtain rfl : L = L' := LinearEquiv.ext fun v => (hL v).trans (hL' v).symm
  exact Module.Ray.ne_neg_self _ (ho.symm.trans ho')

/-- A mark over a bulk insertion on the upper sheet is coloured `U`, framed so that its normal
followed by the germ is positive. -/
theorem mark_above {b : X.Bulk} {m : DGGPR.MarkedPoint C D.surface.surface}
    (hm : m ∈ D.surface.marks) (h : (D.incl m.pt).1 = X.bulkPt b) (ht : 0 < (D.incl m.pt).2) :
    m.colour = X.bulkLeft b ∧ IsPositivePair X.orientation (X.bulkPt b)
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec) (X.bulkVec b) := by
  obtain ⟨m', hm', hi, -, hc, hp⟩ := D.marks_bulk b true
  have he : m'.pt = m.pt := by
    refine ((existsUnique_of_interior D (X.bulkPt_interior b)).1.unique
      ⟨congrArg Prod.fst hi, ?_⟩ ⟨h, ht⟩)
    rw [hi]
    simpa using (pos_iff_interior D.isBoundaryDefining _).2 (X.bulkPt_interior b)
  obtain rfl := D.surface.injOn_pt hm' hm he
  exact ⟨hc, hp⟩

/-- A mark over a bulk insertion on the lower sheet is coloured `V`, and the germ followed by its
normal is positive. -/
theorem mark_below {b : X.Bulk} {m : DGGPR.MarkedPoint C D.surface.surface}
    (hm : m ∈ D.surface.marks) (h : (D.incl m.pt).1 = X.bulkPt b) (ht : (D.incl m.pt).2 < 0) :
    m.colour = X.bulkRight b ∧ IsPositivePair X.orientation (X.bulkPt b) (X.bulkVec b)
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec) := by
  obtain ⟨m', hm', hi, -, hc, hp⟩ := D.marks_bulk b false
  have he : m'.pt = m.pt := by
    refine ((existsUnique_of_interior D (X.bulkPt_interior b)).2.1.unique
      ⟨congrArg Prod.fst hi, ?_⟩ ⟨h, ht⟩)
    rw [hi]
    simpa using (pos_iff_interior D.isBoundaryDefining _).2 (X.bulkPt_interior b)
  obtain rfl := D.surface.injOn_pt hm' hm he
  exact ⟨hc, hp⟩

/-- Orientation alone tells the colours apart: at a point over a bulk insertion the projection
keeps the orientation exactly at the mark coloured `U`, and reverses it at the one coloured
`V`. -/
theorem colour_of_preservesAt {b : X.Bulk} {m : DGGPR.MarkedPoint C D.surface.surface}
    (hm : m ∈ D.surface.marks) (h : (D.incl m.pt).1 = X.bulkPt b) :
    (D.surface.surface.orientation.PreservesAt X.orientation (fun y => (D.incl y).1) m.pt →
        m.colour = X.bulkLeft b) ∧
      (D.surface.surface.orientation.PreservesAt (-X.orientation) (fun y => (D.incl y).1) m.pt →
        m.colour = X.bulkRight b) := by
  have h0 := (existsUnique_of_interior D (X.bulkPt_interior b)).2.2 _ h
  refine ⟨fun ho => ?_, fun ho => ?_⟩ <;> rcases lt_or_gt_of_ne h0 with hlt | hgt
  · exact absurd ho (not_preservesAt_below D hlt)
  · exact (mark_above D hm h hgt).1
  · exact (mark_below D hm h hlt).1
  · obtain ⟨L, hL, hL'⟩ := ho
    obtain ⟨L', hL2, hL2'⟩ := D.upper_orientation m.pt hgt
    obtain rfl : L = L' := LinearEquiv.ext fun v => (hL v).trans (hL2 v).symm
    exact absurd (hL2'.symm.trans hL') (Module.Ray.ne_neg_self _)

/-- In the oriented double all marks over bulk insertions are framed alike: the germ lifts to a
tangent vector `w` of the double, and the band normal followed by `w` is a positive frame. -/
theorem exists_germ_lift {b : X.Bulk} {m : DGGPR.MarkedPoint C D.surface.surface}
    (hm : m ∈ D.surface.marks) (h : (D.incl m.pt).1 = X.bulkPt b) :
    ∃ w : TangentSpace (𝓡 2) m.pt,
      IsPositiveFrame D.surface.surface.orientation m.pt ![m.vec, w] ∧
        tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt w) =
          tangentCoord (X.bulkVec b) := by
  have key : ∀ o' : Manifold.Orientation (𝓡∂ 2) X.carrier,
      D.surface.surface.orientation.PreservesAt o' (fun y => (D.incl y).1) m.pt →
      IsPositivePair o' (X.bulkPt b)
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec) (X.bulkVec b) →
      ∃ w : TangentSpace (𝓡 2) m.pt,
        IsPositiveFrame D.surface.surface.orientation m.pt ![m.vec, w] ∧
          tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt w) =
            tangentCoord (X.bulkVec b) := by
    intro o'
    generalize X.bulkVec b = g
    revert g
    rw [← h]
    rintro g ⟨A, hA, hAo⟩ ⟨β, hβ, hβo⟩
    refine ⟨A.symm g, ⟨finrank_euclideanSpace_fin, β.map A.symm, fun i => ?_, ?_⟩,
      congrArg tangentCoord ((hA _).symm.trans (A.apply_symm_apply g))⟩
    · rw [Module.Basis.map_apply, hβ]
      generalize Fin.cast _ i = l
      fin_cases l
      · exact (congrArg A.symm (hA m.vec).symm).trans (A.symm_apply_apply m.vec)
      · rfl
    · rw [Module.Basis.orientation_map, hβo,
        ← (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo]
      rw [← _root_.Orientation.map_symm]
      exact Equiv.symm_apply_apply _ _
  rcases lt_or_gt_of_ne ((existsUnique_of_interior D (X.bulkPt_interior b)).2.2 _ h) with hlt | hgt
  · exact key _ (D.lower_orientation _ hlt)
      (isPositivePair_neg_iff.2 (mark_below D hm h hlt).2)
  · exact key _ (D.upper_orientation _ hgt) (mark_above D hm h hgt).2

/-- The framings of the two marks over a bulk insertion lie over one line of the world sheet. -/
theorem exists_framing_line (b : X.Bulk) :
    ∃ l : EuclideanSpace ℝ (Fin 2), ∀ m ∈ D.surface.marks, (D.incl m.pt).1 = X.bulkPt b →
      ∃ c : ℝ, tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec) = c • l := by
  obtain ⟨hu, -, h0⟩ := existsUnique_of_interior D (X.bulkPt_interior b)
  have key : ∀ m ∈ D.surface.marks, ∀ m' ∈ D.surface.marks, (D.incl m.pt).1 = X.bulkPt b →
      (D.incl m'.pt).1 = X.bulkPt b → 0 < (D.incl m.pt).2 → ∃ c : ℝ,
        tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m'.pt m'.vec) =
          c • tangentCoord (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec) := by
    intro m hm m' hm' h h' ht
    rcases lt_or_gt_of_ne (h0 _ h') with ht' | ht'
    · obtain ⟨c, -, hc⟩ := D.marks_bulk_opposite b m hm m' hm' h h' ht ht'
      exact ⟨-c, hc⟩
    · obtain rfl := D.surface.injOn_pt hm hm' (hu.unique ⟨h, ht⟩ ⟨h', ht'⟩)
      exact ⟨1, (one_smul ℝ _).symm⟩
  obtain ⟨m, hm, hi, -⟩ := D.marks_bulk b true
  have h1 : (D.incl m.pt).1 = X.bulkPt b := congrArg Prod.fst hi
  refine ⟨_, fun m' hm' h' => key m hm m' hm' h1 h' ?_⟩
  refine lt_of_le_of_ne ?_ (h0 _ h1).symm
  rw [hi]
  simp [Real.sqrt_nonneg]

/-- An embedded annulus of the world sheet gives the two embeddings `f_i`, `f_j` of the source:
`f` lifted to the upper sheet and `(x, y, z) ↦ f (x, -y, z)` to the lower one, both preserving
orientation, with disjoint images. -/
theorem exists_annulus_lifts {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} (hf : IsCircleCollar X f ε) :
    ∃ F : Bool → ℝ × ℝ × ℝ → D.surface.surface.carrier,
      (∀ p ∈ equatorialAnnulus ε,
        ((D.incl (F true p)).1 = f p ∧ 0 < (D.incl (F true p)).2) ∧
        ((D.incl (F false p)).1 = f (p.1, -p.2.1, p.2.2) ∧ (D.incl (F false p)).2 < 0)) ∧
      (∀ u, InjOn (F u) (equatorialAnnulus ε)) ∧
      Disjoint (F true '' equatorialAnnulus ε) (F false '' equatorialAnnulus ε) ∧
      ∀ u, ∀ p ∈ equatorialAnnulus ε, ∀ v w : ℝ × ℝ × ℝ,
        p.1 * v.1 + p.2.1 * v.2.1 + p.2.2 * v.2.2 = 0 →
        p.1 * w.1 + p.2.1 * w.2.1 + p.2.2 * w.2.2 = 0 → 0 < RibbonGraphB.det3 p v w →
          IsPositiveFrame D.surface.surface.orientation (F u p)
            ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (F u) p v,
              mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (F u) p w] := by
  have hm : ∀ u, ∀ p ∈ equatorialAnnulus ε, mirror u p ∈ equatorialAnnulus ε := fun u p hp =>
    ⟨mirror_mem_roundSphere hp.1, hp.2⟩
  have hi : ∀ u, ∀ p ∈ equatorialAnnulus ε, f (mirror u p) ∈ (𝓡∂ 2).interior X.carrier :=
    fun u p hp => hf.interior (mem_image_of_mem f (hm u p hp))
  refine ⟨fun u p => D.sheetLift u (f (mirror u p)), fun p hp => ?_, fun u p hp q hq hpq => ?_,
    ?_, fun u p hp v w hv hw hd => ?_⟩
  · have h1 := D.sheetLift_sign (b := true) (hi true p hp)
    have h2 := D.sheetLift_sign (b := false) (hi false p hp)
    simp only [side, if_true, Bool.false_eq_true, if_false, _root_.one_mul, neg_mul, Left.neg_pos_iff]
      at h1 h2
    exact ⟨⟨by simp [side], h1⟩, ⟨by simp [side], h2⟩⟩
  · have h1 := congrArg (fun s => (D.incl s).1) hpq
    simp only [Double.incl_sheetLift] at h1
    have h2 := hf.injOn (hm u p hp) (hm u q hq) h1
    exact (mirror_mirror u p).symm.trans ((congrArg (mirror u) h2).trans (mirror_mirror u q))
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have h1 := D.sheetLift_sign (b := true) (hi true p hp)
    have h2 := D.sheetLift_sign (b := false) (hi false q hq)
    rw [show D.sheetLift false (f (mirror false q)) = D.sheetLift true (f (mirror true p)) from hpq]
      at h2
    simp only [side, if_true, Bool.false_eq_true, if_false, _root_.one_mul, neg_mul, Left.neg_pos_iff]
      at h1 h2
    exact lt_asymm h1 h2
  · obtain ⟨O, hO, hsub, hfO⟩ := hf.contMDiffOn
    exact D.isPositiveFrame_sheetLift
      ((hfO _ (hsub (hm u p hp))).contMDiffAt (hO.mem_nhds (hsub (hm u p hp)))) (hi u p hp)
      (hf.positive _ (hm u p hp)) hv hw hd

/-- The framing at a boundary insertion points up exactly when its germ is positive. -/
theorem mark_boundary {b : X.Bdry} {m : DGGPR.MarkedPoint C D.surface.surface}
    (hm : m ∈ D.surface.marks) (h : (D.incl m.pt).1 = X.bdryPt b) :
    m.colour = X.bdryColour b ∧ (0 < rateAlong (fun y => (D.incl y).2) m.pt m.vec ↔
      IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) := by
  obtain ⟨m', hm', hi, -, hc, -, hu, hd⟩ := D.marks_bdry b
  have he : m'.pt = m.pt :=
    (existsUnique_of_boundary D (X.bdryPt_boundary b)).unique (congrArg Prod.fst hi) h
  obtain rfl := D.surface.injOn_pt hm' hm he
  exact ⟨hc, fun h1 => by_contra fun h2 => lt_asymm h1 (hd h2), hu⟩

/-- At a boundary insertion the framing spans the directions that project to zero. -/
theorem projection_eq_zero_iff {b : X.Bdry} {m : DGGPR.MarkedPoint C D.surface.surface}
    (hm : m ∈ D.surface.marks) (h : (D.incl m.pt).1 = X.bdryPt b) (v : TangentSpace (𝓡 2) m.pt) :
    mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt v = 0 ↔ ∃ c : ℝ, v = c • m.vec := by
  obtain ⟨m', hm', hi, -, -, h0, hu, hd⟩ := D.marks_bdry b
  have he : m'.pt = m.pt :=
    (existsUnique_of_boundary D (X.bdryPt_boundary b)).unique (congrArg Prod.fst hi) h
  obtain rfl := D.surface.injOn_pt hm' hm he
  refine ⟨fun hv => ?_, ?_⟩
  · have hr : rateAlong (fun y => (D.incl y).2) m'.pt m'.vec ≠ 0 := by
      by_cases hp : IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)
      · exact (hu hp).ne'
      · exact (hd hp).ne
    refine ⟨rateAlong (fun y => (D.incl y).2) m'.pt v / rateAlong (fun y => (D.incl y).2) m'.pt m'.vec,
      eq_of_projection_of_slope D (hv.trans ?_) ?_⟩
    · exact (((map_smul _ _ _).trans (congrArg _ h0)).trans (smul_zero _)).symm
    · exact ((map_smul (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => (D.incl y).2) m'.pt) _ m'.vec).trans
        (div_mul_cancel₀ _ hr)).symm
  · rintro ⟨c, rfl⟩
    exact ((map_smul _ _ _).trans (congrArg _ h0)).trans (smul_zero _)

/-- All marks are directed into the connecting manifold, and there are two for every bulk and
one for every boundary insertion. -/
theorem marks_positive_and_ncard :
    (∀ m ∈ D.surface.marks, m.positive = false) ∧
      D.surface.marks.ncard = 2 * Fintype.card X.Bulk + Fintype.card X.Bdry := by
  choose f hf hfi hfs hfr using D.marks_bulk
  choose g hg hgi hgs hgr using D.marks_bdry
  let F : X.Bulk × Bool ⊕ X.Bdry → DGGPR.MarkedPoint C D.surface.surface :=
    Sum.elim (fun a => f a.1 a.2) g
  have hnb : ∀ b c, X.bulkPt b ≠ X.bdryPt c := fun b c h => by
    have hi : (𝓡∂ 2).IsInteriorPoint (X.bdryPt c) := h ▸ X.bulkPt_interior b
    exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi) (X.bdryPt_boundary c)
  have hF : Function.Injective F := by
    rintro (⟨b, a⟩ | c) (⟨b', a'⟩ | c') h <;> have e := congrArg (fun m => D.incl m.pt) h <;>
      simp only [F, Sum.elim_inl, Sum.elim_inr, hfi, hgi, Prod.ext_iff] at e
    · obtain rfl := X.bulkPt_injective e.1
      have hr : 0 < Real.sqrt (D.height (X.bulkPt b)) :=
        Real.sqrt_pos.2 ((pos_iff_interior D.isBoundaryDefining _).2 (X.bulkPt_interior b))
      cases a <;> cases a' <;> simp at e ⊢ <;> linarith
    · exact absurd e.1 (hnb _ _)
    · exact absurd e.1.symm (hnb _ _)
    · rw [X.bdryPt_injective e.1]
  have hrange : range F = D.surface.marks := by
    refine Subset.antisymm (range_subset_iff.2 ?_) fun m hm => ?_
    · rintro (⟨b, a⟩ | c)
      · exact hf b a
      · exact hg c
    rcases D.marks_over m hm with ⟨b, hb⟩ | ⟨c, hc⟩
    · obtain ⟨hu, hl, h0⟩ := existsUnique_of_interior D (X.bulkPt_interior b)
      have hr : 0 < Real.sqrt (D.height (X.bulkPt b)) :=
        Real.sqrt_pos.2 ((pos_iff_interior D.isBoundaryDefining _).2 (X.bulkPt_interior b))
      rcases lt_or_gt_of_ne (h0 m.pt hb.symm) with h | h
      · refine ⟨Sum.inl (b, false), D.surface.injOn_pt (hf b false) hm
          (hl.unique ⟨congrArg Prod.fst (hfi b false), ?_⟩ ⟨hb.symm, h⟩)⟩
        rw [hfi]
        simpa using hr
      · refine ⟨Sum.inl (b, true), D.surface.injOn_pt (hf b true) hm
          (hu.unique ⟨congrArg Prod.fst (hfi b true), ?_⟩ ⟨hb.symm, h⟩)⟩
        rw [hfi]
        simpa using hr
    · exact ⟨Sum.inr c, D.surface.injOn_pt (hg c) hm
        ((existsUnique_of_boundary D (X.bdryPt_boundary c)).unique
          (congrArg Prod.fst (hgi c)) hc.symm)⟩
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [← hrange] at hm
    obtain ⟨⟨b, a⟩ | c, rfl⟩ := hm
    · exact hfs b a
    · exact hgs c
  · rw [← hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hF]
    simp [Nat.card_eq_fintype_card, mul_comm]

/-- The Lagrangian subspace consists of the classes pulled back from the world sheet. -/
theorem lagrangian_eq_range_projection :
    D.surface.lagrangian = LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      (⟨fun s => (D.incl s).1, D.incl.continuous.fst⟩ : C(D.surface.surface.carrier, X.carrier))) :=
      by
  let R : Set (X.carrier × ℝ) := {p | p.2 ^ 2 ≤ D.height p.1}
  let j : C(D.surface.surface.carrier, R) :=
    ⟨fun s => ⟨D.incl s, (snd_sq D s).le⟩, D.incl.continuous.subtype_mk _⟩
  let π : C(R, X.carrier) := ⟨fun p => p.1.1, continuous_subtype_val.fst⟩
  let i : C(X.carrier, R) :=
    ⟨fun x => ⟨(x, 0), show (0 : ℝ) ^ 2 ≤ _ by simpa using D.isBoundaryDefining.nonneg x⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have hH : (i.comp π).Homotopic (ContinuousMap.id R) := ⟨{
    toFun := fun sp => ⟨(sp.2.1.1, (sp.1 : ℝ) * sp.2.1.2), by
      have h1 : ((sp.1 : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ sp.1.2.1 sp.1.2.2
      calc ((sp.1 : ℝ) * sp.2.1.2) ^ 2 = (sp.1 : ℝ) ^ 2 * sp.2.1.2 ^ 2 := mul_pow _ _ _
        _ ≤ 1 * sp.2.1.2 ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ ≤ D.height sp.2.1.1 := (_root_.one_mul _).trans_le sp.2.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun p => by simp [i, π]
    map_one_left := fun p => by simp }⟩
  have hs : Function.Surjective (singularCohomologyB.map ℝ ℝ 1 π) := fun c => by
    refine ⟨singularCohomologyB.map ℝ ℝ 1 i c, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hH, singularCohomologyB.map_id]
    rfl
  rw [D.lagrangian_eq]
  change LinearMap.range (singularCohomologyB.map ℝ ℝ 1 j) = _
  rw [show (⟨fun s => (D.incl s).1, D.incl.continuous.fst⟩ : C(_, X.carrier)) = π.comp j from rfl,
    singularCohomologyB.map_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 hs)]

section ConnectingManifold

variable {W : BordismB (DGGPR.DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {e : W.carrier → X.carrier × ℝ}

/-- The world sheet lies in its connecting manifold as `t = 0`. -/
theorem middle_mem_range (h : D.IsConnectingManifold W e) (x : X.carrier) : (x, 0) ∈ range e := by
  rw [h.range_eq]
  simpa using D.isBoundaryDefining.nonneg x

/-- The points over the level set are those of the outgoing end. -/
theorem mem_level_iff (h : D.IsConnectingManifold W e) (w : W.carrier) :
    (e w).2 ^ 2 = D.height (e w).1 ↔ w ∈ range W.outEnd := by
  constructor
  · intro hw
    obtain ⟨s, hs⟩ : e w ∈ range D.incl := by rw [D.range_incl]; exact hw
    exact ⟨s, h.injective ((h.outEnd s).trans hs)⟩
  · rintro ⟨s, rfl⟩
    rw [h.outEnd]
    exact snd_sq D s

/-- The Lagrangian subspace of the double consists of the classes that extend to the connecting
manifold. -/
theorem lagrangian_eq_range_outEnd (h : D.IsConnectingManifold W e) :
    D.surface.lagrangian = LinearMap.range (singularCohomologyB.map ℝ ℝ 1
      W.outEnd) := by
  let R : Set (X.carrier × ℝ) := {p | p.2 ^ 2 ≤ D.height p.1}
  have hR : ∀ w, e w ∈ R := fun w => h.range_eq.subset (mem_range_self w)
  let E : W.carrier → R := fun w => ⟨e w, hR w⟩
  have hE : Continuous E := h.contMDiff.continuous.subtype_mk hR
  have hb : Function.Bijective E := ⟨fun a b hab => h.injective (congrArg Subtype.val hab),
    fun q => by
      obtain ⟨w, hw⟩ := h.range_eq.symm.subset q.2
      exact ⟨w, Subtype.ext hw⟩⟩
  let H : W.carrier ≃ₜ R :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective E hb) hE
  let f : C(W.carrier, R) := ⟨E, hE⟩
  let f' : C(R, W.carrier) := ⟨H.symm, H.symm.continuous⟩
  have hf : Function.Surjective (singularCohomologyB.map ℝ ℝ 1 f) := fun c => by
    refine ⟨singularCohomologyB.map ℝ ℝ 1 f' c, ?_⟩
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show f'.comp f = ContinuousMap.id _ from ContinuousMap.ext fun w => H.symm_apply_apply w,
      singularCohomologyB.map_id]
    rfl
  let o : C(D.surface.surface.carrier, W.carrier) := W.outEnd
  let j : C(D.surface.surface.carrier, R) :=
    ⟨fun s => ⟨D.incl s, (snd_sq D s).le⟩, D.incl.continuous.subtype_mk _⟩
  rw [D.lagrangian_eq]
  change LinearMap.range (singularCohomologyB.map ℝ ℝ 1 j) = _
  rw [show j = f.comp o from ContinuousMap.ext fun s => Subtype.ext (h.outEnd s).symm,
    singularCohomologyB.map_comp, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 hf)]

/-- The identification with the region has bijective differentials. -/
theorem bijective_mfderiv (h : D.IsConnectingManifold W e) (w : W.carrier) :
    Function.Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e w) := by
  obtain ⟨L, hL, -⟩ := h.preserves w
  have e' : ⇑(mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e w) = L := funext fun v => (hL v).symm
  rw [e']
  exact L.bijective

end ConnectingManifold

section Rotation

/-- The half turn of the solid cylinder about its axis. -/
def solidTurn (p : Disc × ℝ) : Disc × ℝ :=
  (Manifold.ClosedBall.mk (-p.1.val) (by rw [norm_neg]; exact p.1.norm_val_le), p.2)

theorem contMDiff_solidTurn :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ solidTurn := by
  have h : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun p : Disc × ℝ => -p.1.val :=
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).contDiff.contMDiff.comp
      (Manifold.ClosedBall.contMDiff_val.comp contMDiff_fst)
  exact (Manifold.ClosedBall.contMDiff_mk h fun p => by
    rw [norm_neg]; exact p.1.norm_val_le).prodMk contMDiff_snd

theorem solidTurn_solidTurn (p : Disc × ℝ) : solidTurn (solidTurn p) = p :=
  Prod.ext (Manifold.ClosedBall.ext (by simp [solidTurn])) rfl

theorem preserves_solidTurn : ((Manifold.ClosedBall.orientation 2).prod realLine).Preserves
    ((Manifold.ClosedBall.orientation 2).prod realLine) solidTurn := fun p => by
  let L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ :=
    LinearMap.prodMap (-LinearMap.id) (LinearMap.prodMap (-LinearMap.id) LinearMap.id)
  let L' := L.toContinuousLinearMap
  have hL : 0 < (fderiv ℝ L' (toSpace p)).det := by
    rw [L'.fderiv]
    change 0 < LinearMap.det L
    simp only [L, LinearMap.det_prodMap]
    simp
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := toSpace) (f := solidTurn)
    (preserves_toSpace (solidTurn p)) ?_
    ((contMDiff_toSpace _).mdifferentiableAt (by simp))
    ((contMDiff_solidTurn _).mdifferentiableAt (by simp))
  have e : toSpace ∘ solidTurn = L' ∘ toSpace := funext fun q => by
    simp [toSpace, solidTurn, L', L]
  rw [e]
  exact Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos RibbonGraphB.spaceOrientation hL)
    (preserves_toSpace p) L'.differentiableAt.mdifferentiableAt
    ((contMDiff_toSpace _).mdifferentiableAt (by simp))

/-- A symmetry of the region need not fix its boundary: followed by one, the identification of a
connecting manifold can stop being one. -/
theorem exists_connecting_moved :
    ∃ (X : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ))) (D : Double X)
      (W : BordismB (DGGPR.DecoratedSurface.empty (C := FGModuleCat ℚ)).surface D.surface.surface)
      (e : W.carrier → X.carrier × ℝ) (R : X.carrier × ℝ → X.carrier × ℝ),
      D.IsConnectingManifold W e ∧
        ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ R ∧ Function.Injective R ∧
        (X.orientation.prod realLine).Preserves (X.orientation.prod realLine) R ∧
        R '' {p | p.2 ^ 2 ≤ D.height p.1} = {p | p.2 ^ 2 ≤ D.height p.1} ∧
        ¬ D.IsConnectingManifold W (R ∘ e) := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  let M : Mod (FGModuleCat ℚ) (𝟙_ (FGModuleCat ℚ)) := Mod.regular _
  let D := discDouble (k := ℚ) (𝟙_ (FGModuleCat ℚ)) (𝟙_ _) 0 M M (𝟙_ _) (𝟙_ _) 0 0
  have hR : ∀ p : Disc × ℝ, (p.2 ^ 2 ≤ discHeight p.1 ↔
      (solidTurn p).2 ^ 2 ≤ discHeight (solidTurn p).1) := fun p => by
    simp [solidTurn, discHeight]
  refine ⟨_, D, B.W, ballToSolid B, solidTurn, isConnectingManifold_ball B, contMDiff_solidTurn,
    Function.LeftInverse.injective solidTurn_solidTurn, preserves_solidTurn,
    Subset.antisymm ?_ fun q hq => ⟨solidTurn q, (hR q).1 hq, solidTurn_solidTurn q⟩, fun h => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hR q).1 hq
  · have h1 := (congrArg solidTurn
      ((isConnectingManifold_ball (φ := (0 : bulkFields ℚ (𝟙_ (FGModuleCat ℚ)) (𝟙_ _) (𝟙_ _)))
        (M := M) (N := M) (W := 𝟙_ _) (W' := 𝟙_ _) (ψ := 0) (ψ' := 0) B).outEnd
        (RoundSphere.ofSpace (1, 0, 0)))).symm.trans (h.outEnd (RoundSphere.ofSpace (1, 0, 0)))
    have h2 : planeProj (RoundSphere.ofSpace (1, 0, 0)).1 =
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
      rw [RoundSphere.val_ofSpace_of_sqLength (by simp [RoundSphere.sqLength])]
      ext i
      fin_cases i <;> simp [RoundSphere.toE3_apply]
    have h3 : -planeProj (RoundSphere.ofSpace (1, 0, 0)).1 =
        planeProj (RoundSphere.ofSpace (1, 0, 0)).1 := by
      have h' := congrArg (fun z : Disc × ℝ => z.1.val) h1
      simp only [solidTurn, Manifold.ClosedBall.val_mk] at h'
      exact h'
    rw [h2] at h3
    have h4 : -(1 : ℝ) = 1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h3
    norm_num at h4

end Rotation

section Displacement

/-- The map of the solid cylinder over the disc that lifts the middle of the ball. -/
def solidLift (p : Disc × ℝ) : Disc × ℝ :=
  (p.1, p.2 + posSq (discHeight p.1 - p.2 ^ 2 - 3 / 4))

theorem contMDiff_solidLift :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 1 solidLift := by
  have h : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1
      fun p : Disc × ℝ => discHeight p.1 - p.2 ^ 2 - 3 / 4 :=
    (((contMDiff_discHeight.of_le (by simp)).comp contMDiff_fst).sub
      ((contDiff_id.pow 2).contMDiff.comp contMDiff_snd)).sub contMDiff_const
  exact contMDiff_fst.prodMk (contMDiff_snd.add (contDiff_posSq.contMDiff.comp h))

theorem slope_pos {h : ℝ} (hh : h ≤ 1) (t : ℝ) :
    0 < 1 + 2 * max (h - t ^ 2 - 3 / 4) 0 * (-2 * t) := by
  rcases le_total (h - t ^ 2 - 3 / 4) 0 with h0 | h0
  · simp [h0]
  · rw [max_eq_left h0]
    have h1 : t ^ 2 ≤ 1 / 4 := by linarith
    have h2 : |t| ≤ 1 / 2 := abs_le_of_sq_le_sq (by norm_num; linarith) (by norm_num)
    have h3 := abs_le.1 h2
    nlinarith [sq_nonneg t]

theorem hasDerivAt_slope (h t : ℝ) : HasDerivAt (fun s : ℝ => s + posSq (h - s ^ 2 - 3 / 4))
    (1 + 2 * max (h - t ^ 2 - 3 / 4) 0 * (-2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => h - s ^ 2 - 3 / 4) (-2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub h).sub_const (3 / 4)
  exact (hasDerivAt_id t).add ((hasDerivAt_posSq _).comp t h1)

theorem strictMono_slope {h : ℝ} (hh : h ≤ 1) :
    StrictMono fun s : ℝ => s + posSq (h - s ^ 2 - 3 / 4) :=
  strictMono_of_deriv_pos fun t => (hasDerivAt_slope h t).deriv.symm ▸ slope_pos hh t

/-- The same map in the coordinates of space. -/
def spaceLift (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  q + posSq (1 / 4 - q.1 ^ 2 - q.2.1 ^ 2 - q.2.2 ^ 2) • (0, 0, 1)

theorem toSpace_solidLift (p : Disc × ℝ) : toSpace (solidLift p) = spaceLift (toSpace p) := by
  have h : discHeight p.1 - p.2 ^ 2 - 3 / 4 = 1 / 4 - p.1.val 0 ^ 2 - p.1.val 1 ^ 2 - p.2 ^ 2 := by
    rw [discHeight, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    ring
  simp [toSpace, solidLift, spaceLift, h]

theorem hasFDerivAt_spaceLift (q : ℝ × ℝ × ℝ) : ∃ f : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, 0 < 1 + f (0, 0, 1) ∧
    HasFDerivAt spaceLift (ContinuousLinearMap.id ℝ _ + f.smulRight (0, 0, 1)) q := by
  let N : ℝ × ℝ × ℝ → ℝ := fun q => 1 / 4 - q.1 ^ 2 - q.2.1 ^ 2 - q.2.2 ^ 2
  have hN : DifferentiableAt ℝ N q := by fun_prop
  have h1 : fderiv ℝ N q (0, 0, 1) = -2 * q.2.2 :=
    (hN.hasFDerivAt.comp_hasDerivAt q.2.2 ((hasDerivAt_const q.2.2 q.1).prodMk
      ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2)))).unique
        (by simpa [N, Function.comp_def] using
          (hasDerivAt_pow 2 q.2.2).const_sub (1 / 4 - q.1 ^ 2 - q.2.1 ^ 2))
  refine ⟨(2 * max (N q) 0) • fderiv ℝ N q, ?_, (hasFDerivAt_id q).add
    (((hasDerivAt_posSq (N q)).comp_hasFDerivAt q hN.hasFDerivAt).smul_const _)⟩
  have h2 := slope_pos (h := 1 - q.1 ^ 2 - q.2.1 ^ 2) (by nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]) q.2.2
  rw [show 1 - q.1 ^ 2 - q.2.1 ^ 2 - q.2.2 ^ 2 - 3 / 4 = N q by simp only [N]; ring] at h2
  simpa [h1] using h2

theorem det_fderiv_spaceLift (q : ℝ × ℝ × ℝ) : 0 < (fderiv ℝ spaceLift q).det := by
  obtain ⟨f, hf, h⟩ := hasFDerivAt_spaceLift q
  rw [h.fderiv]
  exact hf.trans_eq (LinearMap.transvection.det (f : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ) (0, 0, 1)).symm

theorem preserves_solidLift : ((Manifold.ClosedBall.orientation 2).prod realLine).Preserves
    ((Manifold.ClosedBall.orientation 2).prod realLine) solidLift := fun p => by
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := toSpace) (f := solidLift)
    (preserves_toSpace (solidLift p)) ?_
    ((contMDiff_toSpace _).mdifferentiableAt (by simp))
    ((contMDiff_solidLift _).mdifferentiableAt (by simp))
  rw [show toSpace ∘ solidLift = spaceLift ∘ toSpace from funext toSpace_solidLift]
  exact Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos RibbonGraphB.spaceOrientation
      (det_fderiv_spaceLift _))
    (preserves_toSpace p) (hasFDerivAt_spaceLift _).choose_spec.2.differentiableAt.mdifferentiableAt
    ((contMDiff_toSpace _).mdifferentiableAt (by simp))

/-- Smoothness is a condition of its own: a symmetry of the region that is only once differentiable
spoils it, though it has bijective differentials and fixes the double. -/
theorem exists_connecting_lifted :
    ∃ (X : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ))) (D : Double X)
      (W : BordismB (DGGPR.DecoratedSurface.empty (C := FGModuleCat ℚ)).surface D.surface.surface)
      (e : W.carrier → X.carrier × ℝ) (R : X.carrier × ℝ → X.carrier × ℝ),
      D.IsConnectingManifold W e ∧
        ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 1 R ∧ Function.Injective R ∧
        (X.orientation.prod realLine).Preserves (X.orientation.prod realLine) R ∧
        R '' {p | p.2 ^ 2 ≤ D.height p.1} = {p | p.2 ^ 2 ≤ D.height p.1} ∧
        (∀ s, R (D.incl s) = D.incl s) ∧ ¬ D.IsConnectingManifold W (R ∘ e) := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  let M : Mod (FGModuleCat ℚ) (𝟙_ (FGModuleCat ℚ)) := Mod.regular _
  let D := discDouble (k := ℚ) (𝟙_ (FGModuleCat ℚ)) (𝟙_ _) 0 M M (𝟙_ _) (𝟙_ _) 0 0
  have hle : ∀ x : Disc, discHeight x ≤ 1 := fun x => by
    simp only [discHeight]
    linarith [sq_nonneg ‖x.val‖]
  have hfix : ∀ p : Disc × ℝ, discHeight p.1 ≤ p.2 ^ 2 → solidLift p = p := fun p hp => by
    have h0 : max (discHeight p.1 - p.2 ^ 2 - 3 / 4) 0 = 0 := max_eq_right (by linarith)
    simp [solidLift, posSq, h0]
  refine ⟨_, D, B.W, ballToSolid B, solidLift, isConnectingManifold_ball B, contMDiff_solidLift,
    fun p q h => ?_, preserves_solidLift, ?_, fun s => hfix _ ?_, fun h => ?_⟩
  · have h1 : p.1 = q.1 := (congrArg Prod.fst h : (solidLift p).1 = (solidLift q).1)
    have h2 : (solidLift p).2 = (solidLift q).2 := congrArg Prod.snd h
    simp only [solidLift, h1] at h2
    exact Prod.ext h1 ((strictMono_slope (hle q.1)).injective h2)
  · have hr : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = discHeight x := fun x =>
      ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt (isBoundaryDefining_discHeight.nonneg x)⟩
    have hends : ∀ x (r : ℝ), r ^ 2 = discHeight x → r + posSq (discHeight x - r ^ 2 - 3 / 4) = r :=
      fun x r hx => congrArg Prod.snd (hfix (x, r) hx.ge)
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨r, h0, hr⟩ := hr p.1
      have h1 := abs_le.1 (abs_le_of_sq_le_sq (hr.symm ▸ hp : p.2 ^ 2 ≤ r ^ 2) h0)
      have h2 : -r ≤ (solidLift p).2 := (hends _ _ ((neg_sq r).trans hr)).symm.trans_le
        ((strictMono_slope (hle p.1)).monotone h1.1)
      have h3 : (solidLift p).2 ≤ r :=
        ((strictMono_slope (hle p.1)).monotone h1.2).trans_eq (hends _ _ hr)
      exact (sq_le_sq' h2 h3).trans_eq hr
    · obtain ⟨r, h0, hr⟩ := hr q.1
      have h1 := abs_le.1 (abs_le_of_sq_le_sq (hr.symm ▸ hq : q.2 ^ 2 ≤ r ^ 2) h0)
      obtain ⟨t, ht, he⟩ := intermediate_value_Icc (neg_le_self h0)
        (fun t _ => (hasDerivAt_slope (discHeight q.1) t).continuousAt.continuousWithinAt)
        (show q.2 ∈ Icc _ _ by
          rw [hends _ _ hr, hends _ _ ((neg_sq r).trans hr)]
          exact h1)
      exact ⟨(q.1, t), (sq_le_sq' ht.1 ht.2).trans_eq hr, Prod.ext rfl he⟩
  · exact (D.range_incl ▸ mem_range_self s : D.incl s ∈ {p : Disc × ℝ | p.2 ^ 2 = discHeight p.1}).ge
  · let c : ℝ → ℝ × ℝ × ℝ := fun t => (Real.sqrt (1 / 4 - t), 0, 0)
    have hc : ContDiffAt ℝ ∞ c 0 := by
      refine ContDiffAt.prodMk ?_ contDiffAt_const
      exact (contDiffAt_const.sub contDiffAt_id).sqrt (by norm_num)
    have hball : c 0 ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1} := by
      simp [c]
      norm_num
    have h1 : ContDiffAt ℝ ∞ (fun t => (solidLift (ballToSolid B (B.σ (c t)))).2) 0 :=
      (contMDiff_snd.contMDiffAt.comp 0 (h.contMDiff.contMDiffAt.comp 0
        ((B.contMDiffOn_σ.contMDiffAt (CGP.UnitBall.Model.isOpen_openBall.mem_nhds hball)).comp 0
          hc.contMDiffAt))).contDiffAt
    refine not_contDiffAt_posSq ((h1.of_le ENat.LEInfty.out).congr_of_eventuallyEq ?_)
    filter_upwards [Icc_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num)]
      with t ht
    have h2 : (c t).1 ^ 2 = 1 / 4 - t := Real.sq_sqrt (by linarith [ht.2])
    have h3 := B.ι_σ (p := c t) (by
      rw [h2]
      simp [c]
      linarith [ht.1])
    have h4 : toSpace (solidLift (ballToSolid B (B.σ (c t)))) = spaceLift (c t) := by
      rw [toSpace_solidLift, toSpace_ballToSolid, h3]
    have h5 : (solidLift (ballToSolid B (B.σ (c t)))).2 = (spaceLift (c t)).2.2 :=
      congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h4
    rw [h5]
    simp [spaceLift, h2]
    simp [c]

end Displacement

section Examples

variable (U : FGModuleCat ℚ) (φ : bulkFields ℚ (𝟙_ (FGModuleCat ℚ)) U U)
  (M : Mod (FGModuleCat ℚ) (𝟙_ (FGModuleCat ℚ)))
  (ψ : boundaryFields ℚ M M U)

/-- The round sphere with four marks is the double of the disc with one bulk and two boundary
insertions; the mark at the right end is framed upwards and that at the left downwards. -/
theorem disc_double :
    let D := discDouble U U φ M M U U ψ ψ
    D.surface.marks.ncard = 4 ∧
      ∀ b : Bool, ∀ m ∈ D.surface.marks, (D.incl m.pt).1 = diameterEnd b →
        (0 < rateAlong (fun y => (D.incl y).2) m.pt m.vec ↔ b = true) := by
  intro D
  refine ⟨(marks_positive_and_ncard D).2.trans (by simp [DiscWitness.disc]), fun b m hm h => ?_⟩
  refine (mark_boundary D (b := b) hm h).2.trans ?_
  refine (DiscWitness.isBoundaryPositive_iff (norm_diameterEnd b) _).trans ?_
  erw [planeVector_discVector]
  cases b <;> simp [area, val_diameterEnd, EuclideanSpace.inner_single_left]

/-- With `U ≠ V` over the middle of the disc the north pole is coloured `U`, one-dimensional here,
and the south pole `V`, two-dimensional. -/
theorem disc_colours :
    let V₁ : FGModuleCat ℚ := FGModuleCat.of ℚ (Fin 1 → ℚ)
    let V₂ : FGModuleCat ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
    let D := discDouble (k := ℚ) V₁ V₂ (0 : bulkFields ℚ (𝟙_ (FGModuleCat ℚ)) V₁ V₂) M M U U ψ ψ
    V₁ ≠ V₂ ∧ ∀ above : Bool, ∃ m ∈ D.surface.marks,
      m.pt = RoundSphere.ofSpace (0, 0, if above then 1 else -1) ∧
        m.colour = if above then V₁ else V₂ := by
  intro V₁ V₂ D
  refine ⟨fun h => ?_, fun above => ⟨_, ⟨.inl above, rfl⟩, ?_, ?_⟩⟩
  · have h2 : Module.finrank ℚ (Fin 1 → ℚ) = Module.finrank ℚ (Fin 2 → ℚ) :=
      congrArg (fun W : FGModuleCat ℚ => Module.finrank ℚ W.obj) h
    simp at h2
  · cases above <;> rfl
  · cases above <;> rfl

/-- The double of the sphere with two insertions is two spheres, at the heights `1` and `-1`. -/
theorem sphere_double (φ' : ∀ _ : Bool, (U ⊗ 𝟙_ (FGModuleCat ℚ)) ⊗ U ⟶ 𝟙_ (FGModuleCat ℚ))
    (hφ : ∀ b, φ' b ∈ bulkFields ℚ (𝟙_ (FGModuleCat ℚ)) U U) :
    let D := RoundSheets.sphereDouble φ' hφ
    (∀ s, (D.incl s).2 = 1 ∨ (D.incl s).2 = -1) ∧ D.surface.marks.ncard = 4 := by
  intro D
  refine ⟨fun s => ?_, (marks_positive_and_ncard D).2.trans (by
    change 2 * Fintype.card Bool + Fintype.card Empty = 4
    simp [Fintype.card_bool])⟩
  have h : (D.incl s).2 ^ 2 = 1 := snd_sq D s
  exact sq_eq_one_iff.1 h

/-- The ball is the connecting manifold of the disc, and the same ball turned upside down is
not. -/
theorem disc_connecting :
    ∃ (W : BordismB _ _) (e : W.carrier → Disc × ℝ),
      (discDouble U U φ M M U U ψ ψ).IsConnectingManifold W e ∧
        ¬ (discDouble U U φ M M U U ψ ψ).IsConnectingManifold W
          fun w => ((e w).1, -(e w).2) := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  refine ⟨B.W, ballToSolid B, isConnectingManifold_ball B, fun h => ?_⟩
  have h1 := congrArg Prod.snd (h.outEnd (RoundSphere.ofSpace (markPlace (.inl true))))
  have h2 := congrArg Prod.snd
    ((isConnectingManifold_ball B (U := U) (V := U) (φ := φ) (M := M) (N := M) (W := U) (W' := U)
      (ψ := ψ) (ψ' := ψ)).outEnd (RoundSphere.ofSpace (markPlace (.inl true))))
  have h3 := congrArg Prod.snd (discIncl_markPlace (.inl true))
  simp only [markPlace] at h1 h2 h3
  change -(_ : ℝ) = _ at h1
  rw [h2] at h1
  have h4 : (discIncl (RoundSphere.ofSpace (markPlace (.inl true)))).2 = 1 := by
    simpa [markPlace] using h3
  change -(discIncl _).2 = (discIncl _).2 at h1
  simp only [markPlace] at h4
  rw [h4] at h1
  norm_num at h1

end Examples

end DefectTQFT.FRS.DoubleSanity

end

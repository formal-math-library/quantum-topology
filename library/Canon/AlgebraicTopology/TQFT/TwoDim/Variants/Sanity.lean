import Canon.AlgebraicTopology.TQFT.TwoDim.Variants
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tests for cobordisms in Euclidean space

* Manifolds: the frames at a point are a tangent space and an orientation of the normal plane
  (`frames_torsor`); in the plane an object is a finite set of points (`finite_points`), and every
  finite sequence of signs occurs (`exists_signed_points`); spheres are examples in every dimension.
  Neither the place of a manifold nor its wall matters (`exists_translate`, `nonempty_iso`).
* Cobordisms: the sphere and the half sphere (`round`, `cup`).  Isotopy is an equivalence relation
  (`equivalence_isotopic`), and it neither creates nor destroys the last component
  (`nonempty_iff_of_isotopic`).
* The category: morphisms are isotopy classes (`toHom_eq_iff`), and the sphere is not the identity
  of the unit (`toHom_round_ne_id`).
* Theories: one that tells the sphere from the empty cobordism (`exists_theory`); the unit has the
  value that a tensor functor gives it (`nonempty_unit_iso`).
-/

noncomputable section

namespace TangleSanity

open Tangle CategoryTheory MonoidalCategory Limits Set Filter TensorProduct
open scoped ContDiff Topology

section Frames

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The frames at a point depend on the map near that point only. -/
theorem pullFrames_congr {h k : Y → X} {y : Y} (e : h =ᶠ[𝓝 y] k) (P : X → Set (X →L[ℝ] ℝ × ℝ)) :
    pullFrames h P y = pullFrames k P y := by
  simp only [pullFrames, e.fderiv_eq, e.self_of_nhds]

/-- A regular equation with values in the plane. -/
theorem isSmoothFamily_equation {F : X → ℝ × ℝ} (hF : ContDiff ℝ ∞ F)
    (h : ∀ x, F x = 0 → Function.Surjective (fderiv ℝ F x)) :
    IsSmoothFamily fun _ : Unit => pullFrames F originFrames := fun _ x =>
  ⟨fun q => F q.2, hF.comp contDiff_snd, h x, Eventually.of_forall fun _ => rfl⟩

/-- Its solutions are the points of the submanifold. -/
theorem nonempty_equation {F : X → ℝ × ℝ} {x : X} :
    (pullFrames F originFrames x).Nonempty ↔ F x = 0 := by
  rw [nonempty_pullFrames]
  exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨.id ℝ _, h, by simp [ContinuousLinearMap.det]⟩⟩

end Frames

variable {d : ℕ} {Y₀ Y₁ : EmbeddedManifold d}

/-- Every frame is onto the plane, and the frames at a point are the composites of one of them with
the linear maps of the plane that preserve orientation.  So they amount to a tangent space of
codimension two, the common kernel, and an orientation of the normal plane. -/
theorem frames_torsor (Y : EmbeddedManifold d) {x : Space d} {L : Space d →L[ℝ] ℝ × ℝ}
    (hL : L ∈ Y.frames x) : Function.Surjective L ∧
      ∀ L', L' ∈ Y.frames x ↔ ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, 0 < A.det ∧ A ∘SL L = L' := by
  obtain ⟨F, -, h₂, h₃⟩ := Y.isSmooth () x
  have e : Y.frames x = _ := h₃.self_of_nhds
  rw [e] at hL ⊢
  obtain ⟨A, ⟨h₀, hA⟩, rfl⟩ := hL
  let B := A.toContinuousLinearEquivOfDetNeZero hA.ne'
  have hB (v : ℝ × ℝ) : B v = A v := rfl
  have hdet (A B : ℝ × ℝ →L[ℝ] ℝ × ℝ) : (A ∘SL B).det = A.det * B.det := LinearMap.det_comp _ _
  refine ⟨fun v => ?_, fun L' => ⟨?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := h₂ h₀ (B.symm v)
    exact ⟨w, by simp [hw, ← hB]⟩
  · rintro ⟨A', ⟨-, hA'⟩, rfl⟩
    refine ⟨A' ∘SL (B.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ), ?_, ContinuousLinearMap.ext fun v => by
      simp [← hB]⟩
    rw [hdet, B.det_coe_symm, A.coe_toContinuousLinearEquivOfDetNeZero]
    exact mul_pos hA' (inv_pos.2 hA)
  · rintro ⟨A', hA', rfl⟩
    exact ⟨A' ∘SL A, ⟨h₀, hdet A' A ▸ mul_pos hA' hA⟩, rfl⟩

/-- The points of an embedded manifold form a compact set. -/
theorem isCompact_points (Y : EmbeddedManifold d) : IsCompact {x | (Y.frames x).Nonempty} := by
  obtain ⟨R, hR⟩ := Y.bounded
  refine (isCompact_closedBall (0 : Space d) R).of_isClosed_subset
    ⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩ fun x hx => by simpa using hR x hx
  have := Y.isSmooth.eventually_empty (s := ()) (not_nonempty_iff_eq_empty.1 hx)
  filter_upwards [((continuous_const (y := ())).prodMk continuous_id).tendsto x |>.eventually this]
    with y hy h
  exact h.ne_empty hy

/-- The objects of the category of tangles are finite sets of points. -/
theorem finite_points (Y : EmbeddedManifold 1) : {x | (Y.frames x).Nonempty}.Finite := by
  by_contra hi
  obtain ⟨x, hx, ha⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi (isCompact_points Y)
    subset_rfl
  obtain ⟨F, h₁, h₂, h₃⟩ := Y.isSmooth () x
  have hd : DifferentiableAt ℝ (fun y => F ((), y)) x :=
    (h₁.comp (contDiff_prodMk_right ())).differentiable (by simp) x
  have h₀ : F ((), x) = 0 :=
    (nonempty_equation (F := fun y => F ((), y))).1 (h₃.self_of_nhds ▸ (hx : (Y.frames x).Nonempty))
  have hinj : Function.Injective (fderiv ℝ (fun y => F ((), y)) x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Space])).2 (h₂ h₀)
  have := hd.hasFDerivAt.eventually_ne (c := 0)
    ((LinearMap.injective_iff_antilipschitz _).1 hinj |>.imp fun _ => And.right)
  rw [accPt_iff_frequently_nhdsNE] at ha
  refine ha ?_
  have hx : Tendsto (fun y => ((), y)) (𝓝[≠] x) (𝓝 ((), x)) :=
    ((continuous_const.prodMk continuous_id).tendsto x).mono_left inf_le_left
  filter_upwards [this, hx.eventually h₃] with y hy hy' h
  exact hy ((nonempty_equation (F := fun y => F ((), y))).1 (hy' ▸ (h : (Y.frames y).Nonempty)))

/-- A cobordism from `Y₀` to `Y₁` begins with the points of `Y₀` and ends with those of `Y₁`. -/
theorem nonempty_ends (a : EmbeddedBordism Y₀ Y₁) (x : Space d) :
    ((a.frames () (x, 0)).Nonempty ↔ (Y₀.frames x).Nonempty) ∧
      ((a.frames () (x, a.height ())).Nonempty ↔ (Y₁.frames x).Nonempty) := by
  have h₀ := congrFun (congrArg Prod.fst (a.lower () 0 le_rfl).self_of_nhds) x
  have h₁ := congrFun (congrArg Prod.fst (a.upper () _ le_rfl).self_of_nhds) x
  exact ⟨(congrArg Set.Nonempty h₀).to_iff.trans image_nonempty,
    (congrArg Set.Nonempty h₁).to_iff.trans image_nonempty⟩

/-- The part of a cobordism between its ends is compact. -/
theorem isCompact_bordism (a : EmbeddedBordism Y₀ Y₁) :
    IsCompact {p | p.2 ∈ Icc 0 (a.height ()) ∧ (a.frames () p).Nonempty} := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ t ∈ Icc 0 (a.height ()), ∀ x,
      (a.frames () (x, t)).Nonempty → ‖x‖ ≤ R := by
    refine isCompact_Icc.induction_on
      (p := fun s => ∃ R, ∀ t ∈ s, ∀ x, (a.frames () (x, t)).Nonempty → ‖x‖ ≤ R)
      ⟨0, fun _ h => h.elim⟩ (fun _ _ h => Exists.imp fun R hR t ht => hR t (h ht)) ?_ ?_
    · rintro s t ⟨R, hR⟩ ⟨R', hR'⟩
      refine ⟨max R R', fun r hr x hx => ?_⟩
      rcases hr with hr | hr
      exacts [(hR r hr x hx).trans (le_max_left _ _), (hR' r hr x hx).trans (le_max_right _ _)]
    · intro t _
      obtain ⟨R, hR⟩ := a.bounded ((), t)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds
        (((continuous_const.prodMk continuous_id).tendsto t).eventually hR), R, fun _ h => h⟩
  refine ((isCompact_closedBall (0 : Space d) R).prod isCompact_Icc).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_snd).inter ⟨isOpen_iff_mem_nhds.2 fun p hp => ?_⟩)
    fun p hp => ⟨by simpa using hR p.2 hp.1 p.1 hp.2, hp.1⟩
  have := a.isSmooth.eventually_empty (s := ()) (not_nonempty_iff_eq_empty.1 hp)
  filter_upwards [((continuous_const (y := ())).prodMk continuous_id).tendsto p |>.eventually this]
    with y hy h
  exact Set.Nonempty.ne_empty h hy

/-- A manifold given by a regular equation. -/
def ofEquation (F : Space d → ℝ × ℝ) (w : ℝ) (hF : ContDiff ℝ ∞ F)
    (h : ∀ x, F x = 0 → Function.Surjective (fderiv ℝ F x)) (hw : 0 ≤ w)
    (hx : ∀ x, F x = 0 → x.1 ∈ Ioo 0 w) (hR : ∃ R, ∀ x, F x = 0 → ‖x‖ ≤ R) :
    EmbeddedManifold d where
  frames := pullFrames F originFrames
  isSmooth := isSmoothFamily_equation hF h
  width := w
  width_nonneg := hw
  fst_mem x hx' := hx x (nonempty_equation.1 hx')
  bounded := hR.imp fun _ h x hx => h x (nonempty_equation.1 hx)

/-- The coordinates of the plane. -/
def coord : Space 1 →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod (EuclideanSpace.proj 0 ∘SL ContinuousLinearMap.snd ℝ ℝ _)

/-- They are all coordinates. -/
theorem bijective_coord : Function.Bijective coord := by
  refine ⟨fun x y h => Prod.ext (congrArg Prod.fst h :) ?_, fun v =>
    ⟨(v.1, EuclideanSpace.single 0 v.2), by simp [coord]⟩⟩
  ext i
  rw [Subsingleton.elim i 0]
  exact congrArg Prod.snd h

/-- The identity of the plane, or a reflection. -/
def reflect (b : Bool) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((if b then 1 else -1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)

/-- Its determinant. -/
theorem det_reflect (b : Bool) : (reflect b).det = if b then 1 else -1 := by
  refine (LinearMap.det_prodMap _ _).trans ?_
  cases b <;> simp

/-- Doing it twice changes nothing. -/
theorem reflect_reflect (b : Bool) (v : ℝ × ℝ) : reflect b (reflect b v) = v := by
  cases b <;> ext <;> simp [reflect]

/-- The point `(1, 0)` of the plane with a sign. -/
def signedPoint (b : Bool) : EmbeddedManifold 1 :=
  have h (x : Space 1) (hx : reflect b (coord (x - (1, 0))) = 0) : x = (1, 0) := by
    have := congrArg (reflect b) hx
    rw [reflect_reflect, map_zero, ← map_zero coord] at this
    exact sub_eq_zero.1 (bijective_coord.1 this)
  ofEquation (fun x => reflect b (coord (x - (1, 0)))) 2 (by fun_prop)
    (fun x _ v => by
      have : fderiv ℝ (fun x => reflect b (coord (x - (1, 0)))) x = reflect b ∘SL coord :=
        ((reflect b ∘SL coord).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const _)).fderiv
      obtain ⟨w, hw⟩ := bijective_coord.2 (reflect b v)
      exact ⟨w, by rw [this, ContinuousLinearMap.comp_apply, hw, reflect_reflect]⟩)
    zero_le_two (fun x hx => by
      rw [h x hx]
      norm_num)
    ⟨‖((1, 0) : Space 1)‖, fun x hx => by rw [h x hx]⟩

/-- Its only point. -/
theorem nonempty_signedPoint (b : Bool) (x : Space 1) :
    ((signedPoint b).frames x).Nonempty ↔ x = (1, 0) := by
  refine (nonempty_equation (F := fun x => reflect b (coord (x - (1, 0))))).trans
    ⟨fun hx => ?_, fun h => by simp [h]⟩
  have := congrArg (reflect b) hx
  rw [reflect_reflect, map_zero, ← map_zero coord] at this
  exact sub_eq_zero.1 (bijective_coord.1 this)

/-- The coordinates are a frame of the positive point and not of the negative one. -/
theorem coord_mem_signedPoint (b : Bool) : coord ∈ (signedPoint b).frames (1, 0) ↔ b = true := by
  have : fderiv ℝ (fun x => reflect b (coord (x - (1, 0)))) (1, 0) = reflect b ∘SL coord :=
    ((reflect b ∘SL coord).hasFDerivAt.comp (1, 0) ((hasFDerivAt_id (1, 0)).sub_const _)).fderiv
  change coord ∈ (· ∘SL _) '' _ ↔ _
  rw [this]
  constructor
  · rintro ⟨A, ⟨-, hA⟩, h⟩
    have h : A ∘SL reflect b = .id ℝ _ := by
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨w, rfl⟩ := bijective_coord.2 v
      exact congrArg (fun L : Space 1 →L[ℝ] ℝ × ℝ => L w) h
    have h := congrArg ContinuousLinearMap.det h
    have h' : (A ∘SL reflect b).det = A.det * (reflect b).det := LinearMap.det_comp _ _
    rw [h', det_reflect] at h
    cases b
    · simp [ContinuousLinearMap.det] at h hA
      linarith
    · rfl
  · rintro rfl
    refine ⟨.id ℝ _, ⟨by simp, by simp [ContinuousLinearMap.det]⟩, ?_⟩
    refine ContinuousLinearMap.ext fun v => ?_
    simp [reflect]

/-- Every finite sequence of signs is that of an object: its points are `1`, `3`, `5` and so on, on
the first axis, and the coordinates of the plane are a frame at the positive ones. -/
theorem exists_signed_points (l : List Bool) : ∃ Y : EmbeddedManifold 1,
    (∀ x, (Y.frames x).Nonempty ↔ ∃ i < l.length, x = (2 * (i : ℝ) + 1, 0)) ∧
      ∀ i (h : i < l.length), coord ∈ Y.frames (2 * (i : ℝ) + 1, 0) ↔ l[i] = true := by
  induction l with
  | nil => exact ⟨.empty 1, by simp [EmbeddedManifold.empty], by simp⟩
  | cons b l ih =>
    obtain ⟨Y, h₁, h₂⟩ := ih
    have hw : (signedPoint b).width = 2 := rfl
    refine ⟨(signedPoint b).tensor Y, fun x => union_nonempty.trans ?_, fun i hi => ?_⟩
    · rw [nonempty_signedPoint, h₁, hw]
      constructor
      · rintro (rfl | ⟨i, hi, hx⟩)
        · exact ⟨0, by simp, by simp⟩
        · refine ⟨i + 1, by simpa using hi, Prod.ext ?_ (congrArg Prod.snd hx :)⟩
          have : x.1 - 2 = 2 * i + 1 := congrArg Prod.fst hx
          push_cast
          linarith
      · rintro ⟨i | i, hi, rfl⟩
        · exact .inl (by simp)
        · refine .inr ⟨i, by simpa using hi, Prod.ext ?_ rfl⟩
          push_cast
          ring
    · refine (mem_union _ _ _).trans ?_
      rw [hw]
      cases i with
      | zero =>
        have : coord ∉ Y.frames (2 * ((0 : ℕ) : ℝ) + 1 - 2, 0) := fun h => by
          have := (Y.fst_mem _ ⟨_, h⟩).1
          norm_num at this
        rw [or_iff_left this]
        simpa using coord_mem_signedPoint b
      | succ i =>
        have : coord ∉ (signedPoint b).frames (2 * ((i + 1 : ℕ) : ℝ) + 1, 0) := fun h => by
          have : 2 * ((i + 1 : ℕ) : ℝ) + 1 = 1 :=
            congrArg Prod.fst ((nonempty_signedPoint b _).1 ⟨_, h⟩)
          push_cast at this
          nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
        rw [or_iff_right this]
        have e : 2 * ((i + 1 : ℕ) : ℝ) + 1 - 2 = 2 * i + 1 := by
          push_cast
          ring
        rw [e]
        exact h₂ i (by simpa using hi)

/-- A bounded closed manifold is an object, wherever it is, up to a translation. -/
theorem exists_translate {P : Space d → Set (Space d →L[ℝ] ℝ × ℝ)}
    (hP : IsSmoothFamily fun _ : Unit => P) {R : ℝ} (hR : ∀ x, (P x).Nonempty → ‖x‖ ≤ R) :
    ∃ (c : ℝ) (Y : EmbeddedManifold d), ∀ x, Y.frames x = P (x - (c, 0)) := by
  have h (x : Space d) (hx : (P (x - (|R| + 1, 0))).Nonempty) : |x.1 - (|R| + 1)| ≤ |R| :=
    (norm_fst_le _).trans ((hR _ hx).trans (le_abs_self R))
  refine ⟨|R| + 1, {
    frames := fun x => P (x - (|R| + 1, 0))
    isSmooth := hP.sub contDiff_id contDiff_const
    width := 2 * (|R| + 1)
    width_nonneg := by positivity
    fst_mem := fun x hx => ?_
    bounded := ⟨R + ‖((|R| + 1, 0) : Space d)‖, fun x hx => ?_⟩ }, fun x => rfl⟩
  · have := abs_le.1 (h x hx)
    exact ⟨by linarith, by linarith⟩
  · exact (norm_le_norm_sub_add x _).trans (add_le_add_left (hR _ hx) _)

/-- The equation of the sphere of radius `√r` in the hyperplane where the first coordinate is
`2`. -/
def sphereEquation (r : ℝ) (x : Space d) : ℝ × ℝ :=
  (x.1 - 2, ‖x.2‖ ^ 2 - r)

/-- Its derivative. -/
theorem hasFDerivAt_sphereEquation (r : ℝ) (x : Space d) : HasFDerivAt (sphereEquation r)
    ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).prod
      ((2 • innerSL ℝ x.2) ∘SL ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) x :=
  (hasFDerivAt_fst.sub_const 2).prodMk (hasFDerivAt_snd.norm_sq.sub_const r)

/-- The unit sphere of dimension `d - 1`, in the hyperplane where the first coordinate is `2`. -/
def sphere (d : ℕ) : EmbeddedManifold d :=
  ofEquation (sphereEquation 1) 4
    ((contDiff_fst.sub contDiff_const).prodMk ((contDiff_snd.norm_sq ℝ).sub contDiff_const))
    (fun x hx v => by
      have h₁ : ‖x.2‖ ^ 2 = 1 := sub_eq_zero.1 (congrArg Prod.snd hx)
      rw [(hasFDerivAt_sphereEquation 1 x).fderiv]
      refine ⟨(v.1, (v.2 / 2) • x.2), Prod.ext rfl ?_⟩
      simp [h₁, mul_div_cancel₀])
    (by norm_num) (fun x hx => by
      have : x.1 = 2 := sub_eq_zero.1 (congrArg Prod.fst hx)
      rw [this]
      norm_num)
    ⟨2, fun x hx => by
      have h₀ : x.1 = 2 := sub_eq_zero.1 (congrArg Prod.fst hx)
      have h₁ : ‖x.2‖ ^ 2 = 1 := sub_eq_zero.1 (congrArg Prod.snd hx)
      have h₂ : ‖x.2‖ = 1 := by nlinarith [norm_nonneg x.2]
      rw [Prod.norm_def, h₀, h₂]
      norm_num⟩

/-- What an end of a surface of revolution is like, when the sphere at the height `t` has the square
`ρ t` of the radius and the wall is at `w t`: nothing, or the unit sphere. -/
def IsEnd (ρ w : ℝ → ℝ) (t : ℝ) (Y : EmbeddedManifold d) : Prop :=
  Y = .empty d ∧ (∀ᶠ r in 𝓝 t, ρ r < 0 ∧ w r = 0) ∨ Y = sphere d ∧ ∀ᶠ r in 𝓝 t, ρ r = 1 ∧ w r = 4

/-- The surface is a straight cylinder near such an end. -/
theorem IsEnd.layer_eq {ρ w : ℝ → ℝ} {t : ℝ} {Y : EmbeddedManifold d} (h : IsEnd ρ w t Y)
    (s : Unit) : ∀ᶠ q in 𝓝 (s, t), layer
      (fun _ : Unit => pullFrames (fun p => sphereEquation (ρ p.2) p.1) originFrames)
      (fun _ => w) q = Y.layer := by
  have ht : Tendsto Prod.snd (𝓝 (s, t)) (𝓝 t) := continuous_snd.tendsto (s, t)
  obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := h
  · filter_upwards [ht.eventually h] with q hq
    refine Prod.ext (funext fun x => ?_) hq.2
    refine Eq.trans ?_ (image_empty _).symm
    refine not_nonempty_iff_eq_empty.1 fun h => ?_
    have : ‖x.2‖ ^ 2 - ρ q.2 = 0 := congrArg Prod.snd (nonempty_equation (x := (x, q.2))
      (F := fun p : Space d × ℝ => sphereEquation (ρ p.2) p.1) |>.1 h)
    nlinarith [sq_nonneg ‖x.2‖]
  · filter_upwards [ht.eventually h.eventually_nhds] with q hq
    refine Prod.ext (funext fun x => ?_) hq.self_of_nhds.2
    have e : (fun p : Space d × ℝ => sphereEquation (ρ p.2) p.1) =ᶠ[𝓝 (x, q.2)]
        sphereEquation 1 ∘ Prod.fst := by
      filter_upwards [(continuous_snd.tendsto (x, q.2)).eventually hq] with p hp
      simp [hp.1]
    refine (pullFrames_congr e _).trans ?_
    rw [← pullFrames_comp (hasFDerivAt_sphereEquation 1 _).differentiableAt differentiableAt_fst]
    rw [pullFrames, fderiv_fst]
    rfl

/-- A surface of revolution in the slab, from `Y₀` to `Y₁`: at the height `t` it is the sphere with
the square `ρ t` of the radius. -/
def revolve (Y₀ Y₁ : EmbeddedManifold d) (ρ w : ℝ → ℝ) (h : ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hw : ContDiff ℝ ∞ w) (hw₀ : ∀ t, 0 ≤ w t) (hρw : ∀ t, 0 ≤ ρ t → 2 < w t)
    (hρ₀ : ∀ t, ρ t = 0 → deriv ρ t ≠ 0) (hh : 0 ≤ h) (h₀ : ∀ t ≤ 0, IsEnd ρ w t Y₀)
    (h₁ : ∀ t, h ≤ t → IsEnd ρ w t Y₁) : EmbeddedBordism Y₀ Y₁ where
  frames _ := pullFrames (fun p => sphereEquation (ρ p.2) p.1) originFrames
  isSmooth := isSmoothFamily_equation
    ((contDiff_fst.fst.sub contDiff_const).prodMk
      ((contDiff_fst.snd.norm_sq ℝ).sub (hρ.comp contDiff_snd))) fun p hp v => by
    have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).fst.sub_const 2).prodMk
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).snd.norm_sq.sub
        ((hρ.differentiable (by simp)).differentiableAt.hasDerivAt.hasFDerivAt.comp p
          (hasFDerivAt_snd (𝕜 := ℝ) (p := p))))
    have e : fderiv ℝ (fun p : Space d × ℝ => sphereEquation (ρ p.2) p.1) p = _ := hd.fderiv
    rw [e]
    have h₂ : ‖p.1.2‖ ^ 2 = ρ p.2 := sub_eq_zero.1 (congrArg Prod.snd hp)
    by_cases hv : ‖p.1.2‖ = 0
    · have := hρ₀ p.2 (by rw [← h₂, hv]; norm_num)
      exact ⟨((v.1, 0), -v.2 / deriv ρ p.2), Prod.ext (by simp) (by simp [this])⟩
    · refine ⟨((v.1, (v.2 / (2 * ‖p.1.2‖ ^ 2)) • p.1.2), 0), Prod.ext (by simp) ?_⟩
      simp
      field_simp
  width _ := w
  contDiff_width := hw.comp contDiff_snd
  width_nonneg _ := hw₀
  fst_mem s p hp := by
    have h := nonempty_equation.1 hp
    have h₁ : p.1.1 = 2 := sub_eq_zero.1 (congrArg Prod.fst h)
    have h₂ : ‖p.1.2‖ ^ 2 = ρ p.2 := sub_eq_zero.1 (congrArg Prod.snd h)
    rw [h₁]
    exact ⟨two_pos, hρw _ (h₂ ▸ sq_nonneg _)⟩
  bounded q := by
    refine ⟨|ρ q.2| + 2, ?_⟩
    filter_upwards [(hρ.continuous.comp continuous_snd).continuousAt.eventually_lt
      continuousAt_const (lt_add_one (ρ q.2))] with r hr x hx
    have h := nonempty_equation.1 hx
    have h₁ : x.1 = 2 := sub_eq_zero.1 (congrArg Prod.fst h)
    have h₂ : ‖x.2‖ ^ 2 = ρ r.2 := sub_eq_zero.1 (congrArg Prod.snd h)
    refine max_le (by simp [h₁]) ?_
    have hr : ρ r.2 < ρ q.2 + 1 := hr
    change ‖x.2‖ ≤ _
    nlinarith [le_abs_self (ρ q.2), sq_nonneg (‖x.2‖ - 1), norm_nonneg x.2]
  height _ := h
  contDiff_height := contDiff_const
  height_nonneg _ := hh
  lower s t ht := (h₀ t ht).layer_eq s
  upper s t ht := (h₁ t ht).layer_eq s

/-- In a family of cobordisms the empty members and the others each form an open set of
parameters. -/
theorem isClopen_nonempty (P : EmbeddedBordism Y₀ Y₁ ℝ) :
    IsClopen {s | ∃ p, (P.frames s p).Nonempty} := by
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun s hs => ?_⟩, isOpen_iff_mem_nhds.2 fun s hs => ?_⟩
  · have h₀ (t : ℝ) : ∀ᶠ q in 𝓝 (s, t), ∀ x, P.frames q.1 (x, q.2) = ∅ := by
      obtain ⟨R, hR⟩ := P.bounded (s, t)
      have := (isCompact_closedBall (0 : Space d) R).eventually_forall_of_forall_eventually
        (x₀ := (s, t)) (P := fun q x => P.frames q.1 (x, q.2) = ∅) fun x _ => by
          have hc : Tendsto (fun q : (ℝ × ℝ) × Space d => (q.1.1, (q.2, q.1.2))) (𝓝 ((s, t), x))
              (𝓝 (s, (x, t))) := by
            refine Continuous.tendsto (x := ((s, t), x)) ?_
            fun_prop
          exact hc.eventually (P.isSmooth.eventually_empty
            (not_nonempty_iff_eq_empty.1 fun h => hs ⟨(x, t), h⟩))
      filter_upwards [this, hR] with q hq hR x
      by_contra hx
      exact hx (hq x (by simpa using hR x (nonempty_iff_ne_empty.2 hx)))
    have h₁ := (isCompact_Icc (a := 0) (b := P.height s + 1)).eventually_forall_of_forall_eventually
      (x₀ := s) (P := fun s t => ∀ x, P.frames s (x, t) = ∅) fun t _ => h₀ t
    filter_upwards [h₁, P.contDiff_height.continuous.continuousAt.eventually_lt continuousAt_const
      (lt_add_one _)] with r hr hr' ⟨⟨x, t⟩, h⟩
    rcases le_total t 0 with ht | ht
    · exact hs ⟨(x, t), frames_eq_of_layer_eq
        ((P.lower r t ht).self_of_nhds.trans (P.lower s t ht).self_of_nhds.symm) x ▸ h⟩
    rcases le_total (P.height r) t with ht' | ht'
    · exact hs ⟨(x, P.height s), frames_eq_of_layer_eq
        ((P.upper r t ht').self_of_nhds.trans (P.upper s _ le_rfl).self_of_nhds.symm) x ▸ h⟩
    · exact h.ne_empty (hr t ⟨ht, ht'.trans hr'.le⟩ x)
  · obtain ⟨p, hp⟩ := hs
    obtain ⟨F, h₁, h₂, h₃⟩ := P.isSmooth s p
    have h₀ : F (s, p) = 0 :=
      (nonempty_equation (F := fun y => F (s, y))).1 (h₃.self_of_nhds ▸ hp)
    have hF : HasStrictFDerivAt F (fderiv ℝ F (s, p)) (s, p) :=
      h₁.contDiffAt.hasStrictFDerivAt (by simp)
    have hG := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (s, p))).prodMk hF
    have hs := hG.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v => by
      obtain ⟨w, hw⟩ := h₂ h₀ (v.2 - fderiv ℝ F (s, p) (v.1, 0))
      have := (hF.hasFDerivAt.comp p (hasFDerivAt_prodMk_right s p)).fderiv
      refine ⟨(v.1, w), Prod.ext rfl ?_⟩
      have e : fderiv ℝ F (s, p) (0, w) = v.2 - fderiv ℝ F (s, p) (v.1, 0) :=
        (congrArg (fun L : Space d × ℝ →L[ℝ] ℝ × ℝ => L w) this).symm.trans hw
      change fderiv ℝ F (s, p) (v.1, w) = v.2
      rw [← sub_add_cancel v.2, ← e, ← map_add]
      simp)
    have := image_mem_map (m := fun q : ℝ × Space d × ℝ => (q.1, F q)) h₃
    rw [hs, h₀] at this
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto s).eventually this]
      with r ⟨q, hq, e⟩
    have e₁ : q.1 = r := congrArg Prod.fst e
    refine ⟨q.2, e₁ ▸ (hq : P.frames q.1 q.2 = _) ▸ ?_⟩
    exact (nonempty_equation (F := fun y => F (q.1, y))).2 (congrArg Prod.snd e)

/-- An isotopy does not create or destroy the last component. -/
theorem nonempty_iff_of_isotopic {a b : EmbeddedBordism Y₀ Y₁} (h : a.Isotopic b) :
    (∃ p, (a.frames () p).Nonempty) ↔ ∃ p, (b.frames () p).Nonempty := by
  obtain ⟨P, rfl, rfl⟩ := h
  change (0 : ℝ) ∈ {s | ∃ p, (P.frames s p).Nonempty} ↔
    (1 : ℝ) ∈ {s | ∃ p, (P.frames s p).Nonempty}
  obtain h | h := isClopen_iff.1 (isClopen_nonempty P)
  · exact h ▸ iff_of_false (notMem_empty _) (notMem_empty _)
  · exact h ▸ iff_of_true (mem_univ _) (mem_univ _)

/-- The sphere of dimension `d`, as a closed cobordism in `ℝ^(d + 2)`: for `d = 1`, the unknot. -/
def round (d : ℕ) : EmbeddedBordism (.empty d) (.empty d) :=
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have z {s : ℝ} (h : s ≤ 0) : σ s = 0 := Real.smoothTransition.zero_of_nonpos h
  have o {s : ℝ} (h : 1 ≤ s) : σ s = 1 := Real.smoothTransition.one_of_one_le h
  revolve _ _ (fun t => 1 - (t - 2) ^ 2) (fun t => 4 * σ (4 * t - 1) * σ (15 - 4 * t)) 4
    (by fun_prop) (by fun_prop)
    (fun t => mul_nonneg (mul_nonneg zero_le_four (Real.smoothTransition.nonneg _))
      (Real.smoothTransition.nonneg _))
    (fun t ht => by
      have h₁ : 1 ≤ t := by nlinarith
      have h₂ : t ≤ 3 := by nlinarith
      rw [o (by linarith), o (by linarith)]
      norm_num)
    (fun t ht => by
      have : deriv (fun t : ℝ => 1 - (t - 2) ^ 2) t = -(2 * (t - 2)) := by
        simp
      rw [this]
      intro h
      have : t = 2 := by linarith
      norm_num [this] at ht)
    (by norm_num)
    (fun t ht => .inl ⟨rfl, by
      filter_upwards [eventually_lt_nhds (ht.trans_lt (show (0 : ℝ) < 1 / 4 by norm_num))] with r hr
      exact ⟨by nlinarith, by rw [z (by linarith)]; simp⟩⟩)
    (fun t ht => .inl ⟨rfl, by
      filter_upwards [eventually_gt_nhds ((show (15 / 4 : ℝ) < 4 by norm_num).trans_le ht)]
        with r hr
      exact ⟨by nlinarith, by rw [z (s := 15 - 4 * r) (by linarith)]; simp⟩⟩)

/-- The half sphere, as a cobordism from the empty manifold to the sphere: for `d = 1`, an arc that
joins two points. -/
def cup (d : ℕ) : EmbeddedBordism (.empty d) (sphere d) :=
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have z {s : ℝ} (h : s ≤ 0) : σ s = 0 := Real.smoothTransition.zero_of_nonpos h
  have o {s : ℝ} (h : 1 ≤ s) : σ s = 1 := Real.smoothTransition.one_of_one_le h
  have hρ {t : ℝ} (ht : t ≤ 2) : (1 - σ (t - 2)) * (t - 1) + σ (t - 2) = t - 1 := by
    rw [z (by linarith)]
    ring
  revolve _ _ (fun t => (1 - σ (t - 2)) * (t - 1) + σ (t - 2)) (fun t => 4 * σ (4 * t - 1)) 4
    (by fun_prop) (by fun_prop)
    (fun t => mul_nonneg zero_le_four (Real.smoothTransition.nonneg _))
    (fun t ht => by
      have h₁ : 1 ≤ t := by
        by_contra! h
        rw [hρ (by linarith)] at ht
        linarith
      rw [o (by linarith)]
      norm_num)
    (fun t ht => by
      have h₁ : t < 2 := by
        by_contra! h
        have := Real.smoothTransition.nonneg (t - 2)
        have := Real.smoothTransition.le_one (t - 2)
        nlinarith [show (1 - σ (t - 2)) * (t - 1) + σ (t - 2) = 0 from ht]
      have : (fun t => (1 - σ (t - 2)) * (t - 1) + σ (t - 2)) =ᶠ[𝓝 t] fun t => t - 1 :=
        (eventually_lt_nhds h₁).mono fun r hr => hρ hr.le
      simp [this.deriv_eq])
    (by norm_num)
    (fun t ht => .inl ⟨rfl, by
      filter_upwards [eventually_lt_nhds (ht.trans_lt (show (0 : ℝ) < 1 / 4 by norm_num))] with r hr
      exact ⟨by rw [hρ (by linarith)]; linarith, by rw [z (by linarith)]; simp⟩⟩)
    (fun t ht => .inr ⟨rfl, by
      filter_upwards [eventually_gt_nhds ((show (3 : ℝ) < 4 by norm_num).trans_le ht)] with r hr
      rw [o (by linarith), o (by linarith)]
      norm_num⟩)

/-- Two families that agree near the parameter `c`, joined there. -/
def glue (P Q : EmbeddedBordism Y₀ Y₁ ℝ) (c : ℝ)
    (h : ∀ᶠ s in 𝓝 c, P.member s = Q.member s) : EmbeddedBordism Y₀ Y₁ ℝ :=
  let R (s : ℝ) := if s ≤ c then P.member s else Q.member s
  have hR (s : ℝ) : (∀ᶠ r in 𝓝 s, R r = P.member r) ∨ ∀ᶠ r in 𝓝 s, R r = Q.member r := by
    rcases lt_trichotomy s c with hs | rfl | hs
    · exact .inl ((eventually_lt_nhds hs).mono fun r hr => if_pos hr.le)
    · exact .inl (h.mono fun r hr => by simp [R, hr])
    · exact .inr ((eventually_gt_nhds hs).mono fun r hr => if_neg hr.not_ge)
  { frames := fun s => (R s).frames ()
    width := fun s => (R s).width ()
    height := fun s => (R s).height ()
    isSmooth := isSmoothFamily_of_eventually fun s p => by
      have hc : Tendsto Prod.fst (𝓝 (s, p)) (𝓝 s) := continuous_fst.tendsto (s, p)
      obtain h | h := hR s
      · exact ⟨_, P.isSmooth, (hc.eventually h).mono fun q hq => by rw [hq]; rfl⟩
      · exact ⟨_, Q.isSmooth, (hc.eventually h).mono fun q hq => by rw [hq]; rfl⟩
    contDiff_width := contDiff_iff_contDiffAt.2 fun q => by
      have hc : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.tendsto q
      obtain h | h := hR q.1
      · exact P.contDiff_width.contDiffAt.congr_of_eventuallyEq
          ((hc.eventually h).mono fun q hq => congrArg (·.width () q.2) hq)
      · exact Q.contDiff_width.contDiffAt.congr_of_eventuallyEq
          ((hc.eventually h).mono fun q hq => congrArg (·.width () q.2) hq)
    width_nonneg := fun s => (R s).width_nonneg ()
    fst_mem := fun s => (R s).fst_mem ()
    bounded := fun q => by
      have hc : Tendsto Prod.fst (𝓝 q) (𝓝 q.1) := continuous_fst.tendsto q
      obtain h | h := hR q.1
      · exact (P.bounded q).imp fun _ hB => by
          filter_upwards [hB, hc.eventually h] with r hr h
          rw [h]
          exact hr
      · exact (Q.bounded q).imp fun _ hB => by
          filter_upwards [hB, hc.eventually h] with r hr h
          rw [h]
          exact hr
    contDiff_height := contDiff_iff_contDiffAt.2 fun s => by
      obtain h | h := hR s
      · exact P.contDiff_height.contDiffAt.congr_of_eventuallyEq
          (h.mono fun q hq => congrArg (·.height ()) hq)
      · exact Q.contDiff_height.contDiffAt.congr_of_eventuallyEq
          (h.mono fun q hq => congrArg (·.height ()) hq)
    height_nonneg := fun s => (R s).height_nonneg ()
    lower := fun s t ht => by
      have hc : Tendsto Prod.fst (𝓝 (s, t)) (𝓝 s) := continuous_fst.tendsto (s, t)
      obtain h | h := hR s
      · filter_upwards [P.lower s t ht, hc.eventually h] with r hr h
        simp only [layer, h]
        exact hr
      · filter_upwards [Q.lower s t ht, hc.eventually h] with r hr h
        simp only [layer, h]
        exact hr
    upper := fun s t ht => by
      have hc : Tendsto Prod.fst (𝓝 (s, t)) (𝓝 s) := continuous_fst.tendsto (s, t)
      obtain h | h := hR s
      · rw [h.self_of_nhds] at ht
        filter_upwards [P.upper s t ht, hc.eventually h] with r hr h
        simp only [layer, h]
        exact hr
      · rw [h.self_of_nhds] at ht
        filter_upwards [Q.upper s t ht, hc.eventually h] with r hr h
        simp only [layer, h]
        exact hr }

/-- Its members. -/
theorem member_glue (P Q : EmbeddedBordism Y₀ Y₁ ℝ) (c : ℝ)
    (h : ∀ᶠ s in 𝓝 c, P.member s = Q.member s) (s : ℝ) :
    (glue P Q c h).member s = if s ≤ c then P.member s else Q.member s := by
  ext1 <;> rfl

/-- Isotopy is an equivalence relation. -/
theorem equivalence_isotopic (Y₀ Y₁ : EmbeddedManifold d) :
    Equivalence (EmbeddedBordism.Isotopic (Y₀ := Y₀) (Y₁ := Y₁)) where
  refl := EmbeddedBordism.Isotopic.refl
  symm := by
    rintro _ _ ⟨P, rfl, rfl⟩
    refine ⟨P.reparam (fun s => 1 - s) (by fun_prop), ?_, ?_⟩
    · exact congrArg P.member (sub_zero 1)
    · exact congrArg P.member (sub_self 1)
  trans := by
    rintro a b c ⟨P, hP, hP'⟩ ⟨Q, hQ, hQ'⟩
    let σ := Real.smoothTransition
    have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
    have z {s : ℝ} (h : s ≤ 0) : σ s = 0 := Real.smoothTransition.zero_of_nonpos h
    have o {s : ℝ} (h : 1 ≤ s) : σ s = 1 := Real.smoothTransition.one_of_one_le h
    have h : ∀ᶠ s in 𝓝 (1 / 2 : ℝ), (P.reparam (fun s => σ (3 * s)) (by fun_prop)).member s =
        (Q.reparam (fun s => σ (3 * s - 2)) (by fun_prop)).member s := by
      filter_upwards [eventually_gt_nhds (show (1 / 3 : ℝ) < 1 / 2 by norm_num),
        eventually_lt_nhds (show (1 / 2 : ℝ) < 2 / 3 by norm_num)] with s h₁ h₂
      change P.member (σ (3 * s)) = Q.member (σ (3 * s - 2))
      rw [o (by linarith), z (by linarith), hP', hQ]
    refine ⟨glue _ _ _ h, ?_, ?_⟩ <;> rw [member_glue]
    · rw [if_pos (by norm_num)]
      change P.member (σ (3 * 0)) = a
      rw [z (by norm_num), hP]
    · rw [if_neg (by norm_num)]
      change Q.member (σ (3 * 1 - 2)) = c
      rw [o (by norm_num), hQ']

/-- Two cobordisms give the same morphism only if they are isotopic. -/
theorem toHom_eq_iff (a b : EmbeddedBordism Y₀ Y₁) : a.toHom = b.toHom ↔ a.Isotopic b :=
  (equivalence_isotopic Y₀ Y₁).quot_mk_eq_iff a b

/-- The straight cylinder with a wall that moves from that of `Y` to that of `Y'`. -/
def between (Y Y' : EmbeddedManifold d) (h : Y.frames = Y'.frames) : EmbeddedBordism Y Y' :=
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have h₀ (s : ℝ) : 0 ≤ σ s := Real.smoothTransition.nonneg s
  have h₁ (s : ℝ) : 0 ≤ 1 - σ s := sub_nonneg.2 (Real.smoothTransition.le_one s)
  { frames := fun _ p => Y.layer.1 p.1
    isSmooth := (EmbeddedBordism.id Y).isSmooth
    width := fun _ t => (1 - σ (3 * t - 1)) * Y.width + σ (3 * t - 1) * Y'.width
    contDiff_width := by fun_prop
    width_nonneg := fun _ t => add_nonneg (mul_nonneg (h₁ _) Y.width_nonneg)
      (mul_nonneg (h₀ _) Y'.width_nonneg)
    fst_mem := fun _ p hp => by
      have hp : (Y.frames p.1).Nonempty := image_nonempty.1 hp
      have h₂ := Y.fst_mem _ hp
      refine ⟨h₂.1, (lt_min h₂.2 (Y'.fst_mem _ (h ▸ hp)).2).trans_le ?_⟩
      nlinarith [h₀ (3 * p.2 - 1), h₁ (3 * p.2 - 1), min_le_left Y.width Y'.width,
        min_le_right Y.width Y'.width]
    bounded := (EmbeddedBordism.id Y).bounded
    height := fun _ => 1
    contDiff_height := contDiff_const
    height_nonneg := fun _ => zero_le_one
    lower := fun s t ht => by
      filter_upwards [(continuous_snd.tendsto (s, t)).eventually
        (eventually_lt_nhds (ht.trans_lt (show (0 : ℝ) < 1 / 3 by norm_num)))] with q hq
      have : σ (3 * q.2 - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      exact Prod.ext rfl (by simp [layer, this, EmbeddedManifold.layer])
    upper := fun s t ht => by
      filter_upwards [(continuous_snd.tendsto (s, t)).eventually
        (eventually_gt_nhds ((show (2 / 3 : ℝ) < 1 by norm_num).trans_le ht))] with q hq
      have : σ (3 * q.2 - 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      exact Prod.ext (by simp [layer, EmbeddedManifold.layer, h])
        (by simp [layer, this, EmbeddedManifold.layer]) }

/-- Manifolds with the same frames are isomorphic: the wall does not matter. -/
theorem nonempty_iso (Y Y' : EmbeddedManifold d) (h : Y.frames = Y'.frames) :
    Nonempty (Y ≅ Y') := by
  have e (Y Y' : EmbeddedManifold d) (h : Y.frames = Y'.frames) :
      (between Y Y' h).toHom ≫ (between Y' Y h.symm).toHom = 𝟙 Y := by
    refine Quot.sound (EmbeddedBordism.isotopic_of_frames_eq (funext fun _ => funext fun p => ?_))
    change (if p.2 ≤ 1 then Y.layer.1 p.1 else Y'.layer.1 p.1) = Y.layer.1 p.1
    simp [EmbeddedManifold.layer, h]
  exact ⟨⟨_, _, e Y Y' h, e Y' Y h.symm⟩⟩

variable {R : Type} [CommRing R]

/-- Numbers for the morphisms that are multiplicative for composition and tensor products. -/
structure Weight (d : ℕ) (R : Type) [CommRing R] where
  /-- The number of a morphism. -/
  val {X Y : EmbeddedManifold d} : (X ⟶ Y) → R
  val_comp {X Y Z : EmbeddedManifold d} (f : X ⟶ Y) (g : Y ⟶ Z) : val (f ≫ g) = val f * val g
  val_tensor {X Y X' Y' : EmbeddedManifold d} (f : X ⟶ Y) (g : X' ⟶ Y') :
    val (f ⊗ₘ g) = val f * val g
  val_unit : val (𝟙 (𝟙_ (EmbeddedManifold d))) = 1

namespace Weight

variable (χ : Weight d R)

/-- The scalars on which the number of the identity of `Y` acts as one. -/
def space (Y : EmbeddedManifold d) : Submodule R R where
  carrier := {c | χ.val (𝟙 Y) * c = c}
  add_mem' {a b} ha hb := by
    change _ * (a + b) = _
    rw [mul_add, ha, hb]
  zero_mem' := mul_zero _
  smul_mem' a b hb := by
    change _ * (a * b) = a * b
    rw [mul_left_comm, hb]

/-- The multiplication by the number of a morphism. -/
def map {X Y : EmbeddedManifold d} (f : X ⟶ Y) : χ.space X →ₗ[R] χ.space Y :=
  ((χ.val f • LinearMap.id) ∘ₗ (χ.space X).subtype).codRestrict _ fun c => by
    change χ.val (𝟙 Y) * (χ.val f * c) = χ.val f * c
    rw [← mul_assoc, mul_comm (χ.val (𝟙 Y)), ← χ.val_comp, Category.comp_id]

/-- The number of an identity is its own square. -/
theorem val_id_mul_self (Y : EmbeddedManifold d) :
    χ.val (𝟙 Y) * χ.val (𝟙 Y) = χ.val (𝟙 Y) := by
  rw [← χ.val_comp, Category.comp_id]

/-- The number of the identity of a product. -/
theorem val_id_tensor (X Y : EmbeddedManifold d) :
    χ.val (𝟙 (X ⊗ Y)) = χ.val (𝟙 X) * χ.val (𝟙 Y) := by
  rw [← id_tensorHom_id, χ.val_tensor]

/-- The multiplication of scalars. -/
def mul (X Y : EmbeddedManifold d) : χ.space X ⊗[R] χ.space Y ≃ₗ[R] χ.space (X ⊗ Y) :=
  have h (a : χ.space X) (b : χ.space Y) : χ.val (𝟙 (X ⊗ Y)) * (a * b) = a * b := by
    rw [χ.val_id_tensor, mul_mul_mul_comm, a.2, b.2]
  .ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ R (fun a b => ⟨a * b, h a b⟩)
      (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
      (fun _ _ _ => Subtype.ext (mul_add _ _ _)) fun _ _ _ => Subtype.ext (mul_left_comm _ _ _)))
    ((TensorProduct.mk R (χ.space X) (χ.space Y)).flip ⟨χ.val (𝟙 Y), χ.val_id_mul_self Y⟩ ∘ₗ
      (χ.space (X ⊗ Y)).subtype.codRestrict _ fun c => by
        change χ.val (𝟙 X) * c = c
        have hc : χ.val (𝟙 (X ⊗ Y)) * c = c := c.2
        rw [← hc, χ.val_id_tensor, ← mul_assoc, ← mul_assoc, χ.val_id_mul_self])
    (LinearMap.ext fun c => Subtype.ext <| by
      have hc : χ.val (𝟙 (X ⊗ Y)) * c = c := c.2
      change (c : R) * χ.val (𝟙 Y) = c
      rw [← hc, χ.val_id_tensor, mul_right_comm, mul_assoc (χ.val (𝟙 X)), χ.val_id_mul_self])
    (TensorProduct.ext' fun a b => by
      have h : (b : R) • (⟨χ.val (𝟙 Y), χ.val_id_mul_self Y⟩ : χ.space Y) = b :=
        Subtype.ext ((mul_comm _ _).trans b.2)
      refine Eq.trans (congrArg (fun z : χ.space X => z ⊗ₜ[R]
        (⟨χ.val (𝟙 Y), χ.val_id_mul_self Y⟩ : χ.space Y))
        (show _ = (b : R) • a from Subtype.ext (mul_comm (a : R) b))) ?_
      rw [TensorProduct.smul_tmul, h]
      rfl)

/-- The functor that sends every morphism to its number. -/
def functor : EmbeddedManifold d ⥤ ModuleCat R where
  obj Y := .of R (χ.space Y)
  map f := ModuleCat.ofHom (χ.map f)
  map_id Y := ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext c.2)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext (by
    change χ.val (f ≫ g) * c = χ.val g * (χ.val f * c)
    rw [χ.val_comp]
    ring))

/-- An equality of manifolds changes no scalar. -/
theorem functor_map_eqToHom {X Y : EmbeddedManifold d} (h : X = Y) (c : χ.space X) :
    ((χ.functor.map (eqToHom h)).hom c : χ.space Y).1 = c.1 := by
  subst h
  exact c.2

/-- It respects the tensor products. -/
def coreMonoidal : χ.functor.CoreMonoidal where
  εIso := (LinearEquiv.ofTop (χ.space (𝟙_ _)) (by
    refine eq_top_iff.2 fun c _ => ?_
    change χ.val _ * c = c
    rw [χ.val_unit, one_mul])).symm.toModuleIso
  μIso X Y := (χ.mul X Y).toModuleIso
  μIso_hom_natural_left {X Y} f Z := ModuleCat.MonoidalCategory.tensor_ext
    fun (a : χ.space X) (b : χ.space Z) => Subtype.ext (by
      change χ.val f * a * b = χ.val (f ▷ Z) * (a * b)
      have hb : χ.val (𝟙 Z) * b = b := b.2
      rw [← tensorHom_id, χ.val_tensor, mul_mul_mul_comm, hb])
  μIso_hom_natural_right {X Y} Z f := ModuleCat.MonoidalCategory.tensor_ext
    fun (a : χ.space Z) (b : χ.space X) => Subtype.ext (by
      change a * (χ.val f * b) = χ.val (Z ◁ f) * (a * b)
      have ha : χ.val (𝟙 Z) * a = a := a.2
      rw [← id_tensorHom, χ.val_tensor, mul_mul_mul_comm, ha])
  associativity X Y Z := ModuleCat.MonoidalCategory.tensor_ext₃'
    fun (a : χ.space X) (b : χ.space Y) (c : χ.space Z) => Subtype.ext (by
    refine (χ.functor_map_eqToHom (X.tensor_assoc Y Z) _).trans ?_
    exact mul_assoc (a : R) b c)
  left_unitality X := ModuleCat.MonoidalCategory.tensor_ext fun a b => Subtype.ext (by
    refine Eq.trans ?_ (χ.functor_map_eqToHom X.empty_tensor _).symm
    rfl)
  right_unitality X := ModuleCat.MonoidalCategory.tensor_ext fun a b => Subtype.ext (by
    refine Eq.trans ?_ (χ.functor_map_eqToHom X.tensor_empty _).symm
    exact mul_comm _ _)

/-- The theory of genus zero with these numbers. -/
def theory : GenusZeroTQFT d (ModuleCat R) where
  toFunctor := χ.functor
  monoidal := χ.coreMonoidal.toMonoidal

end Weight

/-- The sphere has a point. -/
theorem nonempty_round (d : ℕ) : ((round d).frames () ((2, 0), 1)).Nonempty :=
  (nonempty_equation (F := fun p : Space d × ℝ => sphereEquation (1 - (p.2 - 2) ^ 2) p.1)).2
    (by norm_num [sphereEquation])

/-- The sphere is not the identity of the unit. -/
theorem toHom_round_ne_id (d : ℕ) : (round d).toHom ≠ 𝟙 (𝟙_ (EmbeddedManifold d)) := by
  intro h
  obtain ⟨p, hp⟩ := (nonempty_iff_of_isotopic ((toHom_eq_iff _ (EmbeddedBordism.id _)).1 h)).1
    ⟨_, nonempty_round d⟩
  exact not_nonempty_empty (image_nonempty.1 hp)

/-- The morphism is given by the empty cobordism. -/
def IsNothing {X Y : EmbeddedManifold d} : (X ⟶ Y) → Prop :=
  Quot.lift (fun a => ¬∃ p, (a.frames () p).Nonempty) fun _ _ h =>
    propext (not_congr (nonempty_iff_of_isotopic h))

/-- A composite is empty when both parts are. -/
theorem isNothing_comp {X Y Z : EmbeddedManifold d} (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsNothing (f ≫ g) ↔ IsNothing f ∧ IsNothing g := by
  obtain ⟨a⟩ := f
  obtain ⟨b⟩ := g
  change (¬∃ p, ((a.comp b).frames () p).Nonempty) ↔ (¬∃ p, (a.frames () p).Nonempty) ∧
    ¬∃ p, (b.frames () p).Nonempty
  rw [← not_or, not_iff_not]
  constructor
  · rintro ⟨p, hp⟩
    change (if _ then _ else _ : Set _).Nonempty at hp
    split_ifs at hp
    exacts [.inl ⟨_, hp⟩, .inr ⟨_, hp⟩]
  · have h (x : Space d) (t : ℝ) (ht : a.height () ≤ t) (hp : (a.frames () (x, t)).Nonempty) :
        ∃ p, ((a.comp b).frames () p).Nonempty := by
      refine ⟨(x, a.height ()), ?_⟩
      change (if _ then _ else _ : Set _).Nonempty
      rw [if_pos le_rfl]
      exact frames_eq_of_layer_eq ((a.upper () _ le_rfl).self_of_nhds.trans
        (a.upper () t ht).self_of_nhds.symm) x ▸ hp
    rintro (⟨⟨x, t⟩, hp⟩ | ⟨⟨x, t⟩, hp⟩)
    · rcases le_total t (a.height ()) with ht | ht
      · exact ⟨(x, t), by simpa [EmbeddedBordism.comp, ht] using hp⟩
      · exact h x t ht hp
    · rcases le_or_gt t 0 with ht | ht
      · exact h x _ le_rfl (frames_eq_of_layer_eq ((a.upper () _ le_rfl).self_of_nhds.trans
          (b.lower () t ht).self_of_nhds.symm) x ▸ hp)
      · exact ⟨(x, t + a.height ()), by simpa [EmbeddedBordism.comp, ht.not_ge] using hp⟩

/-- A product is empty when both factors are. -/
theorem isNothing_tensor {X Y X' Y' : EmbeddedManifold d} (f : X ⟶ Y) (g : X' ⟶ Y') :
    IsNothing (f ⊗ₘ g) ↔ IsNothing f ∧ IsNothing g := by
  obtain ⟨a⟩ := f
  obtain ⟨b⟩ := g
  change (¬∃ p, ((a.tensor b).frames () p).Nonempty) ↔ (¬∃ p, (a.frames () p).Nonempty) ∧
    ¬∃ p, (b.frames () p).Nonempty
  rw [← not_or, not_iff_not]
  constructor
  · rintro ⟨p, hp⟩
    exact (union_nonempty.1 hp).imp (⟨_, ·⟩) fun h => ⟨_, nonempty_pullFrames.1 h⟩
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · exact ⟨p, hp.inl⟩
    · refine ⟨((p.1.1 + a.width () p.2, p.1.2), p.2), Nonempty.inr (nonempty_pullFrames.2 ?_)⟩
      simpa [EmbeddedBordism.shear] using hp

open Classical in
/-- The number of a morphism is one if it is given by the empty cobordism, otherwise zero. -/
def emptyWeight (d : ℕ) (R : Type) [CommRing R] : Weight d R where
  val f := if IsNothing f then 1 else 0
  val_comp f g := by
    by_cases hf : IsNothing f <;> by_cases hg : IsNothing g <;> simp [isNothing_comp, hf, hg]
  val_tensor f g := by
    by_cases hf : IsNothing f <;> by_cases hg : IsNothing g <;> simp [isNothing_tensor, hf, hg]
  val_unit := if_pos fun ⟨_, h⟩ => not_nonempty_empty (image_nonempty.1 h)

/-- There is a theory that tells the sphere from the empty cobordism. -/
theorem exists_theory (d : ℕ) : ∃ F : GenusZeroTQFT d (ModuleCat ℤ),
    F.toFunctor.map (round d).toHom ≠ F.toFunctor.map (𝟙 (𝟙_ _)) := by
  have h₀ : (emptyWeight d ℤ).val (round d).toHom = 0 := if_neg fun h => h ⟨_, nonempty_round d⟩
  have h₁ := (emptyWeight d ℤ).val_unit
  refine ⟨(emptyWeight d ℤ).theory, fun h => ?_⟩
  have := congrArg (fun L : (emptyWeight d ℤ).functor.obj _ ⟶ (emptyWeight d ℤ).functor.obj _ =>
    (L.hom ⟨1, (mul_one _).trans h₁⟩ : (emptyWeight d ℤ).space _).1) h
  change (emptyWeight d ℤ).val (round d).toHom * 1 = (emptyWeight d ℤ).val (𝟙 _) * 1 at this
  rw [h₀, h₁] at this
  exact zero_ne_one this

/-- A theory sends the empty manifold to the unit. -/
theorem nonempty_unit_iso (F : GenusZeroTQFT d (ModuleCat ℤ)) :
    Nonempty (F.toFunctor.obj (𝟙_ _) ≅ 𝟙_ (ModuleCat ℤ)) :=
  have := F.monoidal
  ⟨(Functor.Monoidal.εIso F.toFunctor).symm⟩

end TangleSanity

end

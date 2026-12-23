import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Stable
import Canon.Topology.InfiniteGrassmannian
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The Madsen–Tillmann spectrum of a tangential structure and its delooped infinite loop space

For `θ : X → BO(d)` the `n`-th space of `MTθ(d)` is the Thom space over `θ⁻¹ Gr_d(ℝ^n)` of the
orthogonal complements in `ℝ^n` of the planes, and `Ω^{∞-1} MTθ(d)` is the colimit of the
`Ω^{n-1}` of these spaces.

## Main definitions

* `GMTW.thomLevel θ n`: the `n`-th space of `MTθ(d)`.
* `GMTW.infiniteLoop θ`: `Ω^{∞-1} MTθ(d)`.
-/

open CategoryTheory Limits Matrix Topology
open scoped Topology.Homotopy unitInterval

noncomputable section

namespace GMTW

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- `θ⁻¹ Gr_d(ℝ^n)`. -/
abbrev Over (n : ℕ) : Type :=
  {x : X // (θ x).1 ≤ LinearMap.range (TopCat.finiteCoordinates n)}

/-- The plane of a point over `Gr_d(ℝ^n)`, in `ℝ^n`. -/
def planeIn (n : ℕ) (x : Over θ n) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (θ x.1).1.comap (TopCat.finiteCoordinates n)

/-- The orthogonal projection of `ℝ^n` onto the complement of the plane, as a matrix. -/
def complement (n : ℕ) (x : Over θ n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm (planeIn θ n x)ᗮ.starProjection.toLinearMap

theorem complement_mulVec_eq_iff {n : ℕ} (x : Over θ n) (v : Fin n → ℝ) :
    complement θ n x *ᵥ v = v ↔ WithLp.toLp 2 v ∈ (planeIn θ n x)ᗮ := by
  rw [← Submodule.starProjection_eq_self_iff]
  have e := LinearMap.congr_fun (Matrix.toEuclideanLin.apply_symm_apply
    (planeIn θ n x)ᗮ.starProjection.toLinearMap) (WithLp.toLp 2 v)
  change Matrix.toEuclideanLin (complement θ n x) (WithLp.toLp 2 v) = _ at e
  refine Iff.trans ?_ (Eq.congr_left e)
  simp [WithLp.ext_iff]

/-- The `n`-th space of the Madsen–Tillmann spectrum `MTθ(d)`: the Thom space, based at infinity,
of the bundle over `θ⁻¹ Gr_d(ℝ^n)` whose fibre is the orthogonal complement in `ℝ^n` of the plane.

See more: gmtw-homotopy-type-cobordism p.22
See more: gmtw-homotopy-type-cobordism p.12
Convention: `n` is the source's `n + d`, the dimension of the ambient space, so that `n < d` gives a point; the bundle is the orthogonal complement `U⊥`, as in the source's colimit; the Thom space is the disc bundle modulo the sphere bundle, for the maximum norm on ℝ^n. -/
abbrev thomLevel (n : ℕ) : Type := ThomSpace (complement θ n)

/-- The point at infinity of the `n`-th space. -/
def infinity (n : ℕ) : thomLevel θ n := Quot.mk _ (.inr ())

theorem le_range_succ {n : ℕ} : LinearMap.range (TopCat.finiteCoordinates n) ≤
    LinearMap.range (TopCat.finiteCoordinates (n + 1)) := by
  rintro _ ⟨w, rfl⟩
  refine ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) w.ofLp 0), Finsupp.ext fun i => ?_⟩
  rw [TopCat.finiteCoordinates_apply, TopCat.finiteCoordinates_apply]
  by_cases h : i < n
  · rw [dif_pos (by omega), dif_pos h]
    exact Fin.snoc_castSucc (α := fun _ => ℝ) 0 w.ofLp ⟨i, h⟩
  · rw [dif_neg h]
    split_ifs with h'
    · obtain rfl : i = n := by omega
      exact Fin.snoc_last (α := fun _ => ℝ) 0 w.ofLp
    · rfl

/-- A vector orthogonal to the plane stays orthogonal with a new coordinate. -/
theorem snoc_mem_disc {n : ℕ} (q : ThomSpace.disc (complement θ n)) (s : I) :
    ((⟨q.1.1.1, q.1.1.2.trans le_range_succ⟩ : Over θ (n + 1)),
      Fin.snoc (α := fun _ => ℝ) q.1.2 (2 * (s : ℝ) - 1)) ∈
        ThomSpace.disc (complement θ (n + 1)) := by
  refine ⟨(complement_mulVec_eq_iff θ _ _).2 ((Submodule.mem_orthogonal _ _).2 fun u hu => ?_),
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_⟩
  · obtain ⟨w, hw⟩ := q.1.1.2 hu
    have hc : ∀ i, u i.castSucc = w i := fun i => by
      have := DFunLike.congr_fun hw i.val
      rw [TopCat.finiteCoordinates_apply, TopCat.finiteCoordinates_apply, dif_pos i.isLt,
        dif_pos (by omega)] at this
      exact this.symm
    have hl : u (Fin.last n) = 0 := by
      have := DFunLike.congr_fun hw n
      rw [TopCat.finiteCoordinates_apply, TopCat.finiteCoordinates_apply, dif_neg (by omega),
        dif_pos (by omega)] at this
      exact this.symm
    have h := (Submodule.mem_orthogonal _ _).1 ((complement_mulVec_eq_iff θ _ _).1 q.2.1) w
      (show TopCat.finiteCoordinates n w ∈ (θ q.1.1.1).1 from hw ▸ hu)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h ⊢
    rw [Fin.sum_univ_castSucc]
    simpa [hc, hl] using h
  · induction k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (norm_le_pi_norm q.1.2 i).trans q.2.2

theorem norm_snoc_eq_one {n : ℕ} (q : ThomSpace.disc (complement θ n)) (s : I)
    (h : ‖q.1.2‖ = 1 ∨ s = 0 ∨ s = 1) :
    ‖Fin.snoc (α := fun _ => ℝ) q.1.2 (2 * (s : ℝ) - 1)‖ = 1 := by
  refine le_antisymm (snoc_mem_disc θ q s).2 ?_
  rcases h with h | rfl | rfl
  · refine h.symm.trans_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    simpa using norm_le_pi_norm (Fin.snoc (α := fun _ => ℝ) q.1.2 (2 * (s : ℝ) - 1)) i.castSucc
  all_goals
    refine le_trans ?_ (norm_le_pi_norm _ (Fin.last n))
    norm_num

/-- The structure map `([x, v], s) ↦ [x, (v, 2 s - 1)]` of the spectrum. -/
def structureMap (n : ℕ) (p : thomLevel θ n × I) : thomLevel θ (n + 1) :=
  Quot.lift (Sum.elim (fun q => Quot.mk _ (.inl ⟨_, snoc_mem_disc θ q p.2⟩))
      fun _ => infinity θ (n + 1))
    (by
      rintro _ _ ⟨q, rfl, rfl, hq⟩
      exact Quot.sound ⟨_, rfl, rfl, norm_snoc_eq_one θ q p.2 (.inl hq)⟩) p.1

theorem structureMap_infinity (n : ℕ) (s : I) :
    structureMap θ n (infinity θ n, s) = infinity θ (n + 1) :=
  rfl

theorem structureMap_end (n : ℕ) (t : thomLevel θ n) {s : I} (h : s = 0 ∨ s = 1) :
    structureMap θ n (t, s) = infinity θ (n + 1) := by
  induction t using Quot.ind with
  | mk a =>
    rcases a with q | _
    · exact Quot.sound ⟨_, rfl, rfl, norm_snoc_eq_one θ q s (.inr h)⟩
    · rfl

theorem continuous_structureMap (n : ℕ) : Continuous (structureMap θ n) := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
  have hj : Continuous fun qs : ThomSpace.disc (complement θ n) × I =>
      ((⟨qs.1.1.1.1, qs.1.1.1.2.trans le_range_succ⟩ : Over θ (n + 1)),
        Fin.snoc (α := fun _ => ℝ) qs.1.1.2 (2 * (qs.2 : ℝ) - 1)) := by
    refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) ?_
    exact Continuous.finSnoc (A := fun _ => ℝ)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)) (by fun_prop)
  have hc : Continuous fun x : (ThomSpace.disc (complement θ n) × I) ⊕ (Unit × I) => Sum.elim
      (fun qs => (Quot.mk _ (.inl ⟨_, snoc_mem_disc θ qs.1 qs.2⟩) : thomLevel θ (n + 1)))
      (fun _ => infinity θ (n + 1)) x :=
    continuous_sum_dom.2 ⟨continuous_quot_mk.comp (continuous_inl.comp
      (hj.subtype_mk fun qs => snoc_mem_disc θ qs.1 qs.2)), continuous_const⟩
  refine (hc.comp Homeomorph.sumProdDistrib.continuous).congr ?_
  rintro ⟨a | a, s⟩ <;> rfl

/-- `Ω^n` of the `(n + 1)`-st space. -/
abbrev loops (n : ℕ) : Type := Ω^ (Fin n) (thomLevel θ (n + 1)) (infinity θ (n + 1))

/-- `Ω^n Th_{n+1} → Ω^{n+1} Th_{n+2}`: `f ↦ ((p, s) ↦ σ (f p, s))`. -/
def loopsSucc (n : ℕ) : C(loops θ n, loops θ (n + 1)) where
  toFun f := ⟨⟨fun p => structureMap θ (n + 1) (f.1 (Fin.init p), p (Fin.last n)),
      (continuous_structureMap θ (n + 1)).comp
        ((f.1.continuous.comp (continuous_pi fun i => continuous_apply i.castSucc)).prodMk
          (continuous_apply _))⟩, by
    rintro p ⟨i, hi⟩
    show structureMap θ (n + 1) (f.1 (Fin.init p), p (Fin.last n)) = _
    induction i using Fin.lastCases with
    | last => exact structureMap_end θ _ _ hi
    | cast i => rw [f.2 _ ⟨i, hi⟩, structureMap_infinity]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    refine (continuous_structureMap θ (n + 1)).comp (Continuous.prodMk ?_ (by fun_prop))
    exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_pi fun i : Fin n => continuous_apply i.castSucc).comp continuous_snd))

/-- `Ω^{∞-1} MTθ(d)`: the colimit over `n` of the `Ω^{n-1}` of the `n`-th spaces of `MTθ(d)`, along
the adjoints of the structure maps.

See more: gmtw-homotopy-type-cobordism p.22
See more: gmtw-homotopy-type-cobordism p.12
Convention: the stage with index n is Ω^n of the (n+1)-st Thom space, the source's Ω^{d+m-1} Th(θ*U⊥_{d,m}) at d + m = n + 1; the new loop coordinate is the last one and goes to the new direction of ℝ^{n+2}. -/
def infiniteLoop : TopCat.{0} :=
  colimit (Functor.ofSequence (X := fun n => TopCat.of (loops θ n))
    fun n => TopCat.ofHom (loopsSucc θ n))

end GMTW

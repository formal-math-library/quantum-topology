/-
Arcs in the square that start at one point of the bottom side.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusCurves
import Canon.Lemmas.Skein.Stated.TwoStrands
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# A fan of arcs in the square

A small model for tests of notions on the diagrams of tangles. The surface is the square `[-1,1]²`,
with its bottom and top sides as boundary edges. All arcs start at the point `(0, -1)` of the bottom
side; they are vertical or slanted and run up to the top side, one above the other, with vertical
framing. They can be run through so that they stand still half way.

## Main definitions

* `ComplementaryLemmas.SquareFan.tangle c m`: the tangle over the arcs `((c k) t, (2t - 1)^(2m+1))`.

## Main results

* `ComplementaryLemmas.SquareFan.range_mfderiv`: the tangent lines of a smooth path in the square.
-/

open Set unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.SquareFan

open ArcMarkedSurface.TwoStrands

/-- The unit vector of the tangent space of a segment, with values in the model space. -/
def unit {a b : ℝ} [Fact (a < b)] (z : Icc a b) : EuclideanSpace ℝ (Fin 1) :=
  (1 : TangentSpace (𝓡∂ 1) z)

/-- The differential of the inclusion of a segment in the line. -/
def dval {a b : ℝ} [Fact (a < b)] (z : Icc a b) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun z : Icc a b => (z : ℝ)) z

/-- The differential of a map of segments. -/
def dmap {a b : ℝ} [Fact (a < b)] (f : I → Icc a b) (t : I) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  mfderiv (𝓡∂ 1) (𝓡∂ 1) f t

/-- The image of the differential of a path is spanned by its velocity. -/
theorem range_eq_span {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : EuclideanSpace ℝ (Fin 1)} (hv : v ≠ 0) (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] V) :
    L.range = Submodule.span ℝ {L v} := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨v, rfl⟩)
  rintro _ ⟨w, rfl⟩
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 finrank_euclideanSpace_fin w
  exact Submodule.mem_span_singleton.2 ⟨c, (map_smul L c _).symm⟩

section

variable {a b : ℝ} [Fact (a < b)] (z : Icc a b)

theorem dval_unit : dval z (unit z) = 1 := mfderiv_subtypeVal_Icc_one z

theorem unit_ne_zero : unit z ≠ 0 := fun h => by
  have h1 := dval_unit z
  rw [h, map_zero] at h1
  exact zero_ne_one h1

theorem exists_smul_unit (v : EuclideanSpace ℝ (Fin 1)) : ∃ c : ℝ, c • unit z = v :=
  (finrank_eq_one_iff_of_nonzero' (unit z) (unit_ne_zero z)).1 finrank_euclideanSpace_fin v

variable {f : I → Icc a b} {φ : ℝ → ℝ}

/-- A map of segments given by a smooth function is smooth. -/
theorem contMDiff_of_eq (hφ : ContDiff ℝ ∞ φ) (hf : ∀ s, (f s : ℝ) = φ s) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ f := by
  have h : (fun z : Icc a b => (z : ℝ)) ∘ f = φ ∘ fun z : I => (z : ℝ) := funext hf
  refine contMDiff_iff_comp_subtypeVal_Icc.2 ⟨?_, ?_⟩
  · refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    exact h ▸ hφ.continuous.comp continuous_subtype_val
  · exact h ▸ hφ.contMDiff.comp contMDiff_subtypeVal_Icc

/-- The derivative of a map of segments given by a smooth function. -/
theorem dmap_unit (hφ : ContDiff ℝ ∞ φ) (hf : ∀ s, (f s : ℝ) = φ s) (t : I) :
    dmap f t (unit t) = deriv φ t • unit (f t) := by
  have hv {a b : ℝ} [Fact (a < b)] (z : Icc a b) :
      MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (fun z : Icc a b => (z : ℝ)) z :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable one_ne_zero z
  have hd : HasDerivAt φ (deriv φ t) t := (hφ.differentiable (by simp) t).hasDerivAt
  have h : (fun z : Icc a b => (z : ℝ)) ∘ f = φ ∘ fun z : I => (z : ℝ) := funext hf
  have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ) ((fun z : Icc a b => (z : ℝ)) ∘ f) t =
      (dval (f t)).comp (dmap f t) :=
    mfderiv_comp t (hv (f t)) ((contMDiff_of_eq hφ hf).mdifferentiable (by simp) t)
  have h2 : mfderiv (𝓡∂ 1) 𝓘(ℝ) (φ ∘ fun z : I => (z : ℝ)) t =
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv φ t)).comp (dval t) :=
    (hd.hasFDerivAt.hasMFDerivAt.comp t (hv t).hasMFDerivAt).mfderiv
  have h3 : dval (f t) (dmap f t (unit t)) = dval t (unit t) • deriv φ t :=
    congrArg (fun L => L (unit t)) (h1.symm.trans (h ▸ h2))
  obtain ⟨c, hc⟩ := exists_smul_unit (f t) (dmap f t (unit t))
  rw [← hc, map_smul, dval_unit, dval_unit, smul_eq_mul, smul_eq_mul, mul_one, one_mul] at h3
  rw [← hc, h3]

end

/-- The tangent line of a path in the square is spanned by its velocity. -/
theorem range_mfderiv {f g : I → Icc (-1 : ℝ) 1} {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hf : ∀ s, (f s : ℝ) = φ s) (hψ : ContDiff ℝ ∞ ψ) (hg : ∀ s, (g s : ℝ) = ψ s) (t : I) :
    (mfderiv (𝓡∂ 1) sqModel (fun s => (f s, g s)) t).range =
      Submodule.span ℝ {(deriv φ t • unit (f t), deriv ψ t • unit (g t))} := by
  have h : mfderiv (𝓡∂ 1) sqModel (fun s => (f s, g s)) t = (dmap f t).prod (dmap g t) :=
    mfderiv_prodMk ((contMDiff_of_eq hφ hf).mdifferentiable (by simp) t)
      ((contMDiff_of_eq hψ hg).mdifferentiable (by simp) t)
  have h' := range_eq_span (unit_ne_zero t) ((dmap f t).prod (dmap g t))
  rw [ContinuousLinearMap.prod_apply, dmap_unit hφ hf, dmap_unit hψ hg] at h'
  exact h ▸ h'

/-- Two velocities that are not proportional span different lines. -/
theorem disjoint_span {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) {a b c d : ℝ} (h : a * d - b * c ≠ 0) :
    Disjoint (Submodule.span ℝ {(a • v, b • w)}) (Submodule.span ℝ {(c • v, d • w)}) := by
  refine Submodule.disjoint_span_singleton.2 fun h1 => ?_
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
  have h2 : r * a = c := smul_left_injective ℝ hv ((mul_smul r a v).trans (congrArg Prod.fst hr))
  have h3 : r * b = d := smul_left_injective ℝ hw ((mul_smul r b w).trans (congrArg Prod.snd hr))
  rw [← h2, ← h3] at h
  exact absurd (by ring) h

/-- The abscissa of the point `t` of an arc: `0` on a vertical arc, `t / 2` on a slanted one. -/
def slant (c : Bool) (t : ℝ) : ℝ := cond c (t / 2) 0

/-- The ordinate of the point `t` of an arc. -/
def rise (m : ℕ) (t : ℝ) : ℝ := (2 * t - 1) ^ (2 * m + 1)

theorem contDiff_slant (c : Bool) : ContDiff ℝ ∞ (slant c) := by
  cases c
  · exact contDiff_const
  · exact contDiff_id.div_const 2

theorem contDiff_rise (m : ℕ) : ContDiff ℝ ∞ (rise m) := by
  unfold rise
  fun_prop

theorem slant_mem (c : Bool) (t : I) : 0 ≤ slant c t ∧ slant c t ≤ 1 / 2 := by
  have := t.2.1
  have := t.2.2
  cases c <;> simp only [slant, cond_false, cond_true] <;> constructor <;> linarith

theorem strictMono_rise (m : ℕ) : StrictMono (rise m) := fun s t h =>
  (Odd.strictMono_pow ⟨m, rfl⟩) (by linarith : 2 * s - 1 < 2 * t - 1)

theorem rise_zero (m : ℕ) : rise m 0 = -1 := by
  simp [rise, Odd.neg_one_pow ⟨m, rfl⟩]

theorem rise_one (m : ℕ) : rise m 1 = 1 := by
  norm_num [rise]

theorem rise_mem (m : ℕ) (t : I) : rise m t ∈ Icc (-1 : ℝ) 1 :=
  ⟨(rise_zero m).symm.trans_le ((strictMono_rise m).monotone t.2.1),
    ((strictMono_rise m).monotone t.2.2).trans_eq (rise_one m)⟩

/-- The thickened arc `k` of a fan of `n` arcs. -/
def arc {n : ℕ} (c : Fin n → Bool) (m : ℕ) (k : Fin n) : C(I × I × I, Sq × Icc (-1 : ℝ) 1) where
  toFun x := ((⟨slant (c k) x.2.1 + (x.2.2 - 1 / 2) / 2, by
    have := slant_mem (c k) x.2.1
    have := x.2.2.2
    constructor <;> linarith [this.1, this.2]⟩, ⟨rise m x.2.1, rise_mem m x.2.1⟩),
    ⟨TorusCurves.height k x.1, Ioo_subset_Icc_self (TorusCurves.height_mem k x.1)⟩)
  continuous_toFun := by
    have h1 := (contDiff_slant (c k)).continuous
    have h2 := (contDiff_rise m).continuous
    unfold TorusCurves.height
    fun_prop

theorem arc_injective {n : ℕ} (c : Fin n → Bool) (m : ℕ) :
    Function.Injective fun p : Fin n × (I × I × I) => arc c m p.1 p.2 := by
  rintro ⟨k, s, t, u⟩ ⟨k', s', t', u'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨rfl, rfl⟩ := TorusCurves.height_inj (congrArg Subtype.val h2)
  obtain ⟨h3, h4⟩ := Prod.mk.inj h1
  obtain rfl : t = t' := Subtype.ext ((strictMono_rise m).injective (congrArg Subtype.val h4))
  have h5 : slant (c k) t + ((u : ℝ) - 1 / 2) / 2 = slant (c k) t + (u' - 1 / 2) / 2 :=
    congrArg Subtype.val h3
  obtain rfl : u = u' := Subtype.ext (by linarith)
  rfl

theorem mem_range_side {p : Sq} {e : Bool} (h : (p.2 : ℝ) = cond e 1 (-1)) :
    p ∈ range (side e) :=
  ⟨⟨(p.1 + 1) / 2, by linarith [p.1.2.1], by linarith [p.1.2.2]⟩,
    Prod.ext (Subtype.ext (show 2 * (((p.1 : ℝ) + 1) / 2) - 1 = p.1 by ring)) (Subtype.ext h.symm)⟩

theorem arc_end {n : ℕ} (c : Fin n → Bool) (m : ℕ) (k : Fin n) (e : Bool) (s u : I) :
    ((arc c m k (s, cond e 1 0, u)).1.2 : ℝ) = cond e 1 (-1) := by
  cases e
  · exact rise_zero m
  · exact rise_one m

theorem eq_of_arc_end_mem {n : ℕ} {c : Fin n → Bool} {m : ℕ} {k : Fin n} {e b : Bool} {s u : I}
    (h : (arc c m k (s, cond e 1 0, u)).1 ∈ range (side b)) : b = e := by
  obtain ⟨t, ht⟩ := h
  have h2 : cond b (1 : ℝ) (-1) = cond e 1 (-1) :=
    (congrArg (fun q : Sq => (q.2 : ℝ)) ht).trans (arc_end c m k e s u)
  cases b <;> cases e <;> first | rfl | (exfalso; norm_num at h2)

/-- The fan over `n` arcs, each above the one before. -/
def tangle {n : ℕ} (c : Fin n → Bool) (m : ℕ) : square.Tangle where
  link := FramedLink.empty _
  κ := Fin n
  arc := arc c m
  injective := arc_injective c m
  disjoint k := Empty.elim k
  link_mem k := Empty.elim k
  arc_mem k y h0 h1 := by
    rw [ModelWithCorners.interior_prod, mem_prod, ModelWithCorners.interior_prod, mem_prod,
      mem_interior_Icc_iff, mem_interior_Icc_iff, mem_interior_Icc_iff]
    have h2 := slant_mem (c k) y.2.1
    have h3 := y.2.2.2
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, TorusCurves.height_mem k y.1⟩
    · change (-1 : ℝ) < slant (c k) y.2.1 + (y.2.2 - 1 / 2) / 2
      linarith [h3.1]
    · change slant (c k) y.2.1 + ((y.2.2 : ℝ) - 1 / 2) / 2 < 1
      linarith [h3.2]
    · exact (rise_zero m).symm.trans_lt (strictMono_rise m h0)
    · exact (strictMono_rise m h1).trans_eq (rise_one m)
  end_mem k e s := ⟨⟨e, mem_range_side (arc_end c m k e s _)⟩,
    abs_lt.2 (TorusCurves.height_mem k s)⟩
  end_vertical _ _ _ := rfl
  end_up k e := fun s t h => TorusCurves.strictMono_height k h
  heights_ne a e a' e' b hne h h' s s' hs := by
    obtain ⟨ha, -⟩ := TorusCurves.height_inj (congrArg Subtype.val hs)
    exact hne (Prod.ext ha ((eq_of_arc_end_mem h).symm.trans (eq_of_arc_end_mem h')))

/-- The coordinates of the point `t` of the core of the arc `k`. -/
theorem arc_core {n : ℕ} (c : Fin n → Bool) (m : ℕ) (k : Fin n) (t : I) :
    ((arc c m k (mid, t, mid)).1.1 : ℝ) = slant (c k) t ∧
      ((arc c m k (mid, t, mid)).1.2 : ℝ) = rise m t := by
  refine ⟨?_, rfl⟩
  change slant (c k) t + (1 / 2 - 1 / 2) / 2 = slant (c k) t
  ring

theorem contMDiff_arc {n : ℕ} (c : Fin n → Bool) (m : ℕ) (k : Fin n) :
    ContMDiff (𝓡∂ 1) sqModel ∞ fun t => (arc c m k (mid, t, mid)).1 :=
  (contMDiff_of_eq (contDiff_slant (c k)) fun t => (arc_core c m k t).1).prodMk
    (contMDiff_of_eq (contDiff_rise m) fun t => (arc_core c m k t).2)

theorem deriv_slant (c : Bool) (t : ℝ) : deriv (slant c) t = cond c (1 / 2) 0 := by
  cases c
  · exact deriv_const _ _
  · exact ((hasDerivAt_id t).div_const 2).deriv

theorem deriv_rise (m : ℕ) (t : ℝ) :
    deriv (rise m) t = 2 * (2 * m + 1) * (2 * t - 1) ^ (2 * m) := by
  have h := (((hasDerivAt_id t).const_mul 2).sub_const 1).pow (2 * m + 1)
  refine h.deriv.trans ?_
  simp only [id, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- The tangent line of the arc `k` at its point `t`. -/
theorem range_arc {n : ℕ} (c : Fin n → Bool) (m : ℕ) (k : Fin n) (t : I) :
    (mfderiv (𝓡∂ 1) sqModel (fun t => (arc c m k (mid, t, mid)).1) t).range =
      Submodule.span ℝ {((cond (c k) (1 / 2) 0 : ℝ) • unit (arc c m k (mid, t, mid)).1.1,
        (2 * (2 * m + 1) * (2 * t - 1) ^ (2 * m) : ℝ) • unit (arc c m k (mid, t, mid)).1.2)} := by
  rw [← deriv_slant, ← deriv_rise]
  exact range_mfderiv (contDiff_slant (c k)) (fun t => (arc_core c m k t).1) (contDiff_rise m)
    (fun t => (arc_core c m k t).2) t

/-- Points of the arcs with the same shadow have the same parameter. -/
theorem eq_of_arc_eq {n : ℕ} {c : Fin n → Bool} {m : ℕ} {k k' : Fin n} {t t' : I}
    (h : (arc c m k (mid, t, mid)).1 = (arc c m k' (mid, t', mid)).1) : t = t' :=
  Subtype.ext ((strictMono_rise m).injective (congrArg (fun p : Sq => (p.2 : ℝ)) h))

/-- A vertical and a slanted segment meet transversally. -/
theorem disjoint_range_arc {n : ℕ} {c : Fin n → Bool} {k k' : Fin n} {t : I}
    (h : (arc c 0 k (mid, t, mid)).1 = (arc c 0 k' (mid, t, mid)).1) (hk : c k ≠ c k') :
    Disjoint (mfderiv (𝓡∂ 1) sqModel (fun t => (arc c 0 k (mid, t, mid)).1) t).range
      (mfderiv (𝓡∂ 1) sqModel (fun t => (arc c 0 k' (mid, t, mid)).1) t).range := by
  have h1 := range_arc c 0 k t
  have h2 := range_arc c 0 k' t
  rw [← h] at h2
  have h3 := disjoint_span (unit_ne_zero (arc c 0 k (mid, t, mid)).1.1)
    (unit_ne_zero (arc c 0 k (mid, t, mid)).1.2) (a := cond (c k) (1 / 2) 0)
    (b := 2 * (2 * (0 : ℕ) + 1) * (2 * t - 1) ^ (2 * 0)) (c := cond (c k') (1 / 2) 0)
    (d := 2 * (2 * (0 : ℕ) + 1) * (2 * t - 1) ^ (2 * 0)) (by
      revert hk
      cases c k <;> cases c k' <;> norm_num)
  exact (Disjoint.mono h1.le h2.le h3 :)

end ComplementaryLemmas.SquareFan

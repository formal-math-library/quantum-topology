import Canon.Braid.Homological.PairConfig
import Canon.Topology.CoveringSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Covering.Quotient

/-!
# The covering space of the Lawrence–Krammer representation

Let `C` be the configuration space of unordered pairs of distinct points of the closed unit disc
away from a finite set `P` of marked points.  Two functions without zeros live on `C`: the
product of the differences of both points with all marked points, and the square of the
difference of the two points.  Along a loop of `C` the winding number of the first function
about the origin counts how often the two points wind around the marked points, and that of the
second is twice the number of times they wind around each other.  The covering space defined
here is the space of points of `C` together with a logarithm of each of the two functions, with
the map to `C` that forgets the logarithms; a loop of `C` lifts to a loop of it exactly when both
winding numbers vanish.

## Main definitions

* `Braid.PairConfig.punctureProd`, `Braid.PairConfig.sepSq`: the two functions.
* `Braid.LKCover P`: the covering space of `C`, a `CoveringSpace`; its covering projection is
  `Braid.LKCover.proj`.
* `Braid.LKCover.deck P`: the action of the group `ℤ × ℤ` by covering transformations.
* `Braid.LKCover.base P`: the base point, above the base point of `C`.
-/

namespace Braid

namespace PairConfig

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The function `{x, y} ↦ ∏_{p ∈ P} (x - p) (y - p)` on the configuration space. -/
noncomputable def punctureProd : PairConfig P → ℂ :=
  Quotient.lift
    (fun w : orderedConfig P => ∏ p ∈ P, (((w.1.1 : ℂ) - (p : ℂ)) * ((w.1.2 : ℂ) - (p : ℂ))))
    (by
      rintro a b (hab | hab)
      · simp only [hab]
      · simp only [hab, Prod.fst_swap, Prod.snd_swap, mul_comm])

/-- The function `{x, y} ↦ (x - y) ^ 2` on the configuration space. -/
noncomputable def sepSq : PairConfig P → ℂ :=
  Quotient.lift (fun w : orderedConfig P => ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ (2:ℕ))
    (by
      rintro a b (hab | hab)
      · simp only [hab]
      · simp only [hab, Prod.fst_swap, Prod.snd_swap]
        ring)

/-- The product over the marked points does not vanish: neither point of a pair is marked. -/
theorem punctureProd_ne_zero (c : PairConfig P) : punctureProd P c ≠ 0 := by
  induction c using Quotient.inductionOn with
  | _ w =>
    show (∏ p ∈ P, (((w.1.1 : ℂ) - (p : ℂ)) * ((w.1.2 : ℂ) - (p : ℂ)))) ≠ 0
    refine Finset.prod_ne_zero_iff.2 fun p hp => mul_ne_zero ?_ ?_
    · exact sub_ne_zero.2 fun h => w.2.1 ⟨p, hp, h.symm⟩
    · exact sub_ne_zero.2 fun h => w.2.2.1 ⟨p, hp, h.symm⟩

/-- The squared difference does not vanish: the two points of a pair are distinct. -/
theorem sepSq_ne_zero (c : PairConfig P) : sepSq P c ≠ 0 := by
  induction c using Quotient.inductionOn with
  | _ w =>
    show ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2 ≠ 0
    exact pow_ne_zero 2 (sub_ne_zero.2 fun h => w.2.2.2 (Subtype.ext h))

/-- The product over the marked points is a continuous function on the configuration space. -/
theorem continuous_punctureProd : Continuous (punctureProd P) := by
  unfold punctureProd
  refine Continuous.quotient_lift ?_ _
  refine continuous_finsetProd _ fun p _ => ?_
  fun_prop

/-- The squared difference is a continuous function on the configuration space. -/
theorem continuous_sepSq : Continuous (sepSq P) := by
  unfold sepSq
  refine Continuous.quotient_lift ?_ _
  fun_prop

end PairConfig

namespace LKCover

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The total space of the covering space `LKCover P`: the triples `(c, u, v)`, with `c = {x, y}`
a point of the configuration space and `u`, `v` complex numbers, such that
`exp u = ∏_{p ∈ P} (x - p) (y - p)` and `exp v = (x - y) ^ 2`. -/
def Carrier : Type :=
  {w : PairConfig P × ℂ × ℂ //
    Complex.exp w.2.1 = PairConfig.punctureProd P w.1 ∧ Complex.exp w.2.2 = PairConfig.sepSq P w.1}

noncomputable instance Carrier.instTopologicalSpace : TopologicalSpace (Carrier P) :=
  instTopologicalSpaceSubtype

/-- The covering projection, which forgets the two logarithms. -/
def proj (x : Carrier P) : PairConfig P :=
  x.1.1

/-- The translation of the two logarithms by the multiples `2 π i a` and `2 π i b` of `2 π i`. -/
noncomputable def deckFun (g : ℤ × ℤ) (x : Carrier P) : Carrier P :=
  ⟨(x.1.1, x.1.2.1 + (g.1 : ℂ) * ((2:ℂ) * Real.pi * Complex.I),
      x.1.2.2 + (g.2 : ℂ) * ((2:ℂ) * Real.pi * Complex.I)),
    by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; exact x.2.1,
    by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; exact x.2.2⟩

/-- The translations of the logarithms are continuous. -/
theorem continuous_deckFun (g : ℤ × ℤ) : Continuous (deckFun P g) := by
  unfold deckFun
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun x : Carrier P => x.1 := continuous_subtype_val
  exact (continuous_fst.comp h).prodMk
    ((((continuous_fst.comp (continuous_snd.comp h)).add continuous_const)).prodMk
      ((continuous_snd.comp (continuous_snd.comp h)).add continuous_const))

/-- Translating by a sum is translating twice. -/
theorem deckFun_add (g g' : ℤ × ℤ) (x : Carrier P) :
    deckFun P (g + g') x = deckFun P g (deckFun P g' x) := by
  apply Subtype.ext
  simp only [deckFun, Prod.fst_add, Prod.snd_add]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> push_cast <;> ring

/-- Translating by zero moves no point. -/
theorem deckFun_zero (x : Carrier P) : deckFun P 0 x = x := by
  apply Subtype.ext
  simp [deckFun]

/-- The projection is continuous. -/
theorem continuous_proj : Continuous (proj P) :=
  continuous_fst.comp continuous_subtype_val

/-- The projection is onto: both functions have logarithms at every configuration. -/
theorem proj_surjective : Function.Surjective (proj P) := fun c =>
  ⟨⟨(c, Complex.log (PairConfig.punctureProd P c), Complex.log (PairConfig.sepSq P c)),
    Complex.exp_log (PairConfig.punctureProd_ne_zero P c),
    Complex.exp_log (PairConfig.sepSq_ne_zero P c)⟩, rfl⟩

/-- Two points of the total space above the same configuration differ by a translation of the
logarithms. -/
theorem exists_deckFun_eq (x y : Carrier P) (h : proj P x = proj P y) :
    ∃ g, deckFun P g x = y := by
  have h1 : Complex.exp y.1.2.1 = Complex.exp x.1.2.1 := by
    rw [y.2.1, x.2.1]
    exact congrArg (PairConfig.punctureProd P) h.symm
  have h2 : Complex.exp y.1.2.2 = Complex.exp x.1.2.2 := by
    rw [y.2.2, x.2.2]
    exact congrArg (PairConfig.sepSq P) h.symm
  obtain ⟨a, ha⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  obtain ⟨b, hb⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  refine ⟨(a, b), ?_⟩
  apply Subtype.ext
  exact Prod.ext h (Prod.ext ha.symm hb.symm)

/-- Through every point of the total space there is a section of the projection that is
continuous at the configuration below the point: the two logarithms are continued by the
principal branch of the logarithm of the quotients. -/
theorem exists_section (x : Carrier P) :
    ∃ s : PairConfig P → Carrier P,
      (∀ c, proj P (s c) = c) ∧ s (proj P x) = x ∧ ContinuousAt s (proj P x) := by
  have h0 := PairConfig.punctureProd_ne_zero P x.1.1
  have h0' := PairConfig.sepSq_ne_zero P x.1.1
  refine ⟨fun c =>
    ⟨(c, x.1.2.1 + Complex.log (PairConfig.punctureProd P c / PairConfig.punctureProd P x.1.1),
      x.1.2.2 + Complex.log (PairConfig.sepSq P c / PairConfig.sepSq P x.1.1)), ?_, ?_⟩,
    fun c => rfl, ?_, ?_⟩
  · have h1 := PairConfig.punctureProd_ne_zero P c
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero h1 h0), x.2.1]
    field_simp
  · have h1 := PairConfig.sepSq_ne_zero P c
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero h1 h0'), x.2.2]
    field_simp
  · apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show x.1.2.1 + Complex.log
        (PairConfig.punctureProd P x.1.1 / PairConfig.punctureProd P x.1.1) = x.1.2.1
      rw [div_self h0, Complex.log_one, add_zero]
    · show x.1.2.2 + Complex.log (PairConfig.sepSq P x.1.1 / PairConfig.sepSq P x.1.1) = x.1.2.2
      rw [div_self h0', Complex.log_one, add_zero]
  · have h1 : ContinuousAt
        (fun c => PairConfig.punctureProd P c / PairConfig.punctureProd P x.1.1) (proj P x) :=
      ((PairConfig.continuous_punctureProd P).div_const _).continuousAt
    have h2 : ContinuousAt (fun c => PairConfig.sepSq P c / PairConfig.sepSq P x.1.1)
        (proj P x) :=
      ((PairConfig.continuous_sepSq P).div_const _).continuousAt
    have e1 : PairConfig.punctureProd P (proj P x) / PairConfig.punctureProd P x.1.1 = 1 :=
      div_self h0
    have e2 : PairConfig.sepSq P (proj P x) / PairConfig.sepSq P x.1.1 = 1 := div_self h0'
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine continuousAt_id.prodMk ((continuousAt_const.add ?_).prodMk (continuousAt_const.add ?_))
    · exact h1.clog (by rw [e1]; exact Complex.one_mem_slitPlane)
    · exact h2.clog (by rw [e2]; exact Complex.one_mem_slitPlane)

/-- The projection is an open map. -/
theorem isOpenMap_proj : IsOpenMap (proj P) := by
  rw [isOpenMap_iff_nhds_le]
  intro x
  obtain ⟨s, hs, hsx, hcont⟩ := exists_section P x
  rw [ContinuousAt, hsx] at hcont
  calc nhds (proj P x) = Filter.map (proj P ∘ s) (nhds (proj P x)) := by
        have : proj P ∘ s = id := funext hs
        rw [this, Filter.map_id]
    _ = Filter.map (proj P) (Filter.map s (nhds (proj P x))) := Filter.map_map.symm
    _ ≤ Filter.map (proj P) (nhds x) := Filter.map_mono hcont

/-- A translation of the logarithms that moves a point by less than `π` in both logarithms is
trivial. -/
theorem eq_zero_of_norm_lt (a : ℤ) (w w' : ℂ) (h1 : ‖w - w'‖ < Real.pi)
    (h2 : ‖w + (a : ℂ) * ((2:ℂ) * Real.pi * Complex.I) - w'‖ < Real.pi) : a = 0 := by
  have h3 : ‖(a : ℂ) * ((2:ℂ) * Real.pi * Complex.I)‖ < 2 * Real.pi := by
    have : (a : ℂ) * ((2:ℂ) * Real.pi * Complex.I) =
        (w + (a : ℂ) * ((2:ℂ) * Real.pi * Complex.I) - w') - (w - w') := by ring
    rw [this]
    calc _ ≤ ‖w + (a : ℂ) * ((2:ℂ) * Real.pi * Complex.I) - w'‖ + ‖w - w'‖ := norm_sub_le _ _
      _ < 2 * Real.pi := by linarith
  have h4 : ‖(a : ℂ) * ((2:ℂ) * Real.pi * Complex.I)‖ = |(a : ℝ)| * (2 * Real.pi) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one]
    norm_num
  rw [h4] at h3
  have h5 : |(a : ℝ)| < 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0:ℝ) ≤ 2 * Real.pi)
    linarith
  have h6 : |a| < 1 := by exact_mod_cast h5
  exact Int.abs_lt_one_iff.1 h6

/-- The projection is a covering map: it is the quotient map of the total space by the free and
properly discontinuous action of `ℤ × ℤ` by translation of the logarithms. -/
theorem isCoveringMap_proj : IsCoveringMap (proj P) := by
  let act : MulAction (Multiplicative (ℤ × ℤ)) (Carrier P) :=
    { smul := fun g x => deckFun P (Multiplicative.toAdd g) x
      one_smul := fun x => deckFun_zero P x
      mul_smul := fun g g' x => deckFun_add P _ _ x }
  have hq : IsQuotientCoveringMap (proj P) (Multiplicative (ℤ × ℤ)) := by
    refine
      { toIsQuotientMap :=
          (isOpenMap_proj P).isQuotientMap (continuous_proj P) (proj_surjective P)
        continuous_const_smul := fun g => continuous_deckFun P _
        apply_eq_iff_mem_orbit := ?_
        disjoint := ?_ }
    · intro e₁ e₂
      constructor
      · intro h
        obtain ⟨g, hg⟩ := exists_deckFun_eq P e₂ e₁ h.symm
        exact ⟨Multiplicative.ofAdd g, hg⟩
      · rintro ⟨g, rfl⟩
        rfl
    · intro e
      have hu : Continuous fun y : Carrier P => y.1.2.1 :=
        continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
      have hv : Continuous fun y : Carrier P => y.1.2.2 :=
        continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
      refine ⟨{y | ‖y.1.2.1 - e.1.2.1‖ < Real.pi ∧ ‖y.1.2.2 - e.1.2.2‖ < Real.pi}, ?_, ?_⟩
      · refine IsOpen.mem_nhds ?_ ⟨by simpa using Real.pi_pos, by simpa using Real.pi_pos⟩
        exact (isOpen_lt (hu.sub continuous_const).norm continuous_const).inter
          (isOpen_lt (hv.sub continuous_const).norm continuous_const)
      · rintro g ⟨z, ⟨y, hy, rfl⟩, hz⟩
        have ha := eq_zero_of_norm_lt (Multiplicative.toAdd g).1 y.1.2.1 e.1.2.1 hy.1 hz.1
        have hb := eq_zero_of_norm_lt (Multiplicative.toAdd g).2 y.1.2.2 e.1.2.2 hy.2 hz.2
        exact Multiplicative.toAdd.injective (Prod.ext ha hb)
  exact hq.isCoveringMap

end LKCover

/-- The covering space of the configuration space `C = PairConfig P` on which the
Lawrence–Krammer representation is built.  Its total space is the space of triples `(c, u, v)`,
with `c = {x, y}` a point of `C` and `u`, `v` complex numbers, such that
`exp u = ∏_{p ∈ P} (x - p) (y - p)` and `exp v = (x - y) ^ 2`, a subspace of `C × ℂ × ℂ`; its
covering projection sends `(c, u, v)` to `c`.  When `P` is not empty the total space is
connected, and this is the covering space of `C` that belongs to the kernel of the map `φ` of the
source.  When `P` is empty, a case that the source does not consider, the product is the constant
`1` and the total space is the disjoint union of countably many copies of the covering space of
`C` in which only the second logarithm is kept.

See more: bigelow-braid-groups-linear p.2
Convention: for P = ∅, outside the source (n ≥ 1), the same pull-back is taken and is not connected; else this is the cover with fundamental group ker φ, as the pull-back of exp × exp along {x,y} ↦ (∏ (x-p)(y-p), (x-y)^2) with its projection to C: a, b of φ are the winding numbers of these two functions. -/
@[reducible]
noncomputable def LKCover (P : Finset (Metric.ball (0 : ℂ) 1)) : CoveringSpace (PairConfig P) where
  Total := LKCover.Carrier P
  proj := LKCover.proj P
  isCoveringMap := LKCover.isCoveringMap_proj P

namespace LKCover

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The covering transformations of `LKCover P`: the element `(a, b)` of `ℤ × ℤ`, written
multiplicatively, sends `(c, u, v)` to `(c, u + 2 π i a, v + 2 π i b)`.  The generators `(1, 0)`
and `(0, 1)` are the covering transformations called `q` and `t`.

See more: bigelow-braid-groups-linear p.2
Convention: `q` adds `2 π i` to the logarithm of ∏ (x-p)(y-p) and `t` adds `2 π i` to the logarithm of (x-y)^2, so the lift of a loop with exponents (a, b) ends at the translate by q^a t^b of its start. -/
noncomputable def deck : Multiplicative (ℤ × ℤ) →* (LKCover P ≃ₜ LKCover P) where
  toFun g :=
    { toFun := deckFun P (Multiplicative.toAdd g)
      invFun := deckFun P (-(Multiplicative.toAdd g))
      left_inv := fun x => by rw [← deckFun_add, neg_add_cancel, deckFun_zero]
      right_inv := fun x => by rw [← deckFun_add, add_neg_cancel, deckFun_zero]
      continuous_toFun := continuous_deckFun P _
      continuous_invFun := continuous_deckFun P _ }
  map_one' := by
    ext x
    exact deckFun_zero P x
  map_mul' g g' := by
    ext x
    exact deckFun_add P _ _ x

/-- The base point of the covering space: above the base point of the configuration space, with
the principal values of the two logarithms.

See more: bigelow-braid-groups-linear p.2
Convention: any point above the base point of the configuration space would do; the principal branch of the logarithm picks one. -/
noncomputable def base : LKCover P :=
  ⟨(PairConfig.base P, Complex.log (PairConfig.punctureProd P (PairConfig.base P)),
      Complex.log (PairConfig.sepSq P (PairConfig.base P))),
    Complex.exp_log (PairConfig.punctureProd_ne_zero P _),
    Complex.exp_log (PairConfig.sepSq_ne_zero P _)⟩

end LKCover

end Braid

/-
The closure of the convergent span of a dilated topological basis.
-/
import Canon.Lemmas.Hadic.ExpSeries
import Canon.Lemmas.Hadic.TensorBasis

/-!
# Closures of dilated topological bases

Let `K` be a field, `V` a module over `K⟦X⟧` with a topological basis `e`, and `a` a `0`-convergent
family of nonzero power series.  The elements of the closure, in the `h`-adic topology of `V`, of
the convergent span of the family `aᵢ eᵢ` are the sums `∑ cᵢ aᵢ eᵢ` for arbitrary coefficients `c`
in `K⟦X⟧`; each has exactly one expression of this kind, and the topology of the closure is the
product topology of the coefficients.

## Main results

* `Checks.HadicFormalBasis.exists_linearEquiv_closure`: the description of the closure.
* `Checks.HadicFormalBasis.closure_ne`: the convergent span is not closed when the basis is
  infinite.
-/

open PowerSeries Hadic

namespace Checks.HadicFormalBasis

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K⟦X⟧ V] {ι : Type*}
  {e : ι → V} {a : ι → K⟦X⟧}

/-- A nonzero power series is associated to a power of `X`. -/
theorem exists_units_mul_eq {a : K⟦X⟧} (ha : a ≠ 0) :
    ∃ (u : K⟦X⟧ˣ) (m : ℕ), a = (u : K⟦X⟧) * X ^ m := by
  obtain ⟨u, hu⟩ := isUnit_divided_by_X_pow_order ha
  exact ⟨u, a.order.toNat, by rw [hu, mul_comm, X_pow_order_mul_divXPowOrder]⟩

/-- A power series that is a multiple of `a ≠ 0` modulo every power of `X` is a multiple of `a`. -/
theorem exists_eq_mul_of_forall {a x : K⟦X⟧} (ha : a ≠ 0)
    (h : ∀ n : ℕ, ∃ d y : K⟦X⟧, x = d * a + X ^ n * y) : ∃ d, x = d * a := by
  obtain ⟨u, m, rfl⟩ := exists_units_mul_eq ha
  obtain ⟨d, y, hx⟩ := h m
  exact ⟨d + y * (↑u⁻¹ : K⟦X⟧), by
    rw [hx, add_mul, mul_assoc y, Units.inv_mul_cancel_left, mul_comm y]⟩

/-- The series `∑ cᵢ aᵢ eᵢ` converges for every choice of the coefficients `c`. -/
theorem hasSum_tsum (he : IsTopologicalBasis K e) (ha : IsZeroConvergent K a) (c : ι → K⟦X⟧) :
    HasSum K (fun i => c i • a i • e i) (tsum K fun i => c i • a i • e i) :=
  have := he.isAdicComplete
  ((ha.smul_right K e).smul_left K c).hasSum_tsum K

/-- The sum `∑ cᵢ aᵢ eᵢ`, as a function of the coefficients `c`. -/
noncomputable def sumMap (he : IsTopologicalBasis K e) (ha : IsZeroConvergent K a) :
    (ι → K⟦X⟧) →ₗ[K⟦X⟧] V where
  toFun c := tsum K fun i => c i • a i • e i
  map_add' c d := by
    have := he.isAdicComplete
    refine tsum_eq_of_hasSum K ?_
    simpa only [Pi.add_def, add_smul] using (hasSum_tsum he ha c).add K (hasSum_tsum he ha d)
  map_smul' r c := by
    have := he.isAdicComplete
    refine tsum_eq_of_hasSum K ?_
    simpa only [Pi.smul_def, smul_assoc, RingHom.id_apply] using
      (hasSum_tsum he ha c).smul K r

/-- The coordinates of `∑ cᵢ aᵢ eᵢ` in the basis `e`. -/
theorem coord_sumMap (he : IsTopologicalBasis K e) (ha : IsZeroConvergent K a) (c : ι → K⟦X⟧)
    (i : ι) : he.coord (sumMap he ha c) i = c i * a i := by
  have h : HasSum K (fun i => c i • a i • e i) (sumMap he ha c) := hasSum_tsum he ha c
  simp only [← smul_assoc] at h
  exact congrFun (he.coord_eq (ha.smul_left K c) h) i

/-- The coefficients `c` of `∑ cᵢ aᵢ eᵢ` are determined by the sum when no `aᵢ` is zero. -/
theorem sumMap_injective (he : IsTopologicalBasis K e) (ha : IsZeroConvergent K a)
    (h0 : ∀ i, a i ≠ 0) : Function.Injective (sumMap he ha) := fun c d h => funext fun i =>
  mul_right_cancel₀ (h0 i) (by rw [← coord_sumMap he ha, h, coord_sumMap])

/-- The sums `∑ cᵢ aᵢ eᵢ` form the closure of the convergent span of the family `aᵢ eᵢ`. -/
theorem range_sumMap (he : IsTopologicalBasis K e) (ha : IsZeroConvergent K a)
    (h0 : ∀ i, a i ≠ 0) :
    LinearMap.range (sumMap he ha) = closure K (convergentSpan K fun i => a i • e i) := by
  classical
  have := he.isAdicComplete
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨c, rfl⟩ n
    obtain ⟨F, hF⟩ := hasSum_tsum he ha c n
    refine ⟨∑ i ∈ F, c i • a i • e i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      ⟨Pi.single i 1, isZeroConvergent_of_eq_zero K {i} fun j hj =>
        Pi.single_eq_of_ne (by simpa using hj) _, ?_⟩, hF F subset_rfl⟩
    have h := hasSum_of_eq_zero K (x := fun j => (Pi.single i 1 : ι → K⟦X⟧) j • a j • e j) {i}
      fun j hj => by rw [Pi.single_eq_of_ne (by simpa using hj), zero_smul]
    simpa using h
  · have hd : ∀ i, ∃ d, he.coord x i = d * a i := fun i =>
      exists_eq_mul_of_forall (h0 i) fun n => by
        obtain ⟨w, ⟨d, hd, hw⟩, y, hy⟩ := hx n
        simp only [← smul_assoc] at hw
        refine ⟨d i, he.coord y i, ?_⟩
        have hc : he.coord w i = d i * a i := congrFun (he.coord_eq (ha.smul_left K d) hw) i
        rw [← hc, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul, ← Pi.add_apply, ← map_add, ← hy,
          add_sub_cancel]
    choose c hc using hd
    refine ⟨c, he.coord_injective (funext fun i => ?_)⟩
    rw [coord_sumMap, hc]

/-- The coefficients `c` carry the topology of the sums `∑ cᵢ aᵢ eᵢ` in `V`: the product topology of
the `h`-adic topologies of the factors `K⟦X⟧`. -/
theorem isInducing_sumMap (he : IsTopologicalBasis K e) (ha : IsZeroConvergent K a)
    (h0 : ∀ i, a i ≠ 0) :
    @Topology.IsInducing (ι → K⟦X⟧) V
      (@Pi.topologicalSpace ι (fun _ => K⟦X⟧) fun _ => adicTopology K K⟦X⟧) (adicTopology K V)
      (sumMap he ha) := by
  let _ := adicTopology K K⟦X⟧
  let _ := adicTopology K V
  refine Topology.isInducing_iff_nhds.2 fun c => ?_
  rw [nhds_pi]
  refine (Filter.hasBasis_pi fun i => hasBasis_nhds_adicTopology K K⟦X⟧ (c i)).ext
    ((hasBasis_nhds_adicTopology K V (sumMap he ha c)).comap _) ?_ ?_
  · rintro ⟨I, k⟩ ⟨hI, -⟩
    choose u m hu using fun i => exists_units_mul_eq (h0 i)
    refine ⟨hI.toFinset.sup fun i => k i + m i, trivial, fun d hd i hi => ?_⟩
    have hle : k i + m i ≤ hI.toFinset.sup fun i => k i + m i :=
      Finset.le_sup (f := fun i => k i + m i) (hI.mem_toFinset.2 hi)
    obtain ⟨r, hr⟩ := (he.exists_eq_X_pow_smul_iff.1 (exists_eq_smul_of_le K hle hd)) i
    rw [← map_sub, coord_sumMap, hu, Pi.sub_apply] at hr
    refine ⟨(↑(u i)⁻¹ : K⟦X⟧) * r, ?_⟩
    have h : (d i - c i) * (u i : K⟦X⟧) = X ^ k i * r :=
      mul_right_cancel₀ (pow_ne_zero (m i) X_ne_zero) (by
        rw [mul_assoc, hr, pow_add, smul_eq_mul, mul_right_comm])
    rw [smul_eq_mul, mul_left_comm, ← h, mul_comm, Units.mul_inv_cancel_right]
  · rintro n -
    obtain ⟨F, hF⟩ := (isZeroConvergent_iff K).1 ha n
    refine ⟨⟨F, fun _ => n⟩, ⟨F.finite_toSet, fun _ _ => trivial⟩, fun d hd => ?_⟩
    refine he.exists_eq_X_pow_smul_iff.2 fun i => ?_
    rw [← map_sub, coord_sumMap, Pi.sub_apply]
    by_cases hi : i ∈ F
    · obtain ⟨r, hr⟩ := hd i hi
      exact ⟨r * a i, by rw [hr, smul_mul_assoc]⟩
    · obtain ⟨r, hr⟩ := hF i hi
      exact ⟨(d i - c i) * r, by rw [hr, mul_smul_comm]⟩

/-- The closure of the convergent span of the family `aᵢ eᵢ` is the module of all families of power
series, the family `c` standing for the sum `∑ cᵢ aᵢ eᵢ`; the topology that `V` induces on it is the
product topology. -/
theorem exists_linearEquiv_closure (he : IsTopologicalBasis K e) (ha : IsZeroConvergent K a)
    (h0 : ∀ i, a i ≠ 0) :
    ∃ f : (ι → K⟦X⟧) ≃ₗ[K⟦X⟧] closure K (convergentSpan K fun i => a i • e i),
      (∀ c, HasSum K (fun i => c i • a i • e i) (f c : V)) ∧
        @Topology.IsInducing (ι → K⟦X⟧) V
          (@Pi.topologicalSpace ι (fun _ => K⟦X⟧) fun _ => adicTopology K K⟦X⟧) (adicTopology K V)
          fun c => f c :=
  ⟨(LinearEquiv.ofInjective _ (sumMap_injective he ha h0)).trans
    (LinearEquiv.ofEq _ _ (range_sumMap he ha h0)), hasSum_tsum he ha, isInducing_sumMap he ha h0⟩

/-- The convergent span of the family `aᵢ eᵢ` is not closed when the basis is infinite. -/
theorem closure_ne [Infinite ι] (he : IsTopologicalBasis K e) (ha : IsZeroConvergent K a)
    (h0 : ∀ i, a i ≠ 0) :
    closure K (convergentSpan K fun i => a i • e i) ≠ convergentSpan K fun i => a i • e i := by
  intro h
  have := he.isAdicComplete
  have h1 : sumMap he ha 1 ∈ convergentSpan K fun i => a i • e i :=
    h ▸ range_sumMap he ha h0 ▸ LinearMap.mem_range_self (sumMap he ha) 1
  obtain ⟨c, hc, hs⟩ := h1
  have hc1 : c = 1 := sumMap_injective he ha h0 ((hasSum_tsum he ha c).unique K hs)
  refine Set.infinite_univ (α := ι) ((hc 1).subset fun i _ => ?_)
  rintro ⟨y, hy⟩
  rw [hc1, Pi.one_apply, pow_one] at hy
  simpa using congrArg constantCoeff hy

end Checks.HadicFormalBasis

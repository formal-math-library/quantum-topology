/-
How often the ends of two holomorphic curves at one orbit meet after a push.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.EndWinding
import Canon.Lemmas.EmbeddedContact.Adjunction.FramedTube
import Canon.Lemmas.EmbeddedContact.Adjunction.PushedEnds
import Canon.Lemmas.EmbeddedContact.Adjunction.Translates
import Canon.Lemmas.EmbeddedContact.Adjunction.VerticalEnds
import Canon.Lemmas.EmbeddedContact.Ends.StrandProducts

/-!
# Intersections of pushed ends

The ends of two holomorphic curves at one orbit meet, after a small translation and a push, as often
as the winding numbers of the ends say.

## Main results

* `EmbeddedContact.HasEndWinding.eventually_hasEndNumber`: curves that are not cylinders.
* `EmbeddedContact.HasEndWinding.hasEndNumber`: a curve and a cylinder over the orbit.
-/

open Filter Manifold3 Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The strands of an end turn together as often as the end. -/
theorem Ends.HasWinding.prod_strand {h : ℝ × ℝ → ℂ} {a : ℕ} (ha : 0 < a) {x : ℝ} {k : ℤ}
    (hw : HasWinding (fun τ => h (x / a, τ)) 1 k) :
    HasWinding (fun τ => ∏ i : Fin a, strand h a i (x, τ)) 1 k := by
  obtain ⟨h0, φ, hφ, h1, h2⟩ := hw
  refine ⟨fun t => Finset.prod_ne_zero_iff.2 fun i _ => h0 _,
    fun t => ∑ i : Fin a, φ ((t + i) / a), by fun_prop, fun t => ?_, ?_⟩
  · rw [norm_prod]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => h1 _
  · have h3 := Finset.sum_range_sub (fun i : ℕ => φ (i / a)) a
    rw [div_self (Nat.cast_ne_zero.2 ha.ne'), Nat.cast_zero, zero_div, h2] at h3
    rw [← h3, ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring_nf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M} {p : u.Domain} {p' : v.Domain}
  {γ : ℝ → M} {T : ℝ} {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {σ : ℤˣ}
  {a a' : ℕ} {h h' : ℝ × ℝ → ℂ} {C : Set M} {w w' : ℤ}

section Pairs

variable [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (hΨ : IsFramedTube α J ψ γ T Ψ K) (hcu : u.IsCurve α J)
  (hcv : v.IsCurve α J)
include hα hn hJ hΨ hcu hcv

/-- **Ends of curves at one orbit** meet after small translations and a push as often as the slower
one turns. -/
theorem IsGraphEnd.eventually_hasEndNumber (hu : IsGraphEnd T Ψ K u p σ a h)
    (hv : IsGraphEnd T Ψ K v p' σ a' h') {n n' : ℤ}
    (hwn : ∀ᶠ x in atTop, Ends.HasWinding (fun τ => h (x, τ)) 1 n)
    (hwn' : ∀ᶠ x in atTop, Ends.HasWinding (fun τ => h' (x, τ)) 1 n') :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), HasEndNumber α ψ u (v.shift c) p p' (-max (a' * n) (a * n')) := by
  obtain ⟨Φ, h0, hΦ, hk⟩ := hΨ.exists_flow hα hn σ
  have hT := hΨ.isReebOrbit.1.ne'
  have hσ : ((σ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast σ.ne_zero
  obtain ⟨ha, -, s₀, t₀, w, hw, hh, -⟩ := id hu
  obtain ⟨ha', -, s₀', t₀', w', hw', hh', -⟩ := id hv
  rw [← Ends.pulledBack_pulledBack] at hw hw'
  have h1 := Ends.eventually_hasWinding_prod (Ends.isTubeStructure_pulledBack
    hΨ.isTube.isTubeStructure σ.ne_zero) h0 hΦ hk ha ha' hw hw' hh hh' hwn hwn'
  have h2 : Tendsto (fun c : ℝ => (σ : ℤ) * c / T) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun c hc =>
        div_ne_zero (mul_ne_zero hσ hc) hT⟩
  filter_upwards [h2.eventually h1] with c hc
  refine hasEndNumber hα hn hJ hΨ hcu (hcv.shift c) hu (hv.shift hT c) (hc.mono fun x hx => ?_)
  have h3 (k : ℕ) (τ : ℝ) :
      Ends.strand (fun y => h' (y.1 - (σ : ℤ) * c / (a' * T), y.2)) a' k (x, τ) =
        Ends.strand h' a' k (x - (σ : ℤ) * c / T, τ) := by
    have : (a' : ℝ) ≠ 0 := by positivity
    simp only [Ends.strand]
    congr 2
    field_simp
  simpa only [h3] using hx

/-- The end of a curve and the cylinder over the orbit. -/
theorem IsGraphEnd.hasEndNumber_of_eq_zero (hu : IsGraphEnd T Ψ K u p σ a h)
    (hv : IsGraphEnd T Ψ K v p' σ 1 h') (h0 : h' =ᶠ[comap Prod.fst atTop] 0) {n : ℤ}
    (hwn : ∀ᶠ x in atTop, Ends.HasWinding (fun τ => h (x, τ)) 1 n) :
    HasEndNumber α ψ u v p p' (-n) := by
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 hu.pos
  refine hasEndNumber hα hn hJ hΨ hcu hcv hu hv ?_
  filter_upwards [(tendsto_id.atTop_div_const ha).eventually hwn, eventually_comap.1 h0]
    with x hx hx'
  have h1 (τ : ℝ) : Ends.strand h' 1 0 (x, τ) = 0 := hx' _ (by simp)
  simpa [h1] using Ends.HasWinding.prod_strand hu.pos hx

/-- The cylinder over an orbit and the end of a curve. -/
theorem IsGraphEnd.hasEndNumber_of_eq_zero_left (hu : IsGraphEnd T Ψ K u p σ 1 h)
    (hv : IsGraphEnd T Ψ K v p' σ a' h') (h0 : h =ᶠ[comap Prod.fst atTop] 0) {n : ℤ}
    (hwn : ∀ᶠ x in atTop, Ends.HasWinding (fun τ => h' (x, τ)) 1 n) :
    HasEndNumber α ψ u v p p' (-n) := by
  have ha : (0 : ℝ) < a' := Nat.cast_pos.2 hv.pos
  refine hasEndNumber hα hn hJ hΨ hcu hcv hu hv ?_
  filter_upwards [(tendsto_id.atTop_div_const ha).eventually hwn, eventually_comap.1 h0]
    with x hx hx'
  have h1 (τ : ℝ) : Ends.strand h 1 0 (x, τ) = 0 := hx' _ (by simp)
  have h2 := (Ends.HasWinding.prod_strand hv.pos hx).const_mul (c := (-1) ^ a') (by simp)
  simpa [h1, Finset.prod_neg] using h2

end Pairs

variable [T2Space M] (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J)
  (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
  (hψα : ∀ x, α x (fun _ => ψ x) = 0)
include hα hn hJ hψ hψα

/-- The winding number of an end is that of its graph. -/
theorem HasEndWinding.eventually_hasWinding (hw : HasEndWinding α J ψ u p w)
    (hΨ : IsFramedTube α J ψ γ T Ψ K) (hh : IsGraphEnd T Ψ K u p σ a h) :
    ∀ᶠ x in atTop, Ends.HasWinding (fun τ => h (x, τ)) 1 w := by
  obtain ⟨w', hw', h1⟩ := hh.exists_hasEndWinding hα hn hJ hψ hψα hΨ
    (hh.not_eventuallyEq_zero hα hn hJ hψ hψα hΨ hw)
  rwa [neg_injective (HasOrder.unique hw hw')]

variable (hC : IsFrameOn α ψ C) (hu : u.IsCurve α J) (hv : v.IsCurve α J)
include hC hu hv

omit hv in
/-- The ends of a curve that is no cylinder have winding numbers. -/
theorem exists_hasEndWinding [CompactSpace M] (hu' : ¬ IsOrbitCylinder α u)
    (hp : u.IsEnd α p σ C a) : ∃ w, HasEndWinding α J ψ u p w := by
  obtain ⟨-, γ, T, -, hγ, rfl, -⟩ := id hp
  obtain ⟨Ψ, K, hΨ⟩ := exists_isFramedTube hα hJ hψ hψα hγ fun t => (hC _ (mem_range_self t)).2
  obtain ⟨h, hh⟩ := hu.exists_isGraphEnd hα hn hJ hΨ hp
  exact (hh.exists_hasEndWinding hα hn hJ hψ hψα hΨ
    fun h0 => hu' (hh.isOrbitCylinder hα hJ hu hp hΨ h0)).imp fun w hw => hw.1

/-- **The ends of two curves at one orbit** after small translations. -/
theorem HasEndWinding.eventually_hasEndNumber (hp : u.IsEnd α p σ C a) (hp' : v.IsEnd α p' σ C a')
    (hw : HasEndWinding α J ψ u p w) (hw' : HasEndWinding α J ψ v p' w') :
    ∀ᶠ c in 𝓝[≠] (0 : ℝ), HasEndNumber α ψ u (v.shift c) p p' (-max (a' * w) (a * w')) := by
  obtain ⟨-, γ, T, -, hγ, rfl, -⟩ := id hp
  obtain ⟨Ψ, K, hΨ⟩ := exists_isFramedTube hα hJ hψ hψα hγ fun t => (hC _ (mem_range_self t)).2
  obtain ⟨h, hh⟩ := hu.exists_isGraphEnd hα hn hJ hΨ hp
  obtain ⟨h', hh'⟩ := hv.exists_isGraphEnd hα hn hJ hΨ hp'
  exact IsGraphEnd.eventually_hasEndNumber hα hn hJ hΨ hu hv hh hh'
    (hw.eventually_hasWinding hα hn hJ hψ hψα hΨ hh)
    (hw'.eventually_hasWinding hα hn hJ hψ hψα hΨ hh')

/-- The end of a curve and a cylinder over the orbit. -/
theorem HasEndWinding.hasEndNumber (hv' : v.image = univ ×ˢ C) (hp : u.IsEnd α p σ C a)
    (hp' : v.IsEnd α p' σ C 1) (hw : HasEndWinding α J ψ u p w) :
    HasEndNumber α ψ u v p p' (-w) ∧ HasEndNumber α ψ v u p' p (-w) := by
  obtain ⟨-, γ, T, -, hγ, rfl, -⟩ := id hp
  obtain ⟨Ψ, K, hΨ⟩ := exists_isFramedTube hα hJ hψ hψα hγ fun t => (hC _ (mem_range_self t)).2
  obtain ⟨h, hh⟩ := hu.exists_isGraphEnd hα hn hJ hΨ hp
  obtain ⟨h', hh'⟩ := hv.exists_isGraphEnd hα hn hJ hΨ hp'
  have := hv.2.1
  have h1 := hh'.eventually_eq_zero hΨ (by
    filter_upwards [nhdsNE_le_cofinite p' v.punctures.finite_toSet.compl_mem_cofinite] with z hz
    exact (hv' ▸ mem_image_of_mem v.map hz : v.map z ∈ univ ×ˢ range γ).2)
  have h2 := hw.eventually_hasWinding hα hn hJ hψ hψα hΨ hh
  exact ⟨IsGraphEnd.hasEndNumber_of_eq_zero hα hn hJ hΨ hu hv hh hh' h1 h2,
    IsGraphEnd.hasEndNumber_of_eq_zero_left hα hn hJ hΨ hv hu hh' hh h1 h2⟩

end EmbeddedContact

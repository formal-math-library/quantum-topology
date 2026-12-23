/-
Classes of Whitney disks with a prescribed domain.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CLS.NoJumpConstant
import Canon.Lemmas.FloerAnalysis.CLS.PathPotential
import Canon.Lemmas.FloerAnalysis.CLS.PunctureTransfer
import Canon.Lemmas.FloerAnalysis.CLS.SphereClass

/-!
# Classes of Whitney disks with a prescribed domain

On a connected closed surface let a function be constant near the points off two crossing
families of curves and jump across the curves by the passages of boundary angles from `x` to `y`
and back.  For two or more entries it is the domain of a class of Whitney disks from `x` to `y`.
Away from a point `o` off the curves the boundary paths are invisible to the additive invariants
of paths, so they bound a disk that misses the divisor of `o`; its domain has the same jumps,
and classes with constant domains from `y` to itself correct the value at `o`.

## Main results

* `FloerAnalysis.exists_isDomain_sub`: a class with the domain `f - f o`.
* `FloerAnalysis.exists_isDomain_const`: classes with every constant domain.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Real

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A point off the curves lies on none of them. -/
theorem ne_of_mem_offCurves {a b : Fin d → Circle → S} {o : S}
    (ho : o ∈ offCurves (range ∘ a) (range ∘ b)) :
    (∀ k z, a k z ≠ o) ∧ ∀ k z, b k z ≠ o :=
  ⟨fun k z e => (notMem_of_mem_offCurves ho).1 k ⟨z, e⟩,
    fun k z e => (notMem_of_mem_offCurves ho).2 k ⟨z, e⟩⟩

variable [Nonempty S] {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- A function that agrees off the curves with a domain of a class is a domain of it. -/
theorem IsDomain.congr {A B : Fin d → Set S} {φ : WhitneyClass (torus A) (torus B) x y}
    {f g : S → ℤ} (hf : IsDomain A B φ f) (h : EqOn f g (offCurves A B)) : IsDomain A B φ g :=
  fun p hp n => h hp ▸ hf p hp n

variable [ConnectedSpace S]

omit [Nonempty S] in
/-- If additive invariants of paths of the surface without `o` do not see the boundary paths,
these bound a disk of multiplicity zero at `o` with those boundary angles. -/
theorem exists_isWhitneyDisk_of_sum_eq_zero (hd : 2 ≤ d) {o : S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hao : ∀ k z, a k z ≠ o) (hbo : ∀ k z, b k z ≠ o)
    {s t s' t' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y)
    (hs' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y)
    (ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x)
    (h : ∀ (G : Type u) [AddCommGroup G] (Θ : ∀ ⦃p q : puncture o⦄, Path p q → G),
      IsPathInvariant Θ →
      (∑ k, Θ (curvePath (avoid o (a k) (hao k)) ((ha.continuous k).subtype_mk _) (s k) (t k))) +
        ∑ k, Θ (curvePath (avoid o (b k) (hbo k)) ((hb.continuous k).subtype_mk _) (s' k) (t' k))
          = 0) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u ∧
      HasMultiplicity SymmetricProductSpace.mk o u 0 ∧
      IsBoundaryLift a u (-(π / 2)) (π / 2) (fun k τ => s k + (τ / π + 1 / 2) * (t k - s k)) ∧
      IsBoundaryLift b u (π / 2) (3 * π / 2)
        (fun k τ => s' k + (τ / π - 1 / 2) * (t' k - s' k)) := by
  have hmk : ∀ p p' : Fin d → puncture o, SymmetricProductSpace.mk (fun k => (p k : S)) =
      SymmetricProductSpace.mk (fun k => (p' k : S)) →
      SymmetricProductSpace.mk p = SymmetricProductSpace.mk p' := fun p p' e => by
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 e
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2
      ⟨σ, funext fun k => Subtype.ext (congrFun hσ k)⟩
  set P := fun k => curvePath (avoid o (a k) (hao k)) ((ha.continuous k).subtype_mk _) (s k) (t k)
    with hP
  set Q := fun k => (curvePath (avoid o (b k) (hbo k)) ((hb.continuous k).subtype_mk _) (s' k)
    (t' k)).symm with hQ
  obtain ⟨u, hu, hu0, hbd⟩ := exists_isWhitneyDisk_avoiding hd o (a := range ∘ a) (b := range ∘ b)
    P Q (hmk _ _ (hs.trans ht'.symm)) (hmk _ _ (ht.trans hs'.symm)) hs ht
    (fun _ k => ⟨_, rfl⟩) (fun _ k => ⟨_, rfl⟩) fun G _ Θ hadd hinv => by
      have hΘ : IsPathInvariant fun ⦃p q⦄ γ => Θ p q γ :=
        ⟨fun γ δ => hadd _ _ _ γ δ, fun hγ => hinv _ _ _ _ hγ⟩
      have h' := h G _ hΘ
      rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at h'
      exact h'.trans (Finset.sum_congr rfl fun k _ => (hΘ.symm _).symm)
  refine ⟨u, hu, hu0, ⟨fun k => by fun_prop, fun τ hτ => ?_⟩,
    ⟨fun k => by fun_prop, fun τ hτ => ?_⟩⟩
  · have h1 : τ / π + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, div_add_div _ _ Real.pi_ne_zero two_ne_zero, le_div_iff₀ (by positivity),
        div_le_one (by positivity)]
      constructor <;> nlinarith [hτ.1, hτ.2, Real.pi_pos]
    have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 1) : ℂ) := by
      rw [coe_strip_right]
      congr 3
      field_simp
      ring
    rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd ⟨_, h1⟩).1]
    refine congrArg _ (funext fun k => congrArg (a k) (congrArg Circle.exp ?_))
    ring
  · have h1 : 3 / 2 - τ / π ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, sub_nonneg, div_le_iff₀ Real.pi_pos, sub_le_iff_le_add, ← sub_le_iff_le_add',
        le_div_iff₀ Real.pi_pos]
      constructor <;> linarith [hτ.1, hτ.2]
    have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 0) : ℂ) := by
      rw [coe_strip_left]
      congr 3
      field_simp
      ring
    rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd ⟨_, h1⟩).2]
    refine congrArg _ (funext fun k => congrArg (b k) (congrArg Circle.exp ?_))
    simp only [unitInterval.coe_symm_eq]
    ring

variable (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)

omit [ConnectedSpace S] in
include ha hb in
/-- A domain is constant near every point off the curves. -/
theorem IsDomain.eventually_eq {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
    {g : S → ℤ} (hg : IsDomain (range ∘ a) (range ∘ b) φ g) {p : S}
    (hp : p ∈ offCurves (range ∘ a) (range ∘ b)) : ∀ᶠ z in 𝓝 p, g z = g p := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  filter_upwards [((isOpen_offCurves (a := range ∘ a) (b := range ∘ b) ha.isClosed_range
    hb.isClosed_range).connectedComponentIn (x := p)).mem_nhds
      (mem_connectedComponentIn hp)] with z hz
  exact hg.eq_of_mem_connectedComponentIn ha.isClosed_range hb.isClosed_range hp hz

include ha hb hab in
/-- A disk with boundary angles from `s` to `t` and from `s'` to `t'` has, up to its value at one
point, the domain that jumps by their passages. -/
theorem isDomain_of_hasJump {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u) {o : S}
    (ho : o ∈ offCurves (range ∘ a) (range ∘ b)) {n : ℤ}
    (hn : HasMultiplicity SymmetricProductSpace.mk o u n)
    {va vb : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va)
    (hvb : IsBoundaryLift b u (π / 2) (3 * π / 2) vb) {f : S → ℤ} (hfo : f o = n)
    (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (a k) θ (crossCount θ (va k (-(π / 2))) (va k (π / 2))))
    (hjb : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump f (b k) θ (crossCount θ (vb k (π / 2)) (vb k (3 * π / 2)))) :
    IsDomain (range ∘ a) (range ∘ b) (Quot.mk _ ⟨u, hu⟩) f := by
  obtain ⟨g, hg⟩ := exists_isDomain (a := range ∘ a) (b := range ∘ b) (Quot.mk _ ⟨u, hu⟩)
  have hgo : g o = n := ((hg o ho n).1 ⟨u, hu, rfl, hn⟩).symm
  have hw := fun w hwa hwb => hasWindingAt_of_isDomain hu hg (w := w) hwa hwb
  refine hg.congr fun p hp => sub_eq_zero.1 ?_
  refine (eq_of_forall_hasJump_zero (f := g - f) ha hb hab (fun q hq => ?_) (fun k θ h => ?_)
    (fun k θ h => ?_) hp ho).trans (by simp [hgo, hfo])
  · filter_upwards [hf q hq, hg.eventually_eq ha hb hq] with z h1 h2
    simp [h1, h2]
  · simpa using (hasJump_lower ha hb hu hva hw k θ h).sub (hja k θ h)
  · simpa using (hasJump_upper ha hb hu hvb hw k θ h).sub (hjb k θ h)

include ha hb hab in
/-- If additive invariants of paths of the surface without `o` do not see the boundary paths,
a function with their jumps is the domain of a class, after subtraction of its value at `o`. -/
theorem exists_isDomain_sub (hd : 2 ≤ d) {o : S} (ho : o ∈ offCurves (range ∘ a) (range ∘ b))
    {s t s' t' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y)
    (hs' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y)
    (ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x)
    (h : ∀ (G : Type u) [AddCommGroup G] (Θ : ∀ ⦃p q : puncture o⦄, Path p q → G),
      IsPathInvariant Θ →
      (∑ k, Θ (curvePath (avoid o (a k) ((ne_of_mem_offCurves ho).1 k))
          ((ha.continuous k).subtype_mk _) (s k) (t k))) +
        ∑ k, Θ (curvePath (avoid o (b k) ((ne_of_mem_offCurves ho).2 k))
          ((hb.continuous k).subtype_mk _) (s' k) (t' k)) = 0)
    {f : S → ℤ} (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjb : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump f (b k) θ (crossCount θ (s' k) (t' k))) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
      IsDomain (range ∘ a) (range ∘ b) φ fun p => f p - f o := by
  obtain ⟨u, hu, hu0, hva, hvb⟩ :=
    exists_isWhitneyDisk_of_sum_eq_zero hd ha hb _ _ hs ht hs' ht' h
  refine ⟨_, isDomain_of_hasJump ha hb hab hu ho hu0 hva hvb (sub_self _) (fun p hp => ?_)
    (fun k θ h' => ?_) (fun k θ h' => ?_)⟩
  · filter_upwards [hf p hp] with z hz
    rw [hz]
  · have h1 : -(π / 2) / π + 1 / 2 = 0 := by field_simp; ring
    have h2 : π / 2 / π + 1 / 2 = 1 := by field_simp; ring
    rw [h1, h2]
    simpa [Pi.sub_def] using (hja k θ h').sub (hasJump_const (c := a k) (θ := θ) (f o))
  · have h1 : π / 2 / π - 1 / 2 = 0 := by field_simp; ring
    have h2 : 3 * π / 2 / π - 1 / 2 = 1 := by field_simp; ring
    rw [h1, h2]
    simpa [Pi.sub_def] using (hjb k θ h').sub (hasJump_const (c := b k) (θ := θ) (f o))

include ha hb hab in
/-- If a small circle round `o` is invisible to additive invariants of paths of the punctured
surface, every generator has classes to itself with all constant domains. -/
theorem exists_isDomain_const (hd : 2 ≤ d) {o : S} (ho : o ∈ offCurves (range ∘ a) (range ∘ b))
    {ε : ℝ} (hε : 0 < ε) (hball : closedBall (chartAt ℂ o o) ε ⊆ (chartAt ℂ o).target)
    (hloop : ∀ (G : Type u) [AddCommGroup G] (Θ : ∀ ⦃p q : puncture o⦄, Path p q → G),
      IsPathInvariant Θ → Θ (smallLoop o ε hε hball) = 0)
    (hxa : x ∈ torus (range ∘ a)) (hxb : x ∈ torus (range ∘ b)) (n : ℤ) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x,
      IsDomain (range ∘ a) (range ∘ b) φ fun _ => n := by
  obtain ⟨p, hpa, hpx⟩ := hxa
  obtain ⟨q, hqb, hqx⟩ := hxb
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin d → ℝ, ∀ k, a k (Circle.exp (σ k)) = p k :=
    Classical.axiomOfChoice fun k => by
      obtain ⟨z, hz⟩ := hpa k
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact ⟨θ, hz⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ : Fin d → ℝ, ∀ k, b k (Circle.exp (σ k)) = q k :=
    Classical.axiomOfChoice fun k => by
      obtain ⟨z, hz⟩ := hqb k
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact ⟨θ, hz⟩
  have hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) := ⟨⟨p, hpa, hpx⟩, ⟨q, hqb, hqx⟩⟩
  obtain ⟨u, hu, hu_bd, hu1⟩ := exists_isWhitneyDisk_self_one hd hε hball
    (fun G _ Θ hadd hinv => hloop G (fun ⦃p q⦄ γ => Θ p q γ)
      ⟨fun γ δ => hadd _ _ _ γ δ, fun hγ => hinv _ _ _ _ hγ⟩) hx.1 hx.2
    (fun k => ⟨p k, fun e => (notMem_of_mem_offCurves ho).1 k (mem_singleton_iff.1 e ▸ hpa k)⟩) hpx
  have hbd : ∀ τ : ℝ, diskExtension u (Complex.exp (τ * Complex.I)) = x := fun τ => by
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I τ).le)]
    exact hu_bd _ (Complex.norm_exp_ofReal_mul_I τ)
  have h1 : IsDomain (range ∘ a) (range ∘ b) (Quot.mk _ ⟨u, hu⟩) fun _ => 1 := by
    refine isDomain_of_hasJump ha hb hab hu ho hu1 (va := fun k _ => σ k) (vb := fun k _ => σ' k)
      ⟨fun _ => continuousOn_const, fun τ _ => ?_⟩ ⟨fun _ => continuousOn_const, fun τ _ => ?_⟩
      rfl (fun _ _ => Eventually.of_forall fun _ => rfl) (fun k θ _ => ?_) (fun k θ _ => ?_)
    · rw [hbd, funext hσ]; exact hpx
    · rw [hbd, funext hσ']; exact hqx
    · rw [crossCount_self]; exact hasJump_const 1
    · rw [crossCount_self]; exact hasJump_const 1
  obtain ⟨ψ, -, -, hψ, -⟩ := exists_inverse_class ha hb hab hx hx (Quot.mk _ ⟨u, hu⟩)
  induction n using Int.induction_on with
  | zero =>
    exact ⟨_, (isDomain_juxtapose hx hx hx h1 (hψ _ h1)).congr fun _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨φ, hφ⟩ := ih
    exact ⟨_, (isDomain_juxtapose hx hx hx hφ h1).congr fun _ _ => rfl⟩
  | pred m ih =>
    obtain ⟨φ, hφ⟩ := ih
    exact ⟨_, (isDomain_juxtapose hx hx hx hφ (hψ _ h1)).congr fun _ _ => by
      simp [sub_eq_add_neg]⟩

end FloerAnalysis

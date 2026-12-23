/-
Classes with prescribed domains on a sphere with one circle in each family.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.SphereCase

/-!
# Classes on a sphere with one circle in each family

A sphere without a point is simply connected, so with one circle in each family boundary arcs
with common ends bound a disk that misses a given point off the circles.  Hence a function with
the corners of two generators that vanishes at a basepoint is the domain of a class between them,
with no constant to subtract.

## Main results

* `FloerAnalysis.INV.exists_isDomain_sub_sphere`: the class of a function with given jumps.
* `FloerAnalysis.INV.exists_isDomain_of_hasCorners_sphere`: the class of a function with given
  corners that vanishes at a basepoint.
-/

noncomputable section

namespace FloerAnalysis.INV

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily
open scoped Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {c : Fin d → Circle → S}
  {s t : Fin d → ℝ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A disk whose right edge runs linearly in the angles has these angles as boundary lift. -/
theorem isBoundaryLift_right
    (h : ∀ r : unitInterval, u (WhitneyPath.strip (r, 1)) =
      SymmetricProductSpace.mk fun k => c k (Circle.exp (s k + r * (t k - s k)))) :
    IsBoundaryLift c u (-(π / 2)) (π / 2) fun k τ => s k + (τ / π + 1 / 2) * (t k - s k) := by
  refine ⟨fun k => by fun_prop, fun τ hτ => ?_⟩
  have h1 : τ / π + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
    have := (le_div_iff₀ Real.pi_pos).2 (show -(1 / 2) * π ≤ τ by linarith [hτ.1])
    have := (div_le_iff₀ Real.pi_pos).2 (show τ ≤ 1 / 2 * π by linarith [hτ.2])
    constructor <;> linarith
  have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 1) : ℂ) := by
    rw [coe_strip_right]
    congr 3
    field_simp
    ring
  rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, h]

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A disk whose left edge runs linearly in the angles, backwards, has these angles as boundary
lift. -/
theorem isBoundaryLift_left
    (h : ∀ r : unitInterval, u (WhitneyPath.strip (r, 0)) =
      SymmetricProductSpace.mk fun k => c k (Circle.exp (s k + (1 - r) * (t k - s k)))) :
    IsBoundaryLift c u (π / 2) (3 * π / 2) fun k τ => s k + (τ / π - 1 / 2) * (t k - s k) := by
  refine ⟨fun k => by fun_prop, fun τ hτ => ?_⟩
  have h1 : 3 / 2 - τ / π ∈ Icc (0 : ℝ) 1 := by
    have := (le_div_iff₀ Real.pi_pos).2 (show 1 / 2 * π ≤ τ by linarith [hτ.1])
    have := (div_le_iff₀ Real.pi_pos).2 (show τ ≤ 3 / 2 * π by linarith [hτ.2])
    constructor <;> linarith
  have hz : Complex.exp (τ * Complex.I) = (WhitneyPath.strip (⟨_, h1⟩, 0) : ℂ) := by
    rw [coe_strip_left]
    congr 3
    field_simp
    ring
  rw [hz, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, h]
  exact congrArg _ (funext fun k => congrArg (c k) (congrArg Circle.exp (by ring)))

variable {a b : Fin 1 → Circle → S} {x y : SymmetricProductSpace S 1}

/-- With one circle in each family on a sphere, a function that jumps by the passages of boundary
angles is the domain of a class, after subtraction of its value at a point off the circles. -/
theorem exists_isDomain_sub_sphere (hS : Surface.IsOfType S 0 0 0) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {o : S}
    (ho : o ∈ offCurves (range ∘ a) (range ∘ b)) {s t s' t' : Fin 1 → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y)
    (hs' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y)
    (ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x)
    {f : S → ℤ} (hf : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p)
    (hja : ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
      HasJump f (a k) θ (crossCount θ (s k) (t k)))
    (hjb : ∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
      HasJump f (b k) θ (crossCount θ (s' k) (t' k))) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
      IsDomain (range ∘ a) (range ∘ b) φ fun p => f p - f o := by
  have : ConnectedSpace S := hS.connectedSpace
  have := DomainDetermines.simplyConnectedSpace_puncture hS o
  obtain ⟨hao, hbo⟩ := ne_of_mem_offCurves ho
  have hinj : ∀ p p' : Fin 1 → S, SymmetricProductSpace.mk p = SymmetricProductSpace.mk p' →
      p 0 = p' 0 := fun p p' e => by
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 e
    exact congrArg p (Subsingleton.elim _ _)
  set P := curvePath (avoid o (a 0) (hao 0)) ((ha.continuous 0).subtype_mk _) (s 0) (t 0) with hP
  have hst : avoid o (a 0) (hao 0) (Circle.exp (s 0)) =
      avoid o (b 0) (hbo 0) (Circle.exp (t' 0)) := Subtype.ext (hinj _ _ (hs.trans ht'.symm))
  have hts : avoid o (a 0) (hao 0) (Circle.exp (t 0)) =
      avoid o (b 0) (hbo 0) (Circle.exp (s' 0)) := Subtype.ext (hinj _ _ (ht.trans hs'.symm))
  set Q := ((curvePath (avoid o (b 0) (hbo 0)) ((hb.continuous 0).subtype_mk _) (s' 0)
    (t' 0)).symm).cast hst hts with hQ
  let i : C(puncture o, SymmetricProductSpace S 1) :=
    ⟨fun z => SymmetricProductSpace.mk fun _ => (z : S),
      SymmetricProductSpace.mk.continuous.comp
        (continuous_pi fun _ => continuous_subtype_val)⟩
  obtain ⟨H⟩ := (SimplyConnectedSpace.paths_homotopic P Q).symm
  have hconst : ∀ p : Fin 1 → S, (fun _ => p 0) = p :=
    fun p => funext fun k => congrArg p (Subsingleton.elim _ _)
  have hfx : x = i (avoid o (a 0) (hao 0) (Circle.exp (s 0))) :=
    hs.symm.trans (congrArg SymmetricProductSpace.mk
      (hconst fun k => a k (Circle.exp (s k))).symm)
  have hfy : y = i (avoid o (a 0) (hao 0) (Circle.exp (t 0))) :=
    ht.symm.trans (congrArg SymmetricProductSpace.mk
      (hconst fun k => a k (Circle.exp (t k))).symm)
  subst hfx hfy
  obtain ⟨u, hu, hbd, hrange⟩ := exists_isWhitneyDisk_of_homotopic
    (Tα := torus (range ∘ a)) (Tβ := torus (range ∘ b)) (pa := P.map i.continuous)
    (pb := Q.map i.continuous)
    (fun r => ⟨fun _ => (P r : S),
      fun k => ⟨_, congrArg (fun j => a j _) (Subsingleton.elim k 0)⟩, rfl⟩)
    (fun r => ⟨fun _ => (Q r : S),
      fun k => ⟨_, congrArg (fun j => b j _) (Subsingleton.elim k 0)⟩, rfl⟩)
    (H.map i)
  have hu0 : HasMultiplicity SymmetricProductSpace.mk o u 0 := by
    refine ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (Finset.notMem_empty _),
      fun z hz => absurd hz (Finset.notMem_empty _), by simp⟩
    rintro ⟨r, hr, k, hk⟩
    obtain ⟨e, he⟩ := hrange ⟨⟨z, hz⟩, rfl⟩
    rw [diskExtension, dif_pos hz, ← he] at hr
    have hmem : o ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk r) :=
      SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩
    rw [hr, show (H.map i) e = i (H e) from rfl] at hmem
    obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1 hmem
    exact (H e).2 hj
  have hva := isBoundaryLift_right (c := a) (s := s) (t := t) (u := u) fun r =>
    (hbd r).1.trans (congrArg SymmetricProductSpace.mk (funext fun k => by
      obtain rfl := Subsingleton.elim k 0
      exact congrArg (a 0) (congrArg Circle.exp (by ring))))
  have hvb := isBoundaryLift_left (c := b) (s := s') (t := t') (u := u) fun r =>
    (hbd r).2.trans (congrArg SymmetricProductSpace.mk (funext fun k => by
      obtain rfl := Subsingleton.elim k 0
      refine congrArg (b 0) (congrArg Circle.exp ?_)
      simp only [unitInterval.coe_symm_eq]
      ring))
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

/-- **Classes on a sphere.**  With one circle in each family on a sphere a function on the regions
with the corners of two generators that vanishes at a basepoint is the domain of a class. -/
theorem exists_isDomain_of_hasCorners_sphere {D : PointedDiagram} (hd : D.d = 1)
    (hg : D.genus = 0) {x y : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (hy : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) {f : D.Surface → ℤ}
    (hf : ∀ z ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ z,
        f w = f z)
    (hK : DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) f x y)
    {m : Fin D.k} (hm : f (D.w m) = 0) :
    ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f := by
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjb⟩ := DomainBoundary.exists_boundary
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hf hK hx hy
  have hja' := fun k θ h => hja k θ fun hh => (mem_iUnion.1 hh).elim h
  have hjb' := fun k θ h => hjb k θ fun hh => (mem_iUnion.1 hh).elim h
  have hS : Surface.IsOfType D.Surface 0 0 0 := hg ▸ D.isOfType
  have key : ∀ {n : ℕ} {a b : Fin n → Circle → D.Surface}, n = 1 → ∀ (ha : IsCurveFamily a)
      (hb : IsCurveFamily b), Crosses a b → ∀ {x y : SymmetricProductSpace D.Surface n}
      {o : D.Surface}, o ∈ offCurves (range ∘ a) (range ∘ b) → ∀ {s t s' t' : Fin n → ℝ},
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x →
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = y →
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (s' k))) = y →
      SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x →
      (∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, f z = f p) →
      (∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) →
        HasJump f (a k) θ (crossCount θ (s k) (t k))) →
      (∀ k θ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) →
        HasJump f (b k) θ (crossCount θ (s' k) (t' k))) →
      ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
        IsDomain (range ∘ a) (range ∘ b) φ fun p => f p - f o := by
    intro n a b hn ha hb hab x y o ho s t s' t' hs ht hs' ht' hloc hja hjb
    subst hn
    exact exists_isDomain_sub_sphere hS ha hb hab ho hs ht hs' ht' hloc hja hjb
  obtain ⟨φ, hφ⟩ := key hd D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (show D.w m ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) from D.w_notMem m) hs ht hs' ht'
    (fun p hp => DomainBoundary.eventually_eq_of_regions
      (DomainBoundary.isClosed_curves D.isCurveFamily_lower)
      (DomainBoundary.isClosed_curves D.isCurveFamily_upper) hf hp) hja' hjb'
  exact ⟨φ, hφ.congr fun p _ => by simp [hm]⟩

end FloerAnalysis.INV

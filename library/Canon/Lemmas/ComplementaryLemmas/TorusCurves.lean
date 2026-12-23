/-
Closed curves on the torus, at different heights.
-/
import Canon.Skein.Stated.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Closed curves on the torus

A small model for tests of notions on the diagrams of tangles. The surface is the torus `S¹ × S¹`,
with no boundary edges. The curves are the meridian `(θ, 1)`, the longitude `(1, θ)` and the
diagonal `(θ, θ)`. Any two of them meet in the point `(1, 1)` alone, transversally.

## Main definitions

* `ComplementaryLemmas.TorusCurves.torus`: the torus as a marked surface.
* `ComplementaryLemmas.TorusCurves.tangle c up`: the tangle over the curves numbered `c 0, c 1, …`, one
  above the other, with vertical framing.

## Main results

* `ComplementaryLemmas.TorusCurves.contMDiff_curve`: the three curves are smooth.
* `ComplementaryLemmas.TorusCurves.disjoint_range_velocity`: the tangent lines of two different curves meet
  in `0` alone.
-/

open Set unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.TorusCurves

/-- The model of the torus. -/
abbrev torusModel := (𝓡 1).prod (𝓡 1)

/-- The torus, without boundary edges. -/
def torus : ArcMarkedSurface torusModel (Circle × Circle) where
  Edge := Empty
  edge := Empty.elim
  injective p := p.1.elim
  edge_mem a := a.elim
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The meridian, the longitude and the diagonal of the torus. -/
def curve : Fin 3 → Circle → Circle × Circle :=
  ![fun θ => (θ, 1), fun θ => (1, θ), fun θ => (θ, θ)]

/-- A strip along each of the curves: `φ` moves the curve `j` along another one. -/
def strip (j : Fin 3) (θ φ : Circle) : Circle × Circle :=
  curve j θ * curve (![1, 0, 1] j) φ

theorem strip_one (j : Fin 3) (θ : Circle) : strip j θ 1 = curve j θ := by
  fin_cases j <;> simp [strip, curve]

theorem strip_inj {j : Fin 3} {θ φ θ' φ' : Circle} (h : strip j θ φ = strip j θ' φ') :
    θ = θ' ∧ φ = φ' := by
  fin_cases j <;> simp [strip, curve] at h <;> aesop

theorem curve_injective (j : Fin 3) : Function.Injective (curve j) := fun θ θ' h =>
  (strip_inj (φ := 1) (φ' := 1) (by rwa [strip_one, strip_one])).1

theorem contMDiff_curve (j : Fin 3) : ContMDiff (𝓡 1) torusModel ∞ (curve j) := by
  fin_cases j
  · exact contMDiff_id.prodMk contMDiff_const
  · exact contMDiff_const.prodMk contMDiff_id
  · exact contMDiff_id.prodMk contMDiff_id

/-- The height of the point `s` of the band over the curve `k`, when there are `n` curves. -/
def height {n : ℕ} (k : Fin n) (s : ℝ) : ℝ := (2 * (k : ℕ) + 1 / 2 + s) / n - 1

theorem height_mem {n : ℕ} (k : Fin n) (s : I) : height k s ∈ Ioo (-1 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast k.pos
  have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have h0 : (0 : ℝ) < (2 * (k : ℕ) + 1 / 2 + s) / n := by have := s.2.1; positivity
  have h1 : (2 * (k : ℕ) + 1 / 2 + (s : ℝ)) / n < 2 := by
    rw [div_lt_iff₀ hn]
    linarith [s.2.2]
  exact ⟨by unfold height; linarith, by unfold height; linarith⟩

theorem height_inj {n : ℕ} {k k' : Fin n} {s s' : I} (h : height k s = height k' s') :
    k = k' ∧ s = s' := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast k.pos.ne'
  rw [height, height, sub_left_inj, div_left_inj' hn] at h
  have h0 := s.2.1
  have h1 := s.2.2
  have h0' := s'.2.1
  have h1' := s'.2.2
  have hk : k = k' := Fin.ext (by
    have h2 : ((k : ℕ) : ℝ) < (k' : ℕ) + 1 := by linarith
    have h3 : ((k' : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith
    have h2 : (k : ℕ) < k' + 1 := by exact_mod_cast h2
    have h3 : (k' : ℕ) < k + 1 := by exact_mod_cast h3
    omega)
  subst hk
  exact ⟨rfl, Subtype.ext (by linarith)⟩

theorem strictMono_height {n : ℕ} (k : Fin n) : StrictMono (height k) := fun s t h => by
  have hn : (0 : ℝ) < n := by exact_mod_cast k.pos
  unfold height
  gcongr

theorem strictMono_band : StrictMono FramedLink.band := fun s t (h : (s : ℝ) < t) =>
  show (1 + 2 * (s : ℝ)) / 4 < (1 + 2 * t) / 4 by linarith

/-- The parameter of the bands: it runs upwards or downwards. -/
def turn (up : Bool) (s : I) : I := cond up s (σ s)

theorem turn_injective (up : Bool) : Function.Injective (turn up) := by
  cases up
  · exact symm_bijective.injective
  · exact Function.injective_id

theorem continuous_turn (up : Bool) : Continuous (turn up) := by
  cases up
  · exact continuous_symm
  · exact continuous_id

/-- The curves numbered `c 0, …, c (n - 1)`, thickened, each above the one before. Their framing
points upwards or downwards. -/
def link {n : ℕ} (c : Fin n → Fin 3) (up : Bool) :
    FramedLink ((Circle × Circle) × Icc (-1 : ℝ) 1) where
  ι := Fin n
  toFun k := ⟨fun x => (strip (c k) x.1 (Circle.exp (x.2.2 - 1 / 2)),
    ⟨height k (turn up x.2.1), Ioo_subset_Icc_self (height_mem k _)⟩), by
      have h1 := (contMDiff_curve (c k)).continuous
      have h2 := (contMDiff_curve (![1, 0, 1] (c k))).continuous
      have h3 := continuous_turn up
      unfold strip height
      fun_prop⟩
  injective := by
    rintro ⟨k, θ, s, u⟩ ⟨k', θ', s', u'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨rfl, h3⟩ := height_inj (congrArg Subtype.val h2)
    obtain rfl := turn_injective up h3
    obtain ⟨rfl, h4⟩ := strip_inj h1
    have h5 : (u : ℝ) - 1 / 2 = u' - 1 / 2 :=
      Circle.exp_injOn_Icc (a := -1) (b := 1) (by linarith [Real.two_le_pi])
        ⟨by linarith [u.2.1], by linarith [u.2.2]⟩ ⟨by linarith [u'.2.1], by linarith [u'.2.2]⟩ h4
    obtain rfl : u = u' := Subtype.ext (by linarith)
    rfl

/-- The tangle over the curves numbered `c 0, …, c (n - 1)`, each above the one before. Its framing
is vertical and points upwards or downwards. -/
def tangle {n : ℕ} (c : Fin n → Fin 3) (up : Bool) : torus.Tangle where
  link := link c up
  κ := Empty
  arc := Empty.elim
  injective p := p.1.elim
  disjoint _ _ a := a.elim
  link_mem k x := by
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint,
      Icc_isInteriorPoint_interior (height_mem k (turn up x.2.1))⟩
  arc_mem a := a.elim
  end_mem a := a.elim
  end_vertical a := a.elim
  end_up a := a.elim
  heights_ne a := a.elim

theorem coreProjection_tangle {n : ℕ} (c : Fin n → Fin 3) (up : Bool) (k : Fin n) :
    ⇑((tangle c up).link.coreProjection k) = curve (c k) := by
  funext θ
  change strip (c k) θ (Circle.exp (1 / 2 - 1 / 2)) = curve (c k) θ
  rw [sub_self, Circle.exp_zero, strip_one]

/-- The velocity of the curve `j` with respect to its parameter. -/
def velocity : Fin 3 → EuclideanSpace ℝ (Fin 1) →L[ℝ]
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  ![.prod (.id ℝ _) 0, .prod 0 (.id ℝ _), .prod (.id ℝ _) (.id ℝ _)]

theorem mfderiv_curve (j : Fin 3) (θ : Circle) :
    mfderiv (𝓡 1) torusModel (curve j) θ = velocity j := by
  fin_cases j
  · exact (mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const).trans
      (by rw [mfderiv_id, mfderiv_const]; rfl)
  · exact (mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id).trans
      (by rw [mfderiv_id, mfderiv_const]; rfl)
  · exact (mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_id).trans
      (by rw [mfderiv_id]; rfl)

theorem mfderiv_coreProjection {n : ℕ} (c : Fin n → Fin 3) (up : Bool) (k : Fin n) (θ : Circle) :
    mfderiv (𝓡 1) torusModel ((tangle c up).link.coreProjection k) θ = velocity (c k) :=
  coreProjection_tangle c up k ▸ mfderiv_curve (c k) θ

theorem range_velocity_ne_bot (j : Fin 3) : (velocity j).range ≠ ⊥ := by
  intro h
  have h1 := (Submodule.eq_bot_iff _).1 h _ ⟨EuclideanSpace.single 0 1, rfl⟩
  fin_cases j <;> simp [velocity] at h1

theorem disjoint_range_velocity {i j : Fin 3} (h : i ≠ j) :
    Disjoint (velocity i).range (velocity j).range := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, rfl⟩ ⟨y, h'⟩
  fin_cases i <;> fin_cases j <;> simp_all [velocity, Prod.ext_iff]
  · exact h'.1.symm.trans h'.2
  · exact h'.2.symm.trans h'.1

/-- The number of the component on which a point of the core lies. -/
def index {n : ℕ} (c : Fin n → Fin 3) (up : Bool) :
    (tangle c up).κ × I ⊕ (tangle c up).link.ι × Circle → Fin n :=
  Sum.elim (fun x => x.1.elim) fun x => x.1

/-- The shadows of two points of one component of the core are different. -/
theorem eq_of_index_eq {n : ℕ} {c : Fin n → Fin 3} {up : Bool}
    {x y : (tangle c up).κ × I ⊕ (tangle c up).link.ι × Circle}
    (h : ((tangle c up).core x).1 = ((tangle c up).core y).1) (hi : index c up x = index c up y) :
    x = y := by
  obtain x | ⟨k, θ⟩ := x
  · exact x.1.elim
  obtain y | ⟨k', θ'⟩ := y
  · exact y.1.elim
  obtain rfl : k = k' := hi
  have h1 : curve (c k) θ = curve (c k) θ' :=
    (congrFun (coreProjection_tangle c up k) θ).symm.trans
      (h.trans (congrFun (coreProjection_tangle c up k) θ'))
  rw [curve_injective _ h1]

end ComplementaryLemmas.TorusCurves

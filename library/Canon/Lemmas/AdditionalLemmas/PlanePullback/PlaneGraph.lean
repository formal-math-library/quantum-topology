import Canon.Lemmas.AdditionalLemmas.PBordSegal.Collar
import Canon.Lemmas.AdditionalLemmas.Planar.Basic
import Canon.Lemmas.AdditionalLemmas.PlanePullback.Framing
import Canon.Lemmas.AdditionalLemmas.PlanePullback.PlaneMap

/-!
# Pullbacks of structured bordisms along maps of the plane

A structured bordism is pulled back along a smooth family of maps of the plane of two neighbouring
box coordinates.

## Main definitions

* `AdditionalLemmas.IsPlanePull`: the conditions on the map of the plane and on its correction.
* `AdditionalLemmas.planeGraph`: the graph of the pullback.

## Main results

* `AdditionalLemmas.IsPlanePull.exists_eq`: the pullback is a structured bordism.
* `AdditionalLemmas.isPlanePull_const`: the conditions on maps with a constant second coordinate.
-/

open Set Function HigherBord Bundle AdditionalLemmas.PBordSegal
open scoped ContDiff

namespace AdditionalLemmas

variable {n d l l' : ℕ} {k : Fin d → ℕ} {X F : Type} {E : X → Type}

/-- The linear form with the coefficients `N` at the places `p` and `q`. -/
noncomputable def planeForm (p q : Fin d) (N : ℝ → ℝ → ExtSimplex l → ℝ × ℝ) (t : Fin d → ℝ)
    (s : ExtSimplex l) : (Fin d → ℝ) →L[ℝ] ℝ :=
  (N (t p) (t q) s).1 • ContinuousLinearMap.proj p +
    (N (t p) (t q) s).2 • ContinuousLinearMap.proj q

/-- The graph of the pullback of a structured bordism with the graph `S` along a family of maps of
the plane of the coordinates `p` and `q`, corrected along the field `ε`. -/
def planeGraph (p q : Fin d) (ε : (ℕ → ℝ) × (Fin d → ℝ) → (ℕ → ℝ) × (Fin d → ℝ))
    (S : Set (GraphInf F E d 0)) (K : ∀ j, IntSimplex (k j) l) (G : ℝ → ℝ → ExtSimplex l → ℝ)
    (H : ℝ → ExtSimplex l → ℝ) (N : ℝ → ℝ → ExtSimplex l → ℝ × ℝ) : Set (GraphInf F E d l) :=
  {z | z.1.1.2 ∈ boxFamily K ∧ shear (planeMap p q G H) (planeForm p q N) ε z ∈ S}

/-- The pullbacks are natural in the parameters. -/
theorem preimage_planeGraph (p q : Fin d) (ε : (ℕ → ℝ) × (Fin d → ℝ) → (ℕ → ℝ) × (Fin d → ℝ))
    (S : Set (GraphInf F E d 0)) (K : ∀ j, IntSimplex (k j) l) (G : ℝ → ℝ → ExtSimplex l → ℝ)
    (H : ℝ → ExtSimplex l → ℝ) (N : ℝ → ℝ → ExtSimplex l → ℝ × ℝ)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    GraphInf.map f ⁻¹' planeGraph p q ε S K G H N =
      planeGraph p q ε S (fun j => (K j).spatial f) (fun x y s => G x y (ExtSimplex.map f s))
        (fun y s => H y (ExtSimplex.map f s)) fun x y s => N x y (ExtSimplex.map f s) := rfl

/-- A smooth family of maps `(x, y) ↦ (G x y, H y)` of the plane pulls bordisms with the intervals
`A` and `B` back to bordisms with the intervals `I` and `J`: it keeps the rectangles and the cuts,
`G` moves wherever it is not cut, and the derivative is injective after a correction by multiples of
the linear form `N`. -/
structure IsPlanePull {a b a' b' : ℕ} (A : IntSimplex a' 0) (B : IntSimplex b' 0)
    (I : IntSimplex a l) (J : IntSimplex b l) (G : ℝ → ℝ → ExtSimplex l → ℝ)
    (H : ℝ → ExtSimplex l → ℝ) (N : ℝ → ℝ → ExtSimplex l → ℝ × ℝ) : Prop where
  smooth_fst : ∃ g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ,
    ContDiff ℝ ∞ g ∧ ∀ x y s, g (x, y, s.1) = G x y s
  smooth_snd : IsSmoothTrack H
  continuous : Continuous fun z : ℝ × ℝ × ExtSimplex l => N z.1 z.2.1 z.2.2
  box : ∀ s, ∀ z ∈ planarBox I J s, (G z.1 z.2 s, H z.2 s) ∈ planarBox A B pt
  cut : ∀ s, ∀ z ∈ planarBox I J s, z.1 ∈ cuts I s → G z.1 z.2 s ∈ cuts A pt
  move : ∀ s, ∀ z ∈ planarBox I J s, G z.1 z.2 s ∈ cuts A pt ∨ deriv (G · z.2 s) z.1 ≠ 0 ∨
    z.2 ∉ cuts J s ∧ deriv (G z.1 · s) z.2 ≠ 0 ∧ deriv (H · s) z.2 = 0
  injective : ∀ s, ∀ z ∈ planarBox I J s, ∀ u v c : ℝ,
    deriv (G · z.2 s) z.1 * u + deriv (G z.1 · s) z.2 * v +
      ((N z.1 z.2 s).1 * u + (N z.1 z.2 s).2 * v) * c = 0 →
    deriv (H · s) z.2 * v + ((N z.1 z.2 s).1 * u + (N z.1 z.2 s).2 * v) = 0 → u = 0 ∧ v = 0

variable [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- **The pullback of a structured bordism** along a family of maps of the plane is a family of
structured bordisms. -/
theorem IsPlanePull.exists_eq {p q : Fin d} (hpq : (q : ℕ) = p + 1) (hq : k q = 0)
    {f : StableStrSimplex F E n d k 0} {ε : (ℕ → ℝ) × (Fin d → ℝ) → (ℕ → ℝ) × (Fin d → ℝ)}
    (hε : IsField f q ε) {K : ∀ j, IntSimplex (k j) l}
    (hK : ∀ j, j ≠ p → j ≠ q → K j = still (f.1.1 j) l)
    {G : ℝ → ℝ → ExtSimplex l → ℝ} {H : ℝ → ExtSimplex l → ℝ} {N : ℝ → ℝ → ExtSimplex l → ℝ × ℝ}
    (h : IsPlanePull (f.1.1 p) (f.1.1 q) (K p) (K q) G H N) :
    ∃ (r : ℕ) (τ : StrSimplex F E r n d k l), τ.I = K ∧
      τ.graphInf = planeGraph p q ε f.1.2 K G H N := by
  have hne : p ≠ q := fun h => by simp [h] at hpq
  have hbox : ∀ z ∈ boxFamily K, (z.1 p, z.1 q) ∈ planarBox (K p) (K q) z.2 := fun z hz =>
    ⟨hz p, hz q⟩
  have hA : ∀ s, cuts (still (f.1.1 p) l) s = cuts (f.1.1 p) pt := fun s =>
    congrArg (cuts (f.1.1 p)) (Subsingleton.elim _ _)
  refine hε (isBoxMap_planeMap hpq h.smooth_fst h.smooth_snd (fun z hz j => ?_) (fun z hz => ?_)
    (fun z hz j hj hj' => ?_) fun z hz => ?_) ?_ fun z hz u c hc hu => ?_
  · have hz' := h.box _ _ (hbox z hz)
    rw [still_a, still_b]
    by_cases hj : j = q
    · subst hj
      simpa [planeMap] using hz'.2
    · by_cases hj' : j = p
      · subst hj'
        simpa [planeMap, hne] using hz'.1
      · have := hz j
        rw [hK j hj' hj, still_a, still_b] at this
        simpa [planeMap, hj, hj'] using this
  · have hz' := hz q
    rw [show Fin.last (k q) = 0 from Fin.ext (by simp [hq])] at hz'
    exact mem_iUnion.2 ⟨0, hz'.1.le, hz'.2.le⟩
  · by_cases hj'' : j = p
    · subst hj''
      simpa [planeMap, hne, hA] using h.cut _ _ (hbox z hz) hj'
    · rw [hK j hj'' hj] at hj'
      simpa [planeMap, hj, hj''] using hj'
  · simpa only [hA] using h.move _ _ (hbox z hz)
  · have h₁ : Continuous fun z : ((Fin d → ℝ) × ExtSimplex l) × (Fin d → ℝ) =>
        N (z.1.1 p) (z.1.1 q) z.1.2 := h.continuous.comp (f := fun z :
          ((Fin d → ℝ) × ExtSimplex l) × (Fin d → ℝ) => (z.1.1 p, z.1.1 q, z.1.2)) (by fun_prop)
    exact (h₁.fst.mul (by fun_prop : Continuous fun z : _ × (Fin d → ℝ) => z.2 p)).add
      (h₁.snd.mul (by fun_prop : Continuous fun z : _ × (Fin d → ℝ) => z.2 q))
  · obtain ⟨g, hg, hgG⟩ := h.smooth_fst
    obtain ⟨g', hg', hgH⟩ := h.smooth_snd
    rw [fderiv_planeMap (by
      simp only [← hgG]
      exact (hg.comp (f := fun y : ℝ × ℝ => (y.1, y.2, z.2.1)) (by fun_prop)).differentiable
        (by simp) _) (by
      simp only [← hgH]
      exact (hg'.comp (f := fun y : ℝ => (y, z.2.1)) (by fun_prop)).differentiable
        (by simp) _)] at hu
    have hN : planeForm p q N z.1 z.2 u =
      (N (z.1 p) (z.1 q) z.2).1 * u p + (N (z.1 p) (z.1 q) z.2).2 * u q := rfl
    have h₁ := congrFun hu p
    have h₂ := congrFun hu q
    simp only [hN, Pi.add_apply, Pi.smul_apply, update_self, update_of_ne hne, smul_eq_mul, hc,
      mul_one, Pi.zero_apply] at h₁ h₂
    obtain ⟨hp₀, hq₀⟩ := h.injective _ _ (hbox z hz) _ _ _ h₁ h₂
    funext j
    by_cases hj : j = q
    · exact hj ▸ hq₀
    · by_cases hj' : j = p
      · exact hj' ▸ hp₀
      · simpa [hN, hp₀, hq₀, hj, hj'] using congrFun hu j

/-- The conditions on a map of the plane whose second coordinate is constant: the form `N` that
corrects the derivative has to be independent of the derivative of the first coordinate. -/
theorem isPlanePull_const {a b a' b' : ℕ} {A : IntSimplex a' 0} {B : IntSimplex b' 0}
    {I : IntSimplex a l} {J : IntSimplex b l} {G : ℝ → ℝ → ExtSimplex l → ℝ} {c : ℝ}
    {N : ℝ → ℝ → ExtSimplex l → ℝ × ℝ}
    (hG : ∃ g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ∀ x y s, g (x, y, s.1) = G x y s)
    (hN : Continuous fun z : ℝ × ℝ × ExtSimplex l => N z.1 z.2.1 z.2.2)
    (hbox : ∀ s, ∀ z ∈ planarBox I J s, (G z.1 z.2 s, c) ∈ planarBox A B pt)
    (hcut : ∀ s, ∀ z ∈ planarBox I J s, z.1 ∈ cuts I s → G z.1 z.2 s ∈ cuts A pt)
    (hmove : ∀ s, ∀ z ∈ planarBox I J s, G z.1 z.2 s ∈ cuts A pt ∨ deriv (G · z.2 s) z.1 ≠ 0)
    (hdet : ∀ s, ∀ z ∈ planarBox I J s, deriv (G · z.2 s) z.1 * (N z.1 z.2 s).2 -
      deriv (G z.1 · s) z.2 * (N z.1 z.2 s).1 ≠ 0) :
    IsPlanePull A B I J G (fun _ _ => c) N where
  smooth_fst := hG
  smooth_snd := ⟨fun _ => c, contDiff_const, fun _ _ => rfl⟩
  continuous := hN
  box := hbox
  cut := hcut
  move s z hz := (hmove s z hz).imp id .inl
  injective s z hz u v e h₁ h₂ := by
    simp only [deriv_const, zero_mul, zero_add] at h₂
    rw [h₂, zero_mul, add_zero] at h₁
    have h := hdet s z hz
    generalize deriv (G · z.2 s) z.1 = x at *
    generalize deriv (G z.1 · s) z.2 = y at *
    exact ⟨(mul_eq_zero_iff_left h).1 (by linear_combination (N z.1 z.2 s).2 * h₁ - y * h₂),
      (mul_eq_zero_iff_left h).1 (by linear_combination x * h₂ - (N z.1 z.2 s).1 * h₁)⟩

end AdditionalLemmas

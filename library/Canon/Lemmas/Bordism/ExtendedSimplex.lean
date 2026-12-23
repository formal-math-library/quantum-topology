import Canon.Bordism.Higher.ExtendedSimplex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Lemmas on extended simplices

Functoriality of the linear pushforward and of the induced maps of extended simplices, and
closure properties of smooth maps on extended simplices.
-/

open scoped ContDiff

namespace HigherBord

namespace ExtSimplex

variable {l m n : ℕ}

/-- Two points of an extended simplex with the same coordinates are equal. -/
theorem ext {s t : ExtSimplex l} (h : s.1 = t.1) : s = t :=
  Subtype.ext h

/-- The coordinates of a point of the extended simplex sum to one. -/
theorem sum_eq_one (s : ExtSimplex l) : ∑ i, s.1 i = 1 :=
  s.2

/-- The `j`-th coordinate of the pushforward of `x` is the sum of `x` over the fibre of `j`. -/
theorem pushforward_apply (f : Fin (m + 1) → Fin (l + 1)) (x : Fin (m + 1) → ℝ)
    (j : Fin (l + 1)) : pushforward f x j = ∑ i with f i = j, x i := by
  simp [pushforward]

/-- The pushforward along the identity is the identity. -/
theorem pushforward_id (x : Fin (l + 1) → ℝ) :
    pushforward (id : Fin (l + 1) → Fin (l + 1)) x = x := by
  funext j
  rw [pushforward_apply]
  simp [Finset.filter_eq']

/-- The pushforward along a composite is the composite of the pushforwards. -/
theorem pushforward_comp (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (n + 1))
    (x : Fin (m + 1) → ℝ) : pushforward (g ∘ f) x = pushforward g (pushforward f x) := by
  funext j
  simp only [pushforward_apply, Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun i => g (f i) = j)
    (t := Finset.univ.filter fun i' => g i' = j) (g := f) (by intro i hi; simpa using hi)]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  have hy' : g y = j := by simpa using hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨by rw [h]; exact hy', h⟩

/-- The pushforward of a basis vector is the basis vector at the image index. -/
theorem pushforward_single (f : Fin (m + 1) → Fin (l + 1)) (i : Fin (m + 1)) (c : ℝ) :
    pushforward f (Pi.single i c) = Pi.single (f i) c := by
  funext j
  rw [pushforward_apply]
  by_cases h : f i = j
  · subst h
    rw [Pi.single_eq_same, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hi
      simp at hi
  · rw [Pi.single_eq_of_ne (Ne.symm h)]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : f b = j := by simpa using hb
    have : b ≠ i := by
      rintro rfl
      exact h hb'
    simp [this]

/-- The coordinates of the image of a point under `map f`. -/
theorem map_val (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) :
    (map f s).1 = pushforward f s.1 :=
  rfl

/-- The map of extended simplices induced by the identity is the identity. -/
theorem map_id (s : ExtSimplex l) : map (id : Fin (l + 1) → Fin (l + 1)) s = s :=
  ext (pushforward_id s.1)

/-- The map of extended simplices induced by a composite is the composite. -/
theorem map_comp (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (n + 1))
    (s : ExtSimplex m) : map (g ∘ f) s = map g (map f s) :=
  ext (pushforward_comp f g s.1)

/-- The induced map of extended simplices sends vertices to vertices. -/
theorem map_vertex (f : Fin (m + 1) → Fin (l + 1)) (i : Fin (m + 1)) :
    map f (vertex i) = vertex (f i) :=
  ext (pushforward_single f i 1)

/-- The induced maps of extended simplices are continuous. -/
theorem continuous_map (f : Fin (m + 1) → Fin (l + 1)) : Continuous (map f) :=
  Continuous.subtype_mk ((pushforward f).continuous.comp continuous_subtype_val) _

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth map on an extended simplex stays smooth after precomposition with an induced map
of extended simplices. -/
theorem IsSmooth.comp_map {g : ExtSimplex l → F} (hg : IsSmooth g)
    (f : Fin (m + 1) → Fin (l + 1)) : IsSmooth (fun s => g (map f s)) := by
  obtain ⟨G, hG, hGg⟩ := hg
  exact ⟨fun x => G (pushforward f x), hG.comp (pushforward f).contDiff,
    fun s => hGg (map f s)⟩

/-- Constant maps on an extended simplex are smooth. -/
theorem isSmooth_const (c : F) : IsSmooth (fun _ : ExtSimplex l => c) :=
  ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

/-- The coordinate functions of an extended simplex are smooth. -/
theorem isSmooth_coord (i : Fin (l + 1)) : IsSmooth (fun s : ExtSimplex l => s.1 i) :=
  ⟨fun x => x i, contDiff_apply ℝ ℝ i, fun _ => rfl⟩

/-- The sum of two smooth maps on an extended simplex is smooth. -/
theorem IsSmooth.add {g h : ExtSimplex l → F} (hg : IsSmooth g) (hh : IsSmooth h) :
    IsSmooth (fun s => g s + h s) := by
  obtain ⟨G, hG, hGg⟩ := hg
  obtain ⟨H, hH, hHh⟩ := hh
  exact ⟨fun x => G x + H x, hG.add hH, fun s => by simp only [hGg, hHh]⟩

/-- The difference of two smooth maps on an extended simplex is smooth. -/
theorem IsSmooth.sub {g h : ExtSimplex l → F} (hg : IsSmooth g) (hh : IsSmooth h) :
    IsSmooth (fun s => g s - h s) := by
  obtain ⟨G, hG, hGg⟩ := hg
  obtain ⟨H, hH, hHh⟩ := hh
  exact ⟨fun x => G x - H x, hG.sub hH, fun s => by simp only [hGg, hHh]⟩

/-- The product of a smooth function and a smooth map on an extended simplex is smooth. -/
theorem IsSmooth.smul {c : ExtSimplex l → ℝ} {g : ExtSimplex l → F} (hc : IsSmooth c)
    (hg : IsSmooth g) : IsSmooth (fun s => c s • g s) := by
  obtain ⟨C, hC, hCc⟩ := hc
  obtain ⟨G, hG, hGg⟩ := hg
  exact ⟨fun x => C x • G x, hC.smul hG, fun s => by simp only [hCc, hGg]⟩

/-- The product of two smooth functions on an extended simplex is smooth. -/
theorem IsSmooth.mul {c g : ExtSimplex l → ℝ} (hc : IsSmooth c) (hg : IsSmooth g) :
    IsSmooth (fun s => c s * g s) :=
  hc.smul hg

/-- A smooth function of a real variable composed with a smooth function on an extended
simplex is smooth. -/
theorem IsSmooth.comp_contDiff {c : ExtSimplex l → ℝ} (hc : IsSmooth c) {φ : ℝ → F}
    (hφ : ContDiff ℝ ∞ φ) : IsSmooth (fun s => φ (c s)) := by
  obtain ⟨C, hC, hCc⟩ := hc
  exact ⟨fun x => φ (C x), hφ.comp hC, fun s => by simp only [hCc]⟩

/-- A smooth map on an extended simplex is smooth along every smooth curve in the extended
simplex. -/
theorem IsSmooth.comp_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ExtSimplex l → F} (hg : IsSmooth g) {c : E → ExtSimplex l}
    (hc : ContDiff ℝ ∞ fun r => (c r).1) : ContDiff ℝ ∞ fun r => g (c r) := by
  obtain ⟨G, hG, hGg⟩ := hg
  have h : (fun r => g (c r)) = fun r => G (c r).1 := funext fun r => (hGg (c r)).symm
  rw [h]
  exact hG.comp hc

end Smooth

/-- The point `(1 - t, t)` of the extended `1`-simplex: the affine line through the two
vertices, which is the whole extended `1`-simplex. -/
def segment (t : ℝ) : ExtSimplex 1 :=
  ⟨![1 - t, t], by rw [Fin.sum_univ_two]; simp⟩

/-- The coordinates of the point `segment t`. -/
theorem segment_val (t : ℝ) : (segment t).1 = ![1 - t, t] :=
  rfl

/-- Every point of the extended `1`-simplex is on the line through the vertices, with
parameter its last coordinate. -/
theorem segment_coord (s : ExtSimplex 1) : segment (s.1 1) = s := by
  apply ext
  funext i
  have hs := s.2
  rw [Fin.sum_univ_two] at hs
  fin_cases i
  · show 1 - s.1 1 = s.1 0
    linarith
  · rfl

/-- The line through the vertices of the extended `1`-simplex is a smooth curve. -/
theorem contDiff_segment : ContDiff ℝ ∞ fun t : ℝ => (segment t).1 := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

/-- A function on the extended `1`-simplex is smooth exactly when it is a smooth function of
the last coordinate. -/
theorem isSmooth_iff_contDiff_segment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ExtSimplex 1 → F) : IsSmooth g ↔ ContDiff ℝ ∞ fun t : ℝ => g (segment t) := by
  constructor
  · intro hg
    exact hg.comp_curve contDiff_segment
  · intro h
    refine ⟨fun x => g (segment (x 1)), h.comp (contDiff_apply ℝ ℝ (1 : Fin 2)), fun s => ?_⟩
    show g (segment (s.1 1)) = g s
    rw [segment_coord]

/-- The absolute value of the last coordinate is not a smooth function on the extended
`1`-simplex. -/
theorem not_isSmooth_abs : ¬ IsSmooth (fun s : ExtSimplex 1 => |s.1 1|) := by
  rw [isSmooth_iff_contDiff_segment]
  intro h
  have h1 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 :=
    (h.differentiable (by simp)).differentiableAt
  exact not_differentiableAt_abs_zero h1

end ExtSimplex

end HigherBord

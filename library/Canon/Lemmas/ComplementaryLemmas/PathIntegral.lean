import Mathlib.Algebra.Order.Pi
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Analysis.Convex.PathConnected

/-!
# Path integrals

A path integral on a space `X` with values in `V` is a function `I` of paths which is additive
under concatenation and near every point is the difference of the values of a function at the end
and at the start.  Such an integral does not change under homotopies with fixed ends.

## Main results

* `ComplementaryLemmas.IsPathIntegral.eq_of_homotopic`: homotopic paths have the same integral.
* `ComplementaryLemmas.IsPathIntegral.symm`: the integral along a reversed path.

The proof of homotopy invariance is the one of Goursat: a square with a non-zero integral along its
boundary could be halved again and again, while the integral round a small square is zero.
-/

open Set Topology

noncomputable section

namespace ComplementaryLemmas

/-- A function `I` of paths is a path integral: it is additive under concatenation, and near every
point it is the difference of the values of a function `F` at the end and at the start. -/
structure IsPathIntegral {X V : Type*} [TopologicalSpace X] [AddCommGroup V]
    (I : ∀ x y : X, Path x y → V) : Prop where
  trans : ∀ {x y z : X} (γ : Path x y) (δ : Path y z), I x z (γ.trans δ) = I x y γ + I y z δ
  exists_potential : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ F : X → V, ∀ (y z : X) (γ : Path y z), (∀ t, γ t ∈ U) →
    I y z γ = F z - F y

namespace IsPathIntegral

variable {X V : Type*} [TopologicalSpace X] [AddCommGroup V] {I : ∀ x y : X, Path x y → V}

omit [AddCommGroup V] in
/-- The integral depends on the values of the path alone. -/
theorem congr (I : ∀ x y : X, Path x y → V) {a b a' b' : X} (γ : Path a b) (δ : Path a' b')
    (h : ∀ t, γ t = δ t) : I a b γ = I a' b' δ := by
  obtain rfl : a = a' := by simpa using h 0
  obtain rfl : b = b' := by simpa using h 1
  rw [show γ = δ from Path.ext (funext h)]

/-- The integral along a constant path is zero. -/
theorem refl (hI : IsPathIntegral I) (x : X) : I x x (Path.refl x) = 0 := by
  have h := hI.trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact left_eq_add.1 h

/-- The integral along the image of a segment. -/
def edge (I : ∀ x y : X, Path x y → V) (h : C(Fin 2 → ℝ, X)) (a c b d : ℝ) : V :=
  I _ _ ((Path.segment ![a, c] ![b, d]).map h.continuous)

/-- A segment is the concatenation of its halves. -/
theorem edge_eq_add (hI : IsPathIntegral I) (h : C(Fin 2 → ℝ, X)) (a c b d : ℝ) :
    edge I h a c b d = edge I h a c ((a + b) / 2) ((c + d) / 2) +
      edge I h ((a + b) / 2) ((c + d) / 2) b d := by
  rw [edge, edge, edge, ← hI.trans]
  refine congr I _ _ fun t => ?_
  rw [Path.trans_apply]
  split_ifs with ht
  · refine congrArg h (funext fun i => ?_)
    fin_cases i <;> simp [AffineMap.lineMap_apply] <;> ring
  · refine congrArg h (funext fun i => ?_)
    fin_cases i <;> simp [AffineMap.lineMap_apply] <;> ring

/-- The integral round the image of a rectangle. -/
def around (I : ∀ x y : X, Path x y → V) (h : C(Fin 2 → ℝ, X)) (a b c d : ℝ) : V :=
  edge I h a c b c + edge I h b c b d - edge I h a c a d - edge I h a d b d

/-- The integral round a rectangle is the sum of those round its quarters. -/
theorem around_eq_add (hI : IsPathIntegral I) (h : C(Fin 2 → ℝ, X)) (a b c d : ℝ) :
    around I h a b c d =
      around I h a ((a + b) / 2) c ((c + d) / 2) + around I h ((a + b) / 2) b c ((c + d) / 2) +
        around I h a ((a + b) / 2) ((c + d) / 2) d +
          around I h ((a + b) / 2) b ((c + d) / 2) d := by
  have h1 := hI.edge_eq_add h a c b c
  have h2 := hI.edge_eq_add h b c b d
  have h3 := hI.edge_eq_add h a c a d
  have h4 := hI.edge_eq_add h a d b d
  simp only [add_self_div_two] at h1 h2 h3 h4
  simp only [around, h1, h2, h3, h4]
  abel

/-- The integral round the image of a rectangle is zero. -/
theorem around_eq_zero (hI : IsPathIntegral I) (h : C(Fin 2 → ℝ, X))
    (B : BoxIntegral.Box (Fin 2)) :
    around I h (B.lower 0) (B.upper 0) (B.lower 1) (B.upper 1) = 0 := by
  induction B using BoxIntegral.Box.subbox_induction_on' with
  | H_ind B hB h' =>
    rw [hI.around_eq_add]
    have h00 := h' ∅
    have h10 := h' {0}
    have h01 := h' {1}
    have h11 := h' univ
    simp [BoxIntegral.Box.splitCenterBox, Set.piecewise] at h00 h10 h01 h11
    rw [h00, h10, h01, h11]
    simp
  | H_nhds z hz =>
    obtain ⟨U, hU, F, hF⟩ := hI.exists_potential (h z)
    refine ⟨h ⁻¹' U, mem_nhdsWithin_of_mem_nhds (h.continuous.continuousAt hU), ?_⟩
    intro B hB m hzB hBU _
    have key (a c b d : ℝ) (h1 : ![a, c] ∈ BoxIntegral.Box.Icc B)
        (h2 : ![b, d] ∈ BoxIntegral.Box.Icc B) :
        edge I h a c b d = F (h ![b, d]) - F (h ![a, c]) := by
      refine hF _ _ _ fun t => hBU ?_
      exact (convex_Icc _ _).lineMap_mem h1 h2 t.2
    have hlu := B.lower_le_upper
    have hmem (a c : ℝ) (h0 : B.lower 0 ≤ a ∧ a ≤ B.upper 0) (h1 : B.lower 1 ≤ c ∧ c ≤ B.upper 1) :
        ![a, c] ∈ BoxIntegral.Box.Icc B := by
      constructor <;> intro i <;> fin_cases i <;> simp [h0, h1]
    have h00 := hmem _ _ ⟨le_rfl, hlu 0⟩ ⟨le_rfl, hlu 1⟩
    have h10 := hmem _ _ ⟨hlu 0, le_rfl⟩ ⟨le_rfl, hlu 1⟩
    have h01 := hmem _ _ ⟨le_rfl, hlu 0⟩ ⟨hlu 1, le_rfl⟩
    have h11 := hmem _ _ ⟨hlu 0, le_rfl⟩ ⟨hlu 1, le_rfl⟩
    rw [around, key _ _ _ _ h00 h10, key _ _ _ _ h10 h11, key _ _ _ _ h00 h01,
      key _ _ _ _ h01 h11]
    abel

/-- Paths which are homotopic with fixed ends have the same integral. -/
theorem eq_of_homotopic (hI : IsPathIntegral I) {x y : X} {γ δ : Path x y} (h : γ.Homotopic δ) :
    I x y γ = I x y δ := by
  obtain ⟨F⟩ := h
  let f : C(Fin 2 → ℝ, X) :=
    ⟨fun p => F (projIcc 0 1 zero_le_one (p 0), projIcc 0 1 zero_le_one (p 1)), by fun_prop⟩
  let B : BoxIntegral.Box (Fin 2) := ⟨fun _ => 0, fun _ => 1, fun _ => one_pos⟩
  have key := hI.around_eq_zero f B
  have hf (s t : unitInterval) : f ![s, t] = F (s, t) := by
    change F (projIcc (0 : ℝ) 1 zero_le_one s, projIcc (0 : ℝ) 1 zero_le_one t) = F (s, t)
    rw [projIcc_val, projIcc_val]
  have hl (a c b d : ℝ) (t : unitInterval) : (Path.segment ![a, c] ![b, d]).map f.continuous t =
      f ![a + t * (b - a), c + t * (d - c)] := by
    refine congrArg f (funext fun i => ?_)
    fin_cases i <;> simp [AffineMap.lineMap_apply, add_comm]
  have e1 : edge I f 0 0 1 0 = 0 := by
    rw [← hI.refl x]
    refine congr I _ _ fun t => ?_
    rw [hl]
    simpa using hf t 0
  have e2 : edge I f 1 0 1 1 = I x y δ := by
    refine congr I _ _ fun t => ?_
    rw [hl]
    simpa using hf 1 t
  have e3 : edge I f 0 0 0 1 = I x y γ := by
    refine congr I _ _ fun t => ?_
    rw [hl]
    simpa using hf 0 t
  have e4 : edge I f 0 1 1 1 = 0 := by
    rw [← hI.refl y]
    refine congr I _ _ fun t => ?_
    rw [hl]
    simpa using hf t 1
  simp only [around, B, e1, e2, e3, e4, zero_add, sub_zero] at key
  exact (sub_eq_zero.1 key).symm

/-- The integral along a reversed path. -/
theorem symm (hI : IsPathIntegral I) {x y : X} (γ : Path x y) : I y x γ.symm = -I x y γ := by
  have h := hI.eq_of_homotopic (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm γ⟩)
  rw [hI.trans, hI.refl] at h
  exact eq_neg_of_add_eq_zero_right h

end IsPathIntegral

end ComplementaryLemmas

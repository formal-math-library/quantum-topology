/-
Tests for the relative sign of two framings and for the transport of a sign along a family of
maps.
-/
import Canon.InstantonFloer.Framing
import Canon.Lemmas.InstantonFloer.Framing
import Canon.Lemmas.InstantonFloer.RelSignCocycle
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Canon.Lemmas.InstantonFloer.TransportCompose
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Tests for `SingularInstanton.relSign` and `SingularInstanton.TransportSign`

The maps are the multiplications `u ↦ a u` of the line, with three borders: the empty one, the
border `ψ = 1`, `Q = id`, `M = 0`, whose extended map has determinant `-1` for every `a`, and the
border `ψ = 0`, `Q = 0`, `M = c`, whose extended map has determinant `a c`.

* The relative sign is the sign of the quotient of the determinants: `-sign a` for the second
  border and the empty one, `sign c` for the third and the empty one, so that adding an unknown
  with the equation `p = y` keeps the orientation and adding it with `-p = y` reverses it.  It is
  zero when a border is not a framing.  For linear maps it is symmetric, multiplicative and
  takes the values `± 1`; a border with an equation reversed has sign `-1` to the border, and one
  with an unknown `p` and the equation `p = y` added at the end has sign `1`, at every index.
* The real border of a complex border of the complex line has the order `1, i`, real and
  imaginary part.
* Transport: along `a = 2 t - 1`, which crosses zero, the empty border is carried to its
  opposite, and to nothing else; along `a = t + 1` to itself; along a constant family the sign is
  the relative sign; along the family that jumps from `-1` to `1` there is no transport.
* On the plane a crossing with a kernel of dimension two keeps the orientation, and a family of
  bijections keeps it too.
* Along a norm continuous path of Fredholm operators of Banach spaces, with the continuous linear
  forms as tests, two framings of the ends differ by exactly one sign, `1` or `-1`.
* The sign does not depend on the chain: it is the one integer in the relation, `1` or `-1` on
  framings and `0` on other borders.  It multiplies under concatenation,
  is kept by reversal, and changes when an equation of an end framing is reversed.
-/

noncomputable section

namespace SingularInstanton

namespace FramingSanity

/-- The multiplication by `a`. -/
def scale (a : ℝ) : ℝ → ℝ := fun u => a * u

/-- The linear forms on the line. -/
def lineForms : Set (ℝ → ℝ) := {q | ∃ c : ℝ, q = fun u => c * u}

/-- The border without unknowns and equations. -/
def emptyBorder : Border ℝ ℝ := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- The border with one unknown and one equation `u = y`. -/
def graphBorder : Border ℝ ℝ := ⟨1, 1, fun _ => 1, fun u _ => u, 0⟩

/-- The border with one unknown `p` and one equation `c p = y`. -/
def paddedBorder (c : ℝ) : Border ℝ ℝ :=
  ⟨1, 1, fun _ => 0, fun _ _ => 0, Matrix.of fun _ _ => c⟩

/-- The empty border is a framing of an invertible map. -/
theorem isFraming_emptyBorder {a : ℝ} (ha : a ≠ 0) :
    emptyBorder.IsFraming (scale a) Set.univ Set.univ lineForms :=
  ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
    fun _ _ _ => funext fun i => i.elim0, fun f _ y =>
      ⟨(f / a, fun j => j.elim0),
        ⟨trivial, Prod.ext (by
          show a * (f / a) + ∑ j : Fin 0, _ = f
          rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
          field_simp) (funext fun i => i.elim0)⟩,
        fun x hx => Prod.ext (by
          have h : a * x.1 + ∑ j : Fin 0, _ = f := congrArg Prod.fst hx.2
          rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
          rw [← h]
          field_simp) (funext fun j => j.elim0)⟩⟩

/-- What fails: the empty border is no framing of the zero map. -/
theorem not_isFraming_emptyBorder :
    ¬ emptyBorder.IsFraming (scale 0) Set.univ Set.univ lineForms := by
  intro h
  rw [emptyBorder, Border.isFraming_mk_iff] at h
  obtain ⟨x, ⟨-, hx⟩, -⟩ := h.2.2.2.2 1 trivial fun i => i.elim0
  have h1 := congrArg Prod.fst hx
  simp [Border.extend, scale] at h1

/-- The equation extended by the second border has the solution `(y, f - a y)`. -/
theorem extend_graphBorder (a f : ℝ) (y : Fin 1 → ℝ) (x : ℝ × (Fin 1 → ℝ)) :
    Border.extend (scale a) (fun _ : Fin 1 => (1 : ℝ)) (fun u _ => u) 0 x = (f, y) ↔
      x = (y 0, fun _ => f - a * y 0) := by
  constructor
  · intro h
    have h1 : a * x.1 + x.2 0 = f := by
      simpa [Border.extend, scale] using congrArg Prod.fst h
    have h2 : x.1 = y 0 := by
      simpa [Border.extend] using congrFun (congrArg Prod.snd h) 0
    refine Prod.ext h2 (funext fun j => ?_)
    rw [Subsingleton.elim j 0]
    show x.2 0 = f - a * y 0
    rw [← h1, h2]
    ring
  · rintro rfl
    refine Prod.ext (by simp [Border.extend, scale]) (funext fun i => ?_)
    simp [Border.extend, Subsingleton.elim i 0]

/-- The second border is a framing of every multiplication. -/
theorem isFraming_graphBorder (a : ℝ) :
    graphBorder.IsFraming (scale a) Set.univ Set.univ lineForms := by
  rw [graphBorder, Border.isFraming_mk_iff]
  exact ⟨fun _ => trivial, fun _ => ⟨1, funext fun u => (one_mul u).symm⟩, fun _ _ _ _ => rfl,
    fun _ _ _ => rfl, fun f _ y => ⟨(y 0, fun _ => f - a * y 0),
      ⟨trivial, (extend_graphBorder a f y _).2 rfl⟩,
      fun x hx => (extend_graphBorder a f y x).1 hx.2⟩⟩

/-- The third border is a framing when neither `a` nor `c` is zero. -/
theorem isFraming_paddedBorder {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (paddedBorder c).IsFraming (scale a) Set.univ Set.univ lineForms := by
  rw [paddedBorder, Border.isFraming_mk_iff]
  refine ⟨fun _ => trivial, fun _ => ⟨0, funext fun u => (zero_mul u).symm⟩,
    fun _ _ _ _ => funext fun _ => (add_zero (0 : ℝ)).symm,
    fun s _ _ => funext fun _ => (mul_zero s).symm, fun f _ y => ?_⟩
  refine ⟨(f / a, fun _ => y 0 / c), ⟨trivial, Prod.ext ?_ (funext fun i => ?_)⟩,
    fun x hx => Prod.ext ?_ (funext fun j => ?_)⟩
  · simp [Border.extend, scale]
    field_simp
  · simp [Border.extend, Matrix.mulVec, dotProduct, Subsingleton.elim i 0]
    field_simp
  · have h : a * x.1 = f := by
      simpa [Border.extend, scale] using congrArg Prod.fst hx.2
    rw [← h]
    field_simp
  · have h : c * x.2 0 = y 0 := by
      simpa [Border.extend, Matrix.mulVec, dotProduct] using congrFun (congrArg Prod.snd hx.2) 0
    show x.2 j = y 0 / c
    rw [Subsingleton.elim j 0, ← h]
    field_simp

/-- For a map `u ↦ a u` with `a ≠ 0` and the empty border with one unknown and the equation
`p = y` added, the solution for the right-hand side `(f, y)` is `(f / a, y)`. -/
theorem solve_pad_emptyBorder {a : ℝ} (ha : a ≠ 0) (f : ℝ) (y : Fin 1 → ℝ) :
    Border.solve (scale a) Set.univ (emptyBorder.padψ 1) (emptyBorder.padQ 1)
      (emptyBorder.padM 1 1) (f, y) = (f / a, y) := by
  have key : ∀ x : ℝ × (Fin 1 → ℝ), Border.extend (scale a) (emptyBorder.padψ 1)
      (emptyBorder.padQ 1) (emptyBorder.padM 1 1) x = (a * x.1, x.2) := fun x => by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [Border.extend, Border.padψ, emptyBorder, Border.m, scale]
    · simp [Border.extend, Border.padQ, Border.padM, emptyBorder, Border.m, Border.n,
        Matrix.mulVec, dotProduct, Subsingleton.elim i 0]
  refine Border.solve_eq ⟨(f / a, y), ⟨Set.mem_univ _, ?_⟩, fun x hx => ?_⟩ ⟨Set.mem_univ _, ?_⟩
  · rw [key]
    exact Prod.ext (by show a * (f / a) = f; field_simp) rfl
  · have h := (key x).symm.trans hx.2
    refine Prod.ext ?_ (Prod.mk.inj h).2
    rw [← (Prod.mk.inj h).1]
    field_simp
  · rw [key]
    exact Prod.ext (by show a * (f / a) = f; field_simp) rfl

/-- The matrix that compares a border of level one with the empty border brought to that
level. -/
theorem compMatrix_emptyBorder {a : ℝ} (ha : a ≠ 0) (ψ : Fin 1 → ℝ) (Q : ℝ → Fin 1 → ℝ)
    (M : Matrix (Fin 1) (Fin 1) ℝ) (hQ : Q 0 = 0) :
    Border.compMatrix (scale a) Set.univ ψ (emptyBorder.padψ 1) Q (emptyBorder.padQ 1) M
      (emptyBorder.padM 1 1) =
      Matrix.fromBlocks 1 1 (Matrix.of fun _ _ => Q (ψ 0 / a) 0)
        (Matrix.of fun _ _ => M 0 0) := by
  ext l k
  rcases k with j | i <;> rcases l with j' | i' <;>
    simp only [Border.compMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      solve_pad_emptyBorder ha, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  · simp [Subsingleton.elim j' j]
  · simp [Subsingleton.elim i' 0, Subsingleton.elim j 0, Border.padψ, Border.padQ,
      Border.padM, emptyBorder, Border.m, Border.n]
  · simp [Subsingleton.elim j' 0, Subsingleton.elim i 0]
  · simp [Subsingleton.elim i' 0, Subsingleton.elim i 0, Border.padQ, Border.padM, emptyBorder,
      Border.m, Border.n, hQ]

/-- The relative sign of the second border and the empty one is `-sign a`, the sign of the
quotient `-1 / a` of the two determinants. -/
theorem relSign_graphBorder_emptyBorder {a : ℝ} (ha : a ≠ 0) :
    relSign (scale a) Set.univ Set.univ lineForms graphBorder emptyBorder =
      -(SignType.sign a : ℤ) := by
  rw [relSign, if_pos ⟨isFraming_graphBorder a, isFraming_emptyBorder ha, rfl⟩]
  show (SignType.sign (Border.compMatrix (scale a) Set.univ (graphBorder.padψ 1)
    (emptyBorder.padψ 1) (graphBorder.padQ 1) (emptyBorder.padQ 1) (graphBorder.padM 1 1)
    (emptyBorder.padM 1 1)).det : ℤ) = _
  rw [compMatrix_emptyBorder ha _ _ _
    (funext fun i => by simp [Border.padQ, graphBorder, Border.Q]),
    Matrix.det_fromBlocks_one₁₁]
  simp [Border.padψ, Border.padQ, Border.padM, graphBorder, Border.ψ, Border.Q, Border.M,
    Border.m, Border.n, Matrix.det_unique]
  rcases lt_or_gt_of_ne ha with h | h
  · simp [sign_neg h, h]
  · simp [sign_pos h, h]

/-- The relative sign of the third border and the empty one is `sign c`. -/
theorem relSign_paddedBorder_emptyBorder {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    relSign (scale a) Set.univ Set.univ lineForms (paddedBorder c) emptyBorder =
      (SignType.sign c : ℤ) := by
  rw [relSign, if_pos ⟨isFraming_paddedBorder ha hc, isFraming_emptyBorder ha, rfl⟩]
  show (SignType.sign (Border.compMatrix (scale a) Set.univ ((paddedBorder c).padψ 1)
    (emptyBorder.padψ 1) ((paddedBorder c).padQ 1) (emptyBorder.padQ 1)
    ((paddedBorder c).padM 1 1) (emptyBorder.padM 1 1)).det : ℤ) = _
  rw [compMatrix_emptyBorder ha _ _ _
    (funext fun i => by simp [Border.padQ, paddedBorder, Border.Q]),
    Matrix.det_fromBlocks_one₁₁]
  simp [Border.padψ, Border.padQ, Border.padM, paddedBorder, Border.ψ, Border.Q, Border.M,
    Border.m, Border.n, Matrix.det_unique]

/-- An added unknown with the equation `p = y` keeps the orientation and one with `-p = y`
reverses it. -/
theorem relSign_stabilisation {a : ℝ} (ha : a ≠ 0) :
    relSign (scale a) Set.univ Set.univ lineForms (paddedBorder 1) emptyBorder = 1 ∧
      relSign (scale a) Set.univ Set.univ lineForms (paddedBorder (-1)) emptyBorder = -1 := by
  rw [relSign_paddedBorder_emptyBorder ha one_ne_zero,
    relSign_paddedBorder_emptyBorder ha (neg_ne_zero.2 one_ne_zero)]
  simp

/-- The two borders with the equations `p = y` and `-p = y` are framings of opposite
orientations. -/
theorem relSign_paddedBorder_opposite :
    relSign (scale 2) Set.univ Set.univ lineForms (paddedBorder (-1)) emptyBorder =
      -relSign (scale 2) Set.univ Set.univ lineForms (paddedBorder 1) emptyBorder := by
  rw [(relSign_stabilisation (a := (2 : ℝ)) two_ne_zero).1,
    (relSign_stabilisation (a := (2 : ℝ)) two_ne_zero).2]

/-- The border with two unknowns `p₁`, `p₂` and the equations `p₁ = y₁`, `p₂ = y₂`. -/
def doubleBorder : Border ℝ ℝ :=
  ⟨2, 2, fun _ => 0, fun _ _ => 0, 1⟩

/-- The equation extended by the border with two trivial unknowns is `(a u, p) = (f, y)`. -/
theorem extend_doubleBorder (a : ℝ) (x : ℝ × (Fin 2 → ℝ)) :
    Border.extend (scale a) (fun _ : Fin 2 => (0 : ℝ)) (fun _ _ => 0) 1 x = (a * x.1, x.2) := by
  refine Prod.ext ?_ (funext fun i => ?_) <;> simp [Border.extend, scale]

/-- The border with two trivial unknowns is a framing of an invertible map. -/
theorem isFraming_doubleBorder {a : ℝ} (ha : a ≠ 0) :
    doubleBorder.IsFraming (scale a) Set.univ Set.univ lineForms := by
  rw [doubleBorder, Border.isFraming_mk_iff]
  refine ⟨fun _ => trivial, fun _ => ⟨0, funext fun u => (zero_mul u).symm⟩,
    fun _ _ _ _ => funext fun _ => (add_zero (0 : ℝ)).symm,
    fun s _ _ => funext fun _ => (mul_zero s).symm, fun f _ y => ?_⟩
  refine ⟨(f / a, y), ⟨trivial, ?_⟩, fun x hx => ?_⟩
  · rw [extend_doubleBorder]
    exact Prod.ext (mul_div_cancel₀ f ha) rfl
  · have h := (extend_doubleBorder a x).symm.trans hx.2
    refine Prod.ext ?_ (Prod.mk.inj h).2
    rw [← (Prod.mk.inj h).1, mul_div_cancel_left₀ _ ha]

/-- Two added unknowns with the equations `p₁ = y₁`, `p₂ = y₂` keep the orientation: each new
row has its entry `1` in its own new column. -/
theorem relSign_emptyBorder_doubleBorder {a : ℝ} (ha : a ≠ 0) :
    relSign (scale a) Set.univ Set.univ lineForms emptyBorder doubleBorder = 1 := by
  have hψ : doubleBorder.padψ 2 = fun _ => 0 := funext fun j => by
    rw [Border.padψ, dif_pos (show (j : ℕ) < doubleBorder.m from j.isLt)]
    rfl
  have hQ : doubleBorder.padQ 2 = fun _ _ => 0 := funext fun u => funext fun i => by
    rw [Border.padQ, dif_pos (show (i : ℕ) < doubleBorder.n from i.isLt)]
    rfl
  have hM : doubleBorder.padM 2 2 = 1 := by
    ext i j
    rw [Border.padM, Matrix.of_apply, dif_pos (show (i : ℕ) < doubleBorder.n from i.isLt),
      dif_pos (show (j : ℕ) < doubleBorder.m from j.isLt)]
    rfl
  have hψ₀ : emptyBorder.padψ 2 = fun _ => 0 := funext fun j =>
    dif_neg (Nat.not_lt_zero _)
  have hQ₀ : emptyBorder.padQ 2 = fun _ _ => 0 := funext fun u => funext fun i =>
    dif_neg (Nat.not_lt_zero _)
  have hM₀ : emptyBorder.padM 2 2 = 1 := by
    ext i j
    simp [Border.padM, emptyBorder, Border.m, Border.n, Matrix.one_apply, Fin.val_inj]
  have hsol : ∀ f y, Border.solve (scale a) Set.univ (fun _ : Fin 2 => (0 : ℝ)) (fun _ _ => 0)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (f, y) = (f / a, y) := fun f y =>
    Border.solve_eq ((isFraming_doubleBorder ha).2.2.2.2 f trivial y)
      ⟨trivial, (extend_doubleBorder a (f / a, y)).trans (Prod.ext (mul_div_cancel₀ f ha) rfl)⟩
  rw [relSign, if_pos ⟨isFraming_emptyBorder ha, isFraming_doubleBorder ha, rfl⟩]
  show (SignType.sign (Border.compMatrix (scale a) Set.univ (emptyBorder.padψ 2)
    (doubleBorder.padψ 2) (emptyBorder.padQ 2) (doubleBorder.padQ 2) (emptyBorder.padM 2 2)
    (doubleBorder.padM 2 2)).det : ℤ) = 1
  rw [hψ, hQ, hM, hψ₀, hQ₀, hM₀]
  have e : Border.compMatrix (scale a) Set.univ (fun _ : Fin 2 => (0 : ℝ)) (fun _ => 0)
      (fun _ _ => 0) (fun _ _ => 0) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.fromBlocks 1 1 0 1 := by
    ext l k
    rcases k with j | i <;> rcases l with j' | i' <;>
      simp [Border.compMatrix, hsol, Matrix.one_apply, Pi.single_apply]
  rw [e, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  simp

/-- The border `f` with one more unknown `p` and one more equation `p = y`, both at the end. -/
def addPair {U T : Type} [AddCommGroup T] (f : Border U T) : Border U T :=
  ⟨f.m + 1, f.n + 1, Fin.snoc f.ψ 0, fun u => Fin.snoc (f.Q u) 0,
    Matrix.of (Fin.snoc (fun i => Fin.snoc (f.M i) 0) (Fin.snoc 0 1))⟩

/-- **Stabilisation.**  At every index an unknown `p` with the equation `p = y`, added at the end,
keeps the orientation. -/
theorem relSign_addPair {U T : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    (hD : IsLinearMap ℝ fun u : U0 => D u) (h0 : (fun _ => 0) ∈ Q0) {f : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) : relSign D (U0 : Set U) T0 Q0 (addPair f) f = 1 := by
  have hψ : f.padψ (f.m + 1) = Fin.snoc f.ψ 0 := funext fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [Border.padψ]
  have hQ : f.padQ (f.n + 1) = fun u => Fin.snoc (f.Q u) 0 := funext fun u => funext fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Border.padQ]
  have hM : f.padM (f.m + 1) (f.n + 1) =
      Matrix.of (Fin.snoc (fun i => Fin.snoc (f.M i) 0) (Fin.snoc 0 1)) := by
    ext i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [Border.padM]
  have hg : (addPair f).IsFraming D U0 T0 Q0 := by
    rw [addPair, Border.isFraming_mk_iff]
    refine ⟨fun j => ?_, fun i => ?_, fun u hu v hv => funext fun i => ?_,
      fun c u hu => funext fun i => ?_, fun w hw y => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      exacts [by simp, by simpa using hf.1 j]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      exacts [by simpa using h0, by simpa using hf.2.1 i]
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hf.2.2.1 u hu v hv]
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [hf.2.2.2.1 c u hu]
    · rw [← hψ, ← hQ, ← hM]
      exact hf.existsUnique_pad 1 hw y
  have hs := relSign_eq hD hg hf (a := 0) (b := 1) (μ := f.m + 1) (ν := f.n + 1) rfl rfl rfl rfl
  rw [hs, show (addPair f).padψ (f.m + 1) = f.padψ (f.m + 1) from ?_,
    show (addPair f).padQ (f.n + 1) = f.padQ (f.n + 1) from ?_,
    show (addPair f).padM (f.m + 1) (f.n + 1) = f.padM (f.m + 1) (f.n + 1) from ?_,
    Border.compMatrix_self _ _ _ (hf.solve_pad_zero 1 U0.zero_mem T0.zero_mem hD.map_zero),
    Matrix.det_fromBlocks_zero₂₁]
  · simp
  · rw [hM]
    ext i j
    exact (dif_pos i.isLt).trans (dif_pos j.isLt)
  · rw [hQ]
    exact funext fun u => funext fun i => dif_pos i.isLt
  · rw [hψ]
    exact funext fun j => dif_pos j.isLt

/-- The relative sign is zero when a border is not a framing. -/
theorem relSign_eq_zero_of_not_isFraming :
    relSign (scale 0) Set.univ Set.univ lineForms graphBorder emptyBorder = 0 := by
  rw [relSign, if_neg fun h => not_isFraming_emptyBorder h.2.1]

/-- The real border of the complex border `ψ = 1`, `Q = id`, `M = i` of the complex line: the
unknowns come as `1, i`, the equations as real and imaginary part, and the matrix is that of the
multiplication by `i`. -/
theorem ofComplex_line (u : ℂ) :
    let f : Border ℂ ℂ := Border.ofComplex (fun z => Complex.I * z) 1 1 (fun _ => 1) (fun v _ => v)
      (Matrix.of fun _ _ => Complex.I)
    f.ψ ⟨0, Nat.two_pos⟩ = 1 ∧ f.ψ ⟨1, Nat.one_lt_two⟩ = Complex.I ∧
      f.Q u ⟨0, Nat.two_pos⟩ = u.re ∧ f.Q u ⟨1, Nat.one_lt_two⟩ = u.im ∧
      f.M ⟨0, Nat.two_pos⟩ ⟨1, Nat.one_lt_two⟩ = -1 ∧
      f.M ⟨1, Nat.one_lt_two⟩ ⟨0, Nat.two_pos⟩ = 1 :=
  ⟨rfl, mul_one _, rfl, rfl, rfl, rfl⟩

/-- Multiplications are linear on the whole line. -/
theorem isLinearMap_scale (a : ℝ) :
    IsLinearMap ℝ fun u : (⊤ : Submodule ℝ ℝ) => scale a u :=
  ⟨fun u v => by simp [scale, mul_add], fun s u => by simp [scale, mul_left_comm]⟩

/-- The second border and the empty one compare with the same sign in either order. -/
theorem relSign_emptyBorder_graphBorder {a : ℝ} (ha : a ≠ 0) :
    relSign (scale a) Set.univ Set.univ lineForms emptyBorder graphBorder =
      -(SignType.sign a : ℤ) := by
  rw [← relSign_graphBorder_emptyBorder ha]
  exact relSign_comm (U0 := (⊤ : Submodule ℝ ℝ)) (T0 := (⊤ : Submodule ℝ ℝ)) (isLinearMap_scale a)

/-- The empty border is a framing of every bijection, so an invertible map has a canonical
orientation. -/
theorem isFraming_empty_of_bijective {U T : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : U → T} (h : Function.Bijective D) (Q0 : Set (U → ℝ)) :
    Border.IsFraming (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : Border U T) D Set.univ Set.univ
      Q0 := by
  rw [Border.isFraming_mk_iff]
  refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
    fun _ _ _ => funext fun i => i.elim0, fun f _ y => ?_⟩
  obtain ⟨u, hu⟩ := h.2 f
  refine ⟨(u, fun j => j.elim0), ⟨trivial, Prod.ext ?_ (funext fun i => i.elim0)⟩,
    fun x hx => Prod.ext (h.1 ?_) (funext fun j => j.elim0)⟩
  · simp [Border.extend, hu]
  · have h1 := congrArg Prod.fst hx.2
    simpa [Border.extend, hu] using h1

section Linear

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- For a linear map two framings of one index have relative sign `1` or `-1`. -/
theorem relSign_eq_one_or_neg_one (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) (h : f.n + g.m = g.n + f.m) :
    relSign D (U0 : Set U) T0 Q0 f g = 1 ∨ relSign D (U0 : Set U) T0 Q0 f g = -1 := by
  have h0 := relSign_ne_zero hD hf hg h
  rw [relSign, if_pos ⟨hf, hg, h⟩] at h0 ⊢
  rcases SignType.trichotomy (SignType.sign (Border.compMatrix D (U0 : Set U)
    (f.padψ (f.m + g.m)) (g.padψ (f.m + g.m)) (f.padQ (f.n + g.m)) (g.padQ (f.n + g.m))
    (f.padM (f.m + g.m) (f.n + g.m)) (g.padM (f.m + g.m) (f.n + g.m))).det) with hs | hs | hs <;>
    simp [hs] at h0 ⊢

/-- A framing has the sign `1` to itself and `-1` to itself with an equation reversed, and the
signs along three framings multiply: they cut the framings of one index into two classes, the
orientations. -/
theorem relSign_orientations (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) {f g k : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) (hk : k.IsFraming D U0 T0 Q0)
    (h : f.n + g.m = g.n + f.m) (h' : g.n + k.m = k.n + g.m) :
    relSign D (U0 : Set U) T0 Q0 f f = 1 ∧
      (∀ i, relSign D (U0 : Set U) T0 Q0 (f.negRow i) f = -1) ∧
      relSign D (U0 : Set U) T0 Q0 f g * relSign D (U0 : Set U) T0 Q0 g k =
        relSign D (U0 : Set U) T0 Q0 f k :=
  have h0 : D 0 = 0 := hD.map_zero
  ⟨relSign_self hf U0.zero_mem T0.zero_mem h0,
    fun i => relSign_negRow hf hQ U0.zero_mem T0.zero_mem h0 i, relSign_mul hD hf hg hk h h'⟩

/-- Along a constant family the transported sign is the relative sign. -/
theorem transportSign_const (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) :
    TransportSign (fun _ => D) (U0 : Set U) T0 Q0 f g (relSign D (U0 : Set U) T0 Q0 f g) :=
  ⟨fun _ _ => IsLinearOn.of_isLinearMap hD, 0, ![0, 1], fun _ => f, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
    fun _ _ _ => hf, fun _ _ _ _ => ⟨continuousOn_const, fun _ _ => continuousOn_const⟩,
    by simp [relSign_self hf U0.zero_mem T0.zero_mem (hD.map_zero : D 0 = 0)]⟩

section Transport

variable {D : ℝ → U → T} {f0 f1 f2 : Border U T} {s s' : ℤ}

/-- All framings of a linear map have one index. -/
theorem index_unique {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) :
    f.n + g.m = g.n + f.m :=
  hf.index_eq hD hg

/-- The transported sign does not depend on the subdivision or on the intermediate borders:
there is at most one integer in the relation. -/
theorem transportSign_unique {A : Set U} {B : Set T}
    (h : TransportSign D A B Q0 f0 f1 s) (h' : TransportSign D A B Q0 f0 f1 s') : s = s' :=
  h.eq_sign h'

/-- Every operator of a transported path is linear. -/
theorem transportSign_isLinearMap (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsLinearMap ℝ fun u : U0 => D t u :=
  (h.1 t ht).isLinearMap

/-- Between framings of the two end maps the transported sign is `1` or `-1`. -/
theorem transportSign_isUnit
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s) (hf0 : f0.IsFraming (D 0) U0 T0 Q0)
    (hf1 : f1.IsFraming (D 1) U0 T0 Q0) : s = 1 ∨ s = -1 :=
  Int.isUnit_iff.1 (h.isUnit hD hf0 hf1)

/-- If an end border is no framing, the only sign is `0`. -/
theorem transportSign_of_not_isFraming (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s)
    (hf : ¬ f0.IsFraming (D 0) U0 T0 Q0 ∨ ¬ f1.IsFraming (D 1) U0 T0 Q0) : s = 0 :=
  hf.elim h.eq_zero_left h.eq_zero_right

/-- Transport along two families in succession multiplies the signs. -/
theorem transportSign_trans {D' : ℝ → U → T} (hD : IsLinearMap ℝ fun u : U0 => D 1 u)
    (hjoin : D' 0 = D 1) (hf1 : f1.IsFraming (D 1) U0 T0 Q0)
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s)
    (h' : TransportSign D' (U0 : Set U) T0 Q0 f1 f2 s') :
    TransportSign (fun t => if t ≤ 1 / 2 then D (2 * t) else D' (2 * t - 1)) (U0 : Set U) T0 Q0
      f0 f2 (s * s') :=
  h.trans hD hjoin hf1 h'

/-- Transport back along the reversed family has the same sign. -/
theorem transportSign_reverse
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s) :
    TransportSign (fun t => D (1 - t)) (U0 : Set U) T0 Q0 f1 f0 s :=
  h.reverse hD

/-- Reversing an equation of the last framing, which gives the other orientation, changes the
transported sign. -/
theorem transportSign_negRow
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s)
    (i : Fin f1.n) : TransportSign D (U0 : Set U) T0 Q0 f0 (f1.negRow i) (-s) :=
  h.negRow_right (hD 1 ⟨zero_le_one, le_rfl⟩) hQ i

end Transport

end Linear

/-- For a family of multiplications by an affine function the second border gives a chain. -/
theorem transportSign_affine (α β : ℝ) :
    TransportSign (fun t => scale (α * t + β)) Set.univ Set.univ lineForms emptyBorder emptyBorder
      (relSign (scale β) Set.univ Set.univ lineForms emptyBorder graphBorder *
        relSign (scale (α + β)) Set.univ Set.univ lineForms graphBorder emptyBorder) := by
  refine ⟨fun t _ => IsLinearOn.univ ⟨fun u v => by simp [scale, mul_add],
      fun c u => by simp [scale, mul_left_comm]⟩, 0, ![0, 1], fun _ => graphBorder, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
    fun _ t _ => isFraming_graphBorder _, fun _ f _ (y : Fin 1 → ℝ) => ?_, by simp⟩
  have hsol : ∀ t : ℝ, Border.solve (scale (α * t + β)) Set.univ graphBorder.ψ graphBorder.Q
      graphBorder.M (f, y) = (y 0, fun _ => f - (α * t + β) * y 0) := fun t =>
    Border.solve_eq ((isFraming_graphBorder _).2.2.2.2 f trivial y)
      ⟨trivial, (extend_graphBorder _ f y _).2 rfl⟩
  refine ⟨?_, fun q _ => ?_⟩
  · simp only [hsol]
    exact continuousOn_pi.2 fun _ => (continuous_const.sub
      (((continuous_const.mul continuous_id).add continuous_const).mul
        continuous_const)).continuousOn
  · simp only [hsol]
    exact continuousOn_const

/-- Along `u ↦ (2 t - 1) u`, which crosses zero, the empty border is carried to its opposite. -/
theorem transportSign_crossing :
    TransportSign (fun t => scale (2 * t + -1)) Set.univ Set.univ lineForms emptyBorder
      emptyBorder (-1) := by
  convert transportSign_affine 2 (-1) using 1
  rw [relSign_emptyBorder_graphBorder (by norm_num), relSign_graphBorder_emptyBorder (by norm_num)]
  norm_num [sign_neg, sign_pos]

/-- Along `u ↦ (t + 1) u`, which stays invertible, it is carried to itself. -/
theorem transportSign_invertible :
    TransportSign (fun t => scale (1 * t + 1)) Set.univ Set.univ lineForms emptyBorder
      emptyBorder 1 := by
  convert transportSign_affine 1 1 using 1
  rw [relSign_emptyBorder_graphBorder (by norm_num), relSign_graphBorder_emptyBorder (by norm_num)]
  norm_num [sign_pos]

/-- What fails: the crossing family does not carry the empty border to itself. -/
theorem not_transportSign_crossing :
    ¬ TransportSign (fun t => scale (2 * t + -1)) Set.univ Set.univ lineForms emptyBorder
      emptyBorder 1 := by
  intro h
  have := TransportSign.unique (U0 := (⊤ : Submodule ℝ ℝ)) (T0 := (⊤ : Submodule ℝ ℝ))
    (fun t _ => isLinearMap_scale _) h transportSign_crossing one_ne_zero (by norm_num)
  norm_num at this

/-- Along an affine family of multiplications with invertible ends the one sign is the product
of the signs of the ends: transport detects the sign of the determinant. -/
theorem transportSign_affine_iff {α β : ℝ} (hβ : β ≠ 0) (hαβ : α + β ≠ 0) (s : ℤ) :
    TransportSign (fun t => scale (α * t + β)) Set.univ Set.univ lineForms emptyBorder
      emptyBorder s ↔ s = (SignType.sign β : ℤ) * SignType.sign (α + β) := by
  have h := transportSign_affine α β
  rw [relSign_emptyBorder_graphBorder hβ, relSign_graphBorder_emptyBorder hαβ, neg_mul_neg] at h
  exact ⟨fun hs => TransportSign.subsingleton (U0 := (⊤ : Submodule ℝ ℝ))
    (T0 := (⊤ : Submodule ℝ ℝ)) (fun t _ => isLinearMap_scale _) hs h, fun hs => hs ▸ h⟩

/-- A family that crosses zero and comes back keeps the orientation, and no chain says
otherwise: the two crossings give `-1` each. -/
theorem transportSign_zigzag (s : ℤ) :
    TransportSign
        (fun t => scale (if t ≤ 1 / 2 then 2 * (2 * t) + -1 else 2 * (1 - (2 * t - 1)) + -1))
        Set.univ Set.univ lineForms emptyBorder emptyBorder s ↔ s = 1 := by
  have hback := TransportSign.reverse (U0 := (⊤ : Submodule ℝ ℝ)) (T0 := (⊤ : Submodule ℝ ℝ))
    (fun t _ => isLinearMap_scale _) transportSign_crossing
  have hf : emptyBorder.IsFraming (scale (2 * 1 + -1)) Set.univ Set.univ lineForms :=
    isFraming_emptyBorder (by norm_num)
  have h := TransportSign.trans (U0 := (⊤ : Submodule ℝ ℝ)) (T0 := (⊤ : Submodule ℝ ℝ))
    (D := fun t => scale (2 * t + -1)) (D' := fun t => scale (2 * (1 - t) + -1))
    (isLinearMap_scale _) (by norm_num) hf transportSign_crossing hback
  simp only [mul_neg, mul_one, neg_neg, ← apply_ite scale] at h
  exact ⟨fun hs => TransportSign.subsingleton (U0 := (⊤ : Submodule ℝ ℝ))
    (T0 := (⊤ : Submodule ℝ ℝ)) (fun t _ => isLinearMap_scale _) hs h, fun hs => hs ▸ h⟩

/-- What fails: along the constant family `u ↦ u` the empty border is not carried with the sign
`1` to the second border, whose extended map has the other determinant sign, whatever borders
stand in between. -/
theorem not_transportSign_const_graphBorder :
    ¬ TransportSign (fun _ => scale 1) Set.univ Set.univ lineForms emptyBorder graphBorder 1 := by
  intro h
  have h' : TransportSign (fun _ => scale 1) Set.univ Set.univ lineForms emptyBorder graphBorder
      (relSign (scale 1) Set.univ Set.univ lineForms emptyBorder graphBorder) :=
    transportSign_const (U0 := (⊤ : Submodule ℝ ℝ)) (T0 := (⊤ : Submodule ℝ ℝ))
      (isLinearMap_scale 1) (isFraming_emptyBorder one_ne_zero)
  have := TransportSign.subsingleton (U0 := (⊤ : Submodule ℝ ℝ)) (T0 := (⊤ : Submodule ℝ ℝ))
    (fun _ _ => isLinearMap_scale 1) h h'
  rw [relSign_emptyBorder_graphBorder one_ne_zero] at this
  norm_num at this

/-- The multiplication by `a` on the plane. -/
def planeScale (a : ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ := fun u => a • u

/-- The linear forms on the plane. -/
def planeForms : Set ((Fin 2 → ℝ) → ℝ) := {q | IsLinearMap ℝ q}

/-- The border of the plane without unknowns and equations. -/
def planeEmpty : Border (Fin 2 → ℝ) (Fin 2 → ℝ) := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩

/-- The border of the plane with two unknowns and the two equations `u = y`. -/
def planeGraph : Border (Fin 2 → ℝ) (Fin 2 → ℝ) :=
  ⟨2, 2, fun j => Pi.single j 1, fun u => u, 0⟩

/-- The equation extended by the second border of the plane has one solution. -/
theorem extend_planeGraph (a : ℝ) (f y : Fin 2 → ℝ) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    Border.extend (planeScale a) (fun j => Pi.single j 1) (fun u => u)
        (0 : Matrix (Fin 2) (Fin 2) ℝ) x = (f, y) ↔ x = (y, f - a • y) := by
  have hsum : ∀ p : Fin 2 → ℝ, ∑ j, p j • (Pi.single j 1 : Fin 2 → ℝ) = p := fun p => by
    funext i
    fin_cases i <;> simp [Fin.sum_univ_two]
  simp only [Border.extend, hsum, planeScale, Matrix.zero_mulVec, add_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, rfl⟩
    exact Prod.ext rfl (eq_sub_of_add_eq' h1)
  · rintro rfl
    exact ⟨add_sub_cancel _ _, rfl⟩

/-- The second border of the plane is a framing of every multiplication. -/
theorem isFraming_planeGraph (a : ℝ) :
    planeGraph.IsFraming (planeScale a) Set.univ Set.univ planeForms := by
  rw [planeGraph, Border.isFraming_mk_iff]
  exact ⟨fun _ => trivial, fun i => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl,
    fun _ _ _ => rfl, fun f _ y => ⟨(y, f - a • y), ⟨trivial, (extend_planeGraph a f y _).2 rfl⟩,
      fun x hx => (extend_planeGraph a f y x).1 hx.2⟩⟩

/-- Multiplications of the plane are linear. -/
theorem isLinearMap_planeScale (a : ℝ) :
    IsLinearMap ℝ fun u : (⊤ : Submodule ℝ (Fin 2 → ℝ)) => planeScale a u :=
  ⟨fun u v => by simp [planeScale, smul_add], fun s u => by simp [planeScale, smul_comm a s]⟩

/-- The empty border of the plane is a framing of an invertible multiplication. -/
theorem isFraming_planeEmpty {a : ℝ} (ha : a ≠ 0) :
    planeEmpty.IsFraming (planeScale a) Set.univ Set.univ planeForms :=
  isFraming_empty_of_bijective
    ⟨fun _ _ h => smul_right_injective _ ha h, fun v => ⟨a⁻¹ • v, smul_inv_smul₀ ha v⟩⟩ _

/-- Over a proper subspace, the first axis of the plane, the empty border frames an invertible
multiplication: unknowns and right-hand sides outside the axis do not matter. -/
theorem relSign_planeEmpty_axis {a : ℝ} (ha : a ≠ 0) :
    relSign (planeScale a) {u | u 1 = 0} {u | u 1 = 0} planeForms planeEmpty planeEmpty = 1 := by
  have h : planeEmpty.IsFraming (planeScale a) {u | u 1 = 0} {u | u 1 = 0} planeForms := by
    refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
      fun _ _ _ => funext fun i => i.elim0, fun f hf y => ⟨(a⁻¹ • f, Fin.elim0), ⟨?_, ?_⟩, ?_⟩⟩
    · show a⁻¹ * f 1 = 0
      rw [show f 1 = 0 from hf, mul_zero]
    · refine Prod.ext ?_ (funext fun i => i.elim0)
      show a • a⁻¹ • f + ∑ j : Fin 0, _ = f
      rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, smul_inv_smul₀ ha]
    · rintro ⟨u, p⟩ ⟨-, hu⟩
      refine Prod.ext ?_ (funext fun i => i.elim0)
      have h1 : a • u + ∑ j : Fin 0, _ = f := congrArg Prod.fst hu
      rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
      show u = a⁻¹ • f
      rw [← h1, inv_smul_smul₀ ha]
  rw [relSign, if_pos ⟨h, h, rfl⟩]
  have : IsEmpty (Fin (planeEmpty.m + planeEmpty.m) ⊕ Fin (planeEmpty.n + planeEmpty.m)) :=
    inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0))
  rw [Matrix.det_isEmpty, sign_one]
  rfl

/-- On the plane the two borders give the same orientation on either side of zero. -/
theorem relSign_planeGraph_planeEmpty {a : ℝ} (ha : a ≠ 0) :
    relSign (planeScale a) Set.univ Set.univ planeForms planeGraph planeEmpty = 1 := by
  rw [relSign, if_pos ⟨isFraming_planeGraph a, isFraming_planeEmpty ha, rfl⟩]
  show (SignType.sign (Border.compMatrix (planeScale a) Set.univ (planeGraph.padψ 2)
    (planeEmpty.padψ 2) (planeGraph.padQ 2) (planeEmpty.padQ 2) (planeGraph.padM 2 2)
    (planeEmpty.padM 2 2)).det : ℤ) = 1
  have hψ : planeGraph.padψ 2 = fun j => Pi.single j 1 := funext fun j => by
    rw [Border.padψ, dif_pos (show (j : ℕ) < planeGraph.m from j.isLt)]
    rfl
  have hQ : planeGraph.padQ 2 = fun u => u := funext fun u => funext fun i => by
    rw [Border.padQ, dif_pos (show (i : ℕ) < planeGraph.n from i.isLt)]
    rfl
  have hM : planeGraph.padM 2 2 = 0 := by
    ext i j
    rw [Border.padM, Matrix.of_apply, dif_pos (show (i : ℕ) < planeGraph.n from i.isLt),
      dif_pos (show (j : ℕ) < planeGraph.m from j.isLt)]
    rfl
  have hψ₀ : planeEmpty.padψ 2 = fun _ => 0 := funext fun j => dif_neg (Nat.not_lt_zero _)
  have hQ₀ : planeEmpty.padQ 2 = fun _ => 0 := funext fun u => funext fun i =>
    dif_neg (Nat.not_lt_zero _)
  have hM₀ : planeEmpty.padM 2 2 = 1 := by
    ext i j
    simp [Border.padM, planeEmpty, Border.m, Border.n, Matrix.one_apply, Fin.val_inj]
  rw [hψ, hQ, hM, hψ₀, hQ₀, hM₀]
  have key : ∀ x : (Fin 2 → ℝ) × (Fin 2 → ℝ), Border.extend (planeScale a) (fun _ : Fin 2 => 0)
      (fun _ => 0) (1 : Matrix (Fin 2) (Fin 2) ℝ) x = (a • x.1, x.2) := fun x => by
    simp [Border.extend, planeScale]
  have hsol : ∀ f y, Border.solve (planeScale a) Set.univ (fun _ : Fin 2 => 0) (fun _ => 0)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (f, y) = (a⁻¹ • f, y) := fun f y => by
    refine Border.solve_eq ⟨(a⁻¹ • f, y), ⟨Set.mem_univ _, (key _).trans ?_⟩, fun x hx => ?_⟩
      ⟨Set.mem_univ _, (key _).trans ?_⟩
    · simp [ha]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj ((key x).symm.trans hx.2)
      exact Prod.ext (by simp [← h1, ha]) h2
    · simp [ha]
  have e : Border.compMatrix (planeScale a) Set.univ (fun j : Fin 2 => Pi.single j 1) (fun _ => 0)
      (fun u => u) (fun _ => 0) 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.fromBlocks 1 1 (a⁻¹ • 1) 0 := by
    ext l k
    rcases k with j | i <;> rcases l with j' | i' <;>
      simp [Border.compMatrix, hsol, Matrix.one_apply, Pi.single_apply]
  rw [e, Matrix.det_fromBlocks_one₁₁]
  have hpos : 0 < (0 - a⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1).det := by
    rw [mul_one, zero_sub, Matrix.det_neg, Matrix.det_smul, Matrix.det_one]
    simp only [Fintype.card_fin, mul_one, neg_one_sq, one_mul]
    positivity
  rw [sign_pos hpos]
  rfl

/-- A kernel of dimension two keeps the orientation: along `u ↦ (2 t - 1) u` on the plane the
only transported sign between the empty borders is `1`. -/
theorem transportSign_plane_crossing (s : ℤ) :
    TransportSign (fun t => planeScale (2 * t + -1)) Set.univ Set.univ planeForms planeEmpty
      planeEmpty s ↔ s = 1 := by
  have h0 : relSign (planeScale (2 * 0 + -1)) Set.univ Set.univ planeForms planeEmpty planeGraph
      = 1 :=
    (relSign_comm (U0 := (⊤ : Submodule ℝ (Fin 2 → ℝ))) (T0 := (⊤ : Submodule ℝ (Fin 2 → ℝ)))
      (isLinearMap_planeScale _)).trans (relSign_planeGraph_planeEmpty (by norm_num))
  have h : TransportSign (fun t => planeScale (2 * t + -1)) Set.univ Set.univ planeForms
      planeEmpty planeEmpty 1 := by
    refine ⟨fun t _ => IsLinearOn.univ ⟨fun u v => by simp [planeScale, smul_add],
        fun c u => smul_comm _ c u⟩, 0, ![0, 1], fun _ => planeGraph, rfl, rfl,
      Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
      fun _ t _ => isFraming_planeGraph _, fun _ f _ (y : Fin 2 → ℝ) => ?_, ?_⟩
    · have hsol : ∀ t : ℝ, Border.solve (planeScale (2 * t + -1)) Set.univ planeGraph.ψ
          planeGraph.Q planeGraph.M (f, y) = (y, f - (2 * t + -1) • y) := fun t =>
        Border.solve_eq ((isFraming_planeGraph _).2.2.2.2 f trivial y)
          ⟨trivial, (extend_planeGraph _ f y _).2 rfl⟩
      refine ⟨?_, fun q _ => ?_⟩
      · simp only [hsol]
        exact (continuous_const.sub (((continuous_const.mul continuous_id).add
          continuous_const).smul continuous_const)).continuousOn
      · simp only [hsol]
        exact continuousOn_const
    · rw [Fin.prod_univ_zero, mul_one, h0,
        relSign_planeGraph_planeEmpty (a := (2 * 1 + -1 : ℝ)) (by norm_num), mul_one]
  exact ⟨fun hs => TransportSign.subsingleton (U0 := (⊤ : Submodule ℝ (Fin 2 → ℝ)))
    (T0 := (⊤ : Submodule ℝ (Fin 2 → ℝ))) (fun t _ => isLinearMap_planeScale _) hs h,
    fun hs => hs ▸ h⟩

/-- A family of bijections, with inverses continuous on the admitted forms, gives no
contribution: it carries the empty border to itself with the sign `1`. -/
theorem transportSign_of_bijective {U T : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D : ℝ → U → T} {Q0 : Set (U → ℝ)} (hlin : ∀ t, IsLinearMap ℝ (D t)) (hbij : ∀ t, Function.Bijective (D t))
    (hc : ∀ f, ∀ q ∈ Q0, ContinuousOn (fun t => q (Function.surjInv (hbij t).2 f)) (Set.Icc 0 1)) :
    TransportSign D Set.univ Set.univ Q0 (⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ : Border U T)
      ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ 1 := by
  obtain ⟨e, he⟩ : ∃ e : Border U T, e = ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ := ⟨_, rfl⟩
  rw [← he]
  have hf : ∀ t, e.IsFraming (D t) Set.univ Set.univ Q0 := fun t =>
    he ▸ isFraming_empty_of_bijective (hbij t) Q0
  have hs : ∀ t, IsLinearMap ℝ (D t) → relSign (D t) Set.univ Set.univ Q0 e e = 1 := fun t ht =>
    relSign_self (hf t) (Set.mem_univ _) (Set.mem_univ _) ht.map_zero
  refine ⟨fun t _ => IsLinearOn.univ (hlin t), 0, ![0, 1], fun _ => e, rfl, rfl,
    Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp,
    fun _ t _ => hf t, fun i f _ y => ?_, by simp [hs 0 (hlin 0), hs 1 (hlin 1)]⟩
  subst he
  obtain rfl : i = 0 := Fin.ext (by omega)
  refine ⟨continuousOn_pi.2 fun j => j.elim0, fun q hq => ?_⟩
  refine (hc f q hq).congr fun t _ => congrArg q ?_
  have h := congrArg Prod.fst (Border.solve_spec ((hf t).2.2.2.2 f trivial y).exists).2
  refine (hbij t).1 (Eq.trans ?_ (Function.surjInv_eq (hbij t).2 f).symm)
  refine Eq.trans ?_ h
  show D t _ = D t _ + ∑ j : Fin 0, _
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]

/-- What fails: the family that jumps from `-1` to `1` transports nothing, since the solutions
are not continuous. -/
theorem not_transportSign_jump (s : ℤ) :
    ¬ TransportSign (fun t => scale (if t < 1 / 2 then -1 else 1)) Set.univ Set.univ lineForms
      emptyBorder emptyBorder s := by
  rintro ⟨-, N, r, g, h0, h1, hmono, hfr, hc, -⟩
  obtain ⟨i, hi1, hi2⟩ : ∃ i : Fin (N + 1), r i.castSucc < 1 / 2 ∧ 1 / 2 ≤ r i.succ := by
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    have hall : ∀ j : Fin (N + 2), r j < 1 / 2 := by
      intro j
      induction j using Fin.induction with
      | zero => rw [h0]; norm_num
      | succ j hj => exact hne j hj
    have := hall (Fin.last (N + 1))
    rw [h1] at this
    norm_num at this
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (r i.castSucc) (r i.succ) := ⟨hi1.le, hi2⟩
  obtain ⟨f, y, he⟩ : ∃ f y, Border.extend (scale 1) (g i).ψ (g i).Q (g i).M (1, 0) = (f, y) :=
    ⟨_, _, rfl⟩
  obtain ⟨hp, hq⟩ := hc i f trivial y
  have hu : ContinuousOn (fun t => (Border.solve (scale (if t < 1 / 2 then -1 else 1)) Set.univ
      (g i).ψ (g i).Q (g i).M (f, y)).1) (Set.Icc (r i.castSucc) (r i.succ)) :=
    hq (fun u => u) ⟨1, funext fun u => (one_mul u).symm⟩
  set X := fun t : ℝ => Border.solve (scale (if t < 1 / 2 then -1 else 1)) Set.univ (g i).ψ (g i).Q
    (g i).M (f, y) with hX
  have hhalf : X (1 / 2) = (1, 0) := by
    have hfr' := hfr i _ hmem
    simp only [lt_irrefl, if_false] at hfr'
    simp only [hX, lt_irrefl, if_false]
    exact Border.solve_eq (hfr'.2.2.2.2 f trivial y) ⟨trivial, he⟩
  set φ := fun t : ℝ => f - ∑ j, (X t).2 j • (g i).ψ j with hφ
  have hφc : ContinuousOn φ (Set.Icc (r i.castSucc) (r i.succ)) :=
    continuousOn_const.sub (continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp_continuousOn hp).smul continuousOn_const)
  have heq : ∀ t ∈ Set.Icc (r i.castSucc) (r i.succ),
      φ t = (if t < 1 / 2 then -1 else 1) * (X t).1 := by
    intro t ht
    have h := congrArg Prod.fst
      (Border.solve_spec ((hfr i t ht).2.2.2.2 f trivial y).exists).2
    simp only [Border.extend, scale] at h
    show f - _ = _
    rw [← h]
    simp [hX]
  have hne : (nhdsWithin (1 / 2 : ℝ) (Set.Ioo (r i.castSucc) (1 / 2))).NeBot :=
    right_nhdsWithin_Ioo_neBot hi1
  have hsub : Set.Ioo (r i.castSucc) (1 / 2) ⊆ Set.Icc (r i.castSucc) (r i.succ) :=
    fun t ht => ⟨ht.1.le, ht.2.le.trans hi2⟩
  have l1 := ((hφc _ hmem).mono hsub).tendsto
  have l2 := (((hu _ hmem).mono hsub).tendsto).neg
  have l3 := l2.congr' (f₂ := φ) (eventually_nhdsWithin_of_forall fun t ht => by
    show -(X t).1 = φ t
    rw [heq t (hsub ht), if_pos ht.2]
    ring)
  have h2 := tendsto_nhds_unique l1 l3
  change φ (1 / 2) = -(X (1 / 2)).1 at h2
  rw [heq _ hmem, if_neg (lt_irrefl _), one_mul, hhalf] at h2
  norm_num at h2

section Fredholm

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The continuous linear forms of a normed space. -/
def dualForms (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set (E → ℝ) :=
  Set.range fun φ : E →L[ℝ] ℝ => ⇑φ

omit [CompleteSpace E] [CompleteSpace F] in
/-- A Fredholm operator has a bordered operator that is bijective. -/
theorem exists_border_of_isFredholm (u : E →L[ℝ] F) (hu : u.IsFredholm) :
    ∃ (m n : ℕ) (ψ : (Fin m → ℝ) →L[ℝ] F) (Q : E →L[ℝ] Fin n → ℝ),
      Function.Bijective fun x : E × (Fin m → ℝ) => (u x.1 + ψ x.2, Q x.1) := by
  have := hu.finite_ker
  obtain ⟨P, hP⟩ := hu.closedComplemented_ker
  obtain ⟨C, hC⟩ := hu.closedComplemented_range.exists_isTopCompl
  have hfin : FiniteDimensional ℝ C := .of_fg <| hu.finite_coker.fg_of_isCompl hC.isCompl
  let eK := (Module.finBasis ℝ u.ker).equivFun.toContinuousLinearEquiv
  let eC := (Module.finBasis ℝ C).equivFun.toContinuousLinearEquiv
  refine ⟨Module.finrank ℝ C, Module.finrank ℝ u.ker, C.subtypeL ∘L eC.symm.toContinuousLinearMap,
    eK.toContinuousLinearMap ∘L P, ?_, ?_⟩
  · rintro ⟨a, p⟩ ⟨b, q⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearEquiv.coe_coe] at h1 h2
    have hd : u (a - b) = (eC.symm (q - p) : F) := by
      rw [map_sub, map_sub, Submodule.coe_sub, sub_eq_sub_iff_add_eq_add, h1, add_comm]
    have hmem : u (a - b) = 0 :=
      Submodule.disjoint_def.1 hC.isCompl.disjoint _ (LinearMap.mem_range_self _ _)
        (hd ▸ (eC.symm (q - p)).2)
    have hp : q = p := by
      rw [← sub_eq_zero, ← eC.symm.map_eq_zero_iff, ← Submodule.coe_eq_zero, ← hd, hmem]
    have ha : a = b := by
      have h3 : P (a - b) = 0 := by rw [map_sub, eK.injective h2, sub_self]
      rw [← sub_eq_zero]
      simpa [h3] using congrArg Subtype.val (hP ⟨a - b, hmem⟩).symm
    exact Prod.ext ha hp.symm
  · rintro ⟨f, y⟩
    obtain ⟨r, hr, c, hc, rfl⟩ := Submodule.mem_sup.1
      (hC.isCompl.sup_eq_top ▸ Submodule.mem_top : f ∈ u.range ⊔ C)
    obtain ⟨a, rfl⟩ := hr
    refine ⟨(a - (P a : E) + ((eK.symm y : u.ker) : E), eC ⟨c, hc⟩), Prod.ext ?_ ?_⟩
    · have h1 : u (P a : E) = 0 := (P a).2
      have h2 : u ((eK.symm y : u.ker) : E) = 0 := (eK.symm y).2
      simp [h1, h2]
    · simp [hP]

/-- Along a norm continuous path of Fredholm operators, framings of the two ends differ by exactly
one sign, `1` or `-1`: transport of orientations of determinant lines in the usual setting. -/
theorem existsUnique_transportSign_of_isFredholm (D : ℝ → E →L[ℝ] F)
    (hD : ContinuousOn D (Set.Icc 0 1)) (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, (D t).IsFredholm)
    {f0 f1 : Border E F} (h0 : f0.IsFraming (D 0) Set.univ Set.univ (dualForms E))
    (h1 : f1.IsFraming (D 1) Set.univ Set.univ (dualForms E)) :
    ∃! s : ℤ, TransportSign (fun t => ⇑(D t)) Set.univ Set.univ (dualForms E) f0 f1 s ∧
      (s = 1 ∨ s = -1) := by
  choose m n ψ Q hbij using fun (t : Set.Icc (0 : ℝ) 1) =>
    exists_border_of_isFredholm (D t) (hF t t.2)
  let Φ : ∀ (t : Set.Icc (0 : ℝ) 1) (A : E →L[ℝ] F),
      E × (Fin (m t) → ℝ) →L[ℝ] F × (Fin (n t) → ℝ) := fun t A =>
    ContinuousLinearMap.inl ℝ F _ ∘L (A ∘L .fst ℝ E _ + ψ t ∘L .snd ℝ E _) +
      ContinuousLinearMap.inr ℝ F _ ∘L (Q t ∘L .fst ℝ E _)
  have hΦ : ∀ t, Continuous (Φ t) := fun t => by
    simp only [Φ]
    fun_prop
  have hΦx : ∀ t A x, Φ t A x = (A x.1 + ψ t x.2, Q t x.1) := fun t A x => by simp [Φ]
  have hΦb : ∀ t : Set.Icc (0 : ℝ) 1, Function.Bijective (Φ t (D t)) := fun t => by
    simpa only [← hΦx] using hbij t
  let O : Set.Icc (0 : ℝ) 1 → Set (E →L[ℝ] F) := fun t =>
    Φ t ⁻¹' Set.range ((↑) : ((E × (Fin (m t) → ℝ)) ≃L[ℝ] F × (Fin (n t) → ℝ)) → _)
  have hO : ∀ t, IsOpen (O t) := fun t => ContinuousLinearEquiv.isOpen.preimage (hΦ t)
  have hmem : ∀ t : Set.Icc (0 : ℝ) 1, D t ∈ O t := fun t =>
    ⟨ContinuousLinearEquiv.ofBijective (Φ t (D t)) (LinearMap.ker_eq_bot.2 (hΦb t).1)
      (LinearMap.range_eq_top.2 (hΦb t).2), ContinuousLinearMap.ext fun _ => rfl⟩
  choose V hV hVeq using fun t => continuousOn_iff'.1 hD (O t) (hO t)
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hV
    fun s hs => Set.mem_iUnion.2 ⟨⟨s, hs⟩, by
      have : s ∈ V ⟨s, hs⟩ ∩ Set.Icc (0 : ℝ) 1 := hVeq ⟨s, hs⟩ ▸ ⟨hmem ⟨s, hs⟩, hs⟩
      exact this.1⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  let r : Fin (N + 2) → ℝ := fun i => (i : ℝ) / (N + 1)
  have hr : ∀ i, r i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨by positivity, by
    rw [div_le_one hN0]; exact_mod_cast (Nat.lt_succ_iff.1 i.2)⟩
  choose c hc using fun i : Fin (N + 1) => hball (r i.castSucc) (hr _)
  have hgood : ∀ (i : Fin (N + 1)), ∀ t ∈ Set.Icc (r i.castSucc) (r i.succ),
      D t ∈ O (c i) := fun i t ht => by
    have hd : r i.succ - r i.castSucc = 1 / (N + 1) := by simp [r]; ring
    have ht' : t ∈ Metric.ball (r i.castSucc) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hr _).1.trans ht.1, ht.2.trans (hr _).2⟩
    exact (hVeq (c i) ▸ ⟨hc i ht', htI⟩ : t ∈ D ⁻¹' O (c i) ∩ Set.Icc 0 1).1
  let g : Fin (N + 1) → Border E F := fun i =>
    ⟨m (c i), n (c i), fun j => ψ (c i) (Pi.single j 1), fun x => Q (c i) x, 0⟩
  have hext : ∀ i (A : E →L[ℝ] F) x, Border.extend A (g i).ψ (g i).Q (g i).M x = Φ (c i) A x := by
    intro i A x
    rw [hΦx]
    refine Prod.ext ?_ ?_
    · show A x.1 + ∑ j, x.2 j • ψ (c i) (Pi.single j 1) = A x.1 + ψ (c i) x.2
      conv_rhs => rw [pi_eq_sum_univ' x.2]
      simp
    · show Q (c i) x.1 + (0 : Matrix _ _ ℝ).mulVec x.2 = Q (c i) x.1
      simp
  have hfr : ∀ i, ∀ t ∈ Set.Icc (r i.castSucc) (r i.succ),
      (g i).IsFraming (D t) Set.univ Set.univ (dualForms E) := by
    intro i t ht
    obtain ⟨e, he⟩ := hgood i t ht
    refine ⟨fun _ => trivial, fun k => ⟨.proj k ∘L Q (c i), rfl⟩,
      fun a _ b _ => map_add (Q (c i)) a b, fun a b _ => map_smul (Q (c i)) a b,
      fun f _ y => ⟨e.symm (f, y), ⟨trivial, ?_⟩, fun x hx => ?_⟩⟩
    · rw [hext, ← he]
      exact e.apply_symm_apply _
    · rw [e.eq_symm_apply]
      exact (congrArg (fun A : _ →L[ℝ] _ => A x) he).trans ((hext i _ x).symm.trans hx.2)
  have hl : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearOn (⇑(D t)) Set.univ Set.univ := fun t _ =>
    IsLinearOn.univ (D t).toLinearMap.isLinear
  have hcont : ∀ i, ∀ f ∈ (Set.univ : Set F), ∀ y : Fin (g i).n → ℝ,
      ContinuousOn (fun t => (Border.solve (D t) Set.univ (g i).ψ (g i).Q (g i).M (f, y)).2)
          (Set.Icc (r i.castSucc) (r i.succ)) ∧
        ∀ q ∈ dualForms E,
          ContinuousOn (fun t => q (Border.solve (D t) Set.univ (g i).ψ (g i).Q (g i).M (f, y)).1)
            (Set.Icc (r i.castSucc) (r i.succ)) := by
    intro i f _ y
    have hs : ContinuousOn (fun t => Border.solve (D t) Set.univ (g i).ψ (g i).Q (g i).M (f, y))
        (Set.Icc (r i.castSucc) (r i.succ)) := by
      have hinv : ContinuousOn (fun t => (Φ (c i) (D t)).inverse (f, y))
          (Set.Icc (r i.castSucc) (r i.succ)) := by
        intro t ht
        obtain ⟨e, he⟩ := hgood i t ht
        have h : ContinuousAt ContinuousLinearMap.inverse (Φ (c i) (D t)) :=
          he ▸ (contDiffAt_map_inverse (n := 0) e).continuousAt
        have h' : ContinuousWithinAt (fun s => Φ (c i) (D s))
            (Set.Icc (r i.castSucc) (r i.succ)) t :=
          (hΦ (c i)).continuousAt.comp_continuousWithinAt ((hD t ⟨(hr _).1.trans ht.1,
            ht.2.trans (hr _).2⟩).mono (Set.Icc_subset_Icc (hr _).1 (hr _).2))
        exact ((ContinuousLinearMap.apply ℝ _ (f, y)).continuous.continuousAt.comp h).comp_continuousWithinAt
          (f := fun s => Φ (c i) (D s)) h'
      refine hinv.congr fun t ht => ?_
      obtain ⟨e, he⟩ := hgood i t ht
      refine Border.solve_eq ((hfr i t ht).2.2.2.2 f trivial y) ⟨trivial, ?_⟩
      rw [hext, ← he]
      simp only [← he, ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply _
    exact ⟨continuous_snd.comp_continuousOn hs, fun q ⟨φ, hφ⟩ =>
      hφ ▸ (φ.continuous.comp continuous_fst).comp_continuousOn hs⟩
  have h : TransportSign (fun t => ⇑(D t)) Set.univ Set.univ (dualForms E) f0 f1 _ :=
    ⟨hl, N, r, g, by simp [r], by simp [r, div_self hN0.ne'],
      fun a b hab => div_lt_div_of_pos_right (by exact_mod_cast hab) hN0, hfr, hcont, rfl⟩
  have hu := TransportSign.isUnit (U0 := (⊤ : Submodule ℝ E)) (T0 := (⊤ : Submodule ℝ F))
    (fun t ht => (hl t ht).isLinearMap) h h0 h1
  exact ⟨_, ⟨h, Int.isUnit_iff.1 hu⟩, fun s hs => hs.1.eq_sign h⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- The framings that transport uses exist for every Fredholm operator. -/
theorem exists_isFraming_of_isFredholm (u : E →L[ℝ] F) (hu : u.IsFredholm) :
    ∃ b : Border E F, b.IsFraming u Set.univ Set.univ (dualForms E) := by
  obtain ⟨m, n, ψ, Q, hb⟩ := exists_border_of_isFredholm u hu
  refine ⟨⟨m, n, fun j => ψ (Pi.single j 1), fun x => Q x, 0⟩, fun _ => trivial,
    fun k => ⟨.proj k ∘L Q, rfl⟩, fun a _ b _ => map_add Q a b, fun a b _ => map_smul Q a b,
    fun f _ y => ?_⟩
  have hext : ∀ x, Border.extend u (fun j => ψ (Pi.single j 1)) (fun x => Q x)
      (0 : Matrix (Fin n) (Fin m) ℝ) x = (u x.1 + ψ x.2, Q x.1) := fun x => by
    refine Prod.ext ?_ (by simp [Border.extend])
    show u x.1 + ∑ j, x.2 j • ψ (Pi.single j 1) = u x.1 + ψ x.2
    conv_rhs => rw [pi_eq_sum_univ' x.2]
    simp
  obtain ⟨x, hx, hx'⟩ := hb.existsUnique (f, y)
  exact ⟨x, ⟨trivial, (hext x).trans hx⟩, fun z hz => hx' z ((hext z).symm.trans hz.2)⟩

omit [CompleteSpace E] [CompleteSpace F] in
/-- A linear map with a framing has a kernel of dimension at most the number of its equations. -/
theorem finiteDimensional_ker_of_isFraming {u : E →ₗ[ℝ] F} {b : Border E F} {Q0 : Set (E → ℝ)}
    (hb : b.IsFraming u Set.univ Set.univ Q0) :
    FiniteDimensional ℝ (LinearMap.ker u) ∧ Module.finrank ℝ (LinearMap.ker u) ≤ b.n := by
  obtain ⟨-, -, ha, hs, hsol⟩ := hb
  let L : LinearMap.ker u →ₗ[ℝ] Fin b.n → ℝ :=
    { toFun := fun x => b.Q x
      map_add' := fun x y => ha _ trivial _ trivial
      map_smul' := fun c x => hs c _ trivial }
  have hL : Function.Injective L := fun x y h => by
    obtain ⟨z, -, hz⟩ := hsol 0 trivial (L x)
    have hx := hz ((x : E), 0) ⟨trivial, Prod.ext (by simp [Border.extend, x.2])
      (by simp [Border.extend]; rfl)⟩
    have hy := hz ((y : E), 0) ⟨trivial, Prod.ext (by simp [Border.extend, y.2])
      (by simp [Border.extend, h]; rfl)⟩
    exact Subtype.ext (congrArg Prod.fst (hx.trans hy.symm))
  exact ⟨FiniteDimensional.of_injective L hL,
    (LinearMap.finrank_le_finrank_of_injective hL).trans (by simp)⟩

end Fredholm

end FramingSanity

end SingularInstanton

end

/-
An almost complex structure of the hyperboloid form adapted to the quaternions.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Flow

/-!
# The adapted structure of the hyperboloid form

With `v = (z, w)`, `w = ξ + i η`, a point of the hyperboloid and `j v = (-w̄, z̄)`, the vectors
`e₁ = j v - 2 η y v` and `e₂ = i j v + 2 η x v`, where `z = x + i y`, span the contact plane and
`dα (e₁, e₂) = 2 (1 + 2 η²)`.  The structure with `e₁ ↦ e₂ ↦ -e₁` is compatible and agrees with
`Hyperboloid.structureMap` on the sphere `η = 0`.

## Main definitions

* `EmbeddedContact.Hyperboloid.level₃`: the coordinate `ξ`.
* `EmbeddedContact.Hyperboloid.adaptedFrame₁`, `adaptedFrame₂`: the two vectors.
* `EmbeddedContact.Hyperboloid.adaptedStructure`: the structure.
-/

open scoped Manifold ContDiff Topology
open Set Module Filter Manifold3 Manifold3.RadialForm

noncomputable section

namespace EmbeddedContact.Hyperboloid

/-- The coordinate `ξ`. -/
def level₃ (p : Space3) : ℝ := root (p 2) * (1 - radiusSq p) / (1 + radiusSq p)

/-- The real part of `z`. -/
def zetaRe (p : Space3) : ℝ := 2 * root (p 2) * p 0 / (1 + radiusSq p)

/-- The imaginary part of `z`. -/
def zetaIm (p : Space3) : ℝ := 2 * root (p 2) * p 1 / (1 + radiusSq p)

/-- The number `1 + 2 η²`. -/
def stretch (p : Space3) : ℝ := 1 + 2 * p 2 ^ 2

theorem stretch_pos (p : Space3) : 0 < stretch p := by
  unfold stretch
  positivity

theorem sq_zeta (p : Space3) :
    zetaRe p ^ 2 + zetaIm p ^ 2 = 1 + p 2 ^ 2 - level₃ p ^ 2 := by
  have h := (one_add_radiusSq_pos p).ne'
  simp only [zetaRe, zetaIm, level₃]
  field_simp
  simp only [radiusSq]
  linear_combination (1 + (p 0 ^ 2 + p 1 ^ 2)) ^ 2 * sq_root (p 2)

theorem level₃_sq_le (p : Space3) : level₃ p ^ 2 ≤ 1 + p 2 ^ 2 := by
  nlinarith [sq_zeta p, sq_nonneg (zetaRe p), sq_nonneg (zetaIm p)]

/-- The vector of the tangent space with given `dz`, `dη` and `dξ`. -/
def liftVector (p : Space3) (dx dy dh dl : ℝ) : Space3 :=
  !₂[(1 + radiusSq p) / (2 * root (p 2)) * (dx - p 0 * (p 2 * dh / root (p 2) + dl)),
    (1 + radiusSq p) / (2 * root (p 2)) * (dy - p 1 * (p 2 * dh / root (p 2) + dl)), dh]

/-- The first vector. -/
def adaptedFrame₁ (p : Space3) : Space3 :=
  liftVector p (-level₃ p - 2 * p 2 * zetaIm p * zetaRe p) (p 2 - 2 * p 2 * zetaIm p ^ 2)
    (-zetaIm p * stretch p) (zetaRe p - 2 * p 2 * level₃ p * zetaIm p)

/-- The second vector. -/
def adaptedFrame₂ (p : Space3) : Space3 :=
  liftVector p (-p 2 + 2 * p 2 * zetaRe p ^ 2) (-level₃ p + 2 * p 2 * zetaRe p * zetaIm p)
    (zetaRe p * stretch p) (zetaIm p + 2 * p 2 * level₃ p * zetaRe p)

theorem form_adaptedFrame₁ (p : Space3) : form p (fun _ => adaptedFrame₁ p) = 0 := by
  have hD := (one_add_radiusSq_pos p).ne'
  have hN := (root_pos (p 2)).ne'
  rw [form_eq]
  simp [coeff, adaptedFrame₁, liftVector, level₃, zetaRe, zetaIm, stretch]
  field_simp
  simp only [radiusSq]
  have := sq_root (p 2)
  grobner

theorem form_adaptedFrame₂ (p : Space3) : form p (fun _ => adaptedFrame₂ p) = 0 := by
  have hD := (one_add_radiusSq_pos p).ne'
  have hN := (root_pos (p 2)).ne'
  rw [form_eq]
  simp [coeff, adaptedFrame₂, liftVector, level₃, zetaRe, zetaIm, stretch]
  field_simp
  have := sq_root (p 2)
  simp only [radiusSq]
  grobner

theorem density_mul_triple_frame (p : Space3) :
    density p * triple (reeb p) (adaptedFrame₁ p) (adaptedFrame₂ p) = 2 * stretch p := by
  have hD := (one_add_radiusSq_pos p).ne'
  have hN := (root_pos (p 2)).ne'
  simp [density, triple, reeb, adaptedFrame₁, adaptedFrame₂, liftVector, level₃, zetaRe, zetaIm,
    stretch]
  field_simp
  have := sq_root (p 2)
  simp only [radiusSq]
  grobner

/-- The differential of the coordinate `ξ`. -/
def levelDeriv (p : Space3) : Space3 →L[ℝ] ℝ :=
  (p 2 / root (p 2) * (1 - radiusSq p) / (1 + radiusSq p)) • EuclideanSpace.proj (2 : Fin 3) +
    (-4 * root (p 2) * p 0 / (1 + radiusSq p) ^ 2) • EuclideanSpace.proj (0 : Fin 3) +
    (-4 * root (p 2) * p 1 / (1 + radiusSq p) ^ 2) • EuclideanSpace.proj (1 : Fin 3)

theorem hasFDerivAt_level₃ (p : Space3) : HasFDerivAt level₃ (levelDeriv p) p := by
  have hp : ∀ j : Fin 3, HasFDerivAt (fun q : Space3 => q j)
      (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ) p := fun j =>
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).hasFDerivAt
  have hD := (one_add_radiusSq_pos p).ne'
  have hN := (hasDerivAt_root (p 2)).comp_hasFDerivAt p (hp 2)
  have hu := ((hp 0).pow 2).fun_add ((hp 1).pow 2)
  have hinv := (hasDerivAt_inv hD).comp_hasFDerivAt p (hu.const_add 1)
  refine (((hN.mul (hu.const_sub 1)).mul hinv).congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun q => by simp [level₃, radiusSq, div_eq_mul_inv])
  ext v
  simp only [radiusSq] at hD
  simp [levelDeriv, radiusSq]
  field_simp
  ring

theorem levelDeriv_reeb (p : Space3) : levelDeriv p (reeb p) = p 2 := by
  have hD := (one_add_radiusSq_pos p).ne'
  have hN := (root_pos (p 2)).ne'
  simp [levelDeriv, reeb]
  field_simp
  simp only [radiusSq]
  have := sq_root (p 2)
  grobner

theorem levelDeriv_adaptedFrame₁ (p : Space3) :
    levelDeriv p (adaptedFrame₁ p) = zetaRe p - 2 * p 2 * level₃ p * zetaIm p := by
  have hD := (one_add_radiusSq_pos p).ne'
  have hN := (root_pos (p 2)).ne'
  simp [levelDeriv, adaptedFrame₁, liftVector, level₃, zetaRe, zetaIm, stretch]
  field_simp
  simp only [radiusSq]
  have := sq_root (p 2)
  grobner

theorem levelDeriv_adaptedFrame₂ (p : Space3) :
    levelDeriv p (adaptedFrame₂ p) = zetaIm p + 2 * p 2 * level₃ p * zetaRe p := by
  have hD := (one_add_radiusSq_pos p).ne'
  have hN := (root_pos (p 2)).ne'
  simp [levelDeriv, adaptedFrame₂, liftVector, level₃, zetaRe, zetaIm, stretch]
  field_simp
  simp only [radiusSq]
  have := sq_root (p 2)
  grobner

theorem adaptedFrame₁_two (p : Space3) : adaptedFrame₁ p 2 = -zetaIm p * stretch p := by
  simp [adaptedFrame₁, liftVector]

theorem adaptedFrame₂_two (p : Space3) : adaptedFrame₂ p 2 = zetaRe p * stretch p := by
  simp [adaptedFrame₂, liftVector]

theorem reeb_two_eq (p : Space3) : reeb p 2 = level₃ p := reeb_two p

/-- The coefficient of the first vector in a tangent vector. -/
def frameCoord₁ (p v : Space3) : ℝ :=
  density p * triple (reeb p) v (adaptedFrame₂ p) / (2 * stretch p)

/-- The coefficient of the second vector in a tangent vector. -/
def frameCoord₂ (p v : Space3) : ℝ :=
  density p * triple (reeb p) (adaptedFrame₁ p) v / (2 * stretch p)

/-- A vector is its Reeb part plus its parts along the frame. -/
theorem eq_frame_sum (p v : Space3) :
    v = form p (fun _ => v) • reeb p + frameCoord₁ p v • adaptedFrame₁ p +
      frameCoord₂ p v • adaptedFrame₂ p := by
  have hρ := density_pos p
  have hK := stretch_pos p
  set A := adaptedFrame₁ p
  set B := adaptedFrame₂ p
  set R := reeb p
  have ht : density p * triple R A B = 2 * stretch p := density_mul_triple_frame p
  have hne : triple R A B ≠ 0 := fun h => by rw [h, mul_zero] at ht; linarith
  have hc : ∀ i, triple R A B * v i =
      triple v A B * R i + triple R v B * A i + triple R A v * B i := fun i => by
    fin_cases i <;> simp [triple] <;> ring
  have hα : triple v A B = form p (fun _ => v) * triple R A B := by
    have hA := form_adaptedFrame₁ p
    have hB := form_adaptedFrame₂ p
    have hR := form_reeb p
    rw [form_eq] at hA hB hR ⊢
    linear_combination -coeff 0 p * hc 0 - coeff 1 p * hc 1 - coeff 2 p * hc 2 -
      triple v A B * hR - triple R v B * hA - triple R A v * hB
  ext i
  have hρ0 := hρ.ne'
  simp [frameCoord₁, frameCoord₂, ← ht]
  field_simp
  linear_combination hc i + R i * hα

/-- The adapted almost complex structure on a vector. -/
def adaptedTurn (p v : Space3) : Space3 :=
  frameCoord₁ p v • adaptedFrame₂ p - frameCoord₂ p v • adaptedFrame₁ p

/-- The adapted almost complex structure. -/
def adaptedStructure (p : Space3) : TangentSpace (𝓡 3) p →L[ℝ] TangentSpace (𝓡 3) p :=
  show Space3 →L[ℝ] Space3 from LinearMap.toContinuousLinearMap
    { toFun := adaptedTurn p
      map_add' := fun u v => by
        ext i
        simp [adaptedTurn, frameCoord₁, frameCoord₂, triple]
        ring
      map_smul' := fun c v => by
        ext i
        simp [adaptedTurn, frameCoord₁, frameCoord₂, triple]
        ring }

theorem form_adaptedTurn (p v : Space3) : form p (fun _ => adaptedTurn p v) = 0 := by
  have hA := form_adaptedFrame₁ p
  have hB := form_adaptedFrame₂ p
  rw [form_eq] at hA hB ⊢
  simp [adaptedTurn]
  linear_combination frameCoord₁ p v * hB - frameCoord₂ p v * hA

theorem adaptedTurn_reeb (p : Space3) : adaptedTurn p (reeb p) = 0 := by
  have h1 : frameCoord₁ p (reeb p) = 0 := by simp [frameCoord₁, triple]; ring_nf; simp
  have h2 : frameCoord₂ p (reeb p) = 0 := by simp [frameCoord₂, triple]; ring_nf; simp
  simp [adaptedTurn, h1, h2]

theorem frameCoord_adaptedTurn (p v : Space3) :
    frameCoord₁ p (adaptedTurn p v) = -frameCoord₂ p v ∧
      frameCoord₂ p (adaptedTurn p v) = frameCoord₁ p v := by
  have hK := (stretch_pos p).ne'
  have ht := density_mul_triple_frame p
  simp only [adaptedTurn]
  constructor
  · conv_lhs => rw [frameCoord₁]
    rw [div_eq_iff (mul_ne_zero two_ne_zero hK), ← ht]
    simp [triple]
    ring
  · conv_lhs => rw [frameCoord₂]
    rw [div_eq_iff (mul_ne_zero two_ne_zero hK), ← ht]
    simp [triple]
    ring

theorem adaptedTurn_adaptedTurn {p v : Space3} (hv : form p (fun _ => v) = 0) :
    adaptedTurn p (adaptedTurn p v) = -v := by
  conv_rhs => rw [eq_frame_sum p v, hv, zero_smul, zero_add]
  rw [adaptedTurn, (frameCoord_adaptedTurn p v).1, (frameCoord_adaptedTurn p v).2]
  module

/-- The exterior derivative in the frame. -/
theorem extDeriv_form_frame (p u v : Space3) :
    Manifold.extDeriv (𝓡 3) form p ![u, v] = 2 * stretch p *
      (frameCoord₁ p u * frameCoord₂ p v - frameCoord₂ p u * frameCoord₁ p v) := by
  rw [← density_mul_triple_frame p]
  refine (extDeriv_form p u v).trans ?_
  conv_lhs => rw [eq_frame_sum p u, eq_frame_sum p v]
  simp [triple]
  ring

theorem extDeriv_adaptedTurn (p v : Space3) :
    Manifold.extDeriv (𝓡 3) form p ![v, adaptedTurn p v] =
      2 * stretch p * (frameCoord₁ p v ^ 2 + frameCoord₂ p v ^ 2) := by
  rw [extDeriv_form_frame, (frameCoord_adaptedTurn p v).1, (frameCoord_adaptedTurn p v).2]
  ring

theorem contDiff_adaptedTurn (v : Space3) : ContDiff ℝ ∞ fun p => adaptedTurn p v := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : Space3 => p j := fun j =>
    (EuclideanSpace.proj j : Space3 →L[ℝ] ℝ).contDiff
  have hN : ContDiff ℝ ∞ fun p : Space3 => root (p 2) := contDiff_root.comp (hp 2)
  have hu : ContDiff ℝ ∞ radiusSq := ((hp 0).pow 2).add ((hp 1).pow 2)
  have hd : ContDiff ℝ ∞ fun p => 1 + radiusSq p := contDiff_const.add hu
  have hd0 : ∀ p, 1 + radiusSq p ≠ 0 := fun p => (one_add_radiusSq_pos p).ne'
  have hl : ContDiff ℝ ∞ level₃ := (hN.mul (contDiff_const.sub hu)).div hd hd0
  have hx : ContDiff ℝ ∞ zetaRe := ((contDiff_const.mul hN).mul (hp 0)).div hd hd0
  have hy : ContDiff ℝ ∞ zetaIm := ((contDiff_const.mul hN).mul (hp 1)).div hd hd0
  have hK : ContDiff ℝ ∞ stretch := contDiff_const.add (contDiff_const.mul ((hp 2).pow 2))
  have hL : ∀ {a b c d : Space3 → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ c →
      ContDiff ℝ ∞ d → ∀ i, ContDiff ℝ ∞ fun p => liftVector p (a p) (b p) (c p) (d p) i := by
    intro a b c d ha hb hc hd' i
    have hk := hd.div (contDiff_const.mul hN) fun p => mul_ne_zero two_ne_zero (root_pos _).ne'
    have hs := (((hp 2).mul hc).div hN fun p => (root_pos _).ne').add hd'
    fin_cases i
    · exact hk.mul (ha.sub ((hp 0).mul hs))
    · exact hk.mul (hb.sub ((hp 1).mul hs))
    · exact hc
  have h2 : ∀ {f : Space3 → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => 2 * p 2 * f p :=
    fun hf => (contDiff_const.mul (hp 2)).mul hf
  have hA : ∀ i, ContDiff ℝ ∞ fun p => adaptedFrame₁ p i :=
    hL (hl.neg.sub (((contDiff_const.mul (hp 2)).mul hy).mul hx))
      ((hp 2).sub (h2 (hy.pow 2))) (hy.neg.mul hK)
      (hx.sub (((contDiff_const.mul (hp 2)).mul hl).mul hy))
  have hB : ∀ i, ContDiff ℝ ∞ fun p => adaptedFrame₂ p i :=
    hL ((hp 2).neg.add (h2 (hx.pow 2)))
      (hl.neg.add (((contDiff_const.mul (hp 2)).mul hx).mul hy)) (hx.mul hK)
      (hy.add (((contDiff_const.mul (hp 2)).mul hl).mul hx))
  have hR : ∀ i, ContDiff ℝ ∞ fun p => reeb p i := fun i => by
    fin_cases i
    · exact (hp 1).neg.sub (((hp 0).mul (hp 2)).div hN fun p => (root_pos _).ne')
    · exact (hp 0).sub (((hp 1).mul (hp 2)).div hN fun p => (root_pos _).ne')
    · exact hl
  have hρ : ContDiff ℝ ∞ density :=
    (contDiff_const.mul hN).div (hd.pow 2) fun p => pow_ne_zero 2 (hd0 p)
  have hc : ∀ {F G : Space3 → Space3}, (∀ i, ContDiff ℝ ∞ fun p => F p i) →
      (∀ i, ContDiff ℝ ∞ fun p => G p i) →
      ContDiff ℝ ∞ fun p => density p * triple (reeb p) (F p) (G p) / (2 * stretch p) :=
    fun hF hG => (hρ.mul ((((hR 0).mul (((hF 1).mul (hG 2)).sub ((hF 2).mul (hG 1)))).add
      ((hR 1).mul (((hF 2).mul (hG 0)).sub ((hF 0).mul (hG 2))))).add
        ((hR 2).mul (((hF 0).mul (hG 1)).sub ((hF 1).mul (hG 0)))))).div
      (contDiff_const.mul hK) fun p => mul_ne_zero two_ne_zero (stretch_pos p).ne'
  rw [contDiff_euclidean]
  intro i
  have h1 : ContDiff ℝ ∞ fun p => frameCoord₁ p v := hc (fun _ => contDiff_const) hB
  have h2' : ContDiff ℝ ∞ fun p => frameCoord₂ p v := hc hA (fun _ => contDiff_const)
  simpa [adaptedTurn] using (h1.mul (hB i)).sub (h2'.mul (hA i))

/-- The adapted structure is compatible. -/
theorem isCompatibleStructure_adaptedStructure :
    IsCompatibleStructure form adaptedStructure := by
  refine ⟨fun x₀ => ?_, fun p v hv => ?_, form_adaptedTurn, fun p v hv =>
    ⟨adaptedTurn_adaptedTurn hv, fun hv0 => ?_⟩⟩
  · have h : ContDiff ℝ ∞ fun p : Space3 =>
        (show Space3 →L[ℝ] Space3 from adaptedStructure p) :=
      contDiff_clm_apply_iff.2 contDiff_adaptedTurn
    refine h.contDiffOn.congr fun z _ => ?_
    simp [tangentCoordChange]
    rfl
  · have e : v = reeb p := eq_reeb hv
    exact (congrArg (adaptedTurn p) e).trans (adaptedTurn_reeb p)
  · refine lt_of_lt_of_eq ?_ (extDeriv_adaptedTurn p v).symm
    refine mul_pos (mul_pos two_pos (stretch_pos p))
      (lt_of_le_of_ne (by positivity) fun h => hv0 ?_)
    have h1 : frameCoord₁ p v = 0 := by nlinarith [sq_nonneg (frameCoord₂ p v)]
    have h2 : frameCoord₂ p v = 0 := by nlinarith [sq_nonneg (frameCoord₁ p v)]
    rw [eq_frame_sum p v]
    erw [hv]
    simp [h1, h2]
    rfl

/-- On the sphere `η = 0` the adapted structure is the first one. -/
theorem adaptedTurn_eq_turn {p : Space3} (hp : p 2 = 0) (v : Space3) :
    adaptedTurn p v = turn p v := by
  have hD := (one_add_radiusSq_pos p).ne'
  have hn : normalNorm p = 1 := by
    rw [normalNorm, Real.sqrt_eq_one]
    simp [normal, coeff, scale, hp, root_zero]
    field_simp
    simp only [radiusSq]
    ring
  have ht : turn p (adaptedFrame₁ p) = adaptedFrame₂ p := by
    ext i
    fin_cases i <;> simp [turn, planar, form_adaptedFrame₁, hn] <;>
      simp [normal, coeff, scale, adaptedFrame₁, adaptedFrame₂, liftVector, level₃, zetaRe,
        zetaIm, stretch, hp, root_zero] <;> field_simp <;> simp only [radiusSq] <;> ring
  have ht' : turn p (adaptedFrame₂ p) = -adaptedFrame₁ p := by
    rw [← ht, turn_turn (form_adaptedFrame₁ p)]
  have lin : ∀ (r a b : ℝ) (x y z : Space3),
      turn p (r • x + a • y + b • z) = r • turn p x + a • turn p y + b • turn p z :=
    fun r a b x y z => by
      ext i
      fin_cases i <;> simp [turn, planar, form_eq] <;> ring
  conv_rhs => rw [eq_frame_sum p v, lin, turn_reeb, smul_zero, zero_add, ht, ht']
  rw [adaptedTurn]
  module

end EmbeddedContact.Hyperboloid

end

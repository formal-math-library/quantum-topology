/-
Tests for flattenings of glued tetrahedra.
-/
import Canon.FurtherNotions.GluingFlattening
import Canon.RingTheory.KTheory.StrongFlattening.Sanity

/-!
# Tests for flattenings of glued tetrahedra

The log-parameters at the three edges from a vertex, passed in turn, add up to zero; backwards a
path has the opposite log-parameter, and its exponential is, up to sign, the product of the
cross-ratios at the edges passed. The strong flattenings are the flattenings for which all these
log-parameters in the links of the vertices are zero. On the double of a tetrahedron equal
flattenings are a flattening, and neither the signs, nor one of the integers can be changed, even by
two. On the two tetrahedra of the figure-eight knot there is a flattening that is not strong.
-/

namespace GluingFlatteningSanity

open FlattenedBloch OrderedGluingSanity FurtherNotions StrongFlatteningSanity

variable (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (F : Fin K.numTet → Flattening)

/-- At the vertex `0` the passage from the triangle `1` to the triangle `2` goes round the edge `03`
counterclockwise, whose log-parameter is `-log (1 - z) + q π i`. -/
theorem linkLogParam_passage (t : Fin K.numTet) (hε : ε t = 1 ∨ ε t = -1) :
    linkLogParam K ε F ![(t, 1, 2)] (fun _ => 0) =
      -Complex.log (1 - (F t).z.1) + (F t).q * Real.pi * Complex.I := by
  have h : OrderedGluing.fourth 0 1 2 = 3 ∧ OrderedGluing.cornerSign 1 0 1 2 = 1 ∧
      OrderedGluing.cornerSign (-1) 0 1 2 = -1 := by decide
  rcases hε with e | e <;>
    simp [linkLogParam, e, h, Flattening.edgeParam, edgePair, Flattening.logParam]

/-- The three edges from a vertex of a tetrahedron, passed in turn, have log-parameters with sum
zero. -/
theorem linkLogParam_triangle (hε : ∀ t, ε t = 1 ∨ ε t = -1) (t : Fin K.numTet) (a i j k : Fin 4)
    (h : [a, i, j, k].Nodup) :
    linkLogParam K ε F ![(t, i, j), (t, j, k), (t, k, i)] (fun _ => a) = 0 := by
  simp only [linkLogParam, Fin.sum_univ_three, StrongFlattening.cornerSign_smul_smul (hε _)]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨hi, hj, hk⟩, ⟨hij, hik⟩, hjk, -⟩ := h
  show OrderedGluing.cornerSign 1 a i j • (F t).edgeParam a (OrderedGluing.fourth a i j) +
    OrderedGluing.cornerSign 1 a j k • (F t).edgeParam a (OrderedGluing.fourth a j k) +
    OrderedGluing.cornerSign 1 a k i • (F t).edgeParam a (OrderedGluing.fourth a k i) = 0
  rw [StrongFlattening.cornerSign_smul_edgeParam _ hi hj hij,
    StrongFlattening.cornerSign_smul_edgeParam _ hj hk hjk,
    StrongFlattening.cornerSign_smul_edgeParam _ hk hi (Ne.symm hik)]
  ring

/-- The path in the opposite direction has the opposite log-parameter. -/
theorem linkLogParam_reverse {m : ℕ} (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4)
    (a : Fin m → Fin 4) :
    linkLogParam K ε F (fun k => ((γ k.rev).1, (γ k.rev).2.2, (γ k.rev).2.1)) (a ∘ Fin.rev) =
      -linkLogParam K ε F γ a := by
  have h : ∀ e a i j, OrderedGluing.cornerSign e a j i = -OrderedGluing.cornerSign e a i j ∧
      OrderedGluing.fourth a j i = OrderedGluing.fourth a i j := fun e a i j => by
    have : ∀ a i j, OrderedGluing.cornerSign 1 a j i = -OrderedGluing.cornerSign 1 a i j ∧
      OrderedGluing.fourth a j i = OrderedGluing.fourth a i j := by decide
    simpa [OrderedGluing.cornerSign, ← mul_neg] using
      And.intro (congrArg (e * ·) (this a i j).1) (this a i j).2
  rw [linkLogParam, linkLogParam, ← Finset.sum_neg_distrib]
  exact (Equiv.sum_comp Fin.revPerm fun k =>
    OrderedGluing.cornerSign (ε (γ k).1) (a k) (γ k).2.2 (γ k).2.1 • ε (γ k).1 •
      (F (γ k).1).edgeParam (a k) (OrderedGluing.fourth (a k) (γ k).2.2 (γ k).2.1)).trans
    (Finset.sum_congr rfl fun k _ => by rw [(h _ _ _ _).1, (h 0 _ _ _).2, neg_smul])

/-- **Strong flattenings** are the flattenings with log-parameter zero along every closed normal
path in the link of a vertex. -/
theorem isStrongFlattening_iff :
    IsStrongFlattening K ε F ↔ IsFlattening K ε (fun t => (F t).z) F ∧
      ∀ (m : ℕ) (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) (a : Fin m → Fin 4),
        K.IsLinkCurve γ a → linkLogParam K ε F γ a = 0 := by
  constructor
  · intro h
    refine ⟨⟨h.1, fun _ => rfl, h.2.1, fun m => ?_⟩, fun m => ?_⟩ <;> cases m
    · exact fun _ _ _ => rfl
    · exact h.2.2.2 _
    · exact fun _ _ _ => rfl
    · exact h.2.2.1 _
  · exact fun h => ⟨h.1.1, h.1.2.2.1, fun m => h.2 (m + 1), fun m => h.1.2.2.2 (m + 1)⟩

/-- The double with one flattening on both tetrahedra and opposite signs is flattened. -/
theorem isFlattening_double (G : Flattening) :
    IsFlattening double signs (fun _ => G.z) fun _ => G :=
  ((isStrongFlattening_iff _ _ _).1 (isStrongFlattening_double G).1).1

/-- It is not flattened so for other shapes. -/
theorem not_isFlattening_other_shape (G : Flattening) (z : PreBloch.Shape) (hz : z ≠ G.z) :
    ¬ IsFlattening double signs (fun _ => z) fun _ => G :=
  fun h => hz (h.2.1 sheet₀).symm

/-- Changing the first integer on one of the two tetrahedra destroys the flattening: the
log-parameter round the edge `01` is then `π i`. -/
theorem not_isFlattening_double (G : Flattening) :
    ¬ IsFlattening double signs (fun _ => G.z)
      (fun t => if t = sheet₀ then ⟨G.z, G.p + 1, G.q⟩ else G) := by
  classical
  intro h
  have h' := h.2.2.1 (sheet₀, 0, 1) (by decide : (0 : Fin 4) < 1)
  rw [edgeClass sheet₀ 0 1 (by decide),
    Finset.sum_pair (fun h => sheet_spec.2.1 (Prod.ext_iff.1 h).1)] at h'
  simp [sheet_spec.2.1.symm, sheet_spec.2.2.1, sheet_spec.2.2.2.1, Flattening.edgeParam, edgePair,
    Flattening.logParam, add_mul] at h'
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
    (by linear_combination h')

/-- Nor can it be changed by two: all parities stay the same then, but the log-parameter round the
edge `01` is `2 π i`, not zero. -/
theorem not_isFlattening_double_two (G : Flattening) :
    ¬ IsFlattening double signs (fun _ => G.z)
      (fun t => if t = sheet₀ then ⟨G.z, G.p + 2, G.q⟩ else G) := by
  classical
  intro h
  have h' := h.2.2.1 (sheet₀, 0, 1) (by decide : (0 : Fin 4) < 1)
  rw [edgeClass sheet₀ 0 1 (by decide),
    Finset.sum_pair (fun h => sheet_spec.2.1 (Prod.ext_iff.1 h).1)] at h'
  simp [sheet_spec.2.1.symm, sheet_spec.2.2.1, sheet_spec.2.2.2.1, Flattening.edgeParam, edgePair,
    Flattening.logParam, add_mul] at h'
  exact Complex.two_pi_I_ne_zero (by linear_combination h')

/-- The weights `2, -2` are no signs of an orientation, so they give no flattening. -/
theorem not_isFlattening_doubled_signs (G : Flattening) :
    ¬ IsFlattening double (![2, -2] : Fin 2 → ℤ) (fun _ => G.z) (fun _ => G) := fun h => by
  simpa using h.1.1 (0 : Fin 2)

/-- A tetrahedron whose triangles `2` and `3` are glued to each other, so that it closes round its
edge `01`, is not flattened when the parity there is odd. -/
theorem not_isFlattening_of_odd_ring (t : Fin K.numTet) (h : K.partner (t, 2) = (t, 3))
    (hp : Odd (F t).p) : ¬ IsFlattening K ε (fun t => (F t).z) F := by
  intro hF
  have h' := hF.2.2.2 1 (fun _ => (t, 3, 2)) (fun _ => h) fun _ => show (3 : Fin 4) ≠ 2 by decide
  have e : (((F t).p : ℤ) : ZMod 2) = 0 := by
    simpa [Flattening.edgeParity, edgePair, Flattening.parity] using h'
  rw [(ZMod.intCast_eq_one_iff_odd).2 hp] at e
  exact one_ne_zero e

variable {K ε F} in
open Classical in
/-- A flattening stays one if its integers are changed by even numbers whose signed sums round the
edges of the gluing are zero. -/
theorem isFlattening_add {z : Fin K.numTet → PreBloch.Shape} {G : Fin K.numTet → Flattening}
    (hG : IsFlattening K ε z G) (hz : ∀ t, (F t).z = z t)
    (d : Fin K.numTet → Fin 3 → ℤ) (hd : ∀ t k, Even (d t k))
    (hF : ∀ t k, (F t).parity k = (G t).parity k + d t k ∧
      (F t).logParam k = (G t).logParam k + d t k • (Real.pi * Complex.I))
    (hs : ∀ e : Fin K.numTet × Fin 4 × Fin 4, e.2.1 < e.2.2 →
      ∑ e' with K.EdgeGlued e e', ε e'.1 * d e'.1 (edgePair e'.2.1 e'.2.2) = 0) :
    IsFlattening K ε z F := by
  refine ⟨hG.1, hz, fun e he => ?_, fun m γ hγ hij => ?_⟩
  · simp only [Flattening.edgeParam, (hF _ _).2, smul_add, smul_smul, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, hs e he, zero_smul, add_zero]
    exact hG.2.2.1 e he
  · simp only [Flattening.edgeParity, (hF _ _).1, (ZMod.intCast_eq_zero_iff_even).2 (hd _ _),
      add_zero]
    exact hG.2.2.2 m γ hγ hij

/-- **A flattening that is not strong.** The regular ideal tetrahedra `(ω; -2, 1)` and `(ω̄; 0, 3)`,
`ω = e^(πi/3)`, flatten the figure-eight gluing, but a closed path in the link of its vertex has a
log-parameter that is not zero. -/
theorem isFlattening_figureEight (F : Fin figureEight.numTet → Flattening)
    (h₀ : (F (0 : Fin 2)).z.1 = Complex.exp (Real.pi / 3 * Complex.I))
    (h₁ : (F (1 : Fin 2)).z.1 = Complex.exp (-(Real.pi / 3 * Complex.I)))
    (p₀ : (F (0 : Fin 2)).p = -2) (q₀ : (F (0 : Fin 2)).q = 1) (p₁ : (F (1 : Fin 2)).p = 0)
    (q₁ : (F (1 : Fin 2)).q = 3) :
    IsFlattening figureEight (![1, -1] : Fin 2 → ℤ) (fun t => (F t).z) F ∧
      ¬ IsStrongFlattening figureEight (![1, -1] : Fin 2 → ℤ) F := by
  refine ⟨?_, not_isStrongFlattening_figureEight F h₀ h₁ p₀ q₀ p₁ q₁⟩
  let G : Fin 2 → Flattening := ![⟨(F (0 : Fin 2)).z, 0, -1⟩, ⟨(F (1 : Fin 2)).z, 0, 1⟩]
  let d : Fin 2 → Fin 3 → ℤ := ![![-2, 2, 0], ![0, 2, -2]]
  have hz : ∀ t : Fin 2, (G t).z = (F t).z := by
    intro t
    fin_cases t <;> rfl
  have hG := ((isStrongFlattening_iff figureEight _ G).1
    (isStrongFlattening_figureEight G h₀ h₁ rfl rfl rfl rfl)).1
  refine isFlattening_add (G := G) ⟨hG.1, hz, hG.2.2⟩ (fun _ => rfl) d ?_ ?_ fun e he => ?_
  · exact (by decide : ∀ (t : Fin 2) (k : Fin 3), Even (d t k))
  · show ∀ (t : Fin 2) (k : Fin 3), _
    intro t k
    fin_cases t <;> fin_cases k <;> refine ⟨?_, ?_⟩ <;>
      simp [G, d, Flattening.logParam, Flattening.parity, p₀, q₀, p₁, q₁] <;>
      first | decide | ring
  · have hd : ∀ e : Fin 2 × Fin 4 × Fin 4, e.2.1 < e.2.2 → ∑ e' : Fin 2 × Fin 4 × Fin 4 with
        e'.2.1 < e'.2.2 ∧ NormalPathSanity.inFirstClass e = NormalPathSanity.inFirstClass e',
          (![1, -1] : Fin 2 → ℤ) e'.1 * d e'.1 (edgePair e'.2.1 e'.2.2) = 0 := by
      decide +kernel
    refine Eq.trans (congrArg (fun s => Finset.sum s _) (@Finset.filter_congr
      (Fin 2 × Fin 4 × Fin 4) _ _ (_) (_) _ fun e' _ => ⟨fun h => ?_, fun h => ?_⟩)) (hd e he)
    · have h' := (NormalPathSanity.edgeGlued_spec _ h).2.2.1 he
      exact ⟨h', (NormalPathSanity.edgeGlued_figureEight_iff e e' he h').1 h⟩
    · exact (NormalPathSanity.edgeGlued_figureEight_iff e e' he h.1).2 h.2

end GluingFlatteningSanity

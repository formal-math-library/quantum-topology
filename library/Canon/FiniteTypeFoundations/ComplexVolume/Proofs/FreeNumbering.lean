/-
The sum over a strong flattening when the vertices are numbered by the orientation alone.
-/
import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.OrientedQuotient
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.KnotResurgence.FigureEightQuads
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CompleteShape
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Holonomy
import Canon.Lemmas.FurtherNotions.RegularGluing.Structure
import Canon.Lemmas.FurtherNotions.ShapedTriangulation.RegularFlattening
import Canon.Lemmas.FurtherNotions.ShapedTriangulation.StraightenedSign
import Canon.Lemmas.ThreeDIndex.OctahedralKnot.Charts
import Canon.Models.FurtherNotions.StrongPotentials

/-!
# Vertices numbered by the orientation alone

The standard triangulation of the figure-eight knot complement has two regular ideal tetrahedra.
When the vertices of one of them are turned, the numbers still follow the orientation, but their
orders do not agree on the faces any more.  Then there are strong flattenings whose sums of values
of the extended Rogers dilogarithm differ by half of `π²`, so these sums do not all give the
complex volume modulo `π²`.

## Main results

* `FiniteTypeFoundations.FreeNumbering.exists_sum_extendedRogers_ne`
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping FlattenedBloch Hyperbolic
open TuraevViro.GluedTetrahedra.FigureEightQuads (quad shift)
open FurtherNotions FurtherNotions.RegularGluing
open scoped Manifold ContDiff Real

namespace FiniteTypeFoundations.FreeNumbering

/-- The triangulation with the vertices of one tetrahedron turned. -/
abbrev renumbered := quad fun t => if t then 1 else 0

/-- Six regular tetrahedra fit around each edge. -/
theorem isRegular_renumbered : IsRegular renumbered where
  oriented := ⟨fun _ _ => trivial, by decide +kernel⟩
  six := by
    unfold cross neighbourSide gluingPerm
    decide +kernel
  two := by
    unfold cross neighbourSide gluingPerm
    decide +kernel
  three := by
    unfold cross neighbourSide gluingPerm
    decide +kernel

/-- Flattenings of the two regular tetrahedra. -/
def flattening (k : ℤ) (t : Bool) : Flattening :=
  bif t then regular k k else regular k (-1 - 2 * k)

/-- They are strong for the shapes of the regular tetrahedra. -/
theorem isStrongFlattening (k : ℤ) :
    FurtherNotions.IsStrongFlattening renumbered (fun _ => FigureEightCusp.ω) (flattening k) := by
  have hc : ∀ t j, (flattening k t).logParam j =
      ((if t then ![1, 1, -2] j else ![1, -2, 1] j : ℤ) : ℂ) *
        ((1 + 3 * k) * (π * Complex.I / 3)) := fun t j => by
    cases t
    · exact (logParam_regular k (-1 - 2 * k) j).trans (by fin_cases j <;> simp <;> ring)
    · exact (logParam_regular k k j).trans (by fin_cases j <;> simp; ring)
  have hp : ∀ t, (flattening k t).parity =
      if t then ![(k : ZMod 2), k, 1] else ![(k : ZMod 2), 1, k] := by
    have h2 : ∀ x : ZMod 2, ![x, x, x + x + 1] = ![x, x, 1] ∧
        ![x, -1 - 2 * x, x + (-1 - 2 * x) + 1] = ![x, 1, x] := by decide
    rintro (_ | _)
    · simpa [flattening, regular, Flattening.parity] using (h2 k).2
    · simpa [flattening, regular, Flattening.parity] using (h2 k).1
  let φ : Bool × Fin 4 × Fin 4 → ℤ := fun x => if x.1 then
    ![![0, -1, -2, 0], ![-1, 0, 0, -2], ![-3, -1, 0, -2], ![-1, -3, -2, 0]]
      ((shift 1).symm x.2.1) ((shift 1).symm x.2.2)
    else ![![0, 0, -1, -2], ![-1, 0, -3, -2], ![-1, -2, 0, 0], ![-3, -2, -1, 0]] x.2.1 x.2.2
  have hφ : ∀ s : Bool × Equiv.Perm (Fin 4), φ (nextSide renumbered s) = φ (s.1, s.2 0, s.2 2) -
      (Equiv.Perm.sign s.2 : ℤ) * if s.1 then ![1, 1, -2] (leadingEdge s.2).parameterIndex else
        ![1, -2, 1] (leadingEdge s.2).parameterIndex := by
    unfold nextSide neighbourSide gluingPerm
    decide +kernel
  let ψ : ZMod 2 → Bool × Fin 4 → ZMod 2 := fun k x =>
    if x.1 then ![1, 1, k, k] ((shift 1).symm x.2) else ![0, k + 1, 0, k + 1] x.2
  have hψ : ∀ k : ZMod 2, ∀ s : Bool × Equiv.Perm (Fin 4),
      ψ k (renumbered.neighbourSide s.1 (s.2 3)) = ψ k (s.1, s.2 2) +
        (if s.1 then ![k, k, 1] else ![k, 1, k]) (leadingEdge s.2).parameterIndex := by
    unfold neighbourSide
    decide +kernel
  refine isStrongFlattening_of_potentials isRegular_renumbered.oriented
    (fun t => by cases t <;> rfl) (φ := fun x => φ x * ((1 + 3 * k) * (π * Complex.I / 3)))
    (ψ := ψ k) (fun s => ?_) fun s => ?_
  · rw [hφ, hc]
    push_cast
    ring
  · rw [hψ, hp]

/-- The value at a flattening of the regular tetrahedron. -/
theorem extendedRogers_regular (p q : ℤ) : extendedRogers (regular p q) =
    extendedRogers (regular 0 0) + QuotientAddGroup.mk ((p - q) * ((π : ℂ) ^ 2 / 6)) := by
  have h₀ := logParam_regular 0 0 0
  have h₁ := logParam_regular 0 0 1
  simp only [regular, Flattening.logParam, extendedRogers, ← QuotientAddGroup.mk_add] at h₀ h₁ ⊢
  simp at h₀ h₁
  congr 1
  rw [h₀]
  push_cast
  linear_combination (-π * Complex.I / 2 * p) * h₁ + ((q : ℂ) - p) * π ^ 2 / 6 * Complex.I_sq

/-- The sums for `0` and `1` differ by half of the square of `π`. -/
theorem sum_extendedRogers_ne :
    ∑ t, extendedRogers (flattening 0 t) ≠ ∑ t, extendedRogers (flattening 1 t) := by
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [flattening, cond_true, cond_false]
  rw [extendedRogers_regular 0 (-1 - 2 * 0), extendedRogers_regular 1 1,
    extendedRogers_regular 1 (-1 - 2 * 1), add_assoc, add_left_comm (QuotientAddGroup.mk _)]
  simp only [ne_eq, add_right_inj, ← QuotientAddGroup.mk_add]
  rw [QuotientAddGroup.eq]
  rintro ⟨n, hn⟩
  have h : ((2 * n : ℤ) : ℂ) * π ^ 2 = (1 : ℤ) * π ^ 2 := by
    simp at hn
    push_cast
    linear_combination 2 * hn
  have h' := mul_right_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) h
  have : 2 * n = 1 := by exact_mod_cast h'
  omega

/-- Without its cusp tori the glued space is not compact. -/
theorem noncompactSpace_interiorSpace {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
    (hI : ∀ t a, T.ideal t a) (t₀ : T.Tet) : NoncompactSpace (InteriorSpace T) := by
  refine not_compactSpace_iff.1 fun _ => ?_
  have key : ∀ s : ℝ, 1 / 2 < s → s < 2 / 3 →
      ∃ y : InteriorSpace T, s ≤ collarHeight T y := fun s h1 h2 => by
    let x : OpenTruncated := ⟨![s, (1 - s) / 3, (1 - s) / 3, (1 - s) / 3],
      ⟨fun a => by fin_cases a <;> simp <;> linarith, by simp [Fin.sum_univ_four]; ring⟩,
      fun a => by fin_cases a <;> simp <;> linarith⟩
    exact ⟨interiorPoint hI t₀ x, (Finset.le_sup' x.1 (Finset.mem_univ 0)).trans_eq
      (collarHeight_mk ⟨t₀, toTruncated t₀ x⟩).symm⟩
  obtain ⟨y₀, -⟩ := key (3 / 5) (by norm_num) (by norm_num)
  obtain ⟨y, -, hy⟩ := (isCompact_univ (X := InteriorSpace T)).exists_isMaxOn
    ⟨y₀, Set.mem_univ _⟩ (continuous_collarHeight.comp continuous_subtype_val).continuousOn
  obtain ⟨t, x, rfl⟩ := exists_interiorPoint_eq hI y
  have hlt : collarHeight T (interiorPoint hI t x) < 2 / 3 :=
    (collarHeight_mk _).trans_lt ((Finset.sup'_lt_iff _).2 fun a _ => x.2.2 a)
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hlt (show (1 / 2 : ℝ) < 2 / 3 by norm_num))
  obtain ⟨y, h⟩ := key s ((le_max_right _ _).trans_lt hs) hs'
  exact absurd (h.trans (hy (Set.mem_univ y))) (not_le.2 ((le_max_left _ _).trans_lt hs))

/-- **The sums for an ideal triangulation do not determine one number modulo `π²`** when the orders
of the vertices need not agree on the faces. -/
theorem exists_sum_extendedRogers_ne :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : ConnectedSpace M) (_ : NoncompactSpace M)
      (o : Manifold.Orientation (𝓡 3) M) (S : CompleteStructure M) (x : M)
      (ρ : FundamentalGroup M x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      (K : ShapedTriangulation.{0, 0} o ρ) (F F' : K.tri.Tet → Flattening),
      IsOrientedUniformisation o S ∧ S.volume < ⊤ ∧ S.IsHolonomy ρ ∧
        K.tri.IsCompleteShape K.shape ∧
        FurtherNotions.IsStrongFlattening K.tri K.shape F ∧
        FurtherNotions.IsStrongFlattening K.tri K.shape F' ∧
        ∑ t, extendedRogers (F t) ≠ ∑ t, extendedRogers (F' t) := by
  have hI := isRegular_renumbered.oriented.1
  obtain ⟨S, G, hvol, hD⟩ := isRegular_renumbered.exists_isDevelopment false fun t => by
    have h : (renumbered.neighbourSide false 0).1 = true := by decide +kernel
    cases t
    · exact ⟨_, .refl⟩
    · exact ⟨_, h ▸ IsPath.refl.step 0⟩
  obtain ⟨_, _, o, ho⟩ := S.exists_isPositive fun g hg => hD.group_le hg
  obtain ⟨x, σ, hσ, hdev⟩ := hD.exists_hasDevelopingHolonomy isRegular_renumbered.oriented.2
  have hz := hD.isCompleteShape isRegular_renumbered.oriented
  exact ⟨InteriorSpace renumbered, inferInstance, inferInstance, inferInstance, S.connectedSpace,
    noncompactSpace_interiorSpace hI false, o, S, x, _,
    ⟨_, renumbered, hz.1, Homeomorph.refl _, StraightenedSign.exists_hasLocalSign hD ho, _,
      hz.2.2.1, σ, hdev, rfl⟩, flattening 0, flattening 1, ho, hvol, hσ, hz, isStrongFlattening 0,
    isStrongFlattening 1, sum_extendedRogers_ne⟩

end FiniteTypeFoundations.FreeNumbering

end

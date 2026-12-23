/-
Paths of planar surfaces.
-/
import Canon.Lemmas.CircleCore.Geometry.PlanarCells
import Canon.Lemmas.CircleCore.States.CellValues

/-!
# Paths of planar surfaces

The heights and the cuts of planar surfaces form a vector space. If all surfaces on the segment
between two of them can be cut, then the values of these two are joined by a path.

## Main results

* `AdditionalLemmas.CircleCore.exists_edge_of_isPlanar`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion Set

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {a b : ℕ} {G₀ G₁ : CutGrid a b} {g₀ g₁ : ℝ × ℝ → ℝ}

/-- The ends of the cuts. -/
def CutGrid.ends (G : CutGrid a b) : ∀ i : Fin 3, Fin (steps a b i + 1) → ℝ × ℝ
  | 0 => G.line
  | 1 => fun j => (G.level j, G.level j + 1)
  | 2 => fun _ => (0, 1)

/-- The cuts on a segment. -/
theorem exists_of_mem_segment {c} (hc : c ∈ segment ℝ (G₀.ends, g₀) (G₁.ends, g₁)) :
    ∃ (G : CutGrid a b) (g : ℝ × ℝ → ℝ), c = (G.ends, g) ∧
      (∀ j, G.line j ∈ segment ℝ (G₀.line j) (G₁.line j)) ∧
        (∀ j, G.level j ∈ segment ℝ (G₀.level j) (G₁.level j)) ∧ g ∈ segment ℝ g₀ g₁ := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hc
  refine ⟨⟨s • G₀.line + t • G₁.line, s • G₀.level + t • G₁.level, fun j => ?_, ?_, ?_⟩,
    s • g₀ + t • g₁, Prod.ext (funext fun i => funext fun j => ?_) rfl,
    fun _ => ⟨s, t, hs, ht, hst, rfl⟩, fun _ => ⟨s, t, hs, ht, hst, rfl⟩, s, t, hs, ht, hst, rfl⟩
  · have h₀ := G₀.lt j
    have h₁ := G₁.lt j
    change s * (G₀.line j).1 + t * (G₁.line j).1 < s * (G₀.line j).2 + t * (G₁.line j).2
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst
      simpa [hst]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₀ hs)
        (mul_le_mul_of_nonneg_left h₁.le ht)
  · exact fun j j' h =>
      ⟨add_le_add (mul_le_mul_of_nonneg_left (G₀.mono h).1 hs)
        (mul_le_mul_of_nonneg_left (G₁.mono h).1 ht),
      add_le_add (mul_le_mul_of_nonneg_left (G₀.mono h).2 hs)
        (mul_le_mul_of_nonneg_left (G₁.mono h).2 ht)⟩
  · exact fun j j' h => add_le_add (smul_le_smul_of_nonneg_left (G₀.mono_level h) hs)
      (smul_le_smul_of_nonneg_left (G₁.mono_level h) ht)
  · fin_cases i
    · rfl
    · refine Prod.ext rfl ?_
      change s * (G₀.level j + 1) + t * (G₁.level j + 1) =
        s * G₀.level j + t * G₁.level j + 1
      linear_combination hst
    · refine Prod.ext ?_ ?_
      · change s * 0 + t * 0 = 0
        ring
      · change s * 1 + t * 1 = 1
        linear_combination hst

variable {B : ℝ} (H : ∀ (G : CutGrid a b) (g : ℝ × ℝ → ℝ),
  (∀ j, G.line j ∈ segment ℝ (G₀.line j) (G₁.line j)) →
    (∀ j, G.level j ∈ segment ℝ (G₀.level j) (G₁.level j)) → g ∈ segment ℝ g₀ g₁ →
      IsPlanar G g ∧ ∀ q, (q, g q) ∈ G.box → |q.1| ≤ B)

/-- The surfaces on a segment. -/
def segmentSpace : PlanarSpace (steps a b) where
  carrier := segment ℝ (G₀.ends, g₀) (G₁.ends, g₁)
  convex := convex_segment _ _
  lt c hc i j := by
    obtain ⟨G, g, rfl, -⟩ := exists_of_mem_segment hc
    fin_cases i
    exacts [G.lt j, lt_add_one _, one_pos]
  mono c hc i := by
    obtain ⟨G, g, rfl, -⟩ := exists_of_mem_segment hc
    fin_cases i
    exacts [G.mono, fun _ _ h => ⟨G.mono_level h, add_le_add_left (G.mono_level h) 1⟩,
      monotone_const]
  contDiff c hc := by
    obtain ⟨G, g, rfl, h₁, h₂, h₃⟩ := exists_of_mem_segment hc
    exact (H G g h₁ h₂ h₃).1.contDiff
  bounded := ⟨B, fun c hc x t ht hx => by
    obtain ⟨G, g, rfl, h₁, h₂, h₃⟩ := exists_of_mem_segment hc
    exact (H G g h₁ h₂ h₃).2 (x, t) ⟨ht, hx⟩⟩
  cut_zero c hc j x t ht hx := by
    obtain ⟨G, g, rfl, h₁, h₂, h₃⟩ := exists_of_mem_segment hc
    exact (H G g h₁ h₂ h₃).1.line j (x, t) ⟨ht, hx⟩
  cut_one c hc j x t ht hx := by
    obtain ⟨G, g, rfl, h₁, h₂, h₃⟩ := exists_of_mem_segment hc
    exact (H G g h₁ h₂ h₃).1.level j (x, t) ⟨ht, hx⟩

/-- The surface at an end of a segment. -/
theorem vertex_eq {S : PlanarSpace (steps a b)} (hS : (G₀.ends, g₀) ∈ S.carrier)
    (H₀ : IsPlanar G₀ g₀) :
    (S.simplex (l := 0) fun _ => ⟨_, hS⟩).toTuple = H₀.arePlanar.cell := by
  have e (s : ExtSimplex 0) : S.mix (fun _ => ⟨_, hS⟩) s = ⟨_, hS⟩ := Subtype.ext (by
    change ∑ i, ExtSimplex.mixWeight i s.1 • (G₀.ends, g₀) = _
    rw [← Finset.sum_smul, ExtSimplex.sum_mixWeight, one_smul])
  have hI : (S.simplex (l := 0) fun _ => ⟨_, hS⟩).I = H₀.arePlanar.family.I := funext fun i =>
    IntSimplex.ext (funext₂ fun j s => by
      refine (congrArg (fun c => (c.1.1 i j).1) (e s)).trans ?_
      fin_cases i <;> rfl) (funext₂ fun j s => by
      refine (congrArg (fun c => (c.1.1 i j).2) (e s)).trans ?_
      fin_cases i <;> rfl)
  refine PlanarFamily.toTuple_eq hI fun β => Set.ext fun x => and_congr (Eq.congr_left ?_)
    (by rw [hI])
  obtain rfl := Fin.fin_one_eq_zero β
  exact (S.mix_apply (fun _ => ⟨_, hS⟩) x.2.2 _).symm.trans (by rw [e]; rfl)

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}

include H in
/-- **Values of planar surfaces are joined by a path** if all surfaces between them can be cut. -/
theorem exists_edge_of_isPlanar (H₀ : IsPlanar G₀ g₀) (H₁ : IsPlanar G₁ g₁) :
    Nonempty (SSet.Edge (cellValue f H₀.arePlanar.cell) (cellValue f H₁.arePlanar.cell)) := by
  let S := segmentSpace H
  let e := S.edge (K := (consFunctor 2).obj (⦋a⦌, (consFunctor 1).obj (⦋b⦌, zeroIndex 1)))
    ⟨_, left_mem_segment ℝ _ _⟩ ⟨_, right_mem_segment ℝ _ _⟩
  have h : SSet.Edge (X := ((grids (PBordFrGamma 3 3)).obj (gridObj 1 a b)).obj (op (zeroIndex 1)))
      H₀.arePlanar.cell H₁.arePlanar.cell :=
    .mk e.edge (e.src_eq.trans (vertex_eq _ H₀)) (e.tgt_eq.trans (vertex_eq _ H₁))
  exact ⟨h.map (((gridsHom f).app (gridObj 1 a b)).app (op (zeroIndex 1)))⟩

end AdditionalLemmas.CircleCore

end

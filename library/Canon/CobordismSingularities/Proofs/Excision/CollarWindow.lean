import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Injective
import Canon.CobordismSingularities.Proofs.Excision.ConeFactor
import Canon.CobordismSingularities.Proofs.Excision.StrataExt

/-!
# A collar factor near the wall

In a part whose top stratum has one label and whose other strata are the product of a collar
factor with a link that is not empty, the factor consists, near each time and for small radial
coordinate, of the rays over the top stratum: the collar of the part at the greatest codimension
says this for the products, and products determine their factors.

## Main results

* `CobordismSingularities.Excision.exists_window_coneFactor`: the factor near the wall.
-/

open Set Canon.Bordism
open CobordismSingularities.Collar (IsCollarPoint subset_of_productSet_subset coneFrame)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (configType X)) m K a} {β : Fin m}
  {x : X.Label (Fin.last k).succ}

/-- The rays over the top stratum of a part consist of collar points. -/
theorem isCollarPoint_of_mem_coneFactor (hk : k < n) (hτ : IsConfigPart τ β)
    {w : Point n a.len × (Fin n → Ambient n)}
    (hw : w ∈ coneFactor k ((fun z ↦ (z.1, z.2.2)) '' {z | z ∈ strata τ β ∧ codim z.2 = k + 1})) :
    IsCollarPoint k w := by
  obtain ⟨-, ⟨z, ⟨hz, hc⟩, rfl⟩, b, -, rfl⟩ := hw
  obtain ⟨hs, hf⟩ := hτ.strata_support (by omega) hz
  rw [hc] at hs hf
  have hsingle : ∀ (b : ℝ) (p : ℕ), p ∉ collarCoords k → (Pi.single 0 b : ℕ → ℝ) p = 0 :=
    fun b p hp ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (fun h ↦ hp (Or.inl h)) b
  refine ⟨fun p hp ↦ ?_, fun q ↦ ?_⟩
  · show (Pi.single 0 b : ℕ → ℝ) p + z.1.1.1 p = 0
    rw [hsingle b p hp, hs p fun h ↦ hp (mem_insert_of_mem _ h), add_zero]
  · simp only [coneFrame]
    split_ifs with h₁ h₂
    · exact ⟨fun p hp ↦ (hf q).1 p fun h ↦ hp (mem_insert_of_mem _ h), fun h ↦ by omega⟩
    · exact ⟨hsingle 1, fun h ↦ by omega⟩
    · exact ⟨fun p _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Near the wall a collar factor consists of rays.** Near each time, where the radial
coordinate is small, the factor of a collar part at a label with a link that is not empty consists
of the rays over the top stratum, framed by the frame there and the radial vector. -/
theorem exists_window_coneFactor (hk : k < n) (hx : X.IsLink (Fin.last k) x)
    (hτ : IsConfigPart τ β)
    (hlabel : ∀ z ∈ strata τ β, k < codim z.2 → z.2.1.ofTopology = ⟨(Fin.last k).succ, x⟩)
    {W : Set (Point n a.len × (Fin n → Ambient n))}
    (hW : ∀ w ∈ W, (∀ p ∉ collarCoords k, w.1.1.1 p = 0) ∧ IsCollarFrame k w.2)
    (hiff : ∀ z, codim z.2 ≤ k → (z ∈ strata τ β ↔ z ∈ productSet x W))
    {j : Fin (k + 1)} (hne : (X.link (Fin.last k) x j).Nonempty)
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len}
    (hq₀ : q₀ ∈ τ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ w : Point n a.len × (Fin n → Ambient n),
      timeParam w.1 ∈ O → w.1.1.1 0 < c →
        (w ∈ W ↔ w ∈ coneFactor k
          ((fun z ↦ (z.1, z.2.2)) '' {z | z ∈ strata τ β ∧ codim z.2 = k + 1})) := by
  set F := coneFactor k ((fun z ↦ (z.1, z.2.2)) '' {z | z ∈ strata τ β ∧ codim z.2 = k + 1})
  obtain ⟨O, hO, hqO, c, hc, hcol⟩ := hτ.collar (Fin.last k) q₀ hq₀
  refine ⟨O, hO, hqO, c, hc, fun w hwO hwc ↦ ?_⟩
  have hrad : radialCoord (k + 1) k = 0 := by simp [radialCoord]
  have hcol' : ∀ z : Point n a.len × ConfigValue X, timeParam z.1 ∈ O → codim z.2 ≤ k →
      z.1.1.1 0 < c → (z ∈ productSet x W ↔ z ∈ productSet x F) := fun z hzO hz hzc ↦ by
    rw [← hiff z hz, ← coneSet_last_eq hk fun z' hz' hc' ↦ hlabel z' hz' (by omega)]
    exact hcol z hzO (by simpa using hz) (by simpa [hrad] using hzc)
  let win : Set (Point n a.len × (Fin n → Ambient n)) :=
    {w | timeParam w.1 ∈ O ∧ w.1.1.1 0 < c}
  -- a point of a product lies over the window with the point of its factor
  have hwin : ∀ {V V' : Set (Point n a.len × (Fin n → Ambient n))},
      (∀ z : Point n a.len × ConfigValue X, timeParam z.1 ∈ O → codim z.2 ≤ k → z.1.1.1 0 < c →
        z ∈ productSet x V → z ∈ productSet x V') →
      productSet x (V ∩ win) ⊆ productSet x (V' ∩ win) := by
    intro V V' h z hz
    have hle := codim_le_of_mem_productSet hz
    obtain ⟨v, ⟨hv, hvO, hvc⟩, rest⟩ := hz
    have hat : ∀ {u : Point n a.len × (Fin n → Ambient n)} {i : Fin (k + 1)}
        {zE : StratumGraph n i (X.Label (i.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))) 0},
        z.1 = ((linkEmb (k + 1) k zE.1.1.1 + u.1.1.1, u.1.1.2), u.1.2) →
          timeParam z.1 = timeParam u.1 ∧ z.1.1.1 0 = u.1.1.1 0 := fun e ↦ by
      rw [e]
      exact ⟨rfl, by simp [linkEmb_apply_of_mem_collarCoords _ (mem_insert 0 _)]⟩
    have hzwin : timeParam z.1 ∈ O ∧ z.1.1.1 0 < c := by
      obtain ⟨i, zE, -, e, -⟩ := rest
      exact ⟨(hat e).1 ▸ hvO, (hat e).2 ▸ hvc⟩
    obtain ⟨u, hu, i, zE, hE, e, rest'⟩ := h z hzwin.1 hle hzwin.2 ⟨v, hv, rest⟩
    exact ⟨u, ⟨hu, (hat e).1 ▸ hzwin.1, (hat e).2 ▸ hzwin.2⟩, i, zE, hE, e, rest'⟩
  have hWp : ∀ v ∈ W ∩ win, IsCollarPoint k v := fun v hv ↦ hW v hv.1
  have hFp : ∀ v ∈ F ∩ win, IsCollarPoint k v := fun v hv ↦
    isCollarPoint_of_mem_coneFactor hk hτ hv.1
  constructor
  · exact fun hw ↦ (subset_of_productSet_subset hx hk hne hWp hFp
      (hwin fun z h₁ h₂ h₃ ↦ (hcol' z h₁ h₂ h₃).1) ⟨hw, hwO, hwc⟩).1
  · exact fun hw ↦ (subset_of_productSet_subset hx hk hne hFp hWp
      (hwin fun z h₁ h₂ h₃ ↦ (hcol' z h₁ h₂ h₃).2) ⟨hw, hwO, hwc⟩).1

end CobordismSingularities.Excision

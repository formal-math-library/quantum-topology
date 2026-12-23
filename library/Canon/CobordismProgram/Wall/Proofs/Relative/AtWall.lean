import Canon.CobordismGeneral.Generation.Proofs.Steps.Centred
import Canon.CobordismProgram.Strata.Proofs.Excision.WallLine

/-!
# Conditions at the points of the wall

The wall is the hyperplane on which the first coordinate of `ℝ^∞` vanishes.  A condition at points
gives the condition that it holds at the points of the wall, and this is again open.  In a class of
bordisms in which centres do not leave the wall a continuous section of centres which meets the
wall stays on it.

## Main definitions

* `CobordismProgram.Relative.atWall P`: the condition at the points of the wall.
* `CobordismProgram.Relative.KeepsCentresNear Col`, `KeepsCentresOnWall C`: near the points of
  the wall with the condition, or of the families of the class, the centres are on the wall.
* `CobordismProgram.Relative.onWallPart Col Φ`: parts with the condition and a form whose centres
  are on the wall.

## Main results

* `CobordismProgram.Relative.KeepsCentresOnWall.forall_fst_eq_zero`: sections of centres stay
  on the wall.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord)
open CobordismLow.Tower (PointProperty IsPointProperty pointSub)
open CobordismGeneral.Generation (IsCentre family)
open scoped Topology

noncomputable section

namespace CobordismProgram.Relative

open CobordismLow

section AtWall

variable {n : ℕ} {D : FieldType n}

/-- A condition, asked only at the points of the wall. -/
def atWall (P : PointProperty D) : PointProperty D :=
  fun _ _ _ σ p ↦ p.1.1.1 0 = 0 → P σ p

/-- A condition at points, asked only on the wall, is again one. -/
theorem isPointProperty_atWall {P : PointProperty D} (hP : IsPointProperty P) :
    IsPointProperty (atWall P) where
  congr h := by simp only [atWall, h.fst_eq, hP.congr h]
  isOpen σ := by
    simp only [atWall, imp_iff_not_or, Set.ofPred_or]
    exact ((Excision.isPointProperty_offWall D).isOpen σ).union (hP.isOpen σ)

/-- A weaker condition is weaker on the wall. -/
theorem pointSub_atWall_mono {P Q : PointProperty D} {hP : IsPointProperty (atWall P)}
    {hQ : IsPointProperty (atWall Q)}
    (h : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total), P σ p → Q σ p) :
    pointSub hP ≤ pointSub hQ :=
  fun _ _ _ hσ p h0 ↦ h _ p (hσ p h0)

end AtWall

variable {n : ℕ} {D : FieldType (n + 1)}

/-- In the families of the class every point of the wall has a neighbourhood in which the points
not submersing onto the last time are on the wall. -/
def KeepsCentresOnWall (C : Local.Sub (Opens.fieldBord D)) : Prop :=
  ∀ {d : Local.Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    {z : ((Opens.fieldBord D).obj d).obj L}, C.Mem z → ∀ p : (family z).total, p.1.1.1 0 = 0 →
    ∀ᶠ q : (family z).total in 𝓝 p,
      IsCentre (z : StructuredFamily (fieldStructure D) _ _ _) q.1.1 q.1.2 → q.1.1.1 0 = 0

/-- Near a point of the wall with the condition the points not submersing onto the last time are
on the wall. -/
def KeepsCentresNear (Col : PointProperty D) : Prop :=
  ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total), Col σ p →
      p.1.1.1 0 = 0 → ∀ᶠ q : σ.family.total in 𝓝 p, IsCentre σ q.1.1 q.1.2 → q.1.1.1 0 = 0

/-- The families with the condition everywhere keep their centres on the wall. -/
theorem KeepsCentresNear.keepsCentresOnWall {Col : PointProperty D} {hCol : IsPointProperty Col}
    (h : KeepsCentresNear Col) : KeepsCentresOnWall (pointSub hCol) :=
  fun hz p h0 ↦ h _ p (hz p) h0

variable {C C' : Local.Sub (Opens.fieldBord D)}

/-- A smaller class keeps centres on the wall as well. -/
theorem KeepsCentresOnWall.mono (hC : KeepsCentresOnWall C') (h : C ≤ C') :
    KeepsCentresOnWall C :=
  fun hz ↦ hC (h _ hz)

/-- **Centres which meet the wall stay on it.** -/
theorem KeepsCentresOnWall.forall_fst_eq_zero (hC : KeepsCentresOnWall C)
    {d : Local.Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    {z : ((Opens.fieldBord D).obj d).obj L} (hz : C.Mem z)
    {c : Canon.TopologicalSimplex L.unop.len → Bordism.Ambient (n + 1)} (hc : Continuous c)
    (hcentre : ∀ s, IsCentre (z : StructuredFamily (fieldStructure D) _ _ _) (c s) s)
    {s₀ : Canon.TopologicalSimplex L.unop.len} (h₀ : (c s₀).1 0 = 0)
    (s : Canon.TopologicalSimplex L.unop.len) : (c s).1 0 = 0 := by
  have hclosed : IsClosed {s | (c s).1 0 = 0} :=
    isClosed_eq ((continuous_apply 0).comp (continuous_fst.comp hc)) continuous_const
  have hopen : IsOpen {s | (c s).1 0 = 0} := isOpen_iff_mem_nhds.2 fun t ht ↦ by
    have hsec : Continuous fun s : Canon.TopologicalSimplex L.unop.len ↦
        (⟨(c s, s), (hcentre s).1⟩ : (family z).total) :=
      (hc.prodMk continuous_id).subtype_mk _
    filter_upwards [(hsec.continuousAt (x := t)).eventually (hC hz _ ht)] with u hu
    exact hu (hcentre u)
  exact (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨s₀, h₀⟩).ge (mem_univ s)

end CobordismProgram.Relative

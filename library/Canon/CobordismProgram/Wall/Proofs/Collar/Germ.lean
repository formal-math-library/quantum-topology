import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses
import Canon.CobordismProgram.Wall.Proofs.Relative.AtWall

/-!
# Bordisms with a standard collar along the wall

A labelled bordism has a standard collar along the wall `x₀ = 0` when near each point of the wall
it is the product of the wall with the line of `x₀`, the last time raised by `x₀²`, and when along
the wall the first vectors of the frame are tangent to it and the last one is a positive multiple
of the direction of `x₀`.  The critical points of the last time near the wall are then those of
the last time on the wall, with one more positive direction.

The collar is the same at every parameter of a family near a point, so it is closed under pieces
and pullbacks and is decided near each parameter.

## Main definitions

* `CobordismProgram.Collar.collarShear n`: the move of a point onto the wall along the collar.
* `CobordismProgram.Collar.HasCollar σ`, `collarSub n`: the standard collar.
* `CobordismProgram.Collar.collarCriticalSub hQ`: the critical points on the wall have data in `Q`.
* `CobordismProgram.Collar.collarFiltration n k`: the filtration of the collared bordisms by the
  index of the critical points on the wall.

## Main results

* `CobordismProgram.Collar.isHereditary_collarSub`, `mem_pull_collarSub`.
* `CobordismProgram.Collar.monotone_collarFiltration`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismGeneral (labelType CriticalData IsCriticalIn IsOpenCondition)
open CobordismLow (Opens.fieldBord Opens.value)
open scoped Topology

noncomputable section

namespace CobordismProgram.Collar

open CobordismLow

variable (n : ℕ)

/-- The move of a point onto the wall along the standard collar: the first position becomes zero
and the last time falls by its square. -/
def collarShear (x : Bordism.Ambient (n + 1)) : Bordism.Ambient (n + 1) :=
  (Function.update x.1 0 0,
    Function.update x.2 (Fin.last n) (x.2 (Fin.last n) - x.1 0 ^ 2))

/-- The move keeps the points of the wall. -/
theorem collarShear_of_eq_zero {x : Bordism.Ambient (n + 1)} (h : x.1 0 = 0) :
    collarShear n x = x := by
  unfold collarShear
  refine Prod.ext ?_ ?_
  · conv_rhs => rw [← Function.update_eq_self 0 x.1]
    rw [h]
  · simp [h]

/-- The move is continuous. -/
theorem continuous_collarShear : Continuous (collarShear n) := by
  unfold collarShear
  fun_prop

/-- Near a point of the wall the move tends to the point. -/
theorem tendsto_collarShear {l : ℕ} {p : Point (n + 1) l} (h : p.1.1 0 = 0) :
    Tendsto (fun z : Point (n + 1) l ↦ ((collarShear n z.1, z.2) : Point (n + 1) l)) (𝓝 p)
      (𝓝 p) := by
  have hc : Continuous fun z : Point (n + 1) l ↦ ((collarShear n z.1, z.2) : Point (n + 1) l) :=
    ((continuous_collarShear n).comp continuous_fst).prodMk continuous_snd
  simpa [collarShear_of_eq_zero n h] using hc.tendsto p

variable {n} {L : Type} [TopologicalSpace L] {m m' : ℕ} {k k' : Fin (n + 1) → ℕ}
  {a b : SimplexCategory}

/-- A family has a standard collar along the wall. -/
structure HasCollar (σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a) :
    Prop where
  /-- The first vectors of the frame are tangent to the wall. -/
  frame_tangent : ∀ p : σ.family.total, p.1.1.1 0 = 0 →
    ∀ i : Fin n, ((Opens.value σ p).1 i.castSucc).1 0 = 0
  /-- The last one points along the collar to the positive side. -/
  frame_normal : ∀ p : σ.family.total, p.1.1.1 0 = 0 →
    ∃ c > 0, (Opens.value σ p).1 (Fin.last n) = (Pi.single 0 c, 0)
  /-- Near the wall the family is the product of the wall with the collar. -/
  product : ∀ p : σ.family.total, p.1.1.1 0 = 0 →
    ∀ᶠ z in 𝓝 (p : Point (n + 1) a.len),
      z ∈ σ.family.total ↔ (collarShear n z.1, z.2) ∈ σ.family.total

/-- A piece of a family with a collar has one. -/
theorem HasCollar.piece {σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}
    {τ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m' k' b}
    {c : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)} {i : ℕ}
    (h : HasCollar σ) (hτ : Stage.IsPiece i σ τ c) : HasCollar τ where
  frame_tangent p hp := by
    rw [hτ.value_eq p.1 p.2]
    exact h.frame_tangent ⟨_, hτ.mem_total _ p.2⟩ hp
  frame_normal p hp := by
    rw [hτ.value_eq p.1 p.2]
    exact h.frame_normal ⟨_, hτ.mem_total _ p.2⟩ hp
  product p hp := by
    have hc : Continuous fun z : Point (n + 1) b.len ↦ ((z.1, c z.2) : Point (n + 1) a.len) :=
      continuous_fst.prodMk (c.continuous.comp continuous_snd)
    filter_upwards [(hc.tendsto p.1).eventually (h.product ⟨_, hτ.mem_total _ p.2⟩ hp),
      hτ.eventually p.1 p.2, (tendsto_collarShear n hp).eventually (hτ.eventually p.1 p.2)]
      with z hz h₁ h₂
    exact ⟨fun hzτ ↦ h₂ (hz.1 (hτ.mem_total z hzτ)),
      fun hzτ ↦ h₁ (hz.2 (hτ.mem_total _ hzτ))⟩

/-- The labelled bordisms with a standard collar along the wall. -/
def collarSub (n : ℕ) (L : Type := Fin (n + 1) → Fin (n + 1) → ℝ) [TopologicalSpace L] :
    Local.Sub (Opens.fieldBord (labelType (n + 1) L)) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ HasCollar
      (σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) _ _ _))
    (fun f σ h ↦ h.piece (Stage.isPiece_simplicial 0 f σ))
    fun f _ σ h ↦ h.piece (Stage.isPiece_map 0 f σ)

/-- The bordisms with a collar contain with a family all its pieces. -/
theorem isHereditary_collarSub (i : ℕ) : Stage.IsHereditary (collarSub n L) i :=
  fun _ _ _ _ _ _ _ hτ h ↦ h.piece hτ

/-- The bordisms with a collar are kept by pullbacks along maps of parameters. -/
theorem mem_pull_collarSub {d : Local.Index (n + 1)} {l l' : ℕ}
    (u : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l))
    {x : ((Opens.fieldBord (labelType (n + 1) L)).obj d) _⦋l⦌} (h : (collarSub n L).Mem x) :
    (collarSub n L).Mem ((Stage.fieldPullbacks (labelType (n + 1) L)).pull u x) :=
  HasCollar.piece h (Stage.isPiece_pullField 0 _ u)

/-- The collared bordisms whose critical points on the wall have data in `Q`. -/
def collarCriticalSub {Q : CriticalData (n + 1) L → Prop} (hQ : IsOpenCondition Q) :
    Local.Sub (Opens.fieldBord (labelType (n + 1) L)) :=
  Local.Sub.inter
    (Tower.pointSub
      (Relative.isPointProperty_atWall (CobordismGeneral.isPointProperty_isCriticalIn hQ)))
    (collarSub n L)

/-- More data allow more bordisms. -/
theorem collarCriticalSub_mono {Q Q' : CriticalData (n + 1) L → Prop} (hQ : IsOpenCondition Q)
    (hQ' : IsOpenCondition Q') (h : ∀ J, Q J → Q' J) :
    collarCriticalSub hQ ≤ collarCriticalSub hQ' :=
  fun _ _ _ hσ ↦ ⟨Relative.pointSub_atWall_mono (fun _ _ hp c hc hcrit ↦ h _ (hp c hc hcrit))
      _ hσ.1,
    hσ.2⟩

/-- The filtration of the collared bordisms by the index of the critical points on the wall. -/
def collarFiltration (n k : ℕ) : Local.Sub (Opens.fieldBord (labelType (n + 1))) :=
  collarCriticalSub (CobordismGeneral.Generation.isOpenCondition_isInFiltration (n := n) k)

/-- The filtration increases. -/
theorem monotone_collarFiltration : Monotone (collarFiltration n) :=
  monotone_nat_of_le_succ fun _ ↦ collarCriticalSub_mono _ _ fun J h ↦ h.succ J

end CobordismProgram.Collar

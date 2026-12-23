import Canon.CobordismLow.Structured.Proofs.Continuous.Transport
import Canon.CobordismSingularities.Proofs.Excision.Comparison.Intervals
import Canon.CobordismSingularities.Proofs.Excision.Slices

/-!
# Smoothings of families of configurations in coordinates

What a smoothing of the encoded members of a family of configurations in some `ℝ^N × ℝ^n` has to
keep so that it is a family of configurations: the stand-ins, the invariance of the zero set and
of the carried values, the supports, the frames, and near each time and parameter the exact
product with the cones on the links.  The value at a point is the carried label with the carried
frame moved by the projection onto the tangent space at the folded point over the standard
stand-in, so it is invariant by its form.

## Main definitions

* `CobordismSingularities.Excision.standardPoint`, `IsStandard`.
* `CobordismSingularities.Excision.smoothedValue`.
* `CobordismSingularities.Excision.SmoothedConfig v F`: a smoothing keeping the conditions.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Excision

variable {n k m l : ℕ} {X : SingularityShape n k} {K : Fin n → ℕ}

/-- Coordinates of points of members. -/
abbrev Coords (n N : ℕ) : Type :=
  (Fin N → ℝ) × (Fin n → ℝ)

variable (N : ℕ)

/-- The folded point over the standard stand-in, in coordinates. -/
def standardPoint (v : ConfigValue X) (w : Coords n N) : Coords n N :=
  projLinear n N (placeCoord n (codim v) (foldedCoord (inclLinear n N w).1 v), w.2)

/-- The point is in the orthant over the standard stand-in. -/
def IsStandard (v : ConfigValue X) (w : Coords n N) : Prop :=
  (inclLinear n N w).1 = placeCoord n (codim v) (coordPart n (inclLinear n N w).1) ∧
    ∀ q < k - codim v, 0 ≤ coordPart n (inclLinear n N w).1 q

/-- A vector of a double in the coordinates of configurations. -/
def liftCoords (e : Ambient n) : Coords n N :=
  projLinear n N (liftVector e)

/-- The part of a vector in coordinates that lies in the double. -/
def dropCoords (u : Coords n N) : Ambient n :=
  (coordPart n (inclLinear n N u).1, u.2)

/-- The value carried to a point: the label, and the frame moved by the projection at the folded
point over the standard stand-in. -/
def smoothedValue (P : Coords n N × ((Fin l → ℝ) × I) → Coords n N →L[ℝ] Coords n N)
    (lab : Coords n N × (Fin l → ℝ) → ConfigValue X) (z : Coords n N × ((Fin l → ℝ) × I)) :
    ConfigValue X :=
  ((lab (z.1, z.2.1)).1, fun d ↦ dropCoords N
    (P (standardPoint N (lab (z.1, z.2.1)) z.1, z.2) (liftCoords N ((lab (z.1, z.2.1)).2 d))))

/-- A smoothing of the members of a family of configurations which keeps its conditions. -/
structure SmoothedConfig (v : ExtSimplex l → ConfigMember X m K) (F : Finset (Fin (l + 1))) where
  /-- The dimension of the coordinates. -/
  N : ℕ
  le : n + 2 ≤ N
  /-- The tuple of the members. -/
  G : ParamFamily n n m K (ExtSimplex l)
  member_eq : G.member = fun s ↦ (v s).base
  isParamFamilyIn : ∀ β, IsParamFamilyIn n N G.grid (G.part β)
  /-- The open condition on points and projections. -/
  T : Set ((Coords n N × (Fin l → ℝ)) × (Coords n N →L[ℝ] Coords n N))
  /-- The deformed total space. -/
  Z : Set (Coords n N × ((Fin l → ℝ) × I))
  /-- The projections onto its tangent spaces. -/
  P : Coords n N × ((Fin l → ℝ) × I) → Coords n N →L[ℝ] Coords n N
  smoothing : IsFamilySmoothing n
    ((fun x ↦ paramIncl N (x.1, (ExtSimplex.chart l).symm x.2)) ⁻¹' G.total)
    {x | (x.1.2, (ExtSimplex.chart l).symm x.2) ∈ G.grid.box} (faceUnion F) T Z P
  /-- The parts. -/
  U : Fin m → Set (Coords n N × (Fin l → ℝ))
  isOpen_U : ∀ β, IsOpen (U β)
  disjoint_U : Pairwise (Function.onFun Disjoint U)
  part_subset : ∀ β, ∀ x : Coords n N × (Fin l → ℝ),
    paramIncl N (x.1, (ExtSimplex.chart l).symm x.2) ∈ G.part β → x ∈ U β
  exists_U : ∀ z ∈ Z, ∃ β, (z.1, z.2.1) ∈ U β
  /-- A bound on the heights. -/
  C : ℝ
  norm_le : ∀ z ∈ Z, ‖z.1.1‖ ≤ C
  /-- The room of the cuts. -/
  δ : C((Fin l → ℝ), ℝ)
  δ_pos : ∀ s, 0 < δ s
  surjective_cut : ∀ z ∈ Z, ∀ i j, z.1.2 i ∈
      Icc (G.grid.lo i j ((ExtSimplex.chart l).symm z.2.1) - δ z.2.1)
        (G.grid.hi i j ((ExtSimplex.chart l).symm z.2.1) + δ z.2.1) →
      Function.Surjective ((lastTimes N i).comp (P z))
  /-- The carried labels and frames. -/
  lab : Coords n N × (Fin l → ℝ) → ConfigValue X
  continuousOn_lab : ContinuousOn (fun z : Coords n N × ((Fin l → ℝ) × I) ↦ lab (z.1, z.2.1)) Z
  lab_eq : ∀ x : Coords n N × (Fin l → ℝ),
    paramIncl N (x.1, (ExtSimplex.chart l).symm x.2) ∈ G.total →
      (v ((ExtSimplex.chart l).symm x.2)).value (inclLinear n N x.1) = some (lab x)
  exists_value : ∀ z ∈ Z, ∃ e,
    (v ((ExtSimplex.chart l).symm z.2.1)).value e = some (lab (z.1, z.2.1))
  standIn : ∀ z ∈ Z, IsStandIn n (codim (lab (z.1, z.2.1))) (inclLinear n N z.1).1
  invariant : ∀ β, ∀ z ∈ Z, (z.1, z.2.1) ∈ U β → ∀ y : ℕ → ℝ,
    IsStandIn n (codim (lab (z.1, z.2.1))) y →
    foldedCoord y (lab (z.1, z.2.1)) = foldedCoord (inclLinear n N z.1).1 (lab (z.1, z.2.1)) →
    ∃ w : Coords n N, inclLinear n N w = (y, z.1.2) ∧ (w, z.2) ∈ Z ∧ (w, z.2.1) ∈ U β ∧
      lab (w, z.2.1) = lab (z.1, z.2.1)
  support : ∀ z ∈ Z, ∀ q ∉ stratumCoords k (codim (lab (z.1, z.2.1))),
    coordPart n (inclLinear n N z.1).1 q = 0
  linearIndependent : ∀ z ∈ Z, IsStandard N (lab (z.1, z.2.1)) z.1 →
    LinearIndependent ℝ fun d : Fin (n - codim (lab (z.1, z.2.1))) ↦
      (smoothedValue N P lab z).2 (d.castLE (Nat.sub_le _ _))
  band : ∀ β (i : Fin k) (q : (Fin n → ℝ) × (Fin l → ℝ)),
    (∀ d, q.1 d ∈ Ioo (G.grid.lo d 0 ((ExtSimplex.chart l).symm q.2))
      (G.grid.hi d (Fin.last (K d)) ((ExtSimplex.chart l).symm q.2))) →
    ∃ c > 0, ∀ᶠ q' in 𝓝 q, ∀ τ : I,
      -- a point of the band comes from one of the stratum of codimension `i + 1`
      (∀ w : Coords n N, (w, (q'.2, τ)) ∈ Z → (w, q'.2) ∈ U β → w.2 = q'.1 →
        codim (lab (w, q'.2)) ≤ i → IsStandard N (lab (w, q'.2)) w →
        coordPart n (inclLinear n N w).1 (radialCoord k i) < c →
        ∃ w' : Coords n N, (w', (q'.2, τ)) ∈ Z ∧ (w', q'.2) ∈ U β ∧ w'.2 = q'.1 ∧
          IsStandard N (lab (w', q'.2)) w' ∧ ∃ x : X.Label i.succ,
          (lab (w', q'.2)).1.ofTopology = ⟨i.succ, x⟩ ∧ ∃ j : Fin ((i : ℕ) + 1),
          ∃ zE ∈ X.link i x j, ∃ a : ℝ, 0 ≤ a ∧
            coordPart n (inclLinear n N w).1 = Pi.single (radialCoord k i) a +
              linkEmb k i zE.1.1.1 + coordPart n (inclLinear n N w').1 ∧
            (lab (w, q'.2)).1.ofTopology =
              ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩ ∧
            ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
              IsConeVector X i x j zE.1.1 (smoothedValue N P lab (w', (q'.2, τ))).2 ⟨d, hd⟩
                ((smoothedValue N P lab (w, (q'.2, τ))).2 d)
              else (smoothedValue N P lab (w, (q'.2, τ))).2 d = 0) ∧
      -- and every cone over that stratum lies in the band
      ∀ w' : Coords n N, (w', (q'.2, τ)) ∈ Z → (w', q'.2) ∈ U β → w'.2 = q'.1 →
        IsStandard N (lab (w', q'.2)) w' → ∀ x : X.Label i.succ,
        (lab (w', q'.2)).1.ofTopology = ⟨i.succ, x⟩ → ∀ j : Fin ((i : ℕ) + 1),
        ∀ zE ∈ X.link i x j, ∀ a : ℝ, 0 ≤ a →
          (Pi.single (radialCoord k i) a + linkEmb k i zE.1.1.1 +
            coordPart n (inclLinear n N w').1 : ℕ → ℝ) (radialCoord k i) < c →
          ∃ w : Coords n N, (w, (q'.2, τ)) ∈ Z ∧ (w, q'.2) ∈ U β ∧ w.2 = q'.1 ∧
            IsStandard N (lab (w, q'.2)) w ∧
            coordPart n (inclLinear n N w).1 = Pi.single (radialCoord k i) a +
              linkEmb k i zE.1.1.1 + coordPart n (inclLinear n N w').1 ∧
            (lab (w, q'.2)).1.ofTopology =
              ⟨j.castLE (Nat.succ_le_succ i.isLt.le), zE.2.proj.ofTopology⟩ ∧
            ∀ u : Fin n → Ambient n, (∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
              IsConeVector X i x j zE.1.1 (smoothedValue N P lab (w', (q'.2, τ))).2 ⟨d, hd⟩ (u d)
              else u d = 0) → (smoothedValue N P lab (w, (q'.2, τ))).2 = u

end CobordismSingularities.Excision

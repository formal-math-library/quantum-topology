import Canon.Bordism.Higher.Submanifold
import Canon.CobordismSingularities.Structured.Proofs.Excision.Shape

/-!
# The laws of the links read through frames

What excision uses of the links of a singularity datum, stated for the links read through frames:
a stratum of a link is the part in the orthant of a compact symmetric manifold in finitely many
coordinates, meeting the open orthant if it is not empty, and the vectors of a representative span
the tangent vectors of its cylinder.

## Main definitions

* `CobordismSingularities.Structured.Excision.IsLinkDouble`: a double of a stratum of a link.
* `CobordismSingularities.Structured.Excision.IsLinkData X`: the laws of the links of a shape.

## Main results

* `CobordismSingularities.Structured.Excision.IsLinkData.exists_mem_span`: every combination of
  the directions of the box is the box component of a combination of the vectors.
-/

open Set Canon.Bordism
open HigherBord (extendZero)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ}

/-- `M` is a double of the stratum `j` of the link over the frame `f`: a compact manifold in
`ℝ^R`, symmetric in the radial coordinates, whose part in the orthant is the stratum, with the
vectors of representatives spanning its tangent vectors and the directions of the box. -/
structure IsLinkDouble (X : ConfigShape n k) (i : Fin k) (f : X.Frame i.succ)
    (j : Fin ((i : ℕ) + 1)) {R : ℕ} (M : Set (Fin R → ℝ)) : Prop where
  isSubmanifold : HigherBord.IsSubmanifold ((i : ℕ) - j) M
  isCompact : IsCompact M
  symmetric : ∀ x ∈ M, ∀ p : Fin R, (p : ℕ) < (i : ℕ) - j → Function.update x p (-x p) ∈ M
  exists_link_iff : ∀ e, (∃ r, (e, r) ∈ X.link i f j) ↔
    ∃ x ∈ M, (∀ p : Fin R, (p : ℕ) < (i : ℕ) - j → 0 ≤ x p) ∧ extendZero R x = e
  mem_span_iff : ∀ e r, (e, r) ∈ X.link i f j → ∀ x ∈ M, extendZero R x = e → ∀ U,
    U ∈ Submodule.span ℝ (range r.vec) ↔
      (∃ u ∈ Submodule.span ℝ (tangentConeAt ℝ M x), U.1 = extendZero R u) ∧
        ∀ d : Fin n, (d : ℕ) < i → U.2 d = 0

/-- The laws of links read through frames.

* (`exists_double`) every stratum of a link has a double;
* (`exists_pos`) if it is not empty it has a point with positive radial coordinates;
* (`vec_eq_zero`) a representative has as many vectors as the dimension of the stratum;
* (`exists_smul`) representatives over one point differ by a rotation;
* (`eq_one_of_smul_eq`) rotations move every frame;
* (`eventually_mem`) near a point of a link the links over nearby frames have points. -/
structure IsLinkData (X : ConfigShape n k) : Prop where
  exists_double : ∀ (i : Fin k) (f : X.Frame i.succ) (j : Fin ((i : ℕ) + 1)),
    ∃ (R : ℕ) (M : Set (Fin R → ℝ)), IsLinkDouble X i f j M
  exists_pos : ∀ (i : Fin k) (f : X.Frame i.succ) (j : Fin ((i : ℕ) + 1)),
    (X.link i f j).Nonempty →
      ∃ e r, (e, r) ∈ X.link i f j ∧ ∀ p < (i : ℕ) - j, 0 < e p
  vec_eq_zero : ∀ (i : Fin k) (f : X.Frame i.succ) (j : Fin ((i : ℕ) + 1)) e r,
    (e, r) ∈ X.link i f j → ∀ d : Fin n, n - (j : ℕ) ≤ d → r.vec d = 0
  exists_smul : ∀ (i : Fin k) (f : X.Frame i.succ) (j : Fin ((i : ℕ) + 1)) e
    (r r' : StratumRep X (j.castLE (Nat.succ_le_succ i.isLt.le))),
    (e, r) ∈ X.link i f j → (e, r') ∈ X.link i f j →
      ∃ g : Matrix.orthogonalGroup
        (Fin (n - (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)))) ℝ, g • r = r'
  eq_one_of_smul_eq : ∀ (j : Fin (k + 1)) (g : Matrix.orthogonalGroup (Fin (n - j)) ℝ)
    (f : X.Frame j), g • f = f → g = 1
  eventually_mem : ∀ (i : Fin k) (f : X.Frame i.succ) (j : Fin ((i : ℕ) + 1)) e r,
    (e, r) ∈ X.link i f j → ∀ U ∈ 𝓝 e, ∀ᶠ f' in 𝓝 f, ∃ e' ∈ U, ∃ r', (e', r') ∈ X.link i f' j

variable {X : ConfigShape n k} {i : Fin k} {f : X.Frame i.succ} {j : Fin ((i : ℕ) + 1)}
  {e : ℕ → ℝ} {r : StratumRep X (j.castLE (Nat.succ_le_succ i.isLt.le))}

/-- The radial coordinates of the points of a link are not negative. -/
theorem IsLinkData.nonneg (hX : IsLinkData X) (h : (e, r) ∈ X.link i f j) {p : ℕ}
    (hp : p < (i : ℕ) - j) : 0 ≤ e p := by
  obtain ⟨R, M, hM⟩ := hX.exists_double i f j
  obtain ⟨x, -, hpos, rfl⟩ := (hM.exists_link_iff e).1 ⟨r, h⟩
  unfold extendZero
  split
  · exact hpos _ hp
  · exact le_rfl

/-- The vectors of a representative have no components in the directions of the box before
`i`. -/
theorem IsLinkData.vec_snd_eq_zero (hX : IsLinkData X) (h : (e, r) ∈ X.link i f j) (q : Fin n)
    {d : Fin n} (hd : (d : ℕ) < i) : (r.vec q).2 d = 0 := by
  obtain ⟨R, M, hM⟩ := hX.exists_double i f j
  obtain ⟨x, hx, -, he⟩ := (hM.exists_link_iff e).1 ⟨r, h⟩
  exact ((hM.mem_span_iff e r h x hx he _).1 (Submodule.subset_span (mem_range_self q))).2 d hd

/-- **The box is seen.** Every combination of the directions of the box is the box component of a
combination of the vectors of a representative without components along the link. -/
theorem IsLinkData.exists_mem_span (hX : IsLinkData X) (h : (e, r) ∈ X.link i f j)
    (a : Fin n → ℝ) (ha : ∀ d : Fin n, (d : ℕ) < i → a d = 0) :
    ((0, a) : Ambient n) ∈ Submodule.span ℝ (range r.vec) := by
  obtain ⟨R, M, hM⟩ := hX.exists_double i f j
  obtain ⟨x, hx, -, he⟩ := (hM.exists_link_iff e).1 ⟨r, h⟩
  exact (hM.mem_span_iff e r h x hx he _).2
    ⟨⟨0, Submodule.zero_mem _, funext fun p ↦ by simp [extendZero]⟩, ha⟩

end CobordismSingularities.Structured.Excision

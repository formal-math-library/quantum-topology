import Canon.Geometry.Manifold.GenericMap.Chambering
import Canon.Lemmas.GenericMap.CompactChambering
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Order.Interval.Set.IsoIoo
import Canon.Lemmas.Topology.OpenConeArcs
import Canon.Lemmas.GenericMap.GraphGraphic
import Canon.Lemmas.ComplementaryLemmas.GenericMap.SlantedEdge
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for the open cone of a stratified space

The tests of `PointedOpenCone.apex`, the cone point of the open cone `CX`, and of
`PointedOpenCone.skeleton`, the filtration `(CX)_0 ⊆ (CX)_1 ⊆ ⋯` of the cone that a filtration
`X_0 ⊆ X_1 ⊆ ⋯` of `X` defines.

* The points: `X × {0}` is collapsed to the cone point and the quotient map is injective
  elsewhere (`point_eq_apex_iff`, `point_eq_point_iff`, `eq_apex_or_exists_point`); the cone on
  the empty space is a point (`eq_apex_of_isEmpty`).
* The topology: the cone is the quotient space of `X × [0, 1)` (`isOpen_iff_preimage_point`,
  `isQuotientMap_point`), and the cone on one point is the interval `[0, 1)` with the cone
  point at `0` (`exists_homeomorph_unit`).
* The filtration: `(CX)_0` is the cone point; `(CX)_{k+1}` is the union of the cone point with
  `X_k × (0, 1)`; the chain is increasing, closed and ends with the whole cone
  (`skeleton_zero`, `skeleton_succ`, `point_mem_skeleton_succ_iff`, `skeleton_mono`,
  `isClosed_skeleton`, `skeleton_succ_eq_univ`).
* The local models: the Euclidean model has one stratum, and the filtration of the conical
  model of a link is that of its open cone (`mem_euclidean_skeleton_iff`,
  `mem_cone_skeleton_iff`).
* The arcs at the cone point: four for the cone on the complete graph on four vertices, two for
  the cone on `P` (`natCard_arcs_completeGraphFour`, `natCard_arcs_pGraph`).
* The strata: the stratum `(CX)_{k+2} \ (CX)_{k+1}` is the product of the stratum
  `X_{k+1} \ X_k` with `(0, 1)`, and the one-dimensional stratum consists of disjoint open
  arcs, one over each point of `X_0` (`skeleton_succ_succ_diff`,
  `skeleton_one_diff_skeleton_zero`, `disjoint_arcs`).
-/

namespace OpenConeSanity

open Set PointedOpenCone

section Points

variable {X : Type*}

/-- The point of the cone over `x ∈ X` at the height `t ∈ [0, 1)`: the image of `(x, t)` under
the quotient map `X × [0, 1) → CX`. -/
def point (x : X) (t : Ico (0 : ℝ) 1) : PointedOpenCone X :=
  Quotient.mk (PointedOpenCone.setoid X) (Sum.inr (x, t))

/-- The points of `X × {0}` are collapsed to the cone point, and no other point is. -/
theorem point_eq_apex_iff (x : X) (t : Ico (0 : ℝ) 1) : point x t = apex ↔ (t : ℝ) = 0 := by
  have hq : point x t = apex ↔
      (PointedOpenCone.setoid X).r (Sum.inr (x, t)) (Sum.inl ()) := Quotient.eq
  rw [hq]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact absurd h (by simp)
    · exact h
  · intro h
    exact Or.inr ⟨h, trivial⟩

/-- Two points of `X × [0, 1)` have the same image in the cone exactly when they are equal or
both lie in `X × {0}`: the quotient map is injective on `X × (0, 1)`. -/
theorem point_eq_point_iff (x y : X) (t s : Ico (0 : ℝ) 1) :
    point x t = point y s ↔ (x = y ∧ t = s) ∨ ((t : ℝ) = 0 ∧ (s : ℝ) = 0) := by
  have hq : point x t = point y s ↔
      (PointedOpenCone.setoid X).r (Sum.inr (x, t)) (Sum.inr (y, s)) := Quotient.eq
  rw [hq]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, h2⟩

/-- Every point of the cone is the cone point or the image of a point of `X × (0, 1)`. -/
theorem eq_apex_or_exists_point (p : PointedOpenCone X) :
    p = apex ∨ ∃ (x : X) (t : Ico (0 : ℝ) 1), 0 < (t : ℝ) ∧ p = point x t := by
  induction p using Quotient.inductionOn with
  | h a =>
    rcases a with ⟨⟩ | ⟨x, t⟩
    · exact Or.inl rfl
    · rcases t.2.1.eq_or_lt with h | h
      · exact Or.inl ((point_eq_apex_iff x t).2 h.symm)
      · exact Or.inr ⟨x, t, h, rfl⟩

/-- The cone on the empty space is a point. -/
theorem eq_apex_of_isEmpty [IsEmpty X] (p : PointedOpenCone X) : p = apex := by
  rcases eq_apex_or_exists_point p with h | ⟨x, -⟩
  · exact h
  · exact isEmptyElim x

end Points

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- A subset of the cone is open exactly when its preimage in `X × [0, 1)` is open. -/
theorem isOpen_iff_preimage_point (U : Set (PointedOpenCone X)) :
    IsOpen U ↔ IsOpen ((fun p : X × Ico (0 : ℝ) 1 => point p.1 p.2) ⁻¹' U) := by
  have h : IsOpen U ↔ IsOpen (Quotient.mk (PointedOpenCone.setoid X) ⁻¹' U) := Iff.rfl
  rw [h, isOpen_sum_iff]
  exact ⟨fun h => h.2, fun h => ⟨isOpen_discrete _, h⟩⟩

/-- For a non-empty space `X`, the cone is the quotient space of `X × [0, 1)` that collapses
`X × {0}` to a point. -/
theorem isQuotientMap_point [Nonempty X] :
    Topology.IsQuotientMap (fun p : X × Ico (0 : ℝ) 1 => point p.1 p.2) := by
  refine (Topology.isQuotientMap_iff _).2
    ⟨Topology.isCoinducing_iff.2 fun U => (isOpen_iff_preimage_point U).symm, fun p => ?_⟩
  rcases eq_apex_or_exists_point p with rfl | ⟨x, t, -, rfl⟩
  · exact ⟨(Classical.arbitrary X, ⟨0, by simp⟩), (point_eq_apex_iff _ _).2 rfl⟩
  · exact ⟨(x, t), rfl⟩

/-- The cone on one point is the half-open interval `[0, 1)`, with the cone point at `0`. -/
theorem exists_homeomorph_unit :
    ∃ e : PointedOpenCone Unit ≃ₜ Ico (0 : ℝ) 1, e apex = ⟨0, by simp⟩ := by
  let f₀ : Unit ⊕ Unit × Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1 :=
    Sum.elim (fun _ => ⟨0, by simp⟩) Prod.snd
  have hf₀ : Continuous f₀ := Continuous.sumElim continuous_const continuous_snd
  have hresp : ∀ a b : Unit ⊕ Unit × Ico (0 : ℝ) 1, (PointedOpenCone.setoid Unit).r a b →
      f₀ a = f₀ b := by
    rintro a b (rfl | ⟨h1, h2⟩)
    · rfl
    · rcases a with ⟨⟩ | ⟨⟨⟩, t⟩ <;> rcases b with ⟨⟩ | ⟨⟨⟩, s⟩
      · rfl
      · exact Subtype.ext h2.symm
      · exact Subtype.ext h1
      · exact Subtype.ext (h1.trans h2.symm)
  let f : PointedOpenCone Unit → Ico (0 : ℝ) 1 := fun p => Quotient.lift f₀ hresp p
  have hf : Continuous f := hf₀.quotient_lift hresp
  let g : Ico (0 : ℝ) 1 → PointedOpenCone Unit := fun t => point () t
  have hg : Continuous g :=
    (isQuotientMap_point (X := Unit)).continuous.comp (Continuous.prodMk_right ())
  have hgf : ∀ p, g (f p) = p := by
    intro p
    rcases eq_apex_or_exists_point p with rfl | ⟨⟨⟩, t, -, rfl⟩
    · exact (point_eq_apex_iff () _).2 rfl
    · rfl
  exact ⟨⟨⟨f, g, hgf, fun t => rfl⟩, hf, hg⟩, rfl⟩

end Topology

section Skeleton

variable {X : Type*}

/-- The cone point lies in every member of the filtration of the cone. -/
theorem apex_mem_skeleton (s : ℕ → Set X) (j : ℕ) : apex ∈ skeleton s j :=
  ⟨Sum.inl (), trivial, rfl⟩

/-- A point of the cone over `x ∈ X` lies in `(CX)_{k+1}` exactly when it is the cone point
or `x ∈ X_k`. -/
theorem point_mem_skeleton_succ_iff (s : ℕ → Set X) (k : ℕ) (x : X) (t : Ico (0 : ℝ) 1) :
    point x t ∈ skeleton s (k + 1) ↔ (t : ℝ) = 0 ∨ x ∈ s k := by
  constructor
  · rintro ⟨a, ha, hEq⟩
    rcases a with ⟨⟩ | ⟨y, r⟩
    · exact Or.inl ((point_eq_apex_iff x t).1 hEq.symm)
    · rcases (point_eq_point_iff y x r t).1 hEq with ⟨rfl, rfl⟩ | ⟨-, h⟩
      · rcases ha with h | ⟨i, hi, hx⟩
        · exact Or.inl h
        · exact Or.inr ((Nat.succ_injective hi) ▸ hx)
      · exact Or.inl h
  · rintro (h | h)
    · rw [(point_eq_apex_iff x t).2 h]
      exact apex_mem_skeleton s _
    · exact ⟨Sum.inr (x, t), Or.inr ⟨k, rfl, h⟩, rfl⟩

/-- The bottom member `(CX)_0` of the filtration is the cone point alone. -/
theorem skeleton_zero (s : ℕ → Set X) : skeleton s 0 = {apex} := by
  ext p
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases a with ⟨⟩ | ⟨y, r⟩
    · rfl
    · rcases ha with h | ⟨i, hi, -⟩
      · exact (point_eq_apex_iff y r).2 h
      · exact absurd hi (Nat.succ_ne_zero i)
  · rintro rfl
    exact apex_mem_skeleton s 0

/-- For `k ≥ 0`, the member `(CX)_{k+1}` of the filtration is the union of the cone point with
the image of `X_k × (0, 1)`. -/
theorem skeleton_succ (s : ℕ → Set X) (k : ℕ) :
    skeleton s (k + 1) = insert apex ((fun p : X × Ico (0 : ℝ) 1 => point p.1 p.2) ''
        (s k ×ˢ {t : Ico (0 : ℝ) 1 | 0 < (t : ℝ)})) := by
  ext p
  rcases eq_apex_or_exists_point p with rfl | ⟨x, t, ht, rfl⟩
  · exact ⟨fun _ => Set.mem_insert _ _, fun _ => apex_mem_skeleton s _⟩
  · rw [point_mem_skeleton_succ_iff]
    constructor
    · rintro (h | h)
      · exact absurd h ht.ne'
      · exact Or.inr ⟨(x, t), ⟨h, ht⟩, rfl⟩
    · rintro (h | ⟨⟨y, r⟩, ⟨hy, hr⟩, hEq⟩)
      · exact Or.inl ((point_eq_apex_iff x t).1 h)
      · rcases (point_eq_point_iff y x r t).1 hEq with ⟨rfl, rfl⟩ | ⟨h, -⟩
        · exact Or.inr hy
        · exact absurd h (ne_of_gt hr)

/-- An increasing chain of subsets of `X` gives an increasing chain of subsets of the cone. -/
theorem skeleton_mono (s : ℕ → Set X) (hs : Monotone s) : Monotone (skeleton s) := by
  refine monotone_nat_of_le_succ fun j => ?_
  rcases j with _ | k
  · rw [skeleton_zero]
    rintro _ rfl
    exact apex_mem_skeleton s _
  · intro p hp
    rcases eq_apex_or_exists_point p with rfl | ⟨x, t, ht, rfl⟩
    · exact apex_mem_skeleton s _
    · rw [point_mem_skeleton_succ_iff] at hp ⊢
      exact hp.imp_right fun h => hs (Nat.le_succ k) h

/-- If `X_n` is all of `X`, then `(CX)_{n+1}` is the whole cone. -/
theorem skeleton_succ_eq_univ (s : ℕ → Set X) (n : ℕ) (h : s n = univ) :
    skeleton s (n + 1) = univ := by
  ext p
  simp only [mem_univ, iff_true]
  rcases eq_apex_or_exists_point p with rfl | ⟨x, t, -, rfl⟩
  · exact apex_mem_skeleton s _
  · exact (point_mem_skeleton_succ_iff s n x t).2 (Or.inr (h ▸ mem_univ x))

/-- The stratum `(CX)_{k+2} \ (CX)_{k+1}` of the cone is the image of the product of the
stratum `X_{k+1} \ X_k` with the open interval `(0, 1)`. -/
theorem skeleton_succ_succ_diff (s : ℕ → Set X) (k : ℕ) :
    skeleton s (k + 2) \ skeleton s (k + 1) = (fun p : X × Ico (0 : ℝ) 1 => point p.1 p.2) ''
        ((s (k + 1) \ s k) ×ˢ {t : Ico (0 : ℝ) 1 | 0 < (t : ℝ)}) := by
  ext p
  rcases eq_apex_or_exists_point p with rfl | ⟨x, t, ht, rfl⟩
  · constructor
    · rintro ⟨-, h⟩
      exact absurd (apex_mem_skeleton s _) h
    · rintro ⟨⟨y, r⟩, ⟨-, hr⟩, hEq⟩
      exact absurd ((point_eq_apex_iff y r).1 hEq) (ne_of_gt hr)
  · rw [mem_sdiff, point_mem_skeleton_succ_iff, point_mem_skeleton_succ_iff]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 ht.ne'
      · exact ⟨(x, t), ⟨⟨h1, fun h => h2 (Or.inr h)⟩, ht⟩, rfl⟩
    · rintro ⟨⟨y, r⟩, ⟨⟨hy1, hy2⟩, hr⟩, hEq⟩
      rcases (point_eq_point_iff y x r t).1 hEq with ⟨rfl, rfl⟩ | ⟨h, -⟩
      · exact ⟨Or.inr hy1, fun h => h.elim (fun h => ht.ne' h) hy2⟩
      · exact absurd h (ne_of_gt hr)

/-- The one-dimensional stratum `(CX)_1 \ (CX)_0` of the cone consists of the open arcs
`{x} × (0, 1)` over the points `x` of `X_0`: one arc over each vertex. -/
theorem skeleton_one_diff_skeleton_zero (s : ℕ → Set X) :
    skeleton s 1 \ skeleton s 0 = ⋃ x ∈ s 0, (fun t : Ico (0 : ℝ) 1 => point x t) ''
        {t : Ico (0 : ℝ) 1 | 0 < (t : ℝ)} := by
  ext p
  rw [skeleton_zero, mem_sdiff, mem_singleton_iff, mem_iUnion₂]
  rcases eq_apex_or_exists_point p with rfl | ⟨x, t, ht, rfl⟩
  · constructor
    · rintro ⟨-, h⟩
      exact absurd rfl h
    · rintro ⟨y, -, r, hr, hEq⟩
      exact absurd ((point_eq_apex_iff y r).1 hEq) (ne_of_gt hr)
  · rw [point_mem_skeleton_succ_iff, point_eq_apex_iff]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact ⟨x, h1, t, ht, rfl⟩
    · rintro ⟨y, hy, r, hr, hEq⟩
      rcases (point_eq_point_iff y x r t).1 hEq with ⟨rfl, rfl⟩ | ⟨h, -⟩
      · exact ⟨Or.inr hy, ht.ne'⟩
      · exact absurd h (ne_of_gt hr)

/-- The arcs over two different points of `X` are disjoint, and each arc is a copy of the open
interval. -/
theorem disjoint_arcs (x y : X) (h : x ≠ y) :
    Disjoint ((fun t : Ico (0 : ℝ) 1 => point x t) '' {t : Ico (0 : ℝ) 1 | 0 < (t : ℝ)})
        ((fun t : Ico (0 : ℝ) 1 => point y t) '' {t : Ico (0 : ℝ) 1 | 0 < (t : ℝ)}) ∧
      InjOn (fun t : Ico (0 : ℝ) 1 => point x t) {t : Ico (0 : ℝ) 1 | 0 < (t : ℝ)} := by
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨r, -, hEq⟩
    rcases (point_eq_point_iff y x r t).1 hEq with ⟨h', -⟩ | ⟨-, h'⟩
    · exact h h'.symm
    · exact (ne_of_gt ht) h'
  · intro t ht r _ hEq
    rcases (point_eq_point_iff x x t r).1 hEq with ⟨-, h'⟩ | ⟨h', -⟩
    · exact h'
    · exact absurd h' (ne_of_gt ht)

end Skeleton

section Closed

variable {X : Type*} [TopologicalSpace X]

/-- A chain of closed subsets of `X` gives a chain of closed subsets of the cone. -/
theorem isClosed_skeleton (s : ℕ → Set X) (hs : ∀ i, IsClosed (s i)) (j : ℕ) :
    IsClosed (skeleton s j) := by
  rw [← isOpen_compl_iff, isOpen_iff_preimage_point, preimage_compl, isOpen_compl_iff]
  have h0 : IsClosed {p : X × Ico (0 : ℝ) 1 | (p.2 : ℝ) = 0} :=
    isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const
  rcases j with _ | k
  · have h : (fun p : X × Ico (0 : ℝ) 1 => point p.1 p.2) ⁻¹' skeleton s 0 =
        {p : X × Ico (0 : ℝ) 1 | (p.2 : ℝ) = 0} := by
      ext ⟨x, t⟩
      rw [skeleton_zero]
      exact point_eq_apex_iff x t
    rw [h]
    exact h0
  · have h : (fun p : X × Ico (0 : ℝ) 1 => point p.1 p.2) ⁻¹' skeleton s (k + 1) =
        {p : X × Ico (0 : ℝ) 1 | (p.2 : ℝ) = 0} ∪ Prod.fst ⁻¹' s k := by
      ext ⟨x, t⟩
      exact point_mem_skeleton_succ_iff s k x t
    rw [h]
    exact h0.union ((hs k).preimage continuous_fst)

end Closed

section LocalModels

open Stratified

/-- The Euclidean local model `ℝⁿ` has a single stratum, of dimension `n`: its filtration is
empty below `n` and everything from `n` on. -/
theorem mem_euclidean_skeleton_iff (n j : ℕ) (z : (LocalModel.euclidean n).Carrier) :
    z ∈ (LocalModel.euclidean n).skeleton j ↔ n ≤ j := by
  constructor
  · rintro ⟨d, hd, -⟩
    have h : ∑ i : Fin (LocalModel.euclidean n).m, d i = 0 :=
      Finset.sum_eq_zero fun i _ => i.elim0
    rw [h, add_zero] at hd
    exact hd
  · intro h
    refine ⟨fun i => i.elim0, ?_, fun i => i.elim0⟩
    have h0 : ∑ i : Fin (LocalModel.euclidean n).m, (fun i => i.elim0 : Fin 0 → ℕ) i = 0 :=
      Finset.sum_eq_zero fun i _ => i.elim0
    rw [h0, add_zero]
    exact h

/-- The filtration of the conical local model `C(P)` of a link `P` is the filtration of the
open cone. -/
theorem mem_cone_skeleton_iff {d : ℕ} (P : FilteredSpace d) (j : ℕ)
    (z : (LocalModel.cone P).Carrier) :
    z ∈ (LocalModel.cone P).skeleton j ↔ z.2 (0 : Fin 1) ∈ skeleton P.skel j := by
  constructor
  · rintro ⟨e, he, hz⟩
    have h1 : (∑ i : Fin 1, e i) = e (0 : Fin 1) := Fin.sum_univ_one fun i : Fin 1 => e i
    have h2 : (0 : ℕ) + ∑ i : Fin 1, e i ≤ j := he
    rw [h1, zero_add] at h2
    exact skeleton_mono P.skel P.monotone_skel h2 (hz (0 : Fin 1))
  · intro h
    refine ⟨fun _ => j, ?_, fun i => ?_⟩
    · have h1 : (∑ _i : Fin 1, j) = j := Fin.sum_univ_one fun _ : Fin 1 => j
      have h2 : (0 : ℕ) + ∑ _i : Fin 1, j ≤ j := by rw [h1, zero_add]
      exact h2
    · have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      rw [hi]
      exact h

end LocalModels

section Arcs

open Stratified GenericMap Topology

theorem natCard_vertices {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T1Space Z]
    (A : Set Y) (g : Y → Z) (hg : Continuous g) (hi : Function.Injective g) (V : Set Z)
    [Finite V] (hA : ∀ y, y ∈ A ↔ g y ∈ V) (hV : V ⊆ range g) :
    DiscreteTopology A ∧ Nat.card A = V.ncard := by
  let f : A → V := fun z => ⟨g z, (hA z).1 z.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun z w h => Subtype.ext (hi (congrArg Subtype.val h)), fun v => ?_⟩
    obtain ⟨y, hy⟩ := hV v.2
    exact ⟨⟨y, (hA y).2 (hy ▸ v.2)⟩, Subtype.ext hy⟩
  exact ⟨DiscreteTopology.of_continuous_injective ((hg.comp continuous_subtype_val).subtype_mk _)
    hf.1, by rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_coe_set_eq]⟩

/-- The zero-dimensional stratum of a graph made of segments consists of the given vertices. -/
theorem natCard_vertices_ofSegments {N : ℕ} (pos : Fin N → Fin 3 → ℝ)
    (hpos : Function.Injective pos) (edges : List (Fin N × Fin N)) (verts : Finset (Fin N))
    (hv : ∀ v ∈ verts, ∃ e ∈ edges, v = e.1 ∨ v = e.2) :
    DiscreteTopology
        (Set.filtrationStratum (FilteredSpace.ofSegments pos edges verts).skel 0) ∧
      Nat.card (Set.filtrationStratum (FilteredSpace.ofSegments pos edges verts).skel 0) =
        verts.card := by
  have : Finite (pos '' (verts : Set (Fin N)) : Set (Fin 3 → ℝ)) :=
    (verts.finite_toSet.image pos).to_subtype
  obtain ⟨hd, hc⟩ := natCard_vertices
    (Set.filtrationStratum (FilteredSpace.ofSegments pos edges verts).skel 0)
    (fun y : (FilteredSpace.ofSegments pos edges verts).carrier => (Subtype.val y : Fin 3 → ℝ))
    continuous_subtype_val Subtype.val_injective (pos '' (verts : Set (Fin N))) (fun y => Iff.rfl)
    (by
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨e, he, hie⟩ := hv i hi
      refine ⟨⟨pos i, mem_iUnion₂.2 ⟨e, he, ?_⟩⟩, rfl⟩
      rcases hie with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _])
  exact ⟨hd, hc.trans (by rw [ncard_image_of_injective _ hpos, ncard_coe_finset])⟩

/-- The cone on the complete graph on four vertices has four arcs at the cone point. -/
theorem natCard_arcs_completeGraphFour :
    Nat.card (ConnectedComponents (Set.filtrationStratum
      (PointedOpenCone.skeleton completeGraphFour.skel) 1)) = 4 := by
  obtain ⟨hd, hc⟩ := natCard_vertices_ofSegments
    (![0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] : Fin 4 → Fin 3 → ℝ) (fun a b h => by
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      fin_cases a <;> fin_cases b <;> simp at h0 h1 h2 ⊢)
    k4Edges Finset.univ (fun v _ => by
      fin_cases v <;> simp [k4Edges])
  haveI : DiscreteTopology (Set.filtrationStratum completeGraphFour.skel 0) := hd
  exact (natCard_arcs completeGraphFour.skel).trans (hc.trans (Finset.card_fin 4))

/-- The cone on `P` has two arcs at the cone point. -/
theorem natCard_arcs_pGraph :
    Nat.card (ConnectedComponents (Set.filtrationStratum
      (PointedOpenCone.skeleton pGraph.skel) 1)) = 2 := by
  obtain ⟨hd, hc⟩ := natCard_vertices_ofSegments
    (![0, ![1, 0, 0], ![0, 1, 0], ![-1, 0, 0]] : Fin 4 → Fin 3 → ℝ) (fun a b h => by
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      fin_cases a <;> fin_cases b <;> simp at h0 h1 ⊢ <;> linarith)
    pGraphEdges {0, 3} (fun v hv => by
      fin_cases hv <;> simp [pGraphEdges])
  haveI : DiscreteTopology (Set.filtrationStratum pGraph.skel 0) := hd
  exact (natCard_arcs pGraph.skel).trans (hc.trans rfl)

end Arcs

end OpenConeSanity

namespace GenericMap.ChamberingModelsSanity

open Set Stratified PointedOpenCone OpenConeSanity

/-- The valence of a one-dimensional local model, the total number of points of its
links: the number of arcs that leave its origin. -/
noncomputable def valence (M : ConeProduct.{0} 1) : ℕ := ∑ i, Nat.card (M.link i).carrier

/-- The line has no link, so its valence is `0`. -/
theorem valence_euclidean : valence (LocalModel.euclidean 1) = 0 :=
  Finset.sum_eq_zero fun i _ => i.elim0

/-- The cone on `r` points has valence `r`. -/
theorem valence_cone_finDiscrete (r : ℕ) : valence (LocalModel.cone (Link.finDiscrete r)) = r := by
  have h : valence (LocalModel.cone (Link.finDiscrete r)) =
      Nat.card ((LocalModel.cone (Link.finDiscrete r)).link (0 : Fin 1)).carrier :=
    Fin.sum_univ_one fun i : Fin 1 =>
      Nat.card ((LocalModel.cone (Link.finDiscrete r)).link i).carrier
  rw [h]
  exact Nat.card_fin r

/-- The three local models of the source are permitted: the line `ℝ`, the cone `C₁` on one point
and the cone `C₃` on three points. -/
theorem mem_chamberingGraphModels :
    LocalModel.euclidean 1 ∈ chamberingGraphModels ∧
      LocalModel.cone (Link.finDiscrete 1) ∈ chamberingGraphModels ∧
        LocalModel.cone (Link.finDiscrete 3) ∈ chamberingGraphModels :=
  ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩

/-- Every vertex of a chambering graph is univalent or trivalent: a permitted model has no
vertex (valence `0`, the line), or one arc, or three arcs at its cone point. -/
theorem valence_of_mem {M : ConeProduct.{0} 1} (h : M ∈ chamberingGraphModels) :
    valence M = 0 ∨ valence M = 1 ∨ valence M = 3 := by
  rcases h with rfl | rfl | rfl
  · exact Or.inl valence_euclidean
  · exact Or.inr (Or.inl (valence_cone_finDiscrete 1))
  · exact Or.inr (Or.inr (valence_cone_finDiscrete 3))

/-- Exclusion: the cone on `r` points is a permitted model only for `r = 1` and `r = 3`. An
isolated point (`r = 0`), a bivalent vertex (`r = 2`) and a vertex of valence four or more are
not permitted. -/
theorem cone_finDiscrete_mem_iff (r : ℕ) :
    LocalModel.cone (Link.finDiscrete r) ∈ chamberingGraphModels ↔ r = 1 ∨ r = 3 := by
  constructor
  · intro h
    have hv := valence_of_mem h
    rw [valence_cone_finDiscrete] at hv
    rcases hv with rfl | hv
    · have h0 : (LocalModel.cone (Link.finDiscrete 0)).k = 0 := rfl
      rcases h with h | h | h
      · rw [h] at h0
        exact absurd h0 one_ne_zero
      · have := congrArg valence h
        rw [valence_cone_finDiscrete, valence_cone_finDiscrete] at this
        exact absurd this zero_ne_one
      · have := congrArg valence h
        rw [valence_cone_finDiscrete, valence_cone_finDiscrete] at this
        exact absurd this (by norm_num)
    · exact hv
  · rintro (rfl | rfl)
    · exact mem_chamberingGraphModels.2.1
    · exact mem_chamberingGraphModels.2.2

/-- The three permitted models are pairwise different: there are exactly three. -/
theorem ncard_chamberingGraphModels : chamberingGraphModels.ncard = 3 := by
  have h13 : LocalModel.cone (Link.finDiscrete 1) ≠ LocalModel.cone (Link.finDiscrete 3) :=
    fun h => by
      have := congrArg valence h
      rw [valence_cone_finDiscrete, valence_cone_finDiscrete] at this
      exact absurd this (by norm_num)
  have h01 : LocalModel.euclidean 1 ≠ LocalModel.cone (Link.finDiscrete 1) := fun h => by
    have := congrArg valence h
    rw [valence_cone_finDiscrete, valence_euclidean] at this
    exact absurd this zero_ne_one
  have h03 : LocalModel.euclidean 1 ≠ LocalModel.cone (Link.finDiscrete 3) := fun h => by
    have := congrArg valence h
    rw [valence_cone_finDiscrete, valence_euclidean] at this
    exact absurd this (by norm_num)
  rw [chamberingGraphModels, Set.ncard_insert_of_notMem, Set.ncard_pair h13]
  rintro (h | h)
  · exact h01 h
  · exact h03 h

/-- The strata of the permitted models: each is one-dimensional (its `1`-skeleton is everything),
and its `0`-dimensional stratum is empty (the line) or consists of the origin alone (the cone
point of `C₁` and of `C₃`). -/
theorem skeleton_of_mem {M : ConeProduct.{0} 1} (h : M ∈ chamberingGraphModels) :
    M.skeleton 1 = univ ∧ (M.skeleton 0 = ∅ ∨ M.skeleton 0 = {M.origin}) := by
  have hcone (r : ℕ) : (LocalModel.cone (Link.finDiscrete r)).skeleton 1 = univ ∧
      (LocalModel.cone (Link.finDiscrete r)).skeleton 0 =
        {(LocalModel.cone (Link.finDiscrete r)).origin} := by
    constructor
    · refine eq_univ_of_forall fun z => (mem_cone_skeleton_iff _ 1 z).2 ?_
      rw [skeleton_succ_eq_univ (Link.finDiscrete r).skel 0 rfl]
      exact mem_univ _
    · ext z
      constructor
      · intro hz
        have hz' := (mem_cone_skeleton_iff _ 0 z).1 hz
        rw [OpenConeSanity.skeleton_zero] at hz'
        have hz'' : z.2 (0 : Fin 1) = apex := hz'
        refine Prod.ext (funext fun i => i.elim0) (funext fun i => ?_)
        have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
        rw [hi]
        exact hz''
      · intro hz
        have hz' : z = (LocalModel.cone (Link.finDiscrete r)).origin := hz
        rw [hz']
        exact (mem_cone_skeleton_iff _ 0 _).2 (OpenConeSanity.apex_mem_skeleton _ 0)
  rcases h with rfl | rfl | rfl
  · refine ⟨eq_univ_of_forall fun z => (mem_euclidean_skeleton_iff 1 1 z).2 le_rfl, Or.inl ?_⟩
    exact eq_empty_of_forall_notMem fun z hz =>
      absurd ((mem_euclidean_skeleton_iff 1 0 z).1 hz) (by norm_num)
  · exact ⟨(hcone 1).1, Or.inr (hcone 1).2⟩
  · exact ⟨(hcone 3).1, Or.inr (hcone 3).2⟩

/-- The first model is the real line: some permitted model has no vertex and carrier
homeomorphic to `ℝ`, with the origin at `0`. -/
theorem exists_mem_homeomorph_real :
    ∃ M ∈ chamberingGraphModels, M.skeleton 0 = ∅ ∧
      ∃ e : M.Carrier ≃ₜ ℝ, e M.origin = 0 := by
  refine ⟨LocalModel.euclidean 1, mem_chamberingGraphModels.1, ?_, ?_⟩
  · exact eq_empty_of_forall_notMem fun z hz =>
      absurd ((mem_euclidean_skeleton_iff 1 0 z).1 hz) (by norm_num)
  · have : Unique ((i : Fin (LocalModel.euclidean.{0} 1).m) →
        PointedOpenCone ((LocalModel.euclidean.{0} 1).link i).carrier) :=
      ⟨⟨fun i => i.elim0⟩, fun f => funext fun i => i.elim0⟩
    exact ⟨(Homeomorph.prodUnique _ _).trans (Homeomorph.funUnique (Fin 1) ℝ), rfl⟩

/-- The trivalent model: some permitted model has a vertex whose complement consists of three
pairwise disjoint open arcs. -/
theorem exists_mem_three_arcs :
    ∃ M ∈ chamberingGraphModels, M.skeleton 0 = {M.origin} ∧
      ∃ a : Fin 3 → Ico (0 : ℝ) 1 → M.Carrier,
        (∀ i, a i ⟨0, by simp⟩ = M.origin) ∧
          (∀ i, InjOn (a i) {t | 0 < (t : ℝ)}) ∧
            (∀ i j, i ≠ j →
              Disjoint (a i '' {t | 0 < (t : ℝ)}) (a j '' {t | 0 < (t : ℝ)})) ∧
              ({M.origin}ᶜ : Set M.Carrier) = ⋃ i, a i '' {t | 0 < (t : ℝ)} := by
  have hM := mem_chamberingGraphModels.2.2
  have hsk := (skeleton_of_mem hM).2
  refine ⟨LocalModel.cone (Link.finDiscrete 3), hM, ?_, ?_⟩
  · rcases hsk with h | h
    · have h0 : (LocalModel.cone (Link.finDiscrete 3)).origin ∈
          (LocalModel.cone (Link.finDiscrete 3)).skeleton 0 :=
        (mem_cone_skeleton_iff _ 0 _).2 (OpenConeSanity.apex_mem_skeleton _ 0)
      rw [h] at h0
      exact absurd h0 (notMem_empty _)
    · exact h
  · refine ⟨fun i t => (fun j => j.elim0, fun _ => point (X := Fin 3) i t), fun i => ?_,
      fun i => ?_, fun i j hij => ?_, ?_⟩
    · exact Prod.ext (funext fun j => j.elim0)
        (funext fun _ => (point_eq_apex_iff (X := Fin 3) i _).2 rfl)
    · intro t ht s _ hts
      rcases (point_eq_point_iff (X := Fin 3) i i t s).1
        (congrFun (congrArg Prod.snd hts) (0 : Fin 1)) with ⟨-, h'⟩ | ⟨h', -⟩
      · exact h'
      · exact absurd h' (ne_of_gt ht)
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
      exact Set.disjoint_left.1 (disjoint_arcs (X := Fin 3) i j hij).1 ⟨t, ht, rfl⟩
        ⟨s, hs, congrFun (congrArg Prod.snd hst) (0 : Fin 1)⟩
    · ext z
      rw [mem_compl_iff, mem_singleton_iff, mem_iUnion]
      constructor
      · intro hz
        rcases eq_apex_or_exists_point (z.2 (0 : Fin 1)) with h | ⟨i, t, ht, h⟩
        · refine absurd (Prod.ext (funext fun j => j.elim0) (funext fun j => ?_)) hz
          have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
          rw [hj]
          exact h
        · refine ⟨i, t, ht, Prod.ext (funext fun j => j.elim0) (funext fun j => ?_)⟩
          have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
          rw [hj]
          exact h.symm
      · rintro ⟨i, t, ht, rfl⟩ h
        have := congrFun (congrArg Prod.snd h) (0 : Fin 1)
        exact absurd ((point_eq_apex_iff (X := Fin 3) i t).1 this) (ne_of_gt ht)

end GenericMap.ChamberingModelsSanity

/-!
# Tests for chambers and subordinate chambering graphs and foams

The tests of `GenericMap.ChamberingGraph.IsSubordinate` (namespace `GenericMap.ChamberSanity`) and
of `GenericMap.ChamberingFoam.IsSubordinate` (namespace `GenericMap.FoamChamberSanity`), in the
strip `−1 ≤ y ≤ 1` and the slab over it.  The chambers are the components of what is left when
the graph or foam and the graphic are deleted.  A segment across the strip, as an edge or as a
fold curve, and a wall across the slab leave two chambers; for the cover by `x < 1` and `−1 < x`
they are subordinate and the empty graph and foam are not.
-/

namespace GenericMap.ChamberSanity

open Set Stratified OpenConeSanity
open scoped Topology ContDiff

/-- The graphic in `X` without curves or points. -/
def emptyGraphic (X : Set (Fin 2 → ℝ)) : Graphic2D X where
  Curve := Empty
  curve := fun c => c.elim
  foldIndex := fun c => c.elim
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := by simp
  isPreconnected := fun c => c.elim
  isLocalGraph := fun c => c.elim
  closure_subset := fun c => c.elim
  disjoint := fun c => c.elim
  disjoint_morse_cusp := by simp
  transverse := fun c => c.elim
  no_triple := fun c => (c 0).elim
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

/-- The strip `−1 ≤ y ≤ 1` of the plane. -/
def band : Set (Fin 2 → ℝ) := {q | q 1 ∈ Icc (-1 : ℝ) 1}

/-- The vertical segment `x = 0` across the strip. -/
def axis : Set (Fin 2 → ℝ) := {q | q 0 = 0 ∧ q ∈ band}

/-- The part `x < 0` of the strip. -/
def leftHalf : Set (Fin 2 → ℝ) := {q | q 0 < 0 ∧ q ∈ band}

/-- The part `0 < x` of the strip. -/
def rightHalf : Set (Fin 2 → ℝ) := {q | 0 < q 0 ∧ q ∈ band}

theorem isClosed_band : IsClosed band := isClosed_Icc.preimage (continuous_apply 1)

theorem isClosed_axis : IsClosed axis :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter isClosed_band

theorem isLinearMap_coord (i : Fin 2) : IsLinearMap ℝ fun q : Fin 2 → ℝ => q i :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem convex_band : Convex ℝ band :=
  (convex_Icc (-1 : ℝ) 1).is_linear_preimage (isLinearMap_coord 1)

theorem zero_mem_band : (0 : Fin 2 → ℝ) ∈ band := by simp [band]

theorem convex_axis : Convex ℝ axis :=
  (convex_hyperplane (isLinearMap_coord 0) 0).inter convex_band

theorem isCompact_axis : IsCompact axis := by
  refine (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset isClosed_axis fun q hq => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i
  · show ‖q 0‖ ≤ 1
    rw [hq.1]; simp
  · exact abs_le.2 hq.2

theorem isPreconnected_axis : IsPreconnected axis := convex_axis.isPreconnected

theorem isPreconnected_leftHalf : IsPreconnected leftHalf :=
  ((convex_halfSpace_lt (isLinearMap_coord 0) 0).inter convex_band).isPreconnected

theorem isPreconnected_rightHalf : IsPreconnected rightHalf :=
  ((convex_halfSpace_gt (isLinearMap_coord 0) 0).inter convex_band).isPreconnected

theorem interior_band : interior band = {q | q 1 ∈ Ioo (-1 : ℝ) 1} := by
  have h := (isOpenMap_eval (X := fun _ : Fin 2 => ℝ) 1).preimage_interior_eq_interior_preimage
    (continuous_apply 1) (Icc (-1 : ℝ) 1)
  rw [interior_Icc] at h
  exact h.symm

theorem frontier_band : frontier band = {q | q 1 = -1 ∨ q 1 = 1} := by
  have h := (isOpenMap_eval (X := fun _ : Fin 2 => ℝ) 1).preimage_frontier_eq_frontier_preimage
    (continuous_apply 1) (Icc (-1 : ℝ) 1)
  rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at h
  exact h.symm

/-- The strip is not bounded: compact type is a condition on the graph, not on the region. -/
theorem not_isCompact_band : ¬ IsCompact band := fun h => by
  have himage : (fun q : Fin 2 → ℝ => q 0) '' band = univ :=
    eq_univ_of_forall fun t => ⟨![t, 0], by simp [band], by simp⟩
  exact noncompact_univ ℝ (himage ▸ h.image (continuous_apply 0))

theorem leftHalf_union_rightHalf : leftHalf ∪ rightHalf = band \ axis := by
  ext q
  constructor
  · rintro (⟨h, hb⟩ | ⟨h, hb⟩)
    · exact ⟨hb, fun hq => h.ne hq.1⟩
    · exact ⟨hb, fun hq => h.ne' hq.1⟩
  · rintro ⟨hb, hq⟩
    rcases lt_or_gt_of_ne (show q 0 ≠ 0 from fun h => hq ⟨h, hb⟩) with h | h
    exacts [Or.inl ⟨h, hb⟩, Or.inr ⟨h, hb⟩]

/-- The component of a point of the left half in the strip without the segment. -/
theorem connectedComponentIn_band_diff_axis_of_neg {x : Fin 2 → ℝ} (hx : x ∈ leftHalf) :
    connectedComponentIn (band \ axis) x = leftHalf := by
  rw [← leftHalf_union_rightHalf]
  refine Subset.antisymm (fun y hy => ?_)
    (isPreconnected_leftHalf.subset_connectedComponentIn hx subset_union_left)
  have h : connectedComponentIn (leftHalf ∪ rightHalf) x ⊆ {q | q 0 < 0} :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt (continuous_apply 0) continuous_const)
      (isOpen_lt continuous_const (continuous_apply 0))
      (disjoint_left.2 fun q (h : q 0 < 0) (h' : 0 < q 0) => lt_asymm h h')
      ((connectedComponentIn_subset _ _).trans
        (union_subset_union (fun _ hq => hq.1) fun _ hq => hq.1))
      ⟨x, mem_connectedComponentIn (Or.inl hx), hx.1⟩
  exact (connectedComponentIn_subset _ _ hy).resolve_right fun h' => lt_asymm (h hy) h'.1

/-- The component of a point of the right half in the strip without the segment. -/
theorem connectedComponentIn_band_diff_axis_of_pos {x : Fin 2 → ℝ} (hx : x ∈ rightHalf) :
    connectedComponentIn (band \ axis) x = rightHalf := by
  rw [← leftHalf_union_rightHalf]
  refine Subset.antisymm (fun y hy => ?_)
    (isPreconnected_rightHalf.subset_connectedComponentIn hx subset_union_right)
  have h : connectedComponentIn (leftHalf ∪ rightHalf) x ⊆ {q | 0 < q 0} :=
    isPreconnected_connectedComponentIn.subset_right_of_subset_union
      (isOpen_lt (continuous_apply 0) continuous_const)
      (isOpen_lt continuous_const (continuous_apply 0))
      (disjoint_left.2 fun q (h : q 0 < 0) (h' : 0 < q 0) => lt_asymm h h')
      ((connectedComponentIn_subset _ _).trans
        (union_subset_union (fun _ hq => hq.1) fun _ hq => hq.1))
      ⟨x, mem_connectedComponentIn (Or.inr hx), hx.1⟩
  exact (connectedComponentIn_subset _ _ hy).resolve_left fun h' => lt_asymm (h hy) h'.1

/-- The components of the strip without the segment are its two halves. -/
theorem image_connectedComponentIn_band_diff_axis :
    connectedComponentIn (band \ axis) '' (band \ axis) = {leftHalf, rightHalf} := by
  ext C
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (leftHalf_union_rightHalf ▸ hx : x ∈ leftHalf ∪ rightHalf) with h | h
    · exact Or.inl (connectedComponentIn_band_diff_axis_of_neg h)
    · exact Or.inr (connectedComponentIn_band_diff_axis_of_pos h)
  · rintro (rfl | rfl)
    · have h : (![-1, 0] : Fin 2 → ℝ) ∈ leftHalf := by simp [leftHalf, band]
      exact ⟨_, leftHalf_union_rightHalf ▸ Or.inl h, connectedComponentIn_band_diff_axis_of_neg h⟩
    · have h : (![1, 0] : Fin 2 → ℝ) ∈ rightHalf := by simp [rightHalf, band]
      exact ⟨_, leftHalf_union_rightHalf ▸ Or.inr h, connectedComponentIn_band_diff_axis_of_pos h⟩

/-- The graphic in the strip with one fold curve, the segment `x = 0`, and no points. -/
def lineGraphic : Graphic2D band where
  Curve := Unit
  curve := fun _ => axis
  foldIndex := fun _ => 1
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := by
    simp only [iUnion_const, Finset.coe_empty, union_empty]
    exact fun q hq => hq.2
  isPreconnected := fun _ => isPreconnected_axis
  isLocalGraph := fun _ p _ => ⟨fun _ => 0, contDiffAt_const, univ, Filter.univ_mem, by
    simp only [inter_univ]; rfl⟩
  closure_subset := fun _ => by
    rw [isClosed_axis.closure_eq]
    exact fun q hq => Or.inl (Or.inl hq.1)
  disjoint := fun _ => by simp
  disjoint_morse_cusp := by simp
  transverse := fun c c' h => (h (Subsingleton.elim c c')).elim
  no_triple := fun c p _ => by
    have := c.injective (Subsingleton.elim (c 0) (c 1))
    exact absurd this (by decide)
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

/-- The chambering graph without vertices or edges. -/
def emptyChambering {X : Set (Fin 2 → ℝ)} (Ψ : Graphic2D X) : ChamberingGraph Ψ where
  skeleton := fun _ => ∅
  monotone_skeleton := monotone_const
  skeleton_succ := fun _ => rfl
  subset := empty_subset _
  locallyConical := fun _ hx => hx.1.elim
  edge_isLocalGraph := fun _ hp => hp.1.elim
  disjoint_vertex := empty_disjoint _
  disjoint_edge := empty_disjoint _
  disjoint_crossing := fun _ _ _ => empty_disjoint _
  transverse := fun _ _ hp => hp.1.1.elim
  disjoint_vertex_frontier := empty_disjoint _
  transverse_frontier := fun _ hp => hp.1.1.elim
  trivalent := fun _ ⟨_, _, e, _, _⟩ => (e.symm (ConeProduct.origin _)).2.2.elim
  isCompact_skeleton := fun _ => isCompact_empty

/-- The filtration `∅ ⊆ {x = 0} = {x = 0} = ⋯` of the plane. -/
def axisSkeleton (j : ℕ) : Set (Fin 2 → ℝ) := if j = 0 then ∅ else axis

theorem axisSkeleton_zero : axisSkeleton 0 = ∅ := if_pos rfl

theorem axisSkeleton_succ (j : ℕ) : axisSkeleton (j + 1) = axis := if_neg j.succ_ne_zero

theorem axisSkeleton_one : axisSkeleton 1 = axis := axisSkeleton_succ 0

theorem mem_axisSkeleton_one {q : Fin 2 → ℝ} : q ∈ axisSkeleton 1 ↔ q 0 = 0 ∧ q ∈ band := by
  rw [axisSkeleton_one]; rfl

/-- The chambering graph of the empty graphic of the strip with no vertex and one edge, the
segment `x = 0` from the lower to the upper side. -/
def lineChambering : ChamberingGraph (emptyGraphic band) where
  skeleton := axisSkeleton
  monotone_skeleton := fun i j h => by
    rcases i with _ | i
    · rw [axisSkeleton_zero]; exact empty_subset _
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [axisSkeleton_succ, axisSkeleton_succ]
  skeleton_succ := fun j => by rw [axisSkeleton_succ, axisSkeleton_one]
  subset := fun q hq => (mem_axisSkeleton_one.1 hq).2
  locallyConical := fun x hx => by
    rw [axisSkeleton_one, interior_band] at hx
    refine ⟨LocalModel.euclidean 1, mem_insert _ _, LocalModel.isModelAt_euclidean_of_vertical
      isOpen_Ioo (orderIsoIooNegOneOne ℝ).symm.toHomeomorph hx.2 (fun q _ => ?_) fun j q hq => ?_⟩
    · rw [axisSkeleton_zero]; exact notMem_empty q
    · rw [axisSkeleton_succ, hx.1.1]
      exact ⟨fun h => h.1, fun h => ⟨h, Ioo_subset_Icc_self hq⟩⟩
  edge_isLocalGraph := fun p _ => ⟨fun _ => 0, contDiffAt_const, univ, Filter.univ_mem, by
    rw [axisSkeleton_one, axisSkeleton_zero, sdiff_empty, inter_univ, inter_univ]; rfl⟩
  disjoint_vertex := by rw [axisSkeleton_zero]; exact empty_disjoint _
  disjoint_edge := by simp [emptyGraphic]
  disjoint_crossing := fun c => c.elim
  transverse := fun c => c.elim
  disjoint_vertex_frontier := by rw [axisSkeleton_zero]; exact empty_disjoint _
  transverse_frontier := fun p hp hsub => by
    rw [axisSkeleton_one, axisSkeleton_zero, sdiff_empty, frontier_band] at hp hsub
    obtain ⟨hpc, hp1⟩ := hp
    have hev : ∀ᶠ y in 𝓝[{q : Fin 2 → ℝ | q 1 = -1 ∨ q 1 = 1}] p,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p := by
      have hU : {y : Fin 2 → ℝ | |y 1 - p 1| < 1} ∈ 𝓝 p :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
      refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset hU fun y hy hyT => ?_)
      have hy1 : |y 1 - p 1| < 1 := hy
      show y 1 = p 1
      rcases hyT with h | h <;> rcases hp1 with h' | h' <;> rw [h, h'] at hy1 ⊢ <;>
        norm_num at hy1
    have h0 : (0 : Fin 2 → ℝ) ∈ axis := ⟨rfl, zero_mem_band⟩
    have hmem := (hsub.trans (tangentConeAt_subset_ker _ hev))
      (mem_tangentConeAt_of_segment_subset (convex_axis.segment_subset hpc h0))
    have hmem' : (0 - p) 1 = 0 := hmem
    rcases hp1 with h | h <;> simp [h] at hmem'
  trivalent := fun p hp => by
    have h0 := LocalModel.mem_skeleton_zero_of_isModelAt_cone hp
    rw [axisSkeleton_zero] at h0
    exact h0.elim
  isCompact_skeleton := fun j => by
    unfold axisSkeleton; split_ifs; exacts [isCompact_empty, isCompact_axis]

section General

variable {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (Γ : ChamberingGraph Ψ)

/-- What is left of `X` when the chambering graph and the points and arcs of the graphic are
deleted. -/
def ambientDiff (Γ : ChamberingGraph Ψ) : Set (Fin 2 → ℝ) :=
  X \ (Γ.skeleton 1 ∪ (⋃ c, Ψ.curve c) ∪ ↑Ψ.morse ∪ ↑Ψ.cusp)

/-- The chambers cover what is left of `X`. -/
theorem sUnion_chambers : ⋃₀ Γ.chambers = ambientDiff Γ := by
  refine Subset.antisymm (sUnion_subset ?_) fun x hx => ?_
  · rintro _ ⟨x, -, rfl⟩
    exact connectedComponentIn_subset _ _
  · exact ⟨_, mem_image_of_mem _ hx, mem_connectedComponentIn hx⟩

/-- A chamber is connected. -/
theorem isConnected_of_mem_chambers {C : Set (Fin 2 → ℝ)} (hC : C ∈ Γ.chambers) :
    IsConnected C := by
  obtain ⟨x, hx, rfl⟩ := hC
  exact isConnected_connectedComponentIn_iff.2 hx

/-- A chamber is a largest connected subset of what is left of `X`: it contains every connected
subset that meets it. -/
theorem subset_of_mem_chambers {C : Set (Fin 2 → ℝ)} (hC : C ∈ Γ.chambers)
    {S : Set (Fin 2 → ℝ)} (hS : IsPreconnected S) (hSK : S ⊆ ambientDiff Γ)
    (h : (S ∩ C).Nonempty) : S ⊆ C := by
  obtain ⟨x, hx, rfl⟩ := hC
  obtain ⟨y, hyS, hy⟩ := h
  rw [connectedComponentIn_eq hy]
  exact hS.subset_connectedComponentIn hyS hSK

/-- Two chambers that meet are equal. -/
theorem eq_of_mem_chambers {C C' : Set (Fin 2 → ℝ)} (hC : C ∈ Γ.chambers)
    (hC' : C' ∈ Γ.chambers) (h : (C ∩ C').Nonempty) : C = C' :=
  Subset.antisymm
    (subset_of_mem_chambers Γ hC' (isConnected_of_mem_chambers Γ hC).isPreconnected
      ((subset_sUnion_of_mem hC).trans (sUnion_chambers Γ).subset) h)
    (subset_of_mem_chambers Γ hC (isConnected_of_mem_chambers Γ hC').isPreconnected
      ((subset_sUnion_of_mem hC').trans (sUnion_chambers Γ).subset) (inter_comm C C' ▸ h))

/-- A chamber misses the chambering graph and the graphic. -/
theorem disjoint_of_mem_chambers {C : Set (Fin 2 → ℝ)} (hC : C ∈ Γ.chambers) :
    Disjoint C (Γ.skeleton 1 ∪ (⋃ c, Ψ.curve c) ∪ ↑Ψ.morse ∪ ↑Ψ.cusp) :=
  disjoint_left.2 fun _ hx =>
    (((subset_sUnion_of_mem hC).trans (sUnion_chambers Γ).subset) hx).2

variable {ι : Type*} (𝒰 : ι → Set (Fin 2 → ℝ))

/-- `Γ` is subordinate to `𝒰` exactly when every nonempty connected set that misses `Γ` and the
graphic lies in a member of `𝒰`. -/
theorem isSubordinate_iff_forall_isPreconnected :
    Γ.IsSubordinate 𝒰 ↔ ∀ S : Set (Fin 2 → ℝ), S.Nonempty → IsPreconnected S →
      S ⊆ ambientDiff Γ → ∃ i, S ⊆ 𝒰 i := by
  constructor
  · intro h S ⟨x, hx⟩ hS hSK
    obtain ⟨i, hi⟩ := h _ (mem_image_of_mem _ (hSK hx))
    exact ⟨i, (hS.subset_connectedComponentIn hx hSK).trans hi⟩
  · intro h C hC
    exact h C (isConnected_of_mem_chambers Γ hC).nonempty
      (isConnected_of_mem_chambers Γ hC).isPreconnected
      ((subset_sUnion_of_mem hC).trans (sUnion_chambers Γ).subset)

/-- A chambering graph is subordinate to every family with a member containing `X`. -/
theorem isSubordinate_of_subset (i : ι) (h : X ⊆ 𝒰 i) : Γ.IsSubordinate 𝒰 := fun _ hC =>
  ⟨i, ((subset_sUnion_of_mem hC).trans (sUnion_chambers Γ).subset).trans
    (sdiff_subset.trans h)⟩

/-- If `Γ` is subordinate to `𝒰`, it is subordinate to every family that `𝒰` refines. -/
theorem isSubordinate_of_refines {κ : Type*} (𝒱 : κ → Set (Fin 2 → ℝ))
    (h : Γ.IsSubordinate 𝒰) (hr : ∀ i, ∃ k, 𝒰 i ⊆ 𝒱 k) : Γ.IsSubordinate 𝒱 := fun C hC =>
  let ⟨i, hi⟩ := h C hC
  let ⟨k, hk⟩ := hr i
  ⟨k, hi.trans hk⟩

/-- If `Γ` is subordinate to `𝒰`, the members of `𝒰` cover what is left of `X`. -/
theorem subset_iUnion_of_isSubordinate (h : Γ.IsSubordinate 𝒰) : ambientDiff Γ ⊆ ⋃ i, 𝒰 i := by
  rw [← sUnion_chambers]
  exact sUnion_subset fun C hC => let ⟨i, hi⟩ := h C hC; hi.trans (subset_iUnion 𝒰 i)

end General

section Values

/-- The cover of the plane by the open half-planes `x < 1` (at `true`) and `−1 < x`. -/
def cover : Bool → Set (Fin 2 → ℝ) := fun b => if b then {q | q 0 < 1} else {q | -1 < q 0}

theorem isOpen_cover (b : Bool) : IsOpen (cover b) := by
  cases b
  · exact isOpen_lt continuous_const (continuous_apply 0)
  · exact isOpen_lt (continuous_apply 0) continuous_const

theorem iUnion_cover : ⋃ b, cover b = univ :=
  eq_univ_of_forall fun q => mem_iUnion.2 <| (lt_or_ge (q 0) 1).elim (fun h => ⟨true, h⟩)
    fun h => ⟨false, show -1 < q 0 by linarith⟩

theorem leftHalf_subset_cover : leftHalf ⊆ cover true := fun q hq =>
  show q 0 < 1 by linarith [hq.1]

theorem rightHalf_subset_cover : rightHalf ⊆ cover false := fun q hq =>
  show -1 < q 0 by linarith [hq.1]

theorem not_rightHalf_subset_cover : ¬ rightHalf ⊆ cover true := fun h => by
  have h1 : (![1, 0] : Fin 2 → ℝ) 0 < 1 :=
    h (show (![1, 0] : Fin 2 → ℝ) ∈ rightHalf by simp [rightHalf, band])
  simp at h1

theorem not_leftHalf_subset_cover : ¬ leftHalf ⊆ cover false := fun h => by
  have h1 : -1 < (![-1, 0] : Fin 2 → ℝ) 0 :=
    h (show (![-1, 0] : Fin 2 → ℝ) ∈ leftHalf by simp [leftHalf, band])
  simp at h1

theorem not_band_subset_cover (b : Bool) : ¬ band ⊆ cover b := fun h => by
  cases b
  · exact not_leftHalf_subset_cover (Subset.trans (fun _ hq => hq.2) h)
  · exact not_rightHalf_subset_cover (Subset.trans (fun _ hq => hq.2) h)

theorem not_univ_subset_cover (b : Bool) : ¬ univ ⊆ cover b := fun h =>
  not_band_subset_cover b ((subset_univ _).trans h)

theorem not_cover_subset_leftHalf (b : Bool) : ¬ cover b ⊆ leftHalf := fun h => by
  cases b
  · have h1 := (h (show -1 < (![1, 0] : Fin 2 → ℝ) 0 by simp)).1
    norm_num at h1
  · have h1 := (h (show (![0, 0] : Fin 2 → ℝ) 0 < 1 by simp)).1
    simp at h1

theorem ambientDiff_emptyChambering_emptyGraphic (X : Set (Fin 2 → ℝ)) :
    ambientDiff (emptyChambering (emptyGraphic X)) = X := by
  simp [ambientDiff, emptyChambering, emptyGraphic]

theorem ambientDiff_lineChambering : ambientDiff lineChambering = band \ axis := by
  simp [ambientDiff, lineChambering, emptyGraphic, axisSkeleton_one]

theorem ambientDiff_emptyChambering_lineGraphic :
    ambientDiff (emptyChambering lineGraphic) = band \ axis := by
  simp [ambientDiff, emptyChambering, lineGraphic, iUnion_const]

/-- Without graphic or chambering graph the plane is the only chamber. -/
theorem chambers_emptyChambering_emptyGraphic_univ :
    (emptyChambering (emptyGraphic univ)).chambers = {univ} := by
  have h : (emptyChambering (emptyGraphic univ)).chambers =
      connectedComponentIn univ '' univ :=
    congrArg (fun K => connectedComponentIn K '' K) (ambientDiff_emptyChambering_emptyGraphic univ)
  rw [h]
  ext C
  constructor
  · rintro ⟨x, -, rfl⟩
    rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    rfl
  · rintro rfl
    exact ⟨0, mem_univ _, by
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]⟩

/-- The chambers of the line `x = 0`, as a chambering graph of the empty graphic, are the two
open half-planes. -/
theorem chambers_lineChambering : lineChambering.chambers = {leftHalf, rightHalf} :=
  (congrArg (fun K => connectedComponentIn K '' K) ambientDiff_lineChambering).trans
    image_connectedComponentIn_band_diff_axis

/-- The chambers of the graphic with the fold line `x = 0` and no chambering graph are the two
open half-planes. -/
theorem chambers_emptyChambering_lineGraphic :
    (emptyChambering lineGraphic).chambers = {leftHalf, rightHalf} :=
  (congrArg (fun K => connectedComponentIn K '' K) ambientDiff_emptyChambering_lineGraphic).trans
    image_connectedComponentIn_band_diff_axis

variable {ι : Type*} (𝒰 : ι → Set (Fin 2 → ℝ))

/-- Without graphic or chambering graph, subordination asks for a member that is the plane. -/
theorem isSubordinate_emptyChambering_iff :
    (emptyChambering (emptyGraphic univ)).IsSubordinate 𝒰 ↔ ∃ i, 𝒰 i = univ := by
  unfold ChamberingGraph.IsSubordinate
  rw [chambers_emptyChambering_emptyGraphic_univ]
  simp [univ_subset_iff]

/-- The line `x = 0` is subordinate to `𝒰` when each open half-plane lies in a member. -/
theorem isSubordinate_lineChambering_iff :
    lineChambering.IsSubordinate 𝒰 ↔ (∃ i, leftHalf ⊆ 𝒰 i) ∧ ∃ i, rightHalf ⊆ 𝒰 i := by
  unfold ChamberingGraph.IsSubordinate
  rw [chambers_lineChambering]
  simp

/-- The line `x = 0` is subordinate to the cover by `x < 1` and `−1 < x`. -/
theorem isSubordinate_lineChambering_cover : lineChambering.IsSubordinate cover :=
  (isSubordinate_lineChambering_iff cover).2
    ⟨⟨true, leftHalf_subset_cover⟩, false, rightHalf_subset_cover⟩

/-- The empty chambering graph of the empty graphic is not subordinate to that cover. -/
theorem not_isSubordinate_emptyChambering_cover :
    ¬ (emptyChambering (emptyGraphic univ)).IsSubordinate cover := fun h => by
  obtain ⟨b, hb⟩ := (isSubordinate_emptyChambering_iff cover).1 h
  exact not_univ_subset_cover b hb.ge

/-- The fold line `x = 0` of a graphic cuts the plane like an edge of the chambering graph. -/
theorem isSubordinate_emptyChambering_lineGraphic_cover :
    (emptyChambering lineGraphic).IsSubordinate cover := by
  unfold ChamberingGraph.IsSubordinate
  rw [chambers_emptyChambering_lineGraphic]
  rintro C (rfl | rfl)
  exacts [⟨true, leftHalf_subset_cover⟩, ⟨false, rightHalf_subset_cover⟩]

/-- In the empty set there is no chamber, and the empty chambering graph is subordinate to the
empty family. -/
theorem isSubordinate_empty :
    (emptyChambering (emptyGraphic ∅)).IsSubordinate (fun i : Empty => i.elim) := fun C hC => by
  have h := ((subset_sUnion_of_mem hC).trans (sUnion_chambers _).subset)
  rw [ambientDiff_emptyChambering_emptyGraphic] at h
  exact ((isConnected_of_mem_chambers _ hC).nonempty.ne_empty (subset_empty_iff.1 h)).elim

/-- Subordination asks for a member about each chamber, not for one member about all. -/
theorem exists_isSubordinate_forall_exists_not_subset :
    ∃ (X : Set (Fin 2 → ℝ)) (Ψ : Graphic2D X) (Γ : ChamberingGraph Ψ)
      (𝒰 : Bool → Set (Fin 2 → ℝ)), Γ.IsSubordinate 𝒰 ∧ ∀ i, ∃ C ∈ Γ.chambers, ¬ C ⊆ 𝒰 i := by
  refine ⟨band, emptyGraphic band, lineChambering, cover, isSubordinate_lineChambering_cover,
    fun b => ?_⟩
  rw [chambers_lineChambering]
  cases b
  · exact ⟨leftHalf, Or.inl rfl, not_leftHalf_subset_cover⟩
  · exact ⟨rightHalf, Or.inr rfl, not_rightHalf_subset_cover⟩

/-- Subordination asks that the chambers be small, not the members of the cover. -/
theorem exists_isSubordinate_exists_forall_not_subset :
    ∃ (X : Set (Fin 2 → ℝ)) (Ψ : Graphic2D X) (Γ : ChamberingGraph Ψ)
      (𝒰 : Bool → Set (Fin 2 → ℝ)), Γ.IsSubordinate 𝒰 ∧ ∃ C ∈ Γ.chambers, ∀ i, ¬ 𝒰 i ⊆ C := by
  refine ⟨band, emptyGraphic band, lineChambering, cover, isSubordinate_lineChambering_cover,
    leftHalf, ?_, not_cover_subset_leftHalf⟩
  rw [chambers_lineChambering]
  exact Or.inl rfl

/-- The chambering graph is deleted: a chambering graph can be subordinate to a cover although
a connected set that misses the graphic lies in no member. -/
theorem exists_isSubordinate_isPreconnected_of_graph :
    ∃ (X : Set (Fin 2 → ℝ)) (Ψ : Graphic2D X) (Γ : ChamberingGraph Ψ)
      (𝒰 : Bool → Set (Fin 2 → ℝ)) (S : Set (Fin 2 → ℝ)), Γ.IsSubordinate 𝒰 ∧ S.Nonempty ∧
        IsPreconnected S ∧ S ⊆ X \ ((⋃ c, Ψ.curve c) ∪ ↑Ψ.morse ∪ ↑Ψ.cusp) ∧ ∀ i, ¬ S ⊆ 𝒰 i := by
  refine ⟨band, emptyGraphic band, lineChambering, cover, band,
    isSubordinate_lineChambering_cover, ⟨0, zero_mem_band⟩, convex_band.isPreconnected, ?_,
    not_band_subset_cover⟩
  simp [emptyGraphic]

/-- The arcs of the graphic are deleted: a chambering graph can be subordinate to a cover
although a connected set that misses the chambering graph and the points of the graphic lies in
no member. -/
theorem exists_isSubordinate_isPreconnected_of_graphic :
    ∃ (X : Set (Fin 2 → ℝ)) (Ψ : Graphic2D X) (Γ : ChamberingGraph Ψ)
      (𝒰 : Bool → Set (Fin 2 → ℝ)) (S : Set (Fin 2 → ℝ)), Γ.IsSubordinate 𝒰 ∧ S.Nonempty ∧
        IsPreconnected S ∧ S ⊆ X \ (Γ.skeleton 1 ∪ ↑Ψ.morse ∪ ↑Ψ.cusp) ∧ ∀ i, ¬ S ⊆ 𝒰 i := by
  refine ⟨band, lineGraphic, emptyChambering lineGraphic, cover, band,
    isSubordinate_emptyChambering_lineGraphic_cover, ⟨0, zero_mem_band⟩,
    convex_band.isPreconnected, ?_, not_band_subset_cover⟩
  simp [emptyChambering, lineGraphic]

end Values

end GenericMap.ChamberSanity

namespace GenericMap.FoamChamberSanity

open Set Stratified OpenConeSanity ChamberSanity
open scoped Topology ContDiff

section Fixtures

/-- The graphic in `X × I` without sheets, arcs or points. -/
def emptyGraphic3 (X : Set (Fin 2 → ℝ)) : Graphic3D X where
  Sheet := Empty
  sheet := fun s => s.elim
  sheetIndex := fun s => s.elim
  Arc := Empty
  arc := fun a => a.elim
  arcLabel := fun a => a.elim
  point := ∅
  pointLabel := fun p => (Finset.notMem_empty _ p.2).elim
  ends := fun _ => emptyGraphic X
  subset := by simp
  sheet_isPreconnected := fun s => s.elim
  arc_isPreconnected := fun a => a.elim
  sheet_isLocalGraph := fun s => s.elim
  arc_isLocalGraph := fun a => a.elim
  closure_sheet := fun s => s.elim
  closure_arc := fun a => a.elim
  disjoint_arc := fun a => a.elim
  disjoint_point := by simp
  transverse := fun s => s.elim
  transverse_branch := fun _ _ _ hg => hg.2.2.choose.elim
  transverse_arc := fun s => s.elim
  no_quadruple := fun _ _ hg => (hg 0).2.2.choose.elim
  finite_events := finite_empty.subset fun _ ⟨_, _, hg, _⟩ => hg.2.2.choose.elim
  transverse_triple := fun _ _ hg => (hg 0).2.2.choose.elim
  nondegenerate_inversion := fun _ _ _ hg => hg.2.2.choose.elim
  arc_model := fun a => a.elim
  point_model := fun p => (Finset.notMem_empty _ p.2).elim
  point_interior := by simp
  ends_fold := fun _ _ => by simp [Graphic2D.foldLocus, emptyGraphic]
  ends_morse := fun _ _ => by simp [Graphic2D.morseLocus, emptyGraphic]
  ends_cusp := fun _ _ => by simp [Graphic2D.cuspLocus, emptyGraphic]

/-- The empty graphic has no multijet events. -/
theorem multijetEvents_emptyGraphic3 (X : Set (Fin 2 → ℝ)) :
    multijetEvents (emptyGraphic3 X).sheet (emptyGraphic3 X).arc = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  rcases hp with ⟨g, hg, -⟩ | ⟨s, -⟩ | ⟨g, g', hg, -⟩
  · exact (hg 0).2.2.choose.elim
  · exact s.elim
  · exact hg.2.2.choose.elim

/-- The empty filtration has no events at the side wall. -/
theorem foamSideEvents_empty (X : Set (Fin 2 → ℝ)) :
    ComplementaryLemmas.foamSideEvents X (fun _ => ∅) = ∅ :=
  eq_empty_of_forall_notMem fun _ hp => hp.elim (fun h => h.1) fun h => h.1.1.1

/-- The empty graphic and a filtration without vertices or edges have no events but those at the
side wall. -/
theorem chamberingEvents_emptyGraphic3 (X : Set (Fin 2 → ℝ)) (s : ℕ → Set (Fin 3 → ℝ))
    (h0 : s 0 = ∅) (h1 : s 1 = ∅) :
    chamberingEvents (emptyGraphic3 X) s = ComplementaryLemmas.foamSideEvents X s := by
  have h2 : timeCritical (∅ : Set (Fin 3 → ℝ)) = ∅ :=
    eq_empty_of_forall_notMem fun p hp => hp.1
  have h3 : (⋃ a, (emptyGraphic3 X).arc a) = ∅ := iUnion_eq_empty.2 fun a => a.elim
  have h4 : ((emptyGraphic3 X).point : Set (Fin 3 → ℝ)) = ∅ := Finset.coe_empty
  have h5 : ∀ f : (emptyGraphic3 X).Sheet → Set (Fin 3 → ℝ), (⋃ σ, f σ) = ∅ := fun f =>
    iUnion_eq_empty.2 fun σ : Empty => σ.elim
  unfold chamberingEvents
  rw [multijetEvents_emptyGraphic3, h3, h4, h0, h1, h5]
  simp only [empty_sdiff, h2, inter_empty, union_empty, empty_union]

/-- The chambering foam without vertices, edges or faces, of the empty graphic. -/
def emptyFoam (X : Set (Fin 2 → ℝ)) : ChamberingFoam (emptyGraphic3 X) where
  skeleton := fun _ => ∅
  monotone_skeleton := monotone_const
  skeleton_add_two := fun _ => rfl
  subset := empty_subset _
  locallyConical := fun _ hx => hx.1.elim
  disjoint_vertex := empty_disjoint _
  disjoint_edge := empty_disjoint _
  disjoint_face := empty_disjoint _
  disjoint_crossing := fun _ hp => hp.elim
  transverse_edge := fun _ _ hp => hp.1.1.elim
  transverse_arc := fun _ _ hp => hp.1.1.elim
  transverse_sheet := fun _ _ hp => hp.1.1.elim
  edge_isLocalGraph := fun _ hp => hp.1.elim
  face_isLocalGraph := fun _ hp => hp.1.elim
  disjoint_vertex_boundary := empty_disjoint _
  transverse_edge_side := fun _ hp => hp.1.1.elim
  transverse_edge_end := fun _ hp => hp.1.1.elim
  transverse_face_side := fun _ hp => hp.1.1.elim
  transverse_face_end := fun _ hp => hp.1.1.elim
  foamSideEvents_subset := (foamSideEvents_empty X).subset.trans (empty_subset _)
  locallyFinite_events := fun x => ⟨univ, Filter.univ_mem, by
    rw [chamberingEvents_emptyGraphic3 X _ rfl rfl, foamSideEvents_empty]; simp⟩
  slice := fun t _ _ => ⟨emptyGraphic X, by simp [emptyGraphic, emptyGraphic3],
    by simp [emptyGraphic, emptyGraphic3], emptyChambering _, fun j => by
      simp [emptyChambering]⟩
  ck4 := fun _ ⟨_, _, e, _, _⟩ => (e.symm (ConeProduct.origin _)).2.2.elim
  cp := fun _ ⟨_, _, e, _, _⟩ => (e.symm (ConeProduct.origin _)).2.2.elim
  isCompact_skeleton := fun _ => isCompact_empty


/-- The wall `x = 0` of the strip times `I`. -/
def wall : Set (Fin 3 → ℝ) := {q | q 0 = 0 ∧ q 1 ∈ Icc (-1 : ℝ) 1 ∧ q 2 ∈ Icc (0 : ℝ) 1}

theorem isClosed_wall : IsClosed wall :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter
    ((isClosed_Icc.preimage (continuous_apply 1)).inter
      (isClosed_Icc.preimage (continuous_apply 2)))

theorem isCompact_wall : IsCompact wall := by
  refine (isCompact_closedBall (0 : Fin 3 → ℝ) 1).of_isClosed_subset isClosed_wall fun q hq => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i
  · show ‖q 0‖ ≤ 1
    rw [hq.1]; simp
  · exact abs_le.2 hq.2.1
  · exact abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans hq.2.2.1, hq.2.2.2⟩

theorem convex_wall : Convex ℝ wall := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, (convex_Icc (-1 : ℝ) 1) hx.2.1 hy.2.1 ha hb hab,
    (convex_Icc (0 : ℝ) 1) hx.2.2 hy.2.2 ha hb hab⟩
  show a * x 0 + b * y 0 = 0
  rw [hx.1, hy.1]; simp

/-- The filtration `∅ = ∅ ⊆ wall = wall = ⋯` of `ℝ³`. -/
def wallSkeleton (j : ℕ) : Set (Fin 3 → ℝ) := if j < 2 then ∅ else wall

theorem wallSkeleton_zero : wallSkeleton 0 = ∅ := if_pos (by norm_num)

theorem wallSkeleton_one : wallSkeleton 1 = ∅ := if_pos (by norm_num)

theorem wallSkeleton_add_two (j : ℕ) : wallSkeleton (j + 2) = wall := if_neg (by omega)

theorem mem_wallSkeleton_add_two {q : Fin 3 → ℝ} {j : ℕ} :
    q ∈ wallSkeleton (j + 2) ↔ q 0 = 0 ∧ q 1 ∈ Icc (-1 : ℝ) 1 ∧ q 2 ∈ Icc (0 : ℝ) 1 := by
  rw [wallSkeleton_add_two]; rfl

theorem mem_wallSkeleton_two {q : Fin 3 → ℝ} :
    q ∈ wallSkeleton 2 ↔ q 0 = 0 ∧ q 1 ∈ Icc (-1 : ℝ) 1 ∧ q 2 ∈ Icc (0 : ℝ) 1 :=
  mem_wallSkeleton_add_two (j := 0)

/-- The wall is a surface about each of its points over the open strip and of height in
`(0, 1)`, in the stratified sense. -/
theorem isModelAt_wall {x : Fin 3 → ℝ} (hx : x 0 = 0) (hx1 : x 1 ∈ Ioo (-1 : ℝ) 1)
    (hx2 : x 2 ∈ Ioo (0 : ℝ) 1) :
    (LocalModel.euclidean 2).IsModelAt wallSkeleton x := by
  let h₀ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have hV : IsOpen {q : Fin 3 → ℝ | q 1 ∈ Ioo (-1 : ℝ) 1 ∧ q 2 ∈ Ioo (0 : ℝ) 1} :=
    (isOpen_Ioo.preimage (continuous_apply 1)).inter (isOpen_Ioo.preimage (continuous_apply 2))
  refine ⟨_, hV, ?_⟩
  have hI : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → 2 * t - 1 ∈ Ioo (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hJ : ∀ u : Ioo (-1 : ℝ) 1, ((u : ℝ) + 1) / 2 ∈ Ioo (0 : ℝ) 1 := fun u =>
    ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  let b : ℝ := h₀.symm ⟨x 1, hx1⟩
  let c : ℝ := h₀.symm ⟨2 * x 2 - 1, hI _ hx2⟩
  have hmem : ∀ s u : Ioo (-1 : ℝ) 1, (![0, (s : ℝ), ((u : ℝ) + 1) / 2] : Fin 3 → ℝ) ∈
      {q : Fin 3 → ℝ | q 1 ∈ Ioo (-1 : ℝ) 1 ∧ q 2 ∈ Ioo (0 : ℝ) 1} ∩ wallSkeleton 2 := fun s u =>
    ⟨⟨s.2, hJ u⟩,
      mem_wallSkeleton_two.2 ⟨rfl, Ioo_subset_Icc_self s.2, Ioo_subset_Icc_self (hJ u)⟩⟩
  let e : ↥({q : Fin 3 → ℝ | q 1 ∈ Ioo (-1 : ℝ) 1 ∧ q 2 ∈ Ioo (0 : ℝ) 1} ∩ wallSkeleton 2) ≃ₜ
      (LocalModel.euclidean.{0} 2).Carrier :=
    { toFun := fun v => (![h₀.symm ⟨(v : Fin 3 → ℝ) 1, v.2.1.1⟩ - b,
        h₀.symm ⟨2 * (v : Fin 3 → ℝ) 2 - 1, hI _ v.2.1.2⟩ - c], fun i => i.elim0)
      invFun := fun z => ⟨![0, (h₀ (z.1 (0 : Fin 2) + b) : ℝ),
        ((h₀ (z.1 (1 : Fin 2) + c) : ℝ) + 1) / 2], hmem _ _⟩
      left_inv := fun v => by
        have hv : (v : Fin 3 → ℝ) 0 = 0 := (mem_wallSkeleton_two.1 v.2.2).1
        apply Subtype.ext; funext i
        fin_cases i
        · exact hv.symm
        · show (h₀ (h₀.symm ⟨(v : Fin 3 → ℝ) 1, v.2.1.1⟩ - b + b) : ℝ) = (v : Fin 3 → ℝ) 1
          rw [sub_add_cancel, h₀.apply_symm_apply]
        · show ((h₀ (h₀.symm ⟨2 * (v : Fin 3 → ℝ) 2 - 1, hI _ v.2.1.2⟩ - c + c) : ℝ) + 1) / 2 =
            (v : Fin 3 → ℝ) 2
          rw [sub_add_cancel, h₀.apply_symm_apply]
          ring
      right_inv := fun z => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
        fin_cases i
        · show h₀.symm ⟨(h₀ (z.1 (0 : Fin 2) + b) : ℝ), _⟩ - b = z.1 (0 : Fin 2)
          exact (congrArg (· - b) (h₀.symm_apply_apply _)).trans (add_sub_cancel_right _ _)
        · show h₀.symm ⟨2 * (((h₀ (z.1 (1 : Fin 2) + c) : ℝ) + 1) / 2) - 1, _⟩ - c =
            z.1 (1 : Fin 2)
          have h : (⟨2 * (((h₀ (z.1 (1 : Fin 2) + c) : ℝ) + 1) / 2) - 1,
              hI _ (hJ (h₀ (z.1 (1 : Fin 2) + c)))⟩ : Ioo (-1 : ℝ) 1) =
              h₀ (z.1 (1 : Fin 2) + c) := Subtype.ext (by ring)
          rw [h, h₀.symm_apply_apply]
          ring
      continuous_toFun := by
        refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => i.elim0)
        fin_cases i
        · exact (h₀.symm.continuous.comp (Continuous.subtype_mk
            ((continuous_apply 1).comp continuous_subtype_val) _)).sub continuous_const
        · refine (h₀.symm.continuous.comp (Continuous.subtype_mk ?_ _)).sub continuous_const
          exact (continuous_const.mul ((continuous_apply 2).comp continuous_subtype_val)).sub
            continuous_const
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact continuous_const
        · refine continuous_subtype_val.comp (h₀.continuous.comp ?_)
          exact ((continuous_apply (0 : Fin 2)).comp continuous_fst).add continuous_const
        · refine ((continuous_subtype_val.comp (h₀.continuous.comp ?_)).add
            continuous_const).div_const 2
          exact ((continuous_apply (1 : Fin 2)).comp continuous_fst).add continuous_const }
  refine ⟨e, ?_, fun j v => ?_⟩
  · funext i
    fin_cases i
    · exact hx.symm
    · show (h₀ ((0 : ℝ) + b) : ℝ) = x 1
      rw [zero_add, h₀.apply_symm_apply]
    · show ((h₀ ((0 : ℝ) + c) : ℝ) + 1) / 2 = x 2
      rw [zero_add, h₀.apply_symm_apply]
      ring
  · rw [mem_euclidean_skeleton_iff]
    rcases j with _ | _ | j
    · rw [wallSkeleton_zero]; simp
    · rw [wallSkeleton_one]; simp
    · exact ⟨fun _ => by omega, fun _ =>
        mem_wallSkeleton_add_two.2 (mem_wallSkeleton_two.1 v.2.2)⟩

/-- Where the wall `x = 0` meets the side wall over the frontier of the strip, it has a horizontal
tangent vector that is not tangent to the side wall. -/
theorem exists_horizontal_mem_tangentConeAt_wall {p : Fin 3 → ℝ}
    (hp : p ∈ wall ∩ prism (frontier band) univ) :
    ∃ v ∈ tangentConeAt ℝ wall p, v 2 = 0 ∧
      v ∉ tangentConeAt ℝ (prism (frontier band) univ) p := by
  rw [frontier_band] at hp ⊢
  obtain ⟨hpw, hp1, -⟩ := hp
  let ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hev : ∀ᶠ y in 𝓝[prism {q : Fin 2 → ℝ | q 1 = -1 ∨ q 1 = 1} univ] p, ℓ y = ℓ p := by
    have hU : {y : Fin 3 → ℝ | |y 1 - p 1| < 1} ∈ 𝓝 p :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
    refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset hU fun y hy hyT => ?_)
    have hy1 : |y 1 - p 1| < 1 := hy
    have hyT' : y 1 = -1 ∨ y 1 = 1 := hyT.1
    have hp1' : p 1 = -1 ∨ p 1 = 1 := hp1
    show y 1 = p 1
    rcases hyT' with h | h <;> rcases hp1' with h' | h' <;> rw [h, h'] at hy1 ⊢ <;>
      norm_num at hy1
  have hy : (![0, 0, p 2] : Fin 3 → ℝ) ∈ wall := ⟨rfl, by simp, hpw.2.2⟩
  refine ⟨![0, 0, p 2] - p, mem_tangentConeAt_of_segment_subset (convex_wall.segment_subset hpw hy),
    sub_self (p 2), fun h => ?_⟩
  have hmem : (![0, 0, p 2] - p : Fin 3 → ℝ) 1 = 0 := tangentConeAt_subset_ker ℓ hev h
  have hp1' : p 1 = -1 ∨ p 1 = 1 := hp1
  rcases hp1' with h | h <;> simp [h] at hmem

/-- The wall `x = 0` has no events at the side wall over the frontier of the strip. -/
theorem foamSideEvents_wallSkeleton : ComplementaryLemmas.foamSideEvents band wallSkeleton = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  rw [ComplementaryLemmas.foamSideEvents, wallSkeleton_add_two 0, wallSkeleton_one, sdiff_empty] at hp
  rcases hp with hp | ⟨hp, hpt⟩
  · exact hp.1
  · obtain ⟨v, hv, hv2, hv'⟩ := exists_horizontal_mem_tangentConeAt_wall hp
    exact hv' (hpt v hv hv2)

/-- The chambering foam of the empty graphic of `ℝ² × I` with no vertex, no edge and one face,
the wall `x = 0`. -/
def wallFoam : ChamberingFoam (emptyGraphic3 band) where
  skeleton := wallSkeleton
  monotone_skeleton := fun i j h => by
    by_cases hi : i < 2
    · rw [wallSkeleton, if_pos hi]; exact empty_subset _
    · rw [wallSkeleton, wallSkeleton, if_neg hi, if_neg (by omega)]
  skeleton_add_two := fun j => by rw [wallSkeleton_add_two, wallSkeleton_add_two 0]
  subset := fun q hq => ⟨(mem_wallSkeleton_two.1 hq).2.1, (mem_wallSkeleton_two.1 hq).2.2⟩
  locallyConical := fun x hx => ⟨LocalModel.euclidean 2, mem_insert _ _,
    isModelAt_wall (mem_wallSkeleton_two.1 hx.1).1 (interior_band.subset hx.2.1) hx.2.2⟩
  disjoint_vertex := by rw [wallSkeleton_zero]; exact empty_disjoint _
  disjoint_edge := by rw [wallSkeleton_one]; exact empty_disjoint _
  disjoint_face := by
    rw [multijetEvents_emptyGraphic3]; simp [emptyGraphic3]
  disjoint_crossing := fun _ hp => hp.elim
  transverse_edge := fun σ => σ.elim
  transverse_arc := fun a => a.elim
  transverse_sheet := fun σ => σ.elim
  edge_isLocalGraph := fun p hp => by rw [wallSkeleton_one] at hp; exact hp.1.elim
  face_isLocalGraph := fun p _ => ⟨fun _ => 0, contDiffAt_const, univ, Filter.univ_mem, by
    rw [wallSkeleton_add_two 0, wallSkeleton_one, sdiff_empty]
    ext q; simp [wall, prism, band, and_assoc]⟩
  disjoint_vertex_boundary := by rw [wallSkeleton_zero]; exact empty_disjoint _
  transverse_edge_side := fun p hp => by rw [wallSkeleton_one] at hp; exact hp.1.1.elim
  transverse_edge_end := fun p hp => by rw [wallSkeleton_one] at hp; exact hp.1.1.elim
  transverse_face_side := fun p hp hsub => by
    rw [wallSkeleton_add_two 0, wallSkeleton_one, sdiff_empty] at hp hsub
    obtain ⟨v, hv, -, hv'⟩ := exists_horizontal_mem_tangentConeAt_wall hp
    exact hv' (hsub hv)
  transverse_face_end := fun p hp hsub => by
    rw [wallSkeleton_add_two 0, wallSkeleton_one, sdiff_empty] at hp hsub
    obtain ⟨hpw, -, hp2⟩ := hp
    have hev : ∀ᶠ y in 𝓝[prism univ {0, 1}] p,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) y =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) p := by
      have hU : {y : Fin 3 → ℝ | |y 2 - p 2| < 1} ∈ 𝓝 p :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
      refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset hU fun y hy hyT => ?_)
      have hy1 : |y 2 - p 2| < 1 := hy
      show y 2 = p 2
      rcases hyT.2 with h | h <;> rcases hp2 with h' | h' <;> rw [h, h'] at hy1 ⊢ <;>
        norm_num at hy1
    have hcone := hsub.trans (tangentConeAt_subset_ker _ hev)
    rcases hp2 with h | h
    · have hy : p + ![0, 0, 1] ∈ wall :=
        ⟨by simp [hpw.1], by simpa using hpw.2.1, by simp [h]⟩
      have hmem := hcone (mem_tangentConeAt_of_segment_subset (convex_wall.segment_subset hpw hy))
      simp at hmem
    · have h' : p 2 = 1 := h
      have hy : p + ![0, 0, -1] ∈ wall :=
        ⟨by simp [hpw.1], by simpa using hpw.2.1, by simp [h']⟩
      have hmem := hcone (mem_tangentConeAt_of_segment_subset (convex_wall.segment_subset hpw hy))
      simp at hmem
  foamSideEvents_subset := foamSideEvents_wallSkeleton.subset.trans (empty_subset _)
  locallyFinite_events := fun x => ⟨univ, Filter.univ_mem, by
    rw [chamberingEvents_emptyGraphic3 _ _ wallSkeleton_zero wallSkeleton_one,
      foamSideEvents_wallSkeleton]
    simp⟩
  slice := fun t ht _ => ⟨emptyGraphic band, by simp [emptyGraphic, emptyGraphic3],
    by simp [emptyGraphic, emptyGraphic3], lineChambering, fun j => by
      rcases j with _ | j
      · show axisSkeleton 0 = _
        rw [axisSkeleton_zero, wallSkeleton_one]; simp
      · show axisSkeleton (j + 1) = _
        rw [axisSkeleton_succ, wallSkeleton_add_two]
        ext y; simp [wall, axis, band, ht.1, ht.2]⟩
  isCompact_skeleton := fun j => by
    unfold wallSkeleton; split_ifs; exacts [isCompact_empty, isCompact_wall]
  ck4 := fun p ⟨V, _, e, _, h⟩ => by
    have h0 := (h 0 (e.symm (ConeProduct.origin _))).2 (by
      rw [e.apply_symm_apply, mem_cone_skeleton_iff]
      exact apex_mem_skeleton _ _)
    rw [wallSkeleton_zero] at h0
    exact h0.elim
  cp := fun p ⟨V, _, e, _, h⟩ => by
    have h0 := (h 0 (e.symm (ConeProduct.origin _))).2 (by
      rw [e.apply_symm_apply, mem_cone_skeleton_iff]
      exact apex_mem_skeleton _ _)
    rw [wallSkeleton_zero] at h0
    exact h0.elim

end Fixtures

/-- Characterisation: an edge of a chambering foam may pass through the side wall.  In the triangle
`x = 0`, `-1 ≤ y ≤ t - 3/2` over the strip `|y| ≤ 1` the edge `y = t - 3/2` does so at the time
`1/2`; the slices are empty before it and segments after it. -/
theorem exists_skeleton_one_eq_slanted :
    ∃ Ψ : Graphic3D {q : Fin 2 → ℝ | q 1 ∈ Icc (-1 : ℝ) 1}, IsEmpty Ψ.Sheet ∧ IsEmpty Ψ.Arc ∧
      Ψ.point = ∅ ∧ ∃ Γ : ChamberingFoam Ψ, Γ.skeleton 0 = ∅ ∧
        Γ.skeleton 1 = {p | p 0 = 0 ∧ -1 ≤ p 1 ∧ p 1 = p 2 - 3 / 2 ∧ p 2 ≤ 1} := by
  have : IsEmpty (emptyGraphic3 band).Sheet := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (emptyGraphic3 band).Arc := inferInstanceAs (IsEmpty Empty)
  obtain ⟨Γ, hΓ⟩ := ComplementaryLemmas.GenericMap.exists_chamberingFoam_slanted (emptyGraphic3 band) rfl
  refine ⟨emptyGraphic3 band, inferInstance, inferInstance, rfl, Γ, ?_, ?_⟩
  · rw [hΓ, ComplementaryLemmas.GenericMap.slantedSkeleton_zero]
  · rw [hΓ]
    exact ext fun p => ComplementaryLemmas.GenericMap.mem_slantedSkeleton_one

section General

variable {X : Set (Fin 2 → ℝ)} {Ψ : Graphic3D X} (Γ : ChamberingFoam Ψ)

/-- What is left of `X × I` when the chambering foam and the points, arcs and surfaces of the
graphic are deleted. -/
def ambientDiff (Γ : ChamberingFoam Ψ) : Set (Fin 3 → ℝ) :=
  prism X (Icc 0 1) \ (Γ.skeleton 2 ∪ (⋃ σ, Ψ.sheet σ) ∪ (⋃ a, Ψ.arc a) ∪ ↑Ψ.point)

/-- The chambers cover what is left of `X × I`. -/
theorem sUnion_chambers : ⋃₀ Γ.chambers = ambientDiff Γ := by
  refine Subset.antisymm (sUnion_subset ?_) fun x hx => ?_
  · rintro _ ⟨x, -, rfl⟩
    exact connectedComponentIn_subset _ _
  · exact ⟨_, mem_image_of_mem _ hx, mem_connectedComponentIn hx⟩

/-- A chamber is connected. -/
theorem isConnected_of_mem_chambers {C : Set (Fin 3 → ℝ)} (hC : C ∈ Γ.chambers) :
    IsConnected C := by
  obtain ⟨x, hx, rfl⟩ := hC
  exact isConnected_connectedComponentIn_iff.2 hx

/-- A chamber is a largest connected subset of what is left of `X × I`: it contains every
connected subset that meets it. -/
theorem subset_of_mem_chambers {C : Set (Fin 3 → ℝ)} (hC : C ∈ Γ.chambers)
    {S : Set (Fin 3 → ℝ)} (hS : IsPreconnected S) (hSK : S ⊆ ambientDiff Γ)
    (h : (S ∩ C).Nonempty) : S ⊆ C := by
  obtain ⟨x, hx, rfl⟩ := hC
  obtain ⟨y, hyS, hy⟩ := h
  rw [connectedComponentIn_eq hy]
  exact hS.subset_connectedComponentIn hyS hSK

/-- Two chambers that meet are equal. -/
theorem eq_of_mem_chambers {C C' : Set (Fin 3 → ℝ)} (hC : C ∈ Γ.chambers)
    (hC' : C' ∈ Γ.chambers) (h : (C ∩ C').Nonempty) : C = C' :=
  Subset.antisymm
    (subset_of_mem_chambers Γ hC' (isConnected_of_mem_chambers Γ hC).isPreconnected
      ((subset_sUnion_of_mem hC).trans (sUnion_chambers Γ).subset) h)
    (subset_of_mem_chambers Γ hC (isConnected_of_mem_chambers Γ hC').isPreconnected
      ((subset_sUnion_of_mem hC').trans (sUnion_chambers Γ).subset) (inter_comm C C' ▸ h))

/-- A chamber misses the chambering foam and the graphic. -/
theorem disjoint_of_mem_chambers {C : Set (Fin 3 → ℝ)} (hC : C ∈ Γ.chambers) :
    Disjoint C (Γ.skeleton 2 ∪ (⋃ σ, Ψ.sheet σ) ∪ (⋃ a, Ψ.arc a) ∪ ↑Ψ.point) :=
  disjoint_left.2 fun _ hx =>
    (((subset_sUnion_of_mem hC).trans (sUnion_chambers Γ).subset) hx).2

variable {ι : Type*} (𝒰 : ι → Set (Fin 3 → ℝ))

/-- `Γ` is subordinate to `𝒰` exactly when every nonempty connected set that misses `Γ` and the
graphic lies in a member of `𝒰`. -/
theorem isSubordinate_iff_forall_isPreconnected :
    Γ.IsSubordinate 𝒰 ↔ ∀ S : Set (Fin 3 → ℝ), S.Nonempty → IsPreconnected S →
      S ⊆ ambientDiff Γ → ∃ i, S ⊆ 𝒰 i := by
  constructor
  · intro h S ⟨x, hx⟩ hS hSK
    obtain ⟨i, hi⟩ := h _ (mem_image_of_mem _ (hSK hx))
    exact ⟨i, (hS.subset_connectedComponentIn hx hSK).trans hi⟩
  · intro h C hC
    exact h C (isConnected_of_mem_chambers Γ hC).nonempty
      (isConnected_of_mem_chambers Γ hC).isPreconnected
      ((subset_sUnion_of_mem hC).trans (sUnion_chambers Γ).subset)

/-- A chambering foam is subordinate to every family with a member containing `X × I`. -/
theorem isSubordinate_of_subset (i : ι) (h : prism X (Icc 0 1) ⊆ 𝒰 i) :
    Γ.IsSubordinate 𝒰 := fun _ hC =>
  ⟨i, ((subset_sUnion_of_mem hC).trans (sUnion_chambers Γ).subset).trans
    (sdiff_subset.trans h)⟩

/-- If `Γ` is subordinate to `𝒰`, it is subordinate to every family that `𝒰` refines. -/
theorem isSubordinate_of_refines {κ : Type*} (𝒱 : κ → Set (Fin 3 → ℝ))
    (h : Γ.IsSubordinate 𝒰) (hr : ∀ i, ∃ k, 𝒰 i ⊆ 𝒱 k) : Γ.IsSubordinate 𝒱 := fun C hC =>
  let ⟨i, hi⟩ := h C hC
  let ⟨k, hk⟩ := hr i
  ⟨k, hi.trans hk⟩

/-- If `Γ` is subordinate to `𝒰`, the members of `𝒰` cover what is left of `X × I`. -/
theorem subset_iUnion_of_isSubordinate (h : Γ.IsSubordinate 𝒰) : ambientDiff Γ ⊆ ⋃ i, 𝒰 i := by
  rw [← sUnion_chambers]
  exact sUnion_subset fun C hC => let ⟨i, hi⟩ := h C hC; hi.trans (subset_iUnion 𝒰 i)

end General

section Values

/-- The component of a point of `A` in the union of two connected sets `A` and `B` that are
separated by open sets is `A`. -/
theorem connectedComponentIn_union_left {α : Type*} [TopologicalSpace α] {A B u v : Set α}
    (hA : IsPreconnected A) (hu : IsOpen u) (hv : IsOpen v) (huv : Disjoint u v) (hAu : A ⊆ u)
    (hBv : B ⊆ v) {x : α} (hx : x ∈ A) : connectedComponentIn (A ∪ B) x = A := by
  refine Subset.antisymm (fun y hy => ?_) (hA.subset_connectedComponentIn hx subset_union_left)
  have h1 : connectedComponentIn (A ∪ B) x ⊆ u :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv huv
      ((connectedComponentIn_subset _ _).trans (union_subset_union hAu hBv))
      ⟨x, mem_connectedComponentIn (Or.inl hx), hAu hx⟩
  rcases connectedComponentIn_subset _ _ hy with h | h
  · exact h
  · exact (disjoint_left.1 huv (h1 hy) (hBv h)).elim

/-- The components of the union of two nonempty connected sets that are separated by open sets
are the two sets. -/
theorem image_connectedComponentIn_union {α : Type*} [TopologicalSpace α] {A B u v : Set α}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hu : IsOpen u) (hv : IsOpen v) (huv : Disjoint u v) (hAu : A ⊆ u) (hBv : B ⊆ v) :
    connectedComponentIn (A ∪ B) '' (A ∪ B) = {A, B} := by
  have hl : ∀ x ∈ A, connectedComponentIn (A ∪ B) x = A := fun x hx =>
    connectedComponentIn_union_left hA hu hv huv hAu hBv hx
  have hr : ∀ x ∈ B, connectedComponentIn (A ∪ B) x = B := fun x hx => by
    rw [union_comm]
    exact connectedComponentIn_union_left hB hv hu huv.symm hBv hAu hx
  ext C
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl (hl x hx)
    · exact Or.inr (hr x hx)
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hAn
      exact ⟨x, Or.inl hx, hl x hx⟩
    · obtain ⟨x, hx⟩ := hBn
      exact ⟨x, Or.inr hx, hr x hx⟩

/-- The strip times `I`. -/
def slab : Set (Fin 3 → ℝ) := prism band (Icc 0 1)

/-- The part `x < 0` of the slab. -/
def leftSlab : Set (Fin 3 → ℝ) := prism leftHalf (Icc 0 1)

/-- The part `0 < x` of the slab. -/
def rightSlab : Set (Fin 3 → ℝ) := prism rightHalf (Icc 0 1)

theorem isLinearMap_apply (i : Fin 3) : IsLinearMap ℝ fun q : Fin 3 → ℝ => q i :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem convex_slab : Convex ℝ slab := by
  have h : slab = (fun q : Fin 3 → ℝ => q 1) ⁻¹' Icc (-1) 1 ∩
      (fun q : Fin 3 → ℝ => q 2) ⁻¹' Icc 0 1 := by
    ext q; simp [slab, prism, band]
  rw [h]
  exact ((convex_Icc (-1) 1).is_linear_preimage (isLinearMap_apply 1)).inter
    ((convex_Icc 0 1).is_linear_preimage (isLinearMap_apply 2))

theorem leftSlab_eq : leftSlab = {q : Fin 3 → ℝ | q 0 < 0} ∩ slab := by
  ext q; simp [leftSlab, leftHalf, slab, prism, band, and_assoc]

theorem rightSlab_eq : rightSlab = {q : Fin 3 → ℝ | 0 < q 0} ∩ slab := by
  ext q; simp [rightSlab, rightHalf, slab, prism, band, and_assoc]

theorem convex_leftSlab : Convex ℝ leftSlab :=
  leftSlab_eq ▸ (convex_halfSpace_lt (isLinearMap_apply 0) 0).inter convex_slab

theorem convex_rightSlab : Convex ℝ rightSlab :=
  rightSlab_eq ▸ (convex_halfSpace_gt (isLinearMap_apply 0) 0).inter convex_slab

theorem zero_mem_slab : (0 : Fin 3 → ℝ) ∈ slab := by simp [slab, prism, band]

theorem mem_leftSlab : (![-1, 0, 0] : Fin 3 → ℝ) ∈ leftSlab := by
  simp [leftSlab, leftHalf, prism, band]

theorem mem_rightSlab : (![1, 0, 0] : Fin 3 → ℝ) ∈ rightSlab := by
  simp [rightSlab, rightHalf, prism, band]

theorem slab_diff_wall : slab \ wall = leftSlab ∪ rightSlab := by
  rw [leftSlab_eq, rightSlab_eq, ← union_inter_distrib_right]
  ext q
  constructor
  · rintro ⟨hs, hn⟩
    exact ⟨lt_or_gt_of_ne fun h => hn ⟨h, hs.1, hs.2⟩, hs⟩
  · rintro ⟨h | h, hs⟩
    · exact ⟨hs, fun hq => h.ne hq.1⟩
    · exact ⟨hs, fun hq => h.ne' hq.1⟩

/-- The cover of `ℝ³` by the open half-spaces `x < 1` (at `true`) and `−1 < x`. -/
def cover : Bool → Set (Fin 3 → ℝ) := fun b => if b then {q | q 0 < 1} else {q | -1 < q 0}

theorem isOpen_cover (b : Bool) : IsOpen (cover b) := by
  cases b
  · exact isOpen_lt continuous_const (continuous_apply 0)
  · exact isOpen_lt (continuous_apply 0) continuous_const

theorem iUnion_cover : ⋃ b, cover b = univ :=
  eq_univ_of_forall fun q => mem_iUnion.2 <| (lt_or_ge (q 0) 1).elim (fun h => ⟨true, h⟩)
    fun h => ⟨false, show -1 < q 0 by linarith⟩

theorem leftSlab_subset_cover : leftSlab ⊆ cover true := fun q hq =>
  show q 0 < 1 by have h : q 0 < 0 := hq.1.1; linarith

theorem rightSlab_subset_cover : rightSlab ⊆ cover false := fun q hq =>
  show -1 < q 0 by have h : 0 < q 0 := hq.1.1; linarith

theorem not_rightSlab_subset_cover : ¬ rightSlab ⊆ cover true := fun h => by
  have h1 : (![1, 0, 0] : Fin 3 → ℝ) 0 < 1 := h mem_rightSlab
  simp at h1

theorem not_leftSlab_subset_cover : ¬ leftSlab ⊆ cover false := fun h => by
  have h1 : -1 < (![-1, 0, 0] : Fin 3 → ℝ) 0 := h mem_leftSlab
  simp at h1

theorem leftSlab_subset_slab : leftSlab ⊆ slab := fun _ hq => ⟨hq.1.2, hq.2⟩

theorem rightSlab_subset_slab : rightSlab ⊆ slab := fun _ hq => ⟨hq.1.2, hq.2⟩

theorem not_slab_subset_cover (b : Bool) : ¬ slab ⊆ cover b := fun h => by
  cases b
  · exact not_leftSlab_subset_cover (leftSlab_subset_slab.trans h)
  · exact not_rightSlab_subset_cover (rightSlab_subset_slab.trans h)

theorem not_cover_subset_leftSlab (b : Bool) : ¬ cover b ⊆ leftSlab := fun h => by
  cases b
  · have h1 : (![1, 0, 0] : Fin 3 → ℝ) ∈ leftSlab :=
      h (show -1 < (![1, 0, 0] : Fin 3 → ℝ) 0 by simp)
    have h2 : (![1, 0, 0] : Fin 3 → ℝ) 0 < 0 := h1.1.1
    norm_num at h2
  · have h1 : (![0, 0, 0] : Fin 3 → ℝ) ∈ leftSlab :=
      h (show (![0, 0, 0] : Fin 3 → ℝ) 0 < 1 by simp)
    have h2 : (![0, 0, 0] : Fin 3 → ℝ) 0 < 0 := h1.1.1
    simp at h2

theorem ambientDiff_emptyFoam (X : Set (Fin 2 → ℝ)) :
    ambientDiff (emptyFoam X) = prism X (Icc 0 1) := by
  simp [ambientDiff, emptyFoam, emptyGraphic3]

theorem ambientDiff_wallFoam : ambientDiff wallFoam = leftSlab ∪ rightSlab := by
  rw [← slab_diff_wall]
  simp [ambientDiff, wallFoam, emptyGraphic3, wallSkeleton_add_two 0, slab]

/-- Without graphic or chambering foam the slab `ℝ² × I` is the only chamber. -/
theorem chambers_emptyFoam_band : (emptyFoam band).chambers = {slab} := by
  have h : (emptyFoam band).chambers = connectedComponentIn slab '' slab :=
    congrArg (fun K => connectedComponentIn K '' K) (ambientDiff_emptyFoam band)
  rw [h]
  ext C
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact convex_slab.isPreconnected.connectedComponentIn hx
  · rintro rfl
    exact ⟨0, zero_mem_slab, convex_slab.isPreconnected.connectedComponentIn zero_mem_slab⟩

/-- The components of the slab without the wall are its two halves. -/
theorem image_connectedComponentIn_slabs :
    connectedComponentIn (leftSlab ∪ rightSlab) '' (leftSlab ∪ rightSlab) =
      {leftSlab, rightSlab} :=
  image_connectedComponentIn_union convex_leftSlab.isPreconnected
    convex_rightSlab.isPreconnected ⟨_, mem_leftSlab⟩ ⟨_, mem_rightSlab⟩
    (isOpen_lt (continuous_apply 0) continuous_const)
    (isOpen_lt continuous_const (continuous_apply 0))
    (disjoint_left.2 fun q (h : q 0 < 0) (h' : 0 < q 0) => lt_asymm h h')
    (fun _ hq => hq.1.1) fun _ hq => hq.1.1

/-- The chambers of the wall `x = 0`, as a chambering foam of the empty graphic, are the two
halves of the slab. -/
theorem chambers_wallFoam : wallFoam.chambers = {leftSlab, rightSlab} :=
  (congrArg (fun K => connectedComponentIn K '' K) ambientDiff_wallFoam).trans
    image_connectedComponentIn_slabs

variable {ι : Type*} (𝒰 : ι → Set (Fin 3 → ℝ))

/-- Without graphic or chambering foam, subordination asks for a member containing the slab. -/
theorem isSubordinate_emptyFoam_iff : (emptyFoam band).IsSubordinate 𝒰 ↔ ∃ i, slab ⊆ 𝒰 i := by
  unfold ChamberingFoam.IsSubordinate
  rw [chambers_emptyFoam_band]
  simp

/-- The wall `x = 0` is subordinate to `𝒰` when each half of the slab lies in a member. -/
theorem isSubordinate_wallFoam_iff :
    wallFoam.IsSubordinate 𝒰 ↔ (∃ i, leftSlab ⊆ 𝒰 i) ∧ ∃ i, rightSlab ⊆ 𝒰 i := by
  unfold ChamberingFoam.IsSubordinate
  rw [chambers_wallFoam]
  simp

/-- The wall `x = 0` is subordinate to the cover by `x < 1` and `−1 < x`. -/
theorem isSubordinate_wallFoam_cover : wallFoam.IsSubordinate cover :=
  (isSubordinate_wallFoam_iff cover).2
    ⟨⟨true, leftSlab_subset_cover⟩, false, rightSlab_subset_cover⟩

/-- The empty chambering foam of the empty graphic is not subordinate to that cover. -/
theorem not_isSubordinate_emptyFoam_cover : ¬ (emptyFoam band).IsSubordinate cover := fun h => by
  obtain ⟨b, hb⟩ := (isSubordinate_emptyFoam_iff cover).1 h
  exact not_slab_subset_cover b hb

/-- Over the empty set there is no chamber, and the empty chambering foam is subordinate to the
empty family. -/
theorem isSubordinate_empty :
    (emptyFoam ∅).IsSubordinate (fun i : Empty => i.elim) := fun C hC => by
  have h := ((subset_sUnion_of_mem hC).trans (sUnion_chambers _).subset)
  rw [ambientDiff_emptyFoam] at h
  obtain ⟨x, hx⟩ := (isConnected_of_mem_chambers _ hC).nonempty
  exact (h hx).1.elim

/-- Subordination asks for a member about each chamber, not for one member about all. -/
theorem exists_isSubordinate_forall_exists_not_subset :
    ∃ (X : Set (Fin 2 → ℝ)) (Ψ : Graphic3D X) (Γ : ChamberingFoam Ψ)
      (𝒰 : Bool → Set (Fin 3 → ℝ)), Γ.IsSubordinate 𝒰 ∧ ∀ i, ∃ C ∈ Γ.chambers, ¬ C ⊆ 𝒰 i := by
  refine ⟨band, emptyGraphic3 band, wallFoam, cover, isSubordinate_wallFoam_cover, fun b => ?_⟩
  rw [chambers_wallFoam]
  cases b
  · exact ⟨leftSlab, Or.inl rfl, not_leftSlab_subset_cover⟩
  · exact ⟨rightSlab, Or.inr rfl, not_rightSlab_subset_cover⟩

/-- Subordination asks that the chambers be small, not the members of the cover. -/
theorem exists_isSubordinate_exists_forall_not_subset :
    ∃ (X : Set (Fin 2 → ℝ)) (Ψ : Graphic3D X) (Γ : ChamberingFoam Ψ)
      (𝒰 : Bool → Set (Fin 3 → ℝ)), Γ.IsSubordinate 𝒰 ∧ ∃ C ∈ Γ.chambers, ∀ i, ¬ 𝒰 i ⊆ C := by
  refine ⟨band, emptyGraphic3 band, wallFoam, cover, isSubordinate_wallFoam_cover, leftSlab, ?_,
    not_cover_subset_leftSlab⟩
  rw [chambers_wallFoam]
  exact Or.inl rfl

/-- The chambering foam is deleted: a chambering foam can be subordinate to a cover although a
connected set that misses the graphic lies in no member. -/
theorem exists_isSubordinate_isPreconnected_of_foam :
    ∃ (X : Set (Fin 2 → ℝ)) (Ψ : Graphic3D X) (Γ : ChamberingFoam Ψ)
      (𝒰 : Bool → Set (Fin 3 → ℝ)) (S : Set (Fin 3 → ℝ)), Γ.IsSubordinate 𝒰 ∧ S.Nonempty ∧
        IsPreconnected S ∧
        S ⊆ prism X (Icc 0 1) \ ((⋃ σ, Ψ.sheet σ) ∪ (⋃ a, Ψ.arc a) ∪ ↑Ψ.point) ∧
        ∀ i, ¬ S ⊆ 𝒰 i := by
  refine ⟨band, emptyGraphic3 band, wallFoam, cover, slab, isSubordinate_wallFoam_cover,
    ⟨0, zero_mem_slab⟩, convex_slab.isPreconnected, ?_, not_slab_subset_cover⟩
  simp [emptyGraphic3, slab]


/-- A face may cross the horizontal slices at heights that are no events: the wall is a chambering
foam. -/
theorem exists_chamberingFoam_skeleton_eq_wall :
    ∃ Γ : ChamberingFoam (emptyGraphic3 band),
      Γ.skeleton 0 = ∅ ∧ Γ.skeleton 1 = ∅ ∧ Γ.skeleton 2 = wall :=
  ⟨wallFoam, wallSkeleton_zero, wallSkeleton_one, wallSkeleton_add_two 0⟩

/-- A horizontal line is critical for the time at each of its points. -/
theorem zero_mem_timeCritical_horizontal :
    (0 : Fin 3 → ℝ) ∈ timeCritical {p : Fin 3 → ℝ | p 1 = 0 ∧ p 2 = 0} := by
  refine ⟨⟨rfl, rfl⟩, fun v hv => ?_⟩
  have hev : ∀ᶠ y in 𝓝[{p : Fin 3 → ℝ | p 1 = 0 ∧ p 2 = 0}] (0 : Fin 3 → ℝ),
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) y =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) 0 :=
    eventually_nhdsWithin_iff.2 (Filter.Eventually.of_forall fun y hy => hy.2)
  exact tangentConeAt_subset_ker _ hev hv

/-- The graph of the link of a vertex of six faces joins every two of its four vertices. -/
theorem mem_k4Edges_of_lt : ∀ i j : Fin 4, i < j → (i, j) ∈ k4Edges := by decide

/-- The graph `P` has one univalent vertex, two bivalent ones and one trivalent vertex. -/
theorem valence_pGraphEdges :
    List.ofFn (fun v : Fin 4 => pGraphEdges.countP fun e => decide (e.1 = v ∨ e.2 = v)) =
      [3, 2, 2, 1] := by decide

end Values

section WallGraphic

/-- A local branch of the wall `x = 0` vanishes on the slab near the point. -/
theorem eventually_eq_zero_of_isLocalBranchAt_wall {p : Fin 3 → ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt (fun _ : Unit => wall) p g) :
    ∀ᶠ b in 𝓝 (p 1, p 2), b.1 ∈ Icc (-1 : ℝ) 1 → b.2 ∈ Icc (0 : ℝ) 1 → g b = 0 := by
  obtain ⟨hg, hgp, _, hp, U, hU, hUg⟩ := h
  have hF : ContinuousAt (fun b : ℝ × ℝ => (![g b, b.1, b.2] : Fin 3 → ℝ)) (p 1, p 2) := by
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    · exact hg.continuousAt
    · exact continuousAt_fst
    · exact continuousAt_snd
  have hG : ContinuousAt (fun b : ℝ × ℝ => (![0, b.1, b.2] : Fin 3 → ℝ)) (p 1, p 2) := by
    refine continuousAt_pi.2 fun i => ?_
    fin_cases i
    · exact continuousAt_const
    · exact continuousAt_fst
    · exact continuousAt_snd
  have hFa : (![g (p 1, p 2), p 1, p 2] : Fin 3 → ℝ) = p := by
    funext i; fin_cases i
    exacts [hgp, rfl, rfl]
  have hGa : (![0, p 1, p 2] : Fin 3 → ℝ) = p := by
    funext i; fin_cases i
    exacts [hp.1.symm, rfl, rfl]
  have h1 : ∀ᶠ b in 𝓝 (p 1, p 2), (![g b, b.1, b.2] : Fin 3 → ℝ) ∈ U :=
    hF.preimage_mem_nhds (by rw [hFa]; exact hU)
  have h2 : ∀ᶠ b in 𝓝 (p 1, p 2), (![0, b.1, b.2] : Fin 3 → ℝ) ∈ U :=
    hG.preimage_mem_nhds (by rw [hGa]; exact hU)
  filter_upwards [h1, h2] with b hb1 hb2 hb hb'
  exact (hUg _ hb1 (![0, b.1, b.2]) ⟨⟨rfl, hb, hb'⟩, hb2⟩ rfl rfl rfl).1

/-- A local branch of the wall `x = 0` has derivative zero. -/
theorem fderiv_eq_zero_of_isLocalBranchAt_wall {p : Fin 3 → ℝ} {g : ℝ × ℝ → ℝ}
    (h : IsLocalBranchAt (fun _ : Unit => wall) p g) : fderiv ℝ g (p 1, p 2) = 0 := by
  have hev := eventually_eq_zero_of_isLocalBranchAt_wall h
  obtain ⟨hg, hgp, _, hp, -⟩ := h
  have hS : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (p 1, p 2) :=
    ((uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc zero_lt_one)) _ ⟨hp.2.1, hp.2.2⟩
  have hd : DifferentiableAt ℝ g (p 1, p 2) := hg.differentiableAt (by simp)
  have h3 : g =ᶠ[𝓝[Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (p 1, p 2)] fun _ => 0 :=
    eventually_nhdsWithin_iff.2 (hev.mono fun b hb hbS => hb hbS.1 hbS.2)
  rw [← hd.fderivWithin hS, h3.fderivWithin_eq (by rw [hgp]; exact hp.1)]
  exact fderivWithin_const_apply _

/-- The graphic in `ℝ² × I` with one fold surface, the wall `x = 0`, and no arcs or points; its
ends are the graphic with the fold line `x = 0`. -/
def wallGraphic : Graphic3D band where
  Sheet := Unit
  sheet := fun _ => wall
  sheetIndex := fun _ => 1
  Arc := Empty
  arc := fun a => a.elim
  arcLabel := fun a => a.elim
  point := ∅
  pointLabel := fun p => (Finset.notMem_empty _ p.2).elim
  ends := fun _ => lineGraphic
  subset := by
    rintro q ((⟨_, ⟨_, rfl⟩, hq⟩ | ⟨_, ⟨a, rfl⟩, -⟩) | hq)
    · exact ⟨hq.2.1, hq.2.2⟩
    · exact a.elim
    · simp at hq
  sheet_isPreconnected := fun _ => convex_wall.isPreconnected
  arc_isPreconnected := fun a => a.elim
  sheet_isLocalGraph := fun _ p _ => ⟨1, fun _ _ => 0, fun _ => contDiffAt_const,
    fun i j h => (h (Subsingleton.elim i j)).elim, univ, Filter.univ_mem, by
      ext q; simp [wall, prism, band, and_assoc]⟩
  arc_isLocalGraph := fun a => a.elim
  closure_sheet := fun _ => by
    rw [isClosed_wall.closure_eq]
    exact inter_subset_left.trans (subset_union_left.trans subset_union_left)
  closure_arc := fun a => a.elim
  disjoint_arc := fun a => a.elim
  disjoint_point := by simp
  transverse := fun s s' h => (h (Subsingleton.elim s s')).elim
  transverse_branch := fun p g g' hg hg' _ => by
    have hπ : ContinuousAt (fun q : Fin 3 → ℝ => (q 1, q 2)) p :=
      (continuous_apply 1).continuousAt.prodMk (continuous_apply 2).continuousAt
    refine ⟨_, hπ.eventually ((eventually_eq_zero_of_isLocalBranchAt_wall hg).and
      (eventually_eq_zero_of_isLocalBranchAt_wall hg')), fun q hq => ?_⟩
    obtain ⟨hq1, _, ⟨_, rfl⟩, hqw⟩ := hq
    rw [hq1.1 hqw.2.1 hqw.2.2, hq1.2 hqw.2.1 hqw.2.2]
  transverse_arc := fun _ a => a.elim
  no_quadruple := fun p g hg hpw => hpw (show (0 : Fin 4) ≠ 1 by decide) (by
    rw [fderiv_eq_zero_of_isLocalBranchAt_wall (hg 0),
      fderiv_eq_zero_of_isLocalBranchAt_wall (hg 1)])
  finite_events := finite_empty.subset fun p ⟨g, g', hg, hg', hne, _⟩ => hne (by
    rw [fderiv_eq_zero_of_isLocalBranchAt_wall hg, fderiv_eq_zero_of_isLocalBranchAt_wall hg'])
  transverse_triple := fun p g hg hpw => absurd (by
    rw [fderiv_eq_zero_of_isLocalBranchAt_wall (hg 0),
      fderiv_eq_zero_of_isLocalBranchAt_wall (hg 1)]) (hpw (show (0 : Fin 3) ≠ 1 by decide))
  nondegenerate_inversion := fun p g g' hg hg' hne => absurd (by
    rw [fderiv_eq_zero_of_isLocalBranchAt_wall hg, fderiv_eq_zero_of_isLocalBranchAt_wall hg'])
    hne
  arc_model := fun a => a.elim
  point_model := fun p => (Finset.notMem_empty _ p.2).elim
  point_interior := by simp
  ends_fold := fun j ε => by
    ext y
    fin_cases j <;> simp [Graphic2D.foldLocus, lineGraphic, wall, axis, band]
  ends_morse := fun _ _ => by simp [Graphic2D.morseLocus, lineGraphic]
  ends_cusp := fun _ _ => by simp [Graphic2D.cuspLocus, lineGraphic]

/-- The wall graphic has no multijet events: all branches of the wall have the same derivative. -/
theorem multijetEvents_wallGraphic :
    multijetEvents wallGraphic.sheet wallGraphic.arc = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  rcases hp with ⟨g, hg, hpw⟩ | ⟨s, a, -⟩ | ⟨g, g', hg, hg', hne, -⟩
  · exact hpw (show (0 : Fin 3) ≠ 1 by decide) (by
      rw [fderiv_eq_zero_of_isLocalBranchAt_wall (hg 0),
        fderiv_eq_zero_of_isLocalBranchAt_wall (hg 1)])
  · exact a.elim
  · exact hne (by
      rw [fderiv_eq_zero_of_isLocalBranchAt_wall hg, fderiv_eq_zero_of_isLocalBranchAt_wall hg'])

/-- The wall graphic and the empty filtration have no events. -/
theorem chamberingEvents_wallGraphic : chamberingEvents wallGraphic (fun _ => ∅) = ∅ := by
  have h2 : timeCritical (∅ : Set (Fin 3 → ℝ)) = ∅ :=
    eq_empty_of_forall_notMem fun p hp => hp.1
  have h3 : (⋃ a, wallGraphic.arc a) = ∅ := iUnion_eq_empty.2 fun a => a.elim
  have h4 : (wallGraphic.point : Set (Fin 3 → ℝ)) = ∅ := Finset.coe_empty
  unfold chamberingEvents
  rw [multijetEvents_wallGraphic, h3, h4, foamSideEvents_empty]
  simp only [empty_sdiff, h2, inter_empty, empty_inter, union_empty, empty_union]
  simp

/-- The chambering foam without vertices, edges or faces, of the wall graphic. -/
def emptyWallFoam : ChamberingFoam wallGraphic where
  skeleton := fun _ => ∅
  monotone_skeleton := monotone_const
  skeleton_add_two := fun _ => rfl
  subset := empty_subset _
  locallyConical := fun _ hx => hx.1.elim
  disjoint_vertex := empty_disjoint _
  disjoint_edge := empty_disjoint _
  disjoint_face := empty_disjoint _
  disjoint_crossing := fun _ hp => hp.elim
  transverse_edge := fun _ _ hp => hp.1.1.elim
  transverse_arc := fun _ _ hp => hp.1.1.elim
  transverse_sheet := fun _ _ hp => hp.1.1.elim
  edge_isLocalGraph := fun _ hp => hp.1.elim
  face_isLocalGraph := fun _ hp => hp.1.elim
  disjoint_vertex_boundary := empty_disjoint _
  transverse_edge_side := fun _ hp => hp.1.1.elim
  transverse_edge_end := fun _ hp => hp.1.1.elim
  transverse_face_side := fun _ hp => hp.1.1.elim
  transverse_face_end := fun _ hp => hp.1.1.elim
  foamSideEvents_subset := (foamSideEvents_empty band).subset.trans (empty_subset _)
  locallyFinite_events := fun x => ⟨univ, Filter.univ_mem, by
    rw [chamberingEvents_wallGraphic]; simp⟩
  slice := fun t ht _ => ⟨lineGraphic, by
      ext y; simp [lineGraphic, wallGraphic, wall, axis, band, ht.1, ht.2],
    by simp [lineGraphic, wallGraphic], emptyChambering _, fun j => by
      simp [emptyChambering]⟩
  ck4 := fun _ ⟨_, _, e, _, _⟩ => (e.symm (ConeProduct.origin _)).2.2.elim
  cp := fun _ ⟨_, _, e, _, _⟩ => (e.symm (ConeProduct.origin _)).2.2.elim
  isCompact_skeleton := fun _ => isCompact_empty

theorem ambientDiff_emptyWallFoam : ambientDiff emptyWallFoam = leftSlab ∪ rightSlab := by
  rw [← slab_diff_wall]
  simp [ambientDiff, emptyWallFoam, wallGraphic, slab, iUnion_const]

/-- The chambers of the graphic with the fold wall `x = 0` and no chambering foam are the two
halves of the slab. -/
theorem chambers_emptyWallFoam : emptyWallFoam.chambers = {leftSlab, rightSlab} :=
  (congrArg (fun K => connectedComponentIn K '' K) ambientDiff_emptyWallFoam).trans
    image_connectedComponentIn_slabs

/-- The fold wall `x = 0` of a graphic cuts the slab like a face of the chambering foam. -/
theorem isSubordinate_emptyWallFoam_cover : emptyWallFoam.IsSubordinate cover := by
  unfold ChamberingFoam.IsSubordinate
  rw [chambers_emptyWallFoam]
  rintro C (rfl | rfl)
  exacts [⟨true, leftSlab_subset_cover⟩, ⟨false, rightSlab_subset_cover⟩]

/-- The surfaces of the graphic are deleted: a chambering foam can be subordinate to a cover
although a connected set that misses the chambering foam and the arcs and points of the graphic
lies in no member. -/
theorem exists_isSubordinate_isPreconnected_of_graphic :
    ∃ (X : Set (Fin 2 → ℝ)) (Ψ : Graphic3D X) (Γ : ChamberingFoam Ψ)
      (𝒰 : Bool → Set (Fin 3 → ℝ)) (S : Set (Fin 3 → ℝ)), Γ.IsSubordinate 𝒰 ∧ S.Nonempty ∧
        IsPreconnected S ∧
        S ⊆ prism X (Icc 0 1) \ (Γ.skeleton 2 ∪ (⋃ a, Ψ.arc a) ∪ ↑Ψ.point) ∧
        ∀ i, ¬ S ⊆ 𝒰 i := by
  refine ⟨band, wallGraphic, emptyWallFoam, cover, slab, isSubordinate_emptyWallFoam_cover,
    ⟨0, zero_mem_slab⟩, convex_slab.isPreconnected, ?_, not_slab_subset_cover⟩
  simp [emptyWallFoam, wallGraphic, slab]

end WallGraphic

end GenericMap.FoamChamberSanity

/-!
# Tests for chambering graphs

Examples in the plane and in the strip `−1 ≤ y ≤ 1`: a segment with two univalent vertices and
a tripod with a trivalent vertex whose edge crosses a fold curve.
Exclusions: the whole line, which is not compact, a vertex on a fold curve, and a trivalent
vertex with all edges upwards or all downwards.  A chambering graph has finitely many vertices, all
univalent or trivalent, and in the plane a nonempty one has a univalent vertex.
-/

namespace GenericMap.ChamberingGraphSanity

open Set Filter Stratified ChamberSanity
open scoped Topology ContDiff

section Bar

open OpenConeSanity PointedOpenCone

/-- The height of a point of an open cone: `0` at the cone point and `t` at the image of
`(x, t)`. -/
def coneHeight {Y : Type*} : PointedOpenCone Y → Ico (0 : ℝ) 1 :=
  Quotient.lift (Sum.elim (fun _ => (⟨0, by simp⟩ : Ico (0 : ℝ) 1)) Prod.snd) (by
    rintro a b (rfl | ⟨h1, h2⟩)
    · rfl
    · rcases a with ⟨⟩ | ⟨x, t⟩ <;> rcases b with ⟨⟩ | ⟨y, s⟩
      · rfl
      · exact Subtype.ext h2.symm
      · exact Subtype.ext h1
      · exact Subtype.ext (h1.trans h2.symm))

theorem coneHeight_point {Y : Type*} (y : Y) (t : Ico (0 : ℝ) 1) : coneHeight (point y t) = t :=
  rfl

theorem coneHeight_apex {Y : Type*} : ((coneHeight (apex : PointedOpenCone Y) : Ico (0 : ℝ) 1) : ℝ)
    = 0 :=
  rfl

theorem continuous_coneHeight {Y : Type*} [TopologicalSpace Y] :
    Continuous (coneHeight (Y := Y)) :=
  (Continuous.sumElim continuous_const continuous_snd).quotient_lift _

theorem continuous_point {Y : Type*} [TopologicalSpace Y] (y : Y) : Continuous (point y) :=
  haveI : Nonempty Y := ⟨y⟩
  (isQuotientMap_point (X := Y)).continuous.comp (Continuous.prodMk_right y)

/-- A point of the cone on one point is determined by its height. -/
theorem point_coneHeight (c : PointedOpenCone (Fin 1)) : point (0 : Fin 1) (coneHeight c) = c := by
  rcases eq_apex_or_exists_point c with rfl | ⟨y, t, -, rfl⟩
  · exact (point_eq_apex_iff _ _).2 rfl
  · rw [Subsingleton.elim y 0]; rfl

/-- A filtration of the plane is the open cone on one point at `x` if, over the heights at
distance less than `1` from that of `x`, its bottom member is `x` alone and its other members
are the vertical ray that leaves `x` upwards (`σ = 1`) or downwards (`σ = -1`). -/
theorem isModelAt_cone_one_of_vertical_end {s : ℕ → Set (Fin 2 → ℝ)} {x : Fin 2 → ℝ} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h0 : ∀ q : Fin 2 → ℝ, |q 1 - x 1| < 1 → (q ∈ s 0 ↔ q = x))
    (h1 : ∀ (j : ℕ) (q : Fin 2 → ℝ), |q 1 - x 1| < 1 →
      (q ∈ s (j + 1) ↔ q 0 = x 0 ∧ 0 ≤ σ * (q 1 - x 1))) :
    (LocalModel.cone (Link.finDiscrete 1)).IsModelAt s x := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hV : IsOpen {q : Fin 2 → ℝ | |q 1 - x 1| < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hround : ∀ t : ℝ, σ * ((![x 0, x 1 + σ * t] : Fin 2 → ℝ) 1 - x 1) = t := fun t => by
    show σ * (x 1 + σ * t - x 1) = t
    rw [add_sub_cancel_left, ← mul_assoc, hσσ, one_mul]
  have hτ : ∀ v : ↥({q : Fin 2 → ℝ | |q 1 - x 1| < 1} ∩ s 1),
      σ * ((v : Fin 2 → ℝ) 1 - x 1) ∈ Ico (0 : ℝ) 1 := fun v => by
    have hv' : |(v : Fin 2 → ℝ) 1 - x 1| < 1 := v.2.1
    have hv := abs_lt.1 hv'
    refine ⟨((h1 0 _ v.2.1).1 v.2.2).2, ?_⟩
    rcases hσ with rfl | rfl <;> linarith [hv.1, hv.2]
  have hmem : ∀ t : Ico (0 : ℝ) 1, (![x 0, x 1 + σ * (t : ℝ)] : Fin 2 → ℝ) ∈
      {q : Fin 2 → ℝ | |q 1 - x 1| < 1} ∩ s 1 := fun t => by
    have hq : |(![x 0, x 1 + σ * (t : ℝ)] : Fin 2 → ℝ) 1 - x 1| < 1 := by
      have h01 := t.2
      rw [abs_lt]
      rcases hσ with rfl | rfl <;> constructor <;> simp <;> linarith [h01.1, h01.2]
    refine ⟨hq, (h1 0 _ hq).2 ⟨by simp, ?_⟩⟩
    rw [hround]
    exact t.2.1
  let e : ↥({q : Fin 2 → ℝ | |q 1 - x 1| < 1} ∩ s 1) ≃ₜ
      (LocalModel.cone (Link.finDiscrete 1)).Carrier :=
    { toFun := fun v => (0, fun _ => point (0 : Fin 1) ⟨σ * ((v : Fin 2 → ℝ) 1 - x 1), hτ v⟩)
      invFun := fun z => ⟨![x 0, x 1 + σ * ((coneHeight (z.2 (0 : Fin 1)) : Ico (0 : ℝ) 1) : ℝ)],
        hmem _⟩
      left_inv := fun v => by
        have hv : (v : Fin 2 → ℝ) 0 = x 0 := ((h1 0 _ v.2.1).1 v.2.2).1
        apply Subtype.ext; funext i
        fin_cases i
        · exact hv.symm
        · show x 1 + σ * (σ * ((v : Fin 2 → ℝ) 1 - x 1)) = (v : Fin 2 → ℝ) 1
          rw [← mul_assoc, hσσ]; ring
      right_inv := fun z => by
        refine Prod.ext (funext fun i => i.elim0) (funext fun i => ?_)
        have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst hi
        refine Eq.trans ?_ (point_coneHeight (z.2 (0 : Fin 1)))
        exact congrArg (point (0 : Fin 1)) (Subtype.ext (hround _))
      continuous_toFun := by
        refine Continuous.prodMk continuous_const (continuous_pi fun _ => ?_)
        exact (continuous_point (0 : Fin 1)).comp (Continuous.subtype_mk (continuous_const.mul
          (((continuous_apply 1).comp continuous_subtype_val).sub continuous_const)) _)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact continuous_const
        · exact continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
            (continuous_coneHeight.comp ((continuous_apply
              (ι := Fin (LocalModel.cone (Link.finDiscrete 1)).m) (0 : Fin 1)).comp
                continuous_snd)))) }
  refine ⟨_, hV, e, ?_, fun j v => ?_⟩
  · funext i
    fin_cases i
    · rfl
    · show x 1 + σ * ((coneHeight (apex : PointedOpenCone (Fin 1)) : Ico (0 : ℝ) 1) : ℝ) = x 1
      rw [coneHeight_apex]; ring
  · rw [mem_cone_skeleton_iff]
    have hv0 : (v : Fin 2 → ℝ) 0 = x 0 := ((h1 0 _ v.2.1).1 v.2.2).1
    rcases j with _ | j
    · rw [h0 _ v.2.1, OpenConeSanity.skeleton_zero]
      show (v : Fin 2 → ℝ) = x ↔ point (0 : Fin 1) ⟨σ * ((v : Fin 2 → ℝ) 1 - x 1), hτ v⟩ = apex
      rw [point_eq_apex_iff]
      constructor
      · intro h; show σ * ((v : Fin 2 → ℝ) 1 - x 1) = 0; rw [h]; ring
      · intro h
        have h' : σ * ((v : Fin 2 → ℝ) 1 - x 1) = 0 := h
        have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
        have h1' : (v : Fin 2 → ℝ) 1 = x 1 := by
          have := (mul_eq_zero.1 h').resolve_left hσ0
          linarith
        funext i
        fin_cases i
        · exact hv0
        · exact h1'
    · have hv : (v : Fin 2 → ℝ) ∈ s (j + 1) := (h1 j _ v.2.1).2 ((h1 0 _ v.2.1).1 v.2.2)
      refine iff_of_true hv ?_
      exact (point_mem_skeleton_succ_iff (X := Fin 1) (fun _ => univ) j 0 _).2
        (Or.inr (mem_univ _))

/-- A filtration of the plane whose member `s 1` lies on a vertical line is nowhere the open
cone on three points: three arcs out of one point do not fit into a line. -/
theorem not_isModelAt_cone_three_of_vertical {s : ℕ → Set (Fin 2 → ℝ)} {a : ℝ}
    (hs : ∀ q ∈ s 1, q 0 = a) (p : Fin 2 → ℝ) :
    ¬ (LocalModel.cone (Link.finDiscrete 3)).IsModelAt s p := by
  rintro ⟨V, -, e, -, -⟩
  have : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
  let z : Fin 3 → Ico (0 : ℝ) 1 → (LocalModel.cone (Link.finDiscrete 3)).Carrier :=
    fun i t => (0, fun _ => point i t)
  let G : Fin 3 → Ico (0 : ℝ) 1 → ℝ := fun i t => (e.symm (z i t) : Fin 2 → ℝ) 1
  have hz : ∀ i, Continuous (z i) := fun i =>
    Continuous.prodMk continuous_const (continuous_pi fun _ => continuous_point i)
  have hG : ∀ i, Continuous (G i) := fun i =>
    (continuous_apply 1).comp (continuous_subtype_val.comp (e.symm.continuous.comp (hz i)))
  have hinj : ∀ i j t t', G i t = G j t' → point i t = point j t' := fun i j t t' h => by
    have hEq : e.symm (z i t) = e.symm (z j t') := by
      apply Subtype.ext; funext k
      fin_cases k
      · exact (hs _ (e.symm (z i t)).2.2).trans (hs _ (e.symm (z j t')).2.2).symm
      · exact h
    exact congrFun (congrArg Prod.snd (e.symm.injective hEq)) (0 : Fin 1)
  let o : Ico (0 : ℝ) 1 := ⟨0, by simp⟩
  let m : Ico (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have ho : ∀ i j, G i o = G j o := fun i j => by
    have : z i o = z j o := by
      refine Prod.ext rfl (funext fun _ => ?_)
      exact ((point_eq_apex_iff i o).2 rfl).trans ((point_eq_apex_iff j o).2 rfl).symm
    show (e.symm (z i o) : Fin 2 → ℝ) 1 = (e.symm (z j o) : Fin 2 → ℝ) 1
    rw [this]
  have hne : ∀ i j (t : Ico (0 : ℝ) 1), i ≠ j → G j t ≠ G i m := fun i j t hij h => by
    rcases (point_eq_point_iff j i t m).1 (hinj j i t m h) with ⟨h', -⟩ | ⟨-, h'⟩
    · exact hij h'.symm
    · norm_num [m] at h'
  have hm : ∀ i, G i m ≠ G 0 o := fun i h => by
    rcases (point_eq_point_iff i i m o).1 (hinj i i m o (h.trans (ho 0 i))) with ⟨-, h'⟩ | ⟨h', -⟩
    · exact absurd (congrArg Subtype.val h') (by norm_num [m, o])
    · norm_num [m] at h'
  have key : ∀ i j, i ≠ j → ¬ (G 0 o < G i m ∧ G i m ≤ G j m) := fun i j hij h => by
    obtain ⟨t, ht⟩ := intermediate_value_univ o m (hG j)
      (show G i m ∈ Icc (G j o) (G j m) from ⟨(ho j 0).trans_le h.1.le, h.2⟩)
    exact hne i j t hij ht
  have key' : ∀ i j, i ≠ j → ¬ (G j m ≤ G i m ∧ G i m < G 0 o) := fun i j hij h => by
    obtain ⟨t, ht⟩ := intermediate_value_univ m o (hG j)
      (show G i m ∈ Icc (G j m) (G j o) from ⟨h.1, h.2.le.trans_eq (ho 0 j)⟩)
    exact hne i j t hij ht
  have up : ∀ i j, i ≠ j → ¬ (G 0 o < G i m ∧ G 0 o < G j m) := fun i j hij h => by
    rcases le_total (G i m) (G j m) with h' | h'
    · exact key i j hij ⟨h.1, h'⟩
    · exact key j i hij.symm ⟨h.2, h'⟩
  have down : ∀ i j, i ≠ j → ¬ (G i m < G 0 o ∧ G j m < G 0 o) := fun i j hij h => by
    rcases le_total (G i m) (G j m) with h' | h'
    · exact key' j i hij.symm ⟨h', h.2⟩
    · exact key' i j hij ⟨h', h.1⟩
  rcases lt_or_gt_of_ne (hm 0) with h0 | h0 <;> rcases lt_or_gt_of_ne (hm 1) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hm 2) with h2 | h2
  · exact down 0 1 (by decide) ⟨h0, h1⟩
  · exact down 0 1 (by decide) ⟨h0, h1⟩
  · exact down 0 2 (by decide) ⟨h0, h2⟩
  · exact up 1 2 (by decide) ⟨h1, h2⟩
  · exact down 1 2 (by decide) ⟨h1, h2⟩
  · exact up 0 2 (by decide) ⟨h0, h2⟩
  · exact up 0 1 (by decide) ⟨h0, h1⟩
  · exact up 0 1 (by decide) ⟨h0, h1⟩

/-- The vertical segment `x = a`, `−1 ≤ y ≤ 1`. -/
def bar (a : ℝ) : Set (Fin 2 → ℝ) := {q | q 0 = a ∧ q 1 ∈ Icc (-1 : ℝ) 1}

/-- The filtration `{(a, −1), (a, 1)} ⊆ bar a = bar a = ⋯` of the plane. -/
def barSkeleton (a : ℝ) (j : ℕ) : Set (Fin 2 → ℝ) :=
  if j = 0 then {![a, -1], ![a, 1]} else bar a

theorem barSkeleton_zero (a : ℝ) : barSkeleton a 0 = {![a, -1], ![a, 1]} := if_pos rfl

theorem barSkeleton_succ (a : ℝ) (j : ℕ) : barSkeleton a (j + 1) = bar a :=
  if_neg j.succ_ne_zero

theorem barSkeleton_one (a : ℝ) : barSkeleton a 1 = bar a := barSkeleton_succ a 0

theorem mem_barSkeleton_zero {a : ℝ} {q : Fin 2 → ℝ} :
    q ∈ barSkeleton a 0 ↔ q 0 = a ∧ (q 1 = -1 ∨ q 1 = 1) := by
  rw [barSkeleton_zero]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro ⟨h0, h | h⟩
    · refine Or.inl (funext fun i => ?_)
      fin_cases i
      · exact h0
      · exact h
    · refine Or.inr (funext fun i => ?_)
      fin_cases i
      · exact h0
      · exact h

theorem barSkeleton_zero_subset (a : ℝ) : barSkeleton a 0 ⊆ bar a := fun q hq => by
  obtain ⟨h0, h | h⟩ := mem_barSkeleton_zero.1 hq
  · exact ⟨h0, by rw [h]; norm_num⟩
  · exact ⟨h0, by rw [h]; norm_num⟩

theorem isClosed_bar (a : ℝ) : IsClosed (bar a) :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_Icc.preimage (continuous_apply 1))

theorem isCompact_bar (a : ℝ) : IsCompact (bar a) := by
  refine (isCompact_closedBall (0 : Fin 2 → ℝ) (max |a| 1)).of_isClosed_subset (isClosed_bar a)
    fun q hq => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_of_le_right zero_le_one)]
  intro i
  fin_cases i
  · show ‖q 0‖ ≤ max |a| 1
    rw [hq.1]; exact le_max_left _ _
  · exact (abs_le.2 hq.2).trans (le_max_right _ _)

/-- At each of its two ends the segment is the open cone on one point. -/
theorem isModelAt_barSkeleton_end (a : ℝ) {x : Fin 2 → ℝ} (hx : x ∈ barSkeleton a 0) :
    (LocalModel.cone (Link.finDiscrete 1)).IsModelAt (barSkeleton a) x := by
  obtain ⟨hx0, hx1⟩ := mem_barSkeleton_zero.1 hx
  have h0 : ∀ q : Fin 2 → ℝ, |q 1 - x 1| < 1 → (q ∈ barSkeleton a 0 ↔ q = x) := fun q hq => by
    have hq' := abs_lt.1 hq
    constructor
    · intro hq0
      obtain ⟨h0, h1⟩ := mem_barSkeleton_zero.1 hq0
      funext i
      fin_cases i
      · exact h0.trans hx0.symm
      · show q 1 = x 1
        rcases h1 with h1 | h1 <;> rcases hx1 with h | h <;> linarith [hq'.1, hq'.2]
    · rintro rfl
      exact hx
  rcases hx1 with h | h
  · refine isModelAt_cone_one_of_vertical_end (σ := 1) (Or.inl rfl) h0 fun j q hq => ?_
    have hq' := abs_lt.1 hq
    rw [barSkeleton_succ, hx0]
    show (q 0 = a ∧ q 1 ∈ Icc (-1 : ℝ) 1) ↔ _
    refine and_congr_right fun _ => ⟨fun hI => ?_, fun hI => ⟨?_, ?_⟩⟩
    · linarith [hI.1]
    · linarith
    · linarith [hq'.2]
  · refine isModelAt_cone_one_of_vertical_end (σ := -1) (Or.inr rfl) h0 fun j q hq => ?_
    have hq' := abs_lt.1 hq
    rw [barSkeleton_succ, hx0]
    show (q 0 = a ∧ q 1 ∈ Icc (-1 : ℝ) 1) ↔ _
    refine and_congr_right fun _ => ⟨fun hI => ?_, fun hI => ⟨?_, ?_⟩⟩
    · linarith [hI.2]
    · linarith [hq'.1]
    · linarith

/-- In the plane, the chambering graph with the two vertices `(a, −1)` and
`(a, 1)` and one edge, the segment between them, for a graphic that does not meet the
segment. -/
def barChambering (a : ℝ) (Ψ : Graphic2D univ)
    (hΨ : Disjoint (bar a) ((⋃ c, Ψ.curve c) ∪ ↑Ψ.morse ∪ ↑Ψ.cusp)) :
    ChamberingGraph Ψ where
  skeleton := barSkeleton a
  monotone_skeleton := fun i j h => by
    rcases j with _ | j
    · rw [Nat.le_zero.1 h]
    · rw [barSkeleton_succ]
      rcases i with _ | i
      · exact barSkeleton_zero_subset a
      · rw [barSkeleton_succ]
  skeleton_succ := fun j => by rw [barSkeleton_succ, barSkeleton_one]
  subset := subset_univ _
  locallyConical := fun x hx => by
    by_cases hx0 : x ∈ barSkeleton a 0
    · exact ⟨_, by simp [chamberingGraphModels], isModelAt_barSkeleton_end a hx0⟩
    · have hb : x ∈ bar a := barSkeleton_one a ▸ hx.1
      have hI : x 1 ∈ Ioo (-1 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hb.2.1 fun h => hx0 (mem_barSkeleton_zero.2 ⟨hb.1, Or.inl h.symm⟩),
          lt_of_le_of_ne hb.2.2 fun h => hx0 (mem_barSkeleton_zero.2 ⟨hb.1, Or.inr h⟩)⟩
      refine ⟨LocalModel.euclidean 1, mem_insert _ _, LocalModel.isModelAt_euclidean_of_vertical
        isOpen_Ioo (orderIsoIooNegOneOne ℝ).symm.toHomeomorph hI (fun q hq hq0 => ?_)
        fun j q hq => ?_⟩
      · rcases (mem_barSkeleton_zero.1 hq0).2 with h | h
        · exact absurd h hq.1.ne'
        · exact absurd h hq.2.ne
      · rw [barSkeleton_succ, hb.1]
        exact ⟨fun h => h.1, fun h => ⟨h, Ioo_subset_Icc_self hq⟩⟩
  edge_isLocalGraph := fun p hp => by
    rw [barSkeleton_one] at hp
    have hI : p 1 ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hp.1.2.1 fun h => hp.2 (mem_barSkeleton_zero.2 ⟨hp.1.1, Or.inl h.symm⟩),
        lt_of_le_of_ne hp.1.2.2 fun h => hp.2 (mem_barSkeleton_zero.2 ⟨hp.1.1, Or.inr h⟩)⟩
    refine ⟨fun _ => a, contDiffAt_const, {q | q 1 ∈ Ioo (-1 : ℝ) 1},
      (isOpen_Ioo.preimage (continuous_apply 1)).mem_nhds hI, ?_⟩
    rw [barSkeleton_one, inter_univ]
    ext q
    constructor
    · rintro ⟨⟨hq, -⟩, hU⟩
      exact ⟨hq.1, hU⟩
    · rintro ⟨hq, hU⟩
      refine ⟨⟨⟨hq, Ioo_subset_Icc_self hU⟩, fun hq0 => ?_⟩, hU⟩
      have hU' : q 1 ∈ Ioo (-1 : ℝ) 1 := hU
      rcases (mem_barSkeleton_zero.1 hq0).2 with h | h
      · exact absurd h hU'.1.ne'
      · exact absurd h hU'.2.ne
  disjoint_vertex := hΨ.mono_left (barSkeleton_zero_subset a)
  disjoint_edge := by
    rw [barSkeleton_one]
    exact hΨ.mono_right (union_subset (subset_union_left.trans' subset_union_right)
      subset_union_right)
  disjoint_crossing := fun c _ _ => by
    rw [barSkeleton_one]
    exact hΨ.mono_right (inter_subset_left.trans
      ((subset_iUnion _ c).trans (subset_union_left.trans subset_union_left)))
  transverse := fun c p hp => by
    rw [barSkeleton_one] at hp
    exact (hΨ.le_bot ⟨hp.1.1, Or.inl (Or.inl (mem_iUnion.2 ⟨c, hp.2⟩))⟩).elim
  disjoint_vertex_frontier := by rw [frontier_univ]; exact disjoint_empty _
  transverse_frontier := fun p hp => by simp at hp
  trivalent := fun p hp => absurd hp (not_isModelAt_cone_three_of_vertical (a := a)
    (fun q hq => ((barSkeleton_one a ▸ hq : q ∈ bar a)).1) p)
  isCompact_skeleton := fun j => by
    unfold barSkeleton; split_ifs
    exacts [(Set.toFinite _).isCompact, isCompact_bar a]

/-- In the whole plane, a chambering graph with vertices: the two vertices
`(0, −1)` and `(0, 1)`, both univalent, and the segment between them as its one edge. -/
theorem exists_plane_skeleton_eq_bar :
    ∃ Γ : ChamberingGraph (emptyGraphic (univ : Set (Fin 2 → ℝ))),
      Γ.skeleton 0 = {![0, -1], ![0, 1]} ∧
        Γ.skeleton 1 = {q | q 0 = 0 ∧ q 1 ∈ Icc (-1 : ℝ) 1} ∧
          ∀ p ∈ Γ.skeleton 0, (LocalModel.cone (Link.finDiscrete 1)).IsModelAt Γ.skeleton p :=
  ⟨barChambering 0 (emptyGraphic univ) (by simp [emptyGraphic]), barSkeleton_zero 0,
    barSkeleton_one 0, fun _ hp => isModelAt_barSkeleton_end 0 hp⟩

end Bar

section Graph

/-- The open interval of centre `c` and radius `r` is homeomorphic to the line. -/
noncomputable def intervalHomeomorph (c r : ℝ) (hr : 0 < r) : Ioo (c - r) (c + r) ≃ₜ ℝ :=
  (show Ioo (c - r) (c + r) ≃ₜ Ioo (-1 : ℝ) 1 from
    { toFun := fun t => ⟨((t : ℝ) - c) / r, by
        have h1 := t.2.1
        have h2 := t.2.2
        constructor
        · rw [lt_div_iff₀ hr]; linarith
        · rw [div_lt_iff₀ hr]; linarith⟩
      invFun := fun u => ⟨c + r * (u : ℝ), by
        have h1 := u.2.1
        have h2 := u.2.2
        constructor <;> nlinarith⟩
      left_inv := fun t => Subtype.ext (by
        show c + r * (((t : ℝ) - c) / r) = (t : ℝ)
        field_simp
        ring)
      right_inv := fun u => Subtype.ext (by
        show (c + r * (u : ℝ) - c) / r = (u : ℝ)
        field_simp
        ring)
      continuous_toFun := Continuous.subtype_mk
        ((continuous_subtype_val.sub continuous_const).div_const r) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_const.add (continuous_const.mul continuous_subtype_val)) _ }).trans
    (orderIsoIooNegOneOne ℝ).symm.toHomeomorph

/-- A filtration of the plane is Euclidean of dimension one at `x` if, in an open set `W` and
over an open set `I` of heights about that of `x` that is homeomorphic to the line, its bottom
member is empty and its other members are the graph `x = f y` of a continuous function. -/
theorem isModelAt_euclidean_of_graph {s : ℕ → Set (Fin 2 → ℝ)} {x : Fin 2 → ℝ} {I : Set ℝ}
    {W : Set (Fin 2 → ℝ)} (hI : IsOpen I) (hW : IsOpen W) (φ : I ≃ₜ ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (hx : x 1 ∈ I) (hxf : x 0 = f (x 1))
    (hfW : ∀ t ∈ I, (![f t, t] : Fin 2 → ℝ) ∈ W)
    (h0 : ∀ q : Fin 2 → ℝ, q 1 ∈ I → q ∈ W → q ∉ s 0)
    (h1 : ∀ (j : ℕ) (q : Fin 2 → ℝ), q 1 ∈ I → q ∈ W → (q ∈ s (j + 1) ↔ q 0 = f (q 1))) :
    (LocalModel.euclidean.{0} 1).IsModelAt s x := by
  refine ⟨{q | q 1 ∈ I} ∩ W, (hI.preimage (continuous_apply 1)).inter hW, ?_⟩
  have hmem : ∀ t : I, (![f t, (t : ℝ)] : Fin 2 → ℝ) ∈ ({q : Fin 2 → ℝ | q 1 ∈ I} ∩ W) ∩ s 1 :=
    fun t => ⟨⟨t.2, hfW t t.2⟩, (h1 0 _ t.2 (hfW t t.2)).2 rfl⟩
  let e : ↥(({q : Fin 2 → ℝ | q 1 ∈ I} ∩ W) ∩ s 1) ≃ₜ (LocalModel.euclidean.{0} 1).Carrier :=
    { toFun := fun v => (fun _ => φ ⟨(v : Fin 2 → ℝ) 1, v.2.1.1⟩ - φ ⟨x 1, hx⟩, fun i => i.elim0)
      invFun := fun z => ⟨![f (φ.symm (z.1 (0 : Fin 1) + φ ⟨x 1, hx⟩)),
        (φ.symm (z.1 (0 : Fin 1) + φ ⟨x 1, hx⟩) : ℝ)], hmem _⟩
      left_inv := fun v => by
        have hv : (v : Fin 2 → ℝ) 0 = f ((v : Fin 2 → ℝ) 1) :=
          (h1 0 _ v.2.1.1 v.2.1.2).1 v.2.2
        apply Subtype.ext; funext i
        fin_cases i
        · simp [hv]
        · simp
      right_inv := fun z => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
        have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rw [hi]
        simp
      continuous_toFun := by
        refine Continuous.prodMk (continuous_pi fun _ => ?_) (continuous_pi fun i => i.elim0)
        exact (φ.continuous.comp (Continuous.subtype_mk
          ((continuous_apply 1).comp continuous_subtype_val) _)).sub continuous_const
      continuous_invFun := by
        have hφ : Continuous fun z : (LocalModel.euclidean.{0} 1).Carrier =>
            (φ.symm (z.1 (0 : Fin 1) + φ ⟨x 1, hx⟩) : ℝ) :=
          continuous_subtype_val.comp (φ.symm.continuous.comp
            (((continuous_apply (0 : Fin 1)).comp continuous_fst).add continuous_const))
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · exact hf.comp hφ
        · exact hφ }
  refine ⟨e, ?_, fun j v => ?_⟩
  · funext i
    fin_cases i
    · show f (φ.symm ((0 : Fin 1 → ℝ) 0 + φ ⟨x 1, hx⟩) : ℝ) = x 0
      simp [hxf]
    · show (φ.symm ((0 : Fin 1 → ℝ) 0 + φ ⟨x 1, hx⟩) : ℝ) = x 1
      simp
  · rw [LocalModel.mem_euclidean_skeleton_iff]
    rcases j with _ | j
    · simp [h0 _ v.2.1.1 v.2.1.2]
    · have hv : (v : Fin 2 → ℝ) ∈ s (j + 1) :=
        (h1 j _ v.2.1.1 v.2.1.2).2 ((h1 0 _ v.2.1.1 v.2.1.2).1 v.2.2)
      simp [hv]

end Graph

section Tripod

open OpenConeSanity PointedOpenCone

/-- The map from the open cone on three points to the plane that sends the cone point to the
origin and the point of the `i`-th arc at the parameter `t` to the point of height `σ i * t` on
the line `x = a i * y`. -/
def legMap (a σ : Fin 3 → ℝ) : PointedOpenCone (Fin 3) → Fin 2 → ℝ :=
  Quotient.lift (Sum.elim (fun _ => 0) fun p : Fin 3 × Ico (0 : ℝ) 1 =>
      ![a p.1 * (σ p.1 * (p.2 : ℝ)), σ p.1 * (p.2 : ℝ)]) (by
    rintro x y (rfl | ⟨h1, h2⟩)
    · rfl
    · rcases x with ⟨⟩ | ⟨i, t⟩ <;> rcases y with ⟨⟩ | ⟨j, u⟩
      · rfl
      · have hu : (u : ℝ) = 0 := h2
        funext k
        fin_cases k <;> simp [hu]
      · have ht : (t : ℝ) = 0 := h1
        funext k
        fin_cases k <;> simp [ht]
      · have ht : (t : ℝ) = 0 := h1
        have hu : (u : ℝ) = 0 := h2
        funext k
        fin_cases k <;> simp [ht, hu])

theorem legMap_point (a σ : Fin 3 → ℝ) (i : Fin 3) (t : Ico (0 : ℝ) 1) :
    legMap a σ (point i t) = ![a i * (σ i * (t : ℝ)), σ i * (t : ℝ)] :=
  rfl

theorem legMap_apex (a σ : Fin 3 → ℝ) : legMap a σ apex = 0 :=
  rfl

theorem continuous_legMap (a σ : Fin 3 → ℝ) : Continuous (legMap a σ) := by
  refine (Continuous.sumElim continuous_const (continuous_pi fun k => ?_)).quotient_lift _
  have ha : Continuous fun p : Fin 3 × Ico (0 : ℝ) 1 => a p.1 :=
    (continuous_of_discreteTopology (f := a)).comp continuous_fst
  have hσ : Continuous fun p : Fin 3 × Ico (0 : ℝ) 1 => σ p.1 :=
    (continuous_of_discreteTopology (f := σ)).comp continuous_fst
  have ht : Continuous fun p : Fin 3 × Ico (0 : ℝ) 1 => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  fin_cases k
  · exact ha.mul (hσ.mul ht)
  · exact hσ.mul ht

/-- A filtration of the plane is the open cone on three points at the origin if, over the
heights of absolute value less than `1`, its bottom member is the origin alone and its other
members are the union of three legs out of the origin: the leg `i` is the part of the line
`x = a i * y` on which `σ i * y ≥ 0`, so that it leaves the origin upwards for `σ i = 1` and
downwards for `σ i = -1`, and two legs on the same side have different slopes. -/
theorem isModelAt_cone_three_of_legs {s : ℕ → Set (Fin 2 → ℝ)} {a σ : Fin 3 → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hne : ∀ i j, i ≠ j → σ i = σ j → a i ≠ a j)
    (h0 : ∀ q : Fin 2 → ℝ, |q 1| < 1 → (q ∈ s 0 ↔ q = 0))
    (h1 : ∀ (j : ℕ) (q : Fin 2 → ℝ), |q 1| < 1 →
      (q ∈ s (j + 1) ↔ ∃ i, q 0 = a i * q 1 ∧ 0 ≤ σ i * q 1)) :
    (LocalModel.cone (Link.finDiscrete 3)).IsModelAt s 0 := by
  classical
  have hV : IsOpen {q : Fin 2 → ℝ | |q 1| < 1} := isOpen_lt (by fun_prop) continuous_const
  have hσσ : ∀ i, σ i * σ i = 1 := fun i => by rcases hσ i with h | h <;> rw [h] <;> norm_num
  have habs : ∀ i (y : ℝ), 0 ≤ σ i * y → σ i * |y| = y := fun i y hy => by
    rcases hσ i with h | h <;> rw [h] at hy ⊢
    · rw [one_mul] at hy ⊢; exact abs_of_nonneg hy
    · have hy' : y ≤ 0 := by linarith
      rw [abs_of_nonpos hy']; ring
  have hleg : ∀ v : ↥({q : Fin 2 → ℝ | |q 1| < 1} ∩ s 1),
      ∃ i, (v : Fin 2 → ℝ) 0 = a i * (v : Fin 2 → ℝ) 1 ∧ 0 ≤ σ i * (v : Fin 2 → ℝ) 1 :=
    fun v => (h1 0 _ v.2.1).1 v.2.2
  let τ : ↥({q : Fin 2 → ℝ | |q 1| < 1} ∩ s 1) → Ico (0 : ℝ) 1 :=
    fun v => ⟨|(v : Fin 2 → ℝ) 1|, abs_nonneg _, v.2.1⟩
  have hτ : Continuous τ :=
    Continuous.subtype_mk (continuous_abs.comp ((continuous_apply 1).comp continuous_subtype_val)) _
  let leg : ↥({q : Fin 2 → ℝ | |q 1| < 1} ∩ s 1) → Fin 3 := fun v => Classical.choose (hleg v)
  have hlegspec : ∀ v : ↥({q : Fin 2 → ℝ | |q 1| < 1} ∩ s 1),
      (v : Fin 2 → ℝ) 0 = a (leg v) * (v : Fin 2 → ℝ) 1 ∧ 0 ≤ σ (leg v) * (v : Fin 2 → ℝ) 1 :=
    fun v => Classical.choose_spec (hleg v)
  have hpoint : ∀ (v : ↥({q : Fin 2 → ℝ | |q 1| < 1} ∩ s 1)) (i : Fin 3),
      (v : Fin 2 → ℝ) 0 = a i * (v : Fin 2 → ℝ) 1 → 0 ≤ σ i * (v : Fin 2 → ℝ) 1 →
        point (leg v) (τ v) = point i (τ v) := fun v i hi hi' => by
    rw [point_eq_point_iff]
    by_cases hv : (v : Fin 2 → ℝ) 1 = 0
    · exact Or.inr ⟨abs_eq_zero.2 hv, abs_eq_zero.2 hv⟩
    · refine Or.inl ⟨?_, rfl⟩
      by_contra hij
      obtain ⟨hl, hl'⟩ := hlegspec v
      have hσeq : σ (leg v) = σ i := by
        rcases hσ (leg v) with h | h <;> rcases hσ i with h' | h' <;> rw [h, h'] <;>
          rw [h] at hl' <;> rw [h'] at hi' <;> exact absurd (by linarith) hv
      have hmul : (a (leg v) - a i) * (v : Fin 2 → ℝ) 1 = 0 := by linarith
      rcases mul_eq_zero.1 hmul with h | h
      · exact hne _ _ hij hσeq (by linarith)
      · exact hv h
  have hmem : ∀ c : PointedOpenCone (Fin 3), legMap a σ c ∈ {q : Fin 2 → ℝ | |q 1| < 1} ∩ s 1 :=
    fun c => by
    rcases eq_apex_or_exists_point c with rfl | ⟨i, t, -, rfl⟩
    · rw [legMap_apex]
      have hz : |(0 : Fin 2 → ℝ) 1| < 1 := by simp
      exact ⟨hz, (h1 0 _ hz).2 ⟨0, by simp, by simp⟩⟩
    · rw [legMap_point]
      have hq1 : (![a i * (σ i * (t : ℝ)), σ i * (t : ℝ)] : Fin 2 → ℝ) 1 = σ i * (t : ℝ) := rfl
      have hq : |(![a i * (σ i * (t : ℝ)), σ i * (t : ℝ)] : Fin 2 → ℝ) 1| < 1 := by
        rw [hq1]
        rcases hσ i with h | h <;> rw [h] <;> simp [abs_of_nonneg t.2.1, t.2.2]
      refine ⟨hq, (h1 0 _ hq).2 ⟨i, rfl, ?_⟩⟩
      rw [hq1, ← mul_assoc, hσσ, one_mul]
      exact t.2.1
  let e : ↥({q : Fin 2 → ℝ | |q 1| < 1} ∩ s 1) ≃ₜ
      (LocalModel.cone (Link.finDiscrete 3)).Carrier :=
    { toFun := fun v => (0, fun _ => point (leg v) (τ v))
      invFun := fun z => ⟨legMap a σ (z.2 (0 : Fin 1)), hmem _⟩
      left_inv := fun v => by
        obtain ⟨hl, hl'⟩ := hlegspec v
        apply Subtype.ext
        show legMap a σ (point (leg v) (τ v)) = (v : Fin 2 → ℝ)
        rw [legMap_point]
        have h1' : σ (leg v) * |(v : Fin 2 → ℝ) 1| = (v : Fin 2 → ℝ) 1 := habs _ _ hl'
        funext k
        fin_cases k
        · show a (leg v) * (σ (leg v) * |(v : Fin 2 → ℝ) 1|) = (v : Fin 2 → ℝ) 0
          rw [h1', hl]
        · exact h1'
      right_inv := fun z => by
        refine Prod.ext (funext fun i => i.elim0) (funext fun i => ?_)
        have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        subst hi
        have key : ∀ c : PointedOpenCone (Fin 3),
            point (leg ⟨legMap a σ c, hmem c⟩) (τ ⟨legMap a σ c, hmem c⟩) = c := fun c => by
          rcases eq_apex_or_exists_point c with rfl | ⟨i, t, -, rfl⟩
          · exact (point_eq_apex_iff _ _).2 (abs_eq_zero.2 rfl)
          · have hτt : τ ⟨legMap a σ (point i t), hmem _⟩ = t := by
              apply Subtype.ext
              show |σ i * (t : ℝ)| = (t : ℝ)
              rcases hσ i with h | h <;> rw [h] <;> simp [abs_of_nonneg t.2.1]
            exact (hpoint ⟨legMap a σ (point i t), hmem _⟩ i rfl (by
              show 0 ≤ σ i * (σ i * (t : ℝ))
              rw [← mul_assoc, hσσ, one_mul]
              exact t.2.1)).trans (congrArg (point i) hτt)
        exact key (z.2 (0 : Fin 1))
      continuous_toFun := by
        refine Continuous.prodMk continuous_const (continuous_pi fun _ => ?_)
        refine (locallyFinite_of_finite fun i : Fin 3 =>
          {v : ↥({q : Fin 2 → ℝ | |q 1| < 1} ∩ s 1) | (v : Fin 2 → ℝ) 0 = a i * (v : Fin 2 → ℝ) 1 ∧
            0 ≤ σ i * (v : Fin 2 → ℝ) 1}).continuous ?_ (fun i => ?_) fun i => ?_
        · exact eq_univ_of_forall fun v => mem_iUnion.2 (hleg v)
        · exact (isClosed_eq ((continuous_apply 0).comp continuous_subtype_val)
            (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))).inter
              (isClosed_le continuous_const
                (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))
        · exact (((continuous_point i).comp hτ).continuousOn).congr
            fun v hv => hpoint v i hv.1 hv.2
      continuous_invFun :=
        Continuous.subtype_mk ((continuous_legMap a σ).comp
          ((continuous_apply (ι := Fin (LocalModel.cone (Link.finDiscrete 3)).m) (0 : Fin 1)).comp
            continuous_snd)) _ }
  refine ⟨_, hV, e, rfl, fun j v => ?_⟩
  rw [mem_cone_skeleton_iff]
  rcases j with _ | j
  · rw [h0 _ v.2.1, OpenConeSanity.skeleton_zero]
    show (v : Fin 2 → ℝ) = 0 ↔ point (leg v) (τ v) = apex
    rw [point_eq_apex_iff]
    show (v : Fin 2 → ℝ) = 0 ↔ |(v : Fin 2 → ℝ) 1| = 0
    rw [abs_eq_zero]
    constructor
    · intro h; rw [h]; rfl
    · intro h
      funext k
      fin_cases k
      · show (v : Fin 2 → ℝ) 0 = 0
        rw [(hlegspec v).1, h, mul_zero]
      · exact h
  · have hv : (v : Fin 2 → ℝ) ∈ s (j + 1) := (h1 j _ v.2.1).2 ((h1 0 _ v.2.1).1 v.2.2)
    refine iff_of_true hv ?_
    exact (point_mem_skeleton_succ_iff (X := Fin 3) (fun _ => univ) j (leg v) _).2
      (Or.inr (mem_univ _))

/-- The tripod: the three segments out of the origin to the points `(0, −1)`, `(−1, 1)` and
`(1, 1)`.  One leg goes down along `x = 0` and two go up, along `x = −y` and along `x = y`. -/
def tripod : Set (Fin 2 → ℝ) :=
  {q | q 1 ∈ Icc (-1 : ℝ) 1 ∧
    ((q 0 = 0 ∧ q 1 ≤ 0) ∨ (q 0 = -q 1 ∧ 0 ≤ q 1) ∨ (q 0 = q 1 ∧ 0 ≤ q 1))}

/-- The filtration `{0} ⊆ tripod = tripod = ⋯` of the plane. -/
def tripodSkeleton (j : ℕ) : Set (Fin 2 → ℝ) := if j = 0 then {0} else tripod

theorem tripodSkeleton_zero : tripodSkeleton 0 = {0} := if_pos rfl

theorem tripodSkeleton_succ (j : ℕ) : tripodSkeleton (j + 1) = tripod := if_neg j.succ_ne_zero

theorem tripodSkeleton_one : tripodSkeleton 1 = tripod := tripodSkeleton_succ 0

theorem zero_mem_tripod : (0 : Fin 2 → ℝ) ∈ tripod :=
  ⟨⟨by simp, by simp⟩, Or.inl ⟨rfl, le_rfl⟩⟩

theorem isClosed_tripod : IsClosed tripod := by
  have h0 : Continuous fun q : Fin 2 → ℝ => q 0 := continuous_apply 0
  have h1 : Continuous fun q : Fin 2 → ℝ => q 1 := continuous_apply 1
  exact (isClosed_Icc.preimage h1).inter
    (((isClosed_eq h0 continuous_const).inter (isClosed_le h1 continuous_const)).union
      (((isClosed_eq h0 h1.neg).inter (isClosed_le continuous_const h1)).union
        ((isClosed_eq h0 h1).inter (isClosed_le continuous_const h1))))

theorem isCompact_tripod : IsCompact tripod := by
  refine (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset isClosed_tripod fun q hq => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  obtain ⟨hI, h⟩ := hq
  have h1 : |q 1| ≤ 1 := abs_le.2 hI
  intro i
  fin_cases i
  · show ‖q 0‖ ≤ 1
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; simp
    · rw [h, norm_neg]; exact h1
    · rw [h]; exact h1
  · exact h1

/-- The tripod is a union of segments out of the origin. -/
theorem smul_mem_tripod {q : Fin 2 → ℝ} (hq : q ∈ tripod) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c • q ∈ tripod := by
  obtain ⟨hI, h⟩ := hq
  have h1 : (c • q) 1 = c * q 1 := rfl
  have h0 : (c • q) 0 = c * q 0 := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [h1]; nlinarith [mul_nonneg hc0 (show (0 : ℝ) ≤ q 1 + 1 by linarith [hI.1])]
  · rw [h1]; nlinarith [mul_nonneg hc0 (show (0 : ℝ) ≤ 1 - q 1 by linarith [hI.2])]
  · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨by rw [h0, ha, mul_zero], by
        rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos hc0 hb⟩
    · exact Or.inr (Or.inl ⟨by rw [h0, h1, ha]; ring, by rw [h1]; exact mul_nonneg hc0 hb⟩)
    · exact Or.inr (Or.inr ⟨by rw [h0, h1, ha], by rw [h1]; exact mul_nonneg hc0 hb⟩)

/-- The only point of the tripod at the height `0` is the origin. -/
theorem eq_zero_of_mem_tripod {q : Fin 2 → ℝ} (hq : q ∈ tripod) (h : q 1 = 0) : q = 0 := by
  funext i
  fin_cases i
  · show q 0 = 0
    rcases hq.2 with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
    · exact h0
    · rw [h0, h, neg_zero]
    · rw [h0, h]
  · exact h

/-- Over the heights of absolute value at most `1`, the tripod is the union of its three legs:
the leg `i` lies on the line `x = a i * y`, on the side `σ i * y ≥ 0`, for the slopes
`a = (0, −1, 1)` and the sides `σ = (−1, 1, 1)`. -/
theorem mem_tripod_iff_exists {q : Fin 2 → ℝ} (hq : q 1 ∈ Icc (-1 : ℝ) 1) :
    q ∈ tripod ↔ ∃ i : Fin 3, q 0 = (![0, -1, 1] : Fin 3 → ℝ) i * q 1 ∧
      0 ≤ (![-1, 1, 1] : Fin 3 → ℝ) i * q 1 := by
  constructor
  · rintro ⟨-, ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
    · exact ⟨0, by simp [h0], by simp; linarith⟩
    · exact ⟨1, by simp [h0], by simp; linarith⟩
    · exact ⟨2, by simp [h0], by simp; linarith⟩
  · rintro ⟨i, h0, h1⟩
    refine ⟨hq, ?_⟩
    fin_cases i
    · exact Or.inl ⟨by simpa using h0, by simp at h1; linarith⟩
    · exact Or.inr (Or.inl ⟨by simpa using h0, by simpa using h1⟩)
    · exact Or.inr (Or.inr ⟨by simpa using h0, by simpa using h1⟩)

/-- At the origin the tripod is the open cone on three points. -/
theorem isModelAt_tripodSkeleton_zero :
    (LocalModel.cone (Link.finDiscrete 3)).IsModelAt tripodSkeleton 0 := by
  refine isModelAt_cone_three_of_legs (a := ![0, -1, 1]) (σ := ![-1, 1, 1]) (fun i => ?_)
    (fun i j hij hσ => ?_) (fun q _ => ?_) fun j q hq => ?_
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp at hij hσ ⊢ <;> norm_num at hσ ⊢
  · rw [tripodSkeleton_zero]; rfl
  · rw [tripodSkeleton_succ, mem_tripod_iff_exists (abs_le.1 hq.le)]

/-- Away from the origin and from its three ends, the tripod is a 1-manifold, in the stratified
sense. -/
theorem isModelAt_tripodSkeleton_of_ne {x : Fin 2 → ℝ} (hx : x ∈ tripod)
    (hI : x 1 ∈ Ioo (-1 : ℝ) 1) (h0 : x ≠ 0) :
    (LocalModel.euclidean.{0} 1).IsModelAt tripodSkeleton x := by
  have hx1 : x 1 ≠ 0 := fun h => h0 (eq_zero_of_mem_tripod hx h)
  have hnot : ∀ q : Fin 2 → ℝ, q 1 ≠ 0 → q ∉ tripodSkeleton 0 := fun q hq hq0 => by
    rw [tripodSkeleton_zero] at hq0
    exact hq (by rw [show q = 0 from hq0]; rfl)
  obtain ⟨-, ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hx
  · have hneg : x 1 < 0 := lt_of_le_of_ne hb hx1
    refine isModelAt_euclidean_of_graph (I := Ioo (-1 / 2 - 1 / 2) (-1 / 2 + 1 / 2)) (W := univ)
      isOpen_Ioo isOpen_univ (intervalHomeomorph (-1 / 2) (1 / 2) (by norm_num))
      (f := fun _ => 0) continuous_const ⟨by linarith [hI.1], by linarith⟩ ha
      (fun _ _ => mem_univ _) (fun q hq _ => hnot q (by linarith [hq.2])) fun j q hq _ => ?_
    rw [tripodSkeleton_succ]
    constructor
    · rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h
      · linarith [hq.2]
      · linarith [hq.2]
    · intro h
      exact ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, Or.inl ⟨h, by linarith [hq.2]⟩⟩
  · have hpos : 0 < x 1 := lt_of_le_of_ne hb (Ne.symm hx1)
    refine isModelAt_euclidean_of_graph (I := Ioo (1 / 2 - 1 / 2) (1 / 2 + 1 / 2))
      (W := {q | q 0 < 0}) isOpen_Ioo (isOpen_lt (continuous_apply 0) continuous_const)
      (intervalHomeomorph (1 / 2) (1 / 2) (by norm_num))
      (f := fun t => -t) continuous_neg ⟨by linarith, by linarith [hI.2]⟩ ha
      (fun t ht => ?_) (fun q hq _ => hnot q (by linarith [hq.1])) fun j q hq hW => ?_
    · show -t < 0
      linarith [ht.1]
    · have hW' : q 0 < 0 := hW
      rw [tripodSkeleton_succ]
      constructor
      · rintro ⟨-, ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, h'⟩⟩
        · linarith [hq.1]
        · exact h
        · linarith
      · intro h
        exact ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, Or.inr (Or.inl ⟨h, by linarith [hq.1]⟩)⟩
  · have hpos : 0 < x 1 := lt_of_le_of_ne hb (Ne.symm hx1)
    refine isModelAt_euclidean_of_graph (I := Ioo (1 / 2 - 1 / 2) (1 / 2 + 1 / 2))
      (W := {q | 0 < q 0}) isOpen_Ioo (isOpen_lt continuous_const (continuous_apply 0))
      (intervalHomeomorph (1 / 2) (1 / 2) (by norm_num))
      (f := fun t => t) continuous_id ⟨by linarith, by linarith [hI.2]⟩ ha
      (fun t ht => ?_) (fun q hq _ => hnot q (by linarith [hq.1])) fun j q hq hW => ?_
    · show 0 < t
      linarith [ht.1]
    · have hW' : 0 < q 0 := hW
      rw [tripodSkeleton_succ]
      constructor
      · rintro ⟨-, ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, -⟩⟩
        · linarith
        · linarith
        · exact h
      · intro h
        exact ⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, Or.inr (Or.inr ⟨h, by linarith [hq.1]⟩)⟩

/-- Inside the strip `−1 < y < 1` the tripod is locally conical: the open cone on three points
at the origin and a line elsewhere. -/
theorem isLocallyConicalOn_tripodSkeleton :
    IsLocallyConicalOn chamberingGraphModels tripodSkeleton (interior band) := by
  intro x hx
  rw [tripodSkeleton_one, interior_band] at hx
  by_cases h0 : x = 0
  · exact ⟨_, by simp [chamberingGraphModels], h0 ▸ isModelAt_tripodSkeleton_zero⟩
  · exact ⟨LocalModel.euclidean 1, mem_insert _ _, isModelAt_tripodSkeleton_of_ne hx.1 hx.2 h0⟩

/-- Each leg of the tripod without the origin is a graph over the height. -/
theorem tripod_edge_isLocalGraph (p : Fin 2 → ℝ) (hp : p ∈ tripodSkeleton 1 \ tripodSkeleton 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (p 1) ∧ ∃ U ∈ 𝓝 p,
      (tripodSkeleton 1 \ tripodSkeleton 0) ∩ U = {q | q 0 = g (q 1)} ∩ U ∩ band := by
  rw [tripodSkeleton_one, tripodSkeleton_zero] at hp ⊢
  obtain ⟨hpt, hp0⟩ := hp
  have hp1 : p 1 ≠ 0 := fun h => hp0 (eq_zero_of_mem_tripod hpt h)
  have hne : ∀ q : Fin 2 → ℝ, q 1 ≠ 0 → q ∉ ({0} : Set (Fin 2 → ℝ)) := fun q hq hq0 =>
    hq (by rw [show q = 0 from hq0]; rfl)
  obtain ⟨-, ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hpt
  · have hneg : p 1 < 0 := lt_of_le_of_ne hb hp1
    refine ⟨fun _ => 0, contDiffAt_const, {q | q 1 < 0},
      (isOpen_lt (continuous_apply 1) continuous_const).mem_nhds hneg, ?_⟩
    ext q
    constructor
    · rintro ⟨⟨⟨hqI, hq⟩, -⟩, hU⟩
      have hU' : q 1 < 0 := hU
      refine ⟨⟨?_, hU⟩, hqI⟩
      rcases hq with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact h
      · linarith
      · linarith
    · rintro ⟨⟨hq, hU⟩, hqI⟩
      have hU' : q 1 < 0 := hU
      exact ⟨⟨⟨hqI, Or.inl ⟨hq, hU'.le⟩⟩, hne q hU'.ne⟩, hU⟩
  · have hpos : 0 < p 1 := lt_of_le_of_ne hb (Ne.symm hp1)
    refine ⟨fun t => -t, contDiff_neg.contDiffAt, {q | q 0 < 0},
      (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds (by show p 0 < 0; linarith), ?_⟩
    ext q
    constructor
    · rintro ⟨⟨⟨hqI, hq⟩, -⟩, hU⟩
      have hU' : q 0 < 0 := hU
      refine ⟨⟨?_, hU⟩, hqI⟩
      rcases hq with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, h'⟩
      · linarith
      · exact h
      · linarith
    · rintro ⟨⟨hq, hU⟩, hqI⟩
      have hU' : q 0 < 0 := hU
      have hq' : q 0 = -q 1 := hq
      exact ⟨⟨⟨hqI, Or.inr (Or.inl ⟨hq', by linarith⟩)⟩, hne q (by linarith)⟩, hU⟩
  · have hpos : 0 < p 1 := lt_of_le_of_ne hb (Ne.symm hp1)
    refine ⟨fun t => t, contDiff_id.contDiffAt, {q | 0 < q 0},
      (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by show 0 < p 0; linarith), ?_⟩
    ext q
    constructor
    · rintro ⟨⟨⟨hqI, hq⟩, -⟩, hU⟩
      have hU' : 0 < q 0 := hU
      refine ⟨⟨?_, hU⟩, hqI⟩
      rcases hq with ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, -⟩
      · linarith
      · linarith
      · exact h
    · rintro ⟨⟨hq, hU⟩, hqI⟩
      have hU' : 0 < q 0 := hU
      have hq' : q 0 = q 1 := hq
      exact ⟨⟨⟨hqI, Or.inr (Or.inr ⟨hq', by linarith⟩)⟩, hne q (by linarith)⟩, hU⟩

theorem convex_bar (a : ℝ) : Convex ℝ (bar a) := by
  intro x hx y hy c d hc hd hcd
  refine ⟨?_, (convex_Icc (-1 : ℝ) 1) hx.2 hy.2 hc hd hcd⟩
  show c * x 0 + d * y 0 = a
  rw [hx.1, hy.1, ← add_mul, hcd, one_mul]

/-- The graphic in the strip `−1 ≤ y ≤ 1` with one fold curve, the segment `x = a` from the
lower to the upper side of the band, and no points. -/
def barGraphic (a : ℝ) : Graphic2D band where
  Curve := Unit
  curve := fun _ => bar a
  foldIndex := fun _ => 1
  morse := ∅
  morseIndex := fun p => (Finset.notMem_empty _ p.2).elim
  cusp := ∅
  cuspIndex := fun p => (Finset.notMem_empty _ p.2).elim
  subset := by
    simp only [iUnion_const, Finset.coe_empty, union_empty]
    exact fun q hq => hq.2
  isPreconnected := fun _ => (convex_bar a).isPreconnected
  isLocalGraph := fun _ p _ => ⟨fun _ => a, contDiffAt_const, univ, Filter.univ_mem, by
    ext q; simp [bar, band]⟩
  closure_subset := fun _ => by
    rw [(isClosed_bar a).closure_eq]
    exact fun q hq => Or.inl (Or.inl hq.1)
  disjoint := fun _ => by simp
  disjoint_morse_cusp := by simp
  transverse := fun c c' h => (h (Subsingleton.elim c c')).elim
  no_triple := fun c p _ => by
    have := c.injective (Subsingleton.elim (c 0) (c 1))
    exact absurd this (by decide)
  morse_model := fun p => (Finset.notMem_empty _ p.2).elim
  cusp_model := fun p => (Finset.notMem_empty _ p.2).elim

/-- The chambering graph, in the strip `−1 ≤ y ≤ 1`, of the graphic whose one
fold curve is the segment `x = 1 / 2`: the tripod, with the origin as its one vertex and its
three legs as edges, which end on the sides of the strip.  The vertex is trivalent, one edge
leaves it downwards and two leave it upwards, and the edge along `x = y` crosses the fold curve
at the point `(1 / 2, 1 / 2)`. -/
def tripodChambering : ChamberingGraph (barGraphic (1 / 2)) where
  skeleton := tripodSkeleton
  monotone_skeleton := fun i j h => by
    rcases j with _ | j
    · rw [Nat.le_zero.1 h]
    · rw [tripodSkeleton_succ]
      rcases i with _ | i
      · rw [tripodSkeleton_zero]; exact singleton_subset_iff.2 zero_mem_tripod
      · rw [tripodSkeleton_succ]
  skeleton_succ := fun j => by rw [tripodSkeleton_succ, tripodSkeleton_one]
  subset := fun q hq => by rw [tripodSkeleton_one] at hq; exact hq.1
  locallyConical := isLocallyConicalOn_tripodSkeleton
  edge_isLocalGraph := tripod_edge_isLocalGraph
  disjoint_vertex := by
    rw [tripodSkeleton_zero, disjoint_singleton_left]
    rintro ((h | h) | h)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h
      have h0 : (0 : Fin 2 → ℝ) 0 = 1 / 2 := hc.1
      norm_num at h0
    · exact absurd h (by simp [barGraphic])
    · exact absurd h (by simp [barGraphic])
  disjoint_edge := by simp [barGraphic]
  disjoint_crossing := fun c c' h => (h (Subsingleton.elim (α := Unit) c c')).elim
  transverse := fun c p hp hEq => by
    rw [tripodSkeleton_one, tripodSkeleton_zero] at hp hEq
    obtain ⟨⟨⟨hpI, hleg⟩, -⟩, hpc⟩ := hp
    have hx : p 0 = 1 / 2 := hpc.1
    have hR : p 1 = 1 / 2 := by
      rcases hleg with ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, -⟩ <;> linarith
    have hseg : segment ℝ p (p + (![1 / 4, 1 / 4] : Fin 2 → ℝ)) ⊆ tripod \ {0} := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      have hz0 : (a • p + b • (p + (![1 / 4, 1 / 4] : Fin 2 → ℝ))) 0 = 1 / 2 + b / 4 := by
        show a * p 0 + b * (p 0 + 1 / 4) = 1 / 2 + b / 4
        rw [hx]; nlinarith
      have hz1 : (a • p + b • (p + (![1 / 4, 1 / 4] : Fin 2 → ℝ))) 1 = 1 / 2 + b / 4 := by
        show a * p 1 + b * (p 1 + 1 / 4) = 1 / 2 + b / 4
        rw [hR]; nlinarith
      refine ⟨⟨⟨by rw [hz1]; linarith, by rw [hz1]; linarith⟩,
        Or.inr (Or.inr ⟨by rw [hz0, hz1], by rw [hz1]; linarith⟩)⟩, fun h => ?_⟩
      have h1 : (a • p + b • (p + (![1 / 4, 1 / 4] : Fin 2 → ℝ))) 1 = 0 := by
        rw [show a • p + b • (p + (![1 / 4, 1 / 4] : Fin 2 → ℝ)) = (0 : Fin 2 → ℝ) from h]; rfl
      rw [hz1] at h1
      linarith
    have hw := mem_tangentConeAt_of_segment_subset hseg
    rw [hEq] at hw
    have hker := tangentConeAt_subset_ker
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) (s := bar (1 / 2)) (z := p)
      (eventually_nhdsWithin_of_forall fun y hy => by
        show y 0 = p 0
        rw [hy.1, hx]) hw
    have h0 : p 0 + 1 / 4 - p 0 = 0 := hker
    norm_num at h0
  disjoint_vertex_frontier := by
    rw [tripodSkeleton_zero, disjoint_singleton_left, frontier_band]
    rintro (h | h)
    · have h' : (0 : ℝ) = -1 := h
      norm_num at h'
    · have h' : (0 : ℝ) = 1 := h
      norm_num at h'
  transverse_frontier := fun p hp hsub => by
    rw [tripodSkeleton_one, tripodSkeleton_zero, frontier_band] at hp hsub
    obtain ⟨⟨hpt, -⟩, hp1⟩ := hp
    have hev : ∀ᶠ y in 𝓝[{q : Fin 2 → ℝ | q 1 = -1 ∨ q 1 = 1}] p,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y =
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p := by
      have hU : {y : Fin 2 → ℝ | |y 1 - p 1| < 1} ∈ 𝓝 p :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
      refine eventually_nhdsWithin_iff.2 (Filter.mem_of_superset hU fun y hy hyT => ?_)
      have hy1 : |y 1 - p 1| < 1 := hy
      show y 1 = p 1
      rcases hyT with h | h <;> rcases hp1 with h' | h' <;> rw [h, h'] at hy1 ⊢ <;>
        norm_num at hy1
    have hseg : segment ℝ p ((1 / 2 : ℝ) • p) ⊆ tripod \ {0} := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      have hz : a • p + b • ((1 / 2 : ℝ) • p) = (a + b / 2) • p := by
        rw [smul_smul, ← add_smul]; congr 1; ring
      rw [hz]
      refine ⟨smul_mem_tripod hpt (by linarith) (by linarith), fun h => ?_⟩
      have h1 : (a + b / 2) * p 1 = 0 := by
        show ((a + b / 2) • p) 1 = 0
        rw [show (a + b / 2) • p = (0 : Fin 2 → ℝ) from h]; rfl
      rcases hp1 with h' | h' <;> rw [h'] at h1 <;> linarith
    have hmem := (hsub.trans (tangentConeAt_subset_ker _ hev))
      (mem_tangentConeAt_of_segment_subset hseg)
    have hmem' : ((1 / 2 : ℝ) • p - p) 1 = 0 := hmem
    have hmem'' : (1 / 2 : ℝ) * p 1 - p 1 = 0 := hmem'
    rcases hp1 with h | h <;> rw [h] at hmem'' <;> norm_num at hmem''
  trivalent := fun p hp => by
    have h0 := LocalModel.mem_skeleton_zero_of_isModelAt_cone hp
    rw [tripodSkeleton_zero] at h0
    obtain rfl : p = 0 := h0
    rw [tripodSkeleton_one]
    constructor
    · refine frequently_nhdsWithin_iff.2 (mem_closure_iff_frequently.1 ?_)
      have h := map_mem_closure (f := fun t : ℝ => t • (![1, 1] : Fin 2 → ℝ)) (s := Ioo (0 : ℝ) 1)
        (t := {q : Fin 2 → ℝ | (0 : Fin 2 → ℝ) 1 < q 1 ∧ q ∈ tripod}) (by fun_prop)
        (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨le_rfl, zero_le_one⟩)
        fun t ht => by
          have h1 : (t • (![1, 1] : Fin 2 → ℝ)) 1 = t := by simp
          have h0 : (t • (![1, 1] : Fin 2 → ℝ)) 0 = t := by simp
          have hmem : t • (![1, 1] : Fin 2 → ℝ) ∈ tripod :=
            ⟨by rw [h1]; constructor <;> linarith [ht.1, ht.2],
              Or.inr (Or.inr ⟨by rw [h0, h1], by rw [h1]; exact ht.1.le⟩)⟩
          exact ⟨by show (0 : ℝ) < (t • (![1, 1] : Fin 2 → ℝ)) 1; rw [h1]; exact ht.1, hmem⟩
      rw [zero_smul] at h
      exact h
    · refine frequently_nhdsWithin_iff.2 (mem_closure_iff_frequently.1 ?_)
      have h := map_mem_closure (f := fun t : ℝ => t • (![0, -1] : Fin 2 → ℝ)) (s := Ioo (0 : ℝ) 1)
        (t := {q : Fin 2 → ℝ | q 1 < (0 : Fin 2 → ℝ) 1 ∧ q ∈ tripod}) (by fun_prop)
        (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ⟨le_rfl, zero_le_one⟩)
        fun t ht => by
          have h1 : (t • (![0, -1] : Fin 2 → ℝ)) 1 = -t := by simp
          have h0 : (t • (![0, -1] : Fin 2 → ℝ)) 0 = 0 := by simp
          have hmem : t • (![0, -1] : Fin 2 → ℝ) ∈ tripod :=
            ⟨by rw [h1]; constructor <;> linarith [ht.1, ht.2],
              Or.inl ⟨h0, by rw [h1]; linarith [ht.1]⟩⟩
          exact ⟨by show (t • (![0, -1] : Fin 2 → ℝ)) 1 < (0 : ℝ); rw [h1]; linarith [ht.1], hmem⟩
      rw [zero_smul] at h
      exact h
  isCompact_skeleton := fun j => by
    unfold tripodSkeleton; split_ifs
    exacts [isCompact_singleton, isCompact_tripod]

/-- A chambering graph with a trivalent vertex: in the strip `−1 ≤ y ≤ 1`, the
origin is the one vertex, the graph is there the open cone on three points, and its edges are
the three legs of the tripod, one of which leaves the vertex downwards and two upwards. -/
theorem exists_isModelAt_cone_three :
    ∃ (Ψ : Graphic2D {q : Fin 2 → ℝ | q 1 ∈ Icc (-1 : ℝ) 1}) (Γ : ChamberingGraph Ψ),
      Γ.skeleton 0 = {0} ∧
        Γ.skeleton 1 = {q | q 1 ∈ Icc (-1 : ℝ) 1 ∧
          ((q 0 = 0 ∧ q 1 ≤ 0) ∨ (q 0 = -q 1 ∧ 0 ≤ q 1) ∨ (q 0 = q 1 ∧ 0 ≤ q 1))} ∧
          (LocalModel.cone (Link.finDiscrete 3)).IsModelAt Γ.skeleton 0 :=
  ⟨barGraphic (1 / 2), tripodChambering, tripodSkeleton_zero, tripodSkeleton_one,
    isModelAt_tripodSkeleton_zero⟩

/-- A chambering graph with an edge that crosses a fold curve: the edges of the
tripod meet the fold curve `x = 1 / 2` of the graphic in the one point `(1 / 2, 1 / 2)`, which
lies on the edge along `x = y` and is not a vertex. -/
theorem exists_edge_inter_curve_eq_singleton :
    ∃ (Ψ : Graphic2D {q : Fin 2 → ℝ | q 1 ∈ Icc (-1 : ℝ) 1}) (Γ : ChamberingGraph Ψ)
      (c : Ψ.Curve), Ψ.curve c = {q | q 0 = 1 / 2 ∧ q 1 ∈ Icc (-1 : ℝ) 1} ∧
        (Γ.skeleton 1 \ Γ.skeleton 0) ∩ Ψ.curve c = {![1 / 2, 1 / 2]} := by
  refine ⟨barGraphic (1 / 2), tripodChambering, (), rfl, ?_⟩
  show (tripodSkeleton 1 \ tripodSkeleton 0) ∩ bar (1 / 2) = {![1 / 2, 1 / 2]}
  rw [tripodSkeleton_one, tripodSkeleton_zero]
  ext q
  constructor
  · rintro ⟨⟨⟨-, hq⟩, -⟩, hq0, -⟩
    have h1 : q 1 = 1 / 2 := by
      rcases hq with ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, -⟩ <;> linarith
    show q = ![1 / 2, 1 / 2]
    funext i
    fin_cases i
    · exact hq0
    · exact h1
  · rintro rfl
    refine ⟨⟨⟨by norm_num, Or.inr (Or.inr ⟨by simp, by norm_num⟩)⟩, fun h => ?_⟩, by simp,
      by norm_num⟩
    have h0 : (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 = 0 := by
      rw [show (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 0 from h]; rfl
    norm_num at h0

/-- A vertex does not lie on a fold curve: for the graphic of the strip whose fold curve is the
segment `x = 0`, no chambering graph has the origin as a vertex. -/
theorem zero_notMem_skeleton_zero_barGraphic (Γ : ChamberingGraph (barGraphic 0)) :
    (0 : Fin 2 → ℝ) ∉ Γ.skeleton 0 := fun h =>
  Γ.disjoint_vertex.le_bot ⟨h, Or.inl (Or.inl (mem_iUnion.2 ⟨(), rfl, by simp⟩))⟩

/-- At a trivalent vertex an edge leaves downwards: the three segments out of the origin to the
points `(−1, 1)`, `(0, 1)` and `(1, 1)`, all of which leave the origin upwards, are not the
edges of a chambering graph of the strip with the origin as its vertex, whatever
the graphic. -/
theorem not_exists_skeleton_one_eq_trident (Ψ : Graphic2D band) :
    ¬ ∃ Γ : ChamberingGraph Ψ, Γ.skeleton 0 = {0} ∧
      Γ.skeleton 1 = {q | q 1 ∈ Icc (0 : ℝ) 1 ∧ (q 0 = -q 1 ∨ q 0 = 0 ∨ q 0 = q 1)} := by
  rintro ⟨Γ, h0, h1⟩
  have hmodel : (LocalModel.cone (Link.finDiscrete 3)).IsModelAt Γ.skeleton 0 := by
    refine isModelAt_cone_three_of_legs (a := ![-1, 0, 1]) (σ := ![1, 1, 1]) (fun i => ?_)
      (fun i j hij _ => ?_) (fun q _ => ?_) fun j q hq => ?_
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
    · rw [h0]; rfl
    · have hq' := abs_lt.1 hq
      rw [Γ.skeleton_succ j, h1]
      constructor
      · rintro ⟨hI, h | h | h⟩
        · exact ⟨0, by simp [h], by simpa using hI.1⟩
        · exact ⟨1, by simp [h], by simpa using hI.1⟩
        · exact ⟨2, by simp [h], by simpa using hI.1⟩
      · rintro ⟨i, ha, hb⟩
        fin_cases i
        · exact ⟨⟨by simpa using hb, hq'.2.le⟩, Or.inl (by simpa using ha)⟩
        · exact ⟨⟨by simpa using hb, hq'.2.le⟩, Or.inr (Or.inl (by simpa using ha))⟩
        · exact ⟨⟨by simpa using hb, hq'.2.le⟩, Or.inr (Or.inr (by simpa using ha))⟩
  obtain ⟨q, hlt, hq⟩ := ((Γ.trivalent 0 hmodel).2.and_eventually self_mem_nhdsWithin).exists
  rw [h1] at hq
  have hlt' : q 1 < 0 := hlt
  exact absurd hq.1.1 (not_le.2 hlt')

/-- At a trivalent vertex an edge leaves upwards: the three segments out of the origin to the
points `(−1, −1)`, `(0, −1)` and `(1, −1)`, all of which leave the origin downwards, are not the
edges of a chambering graph of the strip with the origin as its vertex, whatever the graphic. -/
theorem not_exists_skeleton_one_eq_down_trident (Ψ : Graphic2D band) :
    ¬ ∃ Γ : ChamberingGraph Ψ, Γ.skeleton 0 = {0} ∧
      Γ.skeleton 1 = {q | q 1 ∈ Icc (-1 : ℝ) 0 ∧ (q 0 = -q 1 ∨ q 0 = 0 ∨ q 0 = q 1)} := by
  rintro ⟨Γ, h0, h1⟩
  have hmodel : (LocalModel.cone (Link.finDiscrete 3)).IsModelAt Γ.skeleton 0 := by
    refine isModelAt_cone_three_of_legs (a := ![-1, 0, 1]) (σ := ![-1, -1, -1]) (fun i => ?_)
      (fun i j hij _ => ?_) (fun q _ => ?_) fun j q hq => ?_
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
    · rw [h0]; rfl
    · have hq' := abs_lt.1 hq
      rw [Γ.skeleton_succ j, h1]
      constructor
      · rintro ⟨hI, h | h | h⟩
        · exact ⟨0, by simp [h], by simpa using hI.2⟩
        · exact ⟨1, by simp [h], by simpa using hI.2⟩
        · exact ⟨2, by simp [h], by simpa using hI.2⟩
      · rintro ⟨i, ha, hb⟩
        fin_cases i
        · exact ⟨⟨hq'.1.le, by simpa using hb⟩, Or.inl (by simpa using ha)⟩
        · exact ⟨⟨hq'.1.le, by simpa using hb⟩, Or.inr (Or.inl (by simpa using ha))⟩
        · exact ⟨⟨hq'.1.le, by simpa using hb⟩, Or.inr (Or.inr (by simpa using ha))⟩
  obtain ⟨q, hlt, hq⟩ := ((Γ.trivalent 0 hmodel).1.and_eventually self_mem_nhdsWithin).exists
  rw [h1] at hq
  have hlt' : 0 < q 1 := hlt
  exact absurd hq.1.2 (not_le.2 hlt')

end Tripod

section Line

/-- The whole vertical line is not the graph of a chambering graph: a chambering graph is of
compact type. -/
theorem skeleton_one_ne_line (Ψ : Graphic2D univ) (Γ : ChamberingGraph Ψ) :
    Γ.skeleton 1 ≠ {q | q 0 = 0} := fun h => by
  have hc := Γ.isCompact_skeleton 1
  rw [h] at hc
  have himage : (fun q : Fin 2 → ℝ => q 1) '' {q : Fin 2 → ℝ | q 0 = 0} = univ :=
    eq_univ_of_forall fun t => ⟨![0, t], by simp, by simp⟩
  exact noncompact_univ ℝ (himage ▸ hc.image (continuous_apply 1))

/-- Compact type is a condition on the graph and not on the region: the segment across the
unbounded strip is a chambering graph. -/
theorem exists_not_isCompact_region :
    ∃ (X : Set (Fin 2 → ℝ)) (Ψ : Graphic2D X) (Γ : ChamberingGraph Ψ),
      (Γ.skeleton 1).Nonempty ∧ ¬ IsCompact X :=
  ⟨band, emptyGraphic band, lineChambering,
    ⟨0, mem_axisSkeleton_one.2 ⟨rfl, zero_mem_band⟩⟩, not_isCompact_band⟩

end Line

section Consequences

variable {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (Γ : ChamberingGraph Ψ)

/-- A chambering graph has finitely many vertices. -/
theorem finite_vertices : (Γ.skeleton 0).Finite :=
  Γ.finite_skeleton_zero (Γ.isCompact_skeleton 0)

/-- At each vertex a chambering graph is the open cone on one point or on three
points: its vertices are univalent or trivalent. -/
theorem isModelAt_cone_of_vertex {p : Fin 2 → ℝ} (hp : p ∈ Γ.skeleton 0) :
    (LocalModel.cone (Link.finDiscrete 1)).IsModelAt Γ.skeleton p ∨
      (LocalModel.cone (Link.finDiscrete 3)).IsModelAt Γ.skeleton p :=
  Γ.isModelAt_cone_of_mem_skeleton_zero hp

/-- A nonempty chambering graph has a highest point, and that point is a vertex
or lies on the frontier of the region: no edge has a highest point in the interior. -/
theorem exists_highest (hne : (Γ.skeleton 1).Nonempty) :
    ∃ p ∈ Γ.skeleton 1, (∀ q ∈ Γ.skeleton 1, q 1 ≤ p 1) ∧
      (p ∈ Γ.skeleton 0 ∨ p ∈ frontier X) :=
  Γ.exists_isMaxOn_height (Γ.isCompact_skeleton 1) hne

/-- In the whole plane a nonempty chambering graph has a vertex. -/
theorem nonempty_vertices_of_plane (Ψ : Graphic2D univ) (Γ : ChamberingGraph Ψ)
    (hne : (Γ.skeleton 1).Nonempty) : (Γ.skeleton 0).Nonempty := by
  obtain ⟨p, -, -, hp | hp⟩ := exists_highest Γ hne
  · exact ⟨p, hp⟩
  · rw [frontier_univ] at hp
    exact hp.elim

/-- In the whole plane a nonempty chambering graph has a univalent vertex: its
highest point is a vertex, and no edge leaves it upwards, so it is not trivalent. -/
theorem exists_univalent_vertex_of_plane (Ψ : Graphic2D univ) (Γ : ChamberingGraph Ψ)
    (hne : (Γ.skeleton 1).Nonempty) :
    ∃ p ∈ Γ.skeleton 0, (LocalModel.cone (Link.finDiscrete 1)).IsModelAt Γ.skeleton p := by
  obtain ⟨p, -, hmax, hp | hp⟩ := exists_highest Γ hne
  · refine ⟨p, hp, (isModelAt_cone_of_vertex Γ hp).resolve_right fun h3 => ?_⟩
    obtain ⟨q, hlt, hq⟩ := ((Γ.trivalent p h3).1.and_eventually self_mem_nhdsWithin).exists
    exact absurd (hmax q hq) (not_le.2 hlt)
  · rw [frontier_univ] at hp
    exact hp.elim

/-- The filtration stops at the graph, which lies in the region. -/
theorem skeleton_subset_region (j : ℕ) : Γ.skeleton j ⊆ X :=
  (Γ.monotone_skeleton j.le_succ).trans ((Γ.skeleton_succ j).subset.trans Γ.subset)

end Consequences

end GenericMap.ChamberingGraphSanity

namespace GenericMap.TimeDirectionsSanity

open Set Filter
open scoped Topology

/-- The point with time `t` on the line of constant place `(1, 0)`. -/
def onAxis (t : ℝ) : Fin 3 → ℝ := ![1, 0, t]

theorem continuous_onAxis : Continuous onAxis := by
  unfold onAxis; fun_prop

/-- A line of constant place leaves its point at time `0` both ways in time. -/
theorem leavesBothWaysInTime_range :
    LeavesBothWaysInTime (range onAxis) (onAxis 0) := by
  have h : ∀ l ≤ 𝓝 (0 : ℝ), Tendsto onAxis l (𝓝[range onAxis] (onAxis 0)) := fun l hl =>
    tendsto_nhdsWithin_iff.2 ⟨(continuous_onAxis.tendsto 0).mono_left hl,
      Eventually.of_forall fun t => mem_range_self t⟩
  constructor
  · refine (h (𝓝[Ioi 0] 0) nhdsWithin_le_nhds).frequently
      (eventually_nhdsWithin_of_forall fun t ht => ?_).frequently
    simpa [onAxis] using ht
  · refine (h (𝓝[Iio 0] 0) nhdsWithin_le_nhds).frequently
      (eventually_nhdsWithin_of_forall fun t ht => ?_).frequently
    simpa [onAxis] using ht

/-- A ray of earlier times does not leave its end both ways. -/
theorem not_leavesBothWaysInTime_past :
    ¬ LeavesBothWaysInTime (onAxis '' Iic 0) (onAxis 0) := fun h => by
  obtain ⟨q, hlt, t, ht, rfl⟩ := (h.1.and_eventually self_mem_nhdsWithin).exists
  simp [onAxis] at hlt
  exact absurd ht (not_le.2 hlt)

/-- A ray of later times does not leave its end both ways. -/
theorem not_leavesBothWaysInTime_future :
    ¬ LeavesBothWaysInTime (onAxis '' Ici 0) (onAxis 0) := fun h => by
  obtain ⟨q, hlt, t, ht, rfl⟩ := (h.2.and_eventually self_mem_nhdsWithin).exists
  simp [onAxis] at hlt
  exact absurd ht (not_le.2 hlt)

end GenericMap.TimeDirectionsSanity

namespace GenericMap.FoamFiltrationSanity

open Set

/-- Every member of the filtration of a chambering foam lies in the slab over the region. -/
theorem skeleton_subset_prism {X : Set (Fin 2 → ℝ)} {Ψ : Graphic3D X} (Γ : ChamberingFoam Ψ)
    (j : ℕ) : Γ.skeleton j ⊆ prism X (Icc 0 1) :=
  (Γ.monotone_skeleton (by omega : j ≤ j + 2)).trans ((Γ.skeleton_add_two j).subset.trans Γ.subset)

end GenericMap.FoamFiltrationSanity

/-!
# Products of chambering graphs with the interval

* `exists_foam_prism`: a chambering graph of the plane, or of a region, times `I` is a chambering
  foam; its chambers are those of the graph times `I`, and it is subordinate to the cover by the
  products `U × I` exactly when the graph is subordinate to the cover by the sets `U`.
* `exists_plane_foam_univalent_edges`: in `ℝ² × I`, a foam with two edges and one face.
* `exists_foam_trivalent_edge`: a foam with an edge at which three faces meet.
* `exists_isSubordinate_of_graphic_and_foam`: in `ℝ² × I`, a graphic and a foam that cross; only
  together they cut `ℝ² × I` into pieces that lie in the members of a cover.
-/

namespace GenericMap.ProductFoamSanity

open Set Stratified ChamberSanity FoamChamberSanity ChamberingGraphSanity
open scoped ContDiff

/-- The product of a chambering graph with `I` is a chambering foam, with the products of the
vertices as edges and the products of the edges as faces.  Its chambers are the products of the
chambers, so that it is subordinate to a cover by products exactly when the graph is subordinate
to the cover of the region. -/
theorem exists_foam_prism {X : Set (Fin 2 → ℝ)} (Γ : ChamberingGraph (emptyGraphic X)) :
    ∃ F : ChamberingFoam (emptyGraphic3 X), F.skeleton 0 = ∅ ∧
      (∀ j, F.skeleton (j + 1) = {q | ![q 0, q 1] ∈ Γ.skeleton j ∧ q 2 ∈ Icc (0 : ℝ) 1}) ∧
      F.chambers = (fun C => {q | ![q 0, q 1] ∈ C ∧ q 2 ∈ Icc (0 : ℝ) 1}) '' Γ.chambers ∧
      ∀ {ι : Type} (𝒰 : ι → Set (Fin 2 → ℝ)),
        F.IsSubordinate (fun i => {q | ![q 0, q 1] ∈ 𝒰 i}) ↔ Γ.IsSubordinate 𝒰 := by
  have : IsEmpty (emptyGraphic3 X).Arc := inferInstanceAs (IsEmpty Empty)
  obtain ⟨F, h0, h⟩ := exists_chamberingFoam_prism Γ rfl rfl (emptyGraphic3 X) rfl
    (Equiv.refl Empty) (fun σ => σ.elim) fun _ _ _ hg => hg.2.2.choose.elim
  have hc : F.chambers = (fun C => prism C (Icc 0 1)) '' Γ.chambers :=
    chambers_eq_image_prism Γ rfl rfl rfl
      (by ext q; simp [emptyGraphic3, emptyGraphic, prism]) F (h 1)
  refine ⟨F, h0, h, hc, fun 𝒰 => ?_⟩
  unfold ChamberingFoam.IsSubordinate ChamberingGraph.IsSubordinate
  rw [hc]
  constructor
  · intro hF C hC
    obtain ⟨i, hi⟩ := hF _ ⟨C, hC, rfl⟩
    refine ⟨i, fun y hy => ?_⟩
    have hy' : (![![y 0, y 1, 0] 0, ![y 0, y 1, 0] 1] : Fin 2 → ℝ) = y := by
      ext i; fin_cases i <;> rfl
    have := hi (show (![y 0, y 1, 0] : Fin 3 → ℝ) ∈ prism C (Icc 0 1) from
      ⟨hy'.symm ▸ hy, left_mem_Icc.2 zero_le_one⟩)
    exact hy' ▸ this
  · rintro hΓ _ ⟨C, hC, rfl⟩
    obtain ⟨i, hi⟩ := hΓ C hC
    exact ⟨i, fun q hq => hi hq.1⟩

/-- In the source's ambient space `ℝ² × I`: the chambering foam with no vertex, with the two edges
over `(0, −1)` and `(0, 1)`, and with the face between them. -/
theorem exists_plane_foam_univalent_edges :
    ∃ F : ChamberingFoam (emptyGraphic3 (univ : Set (Fin 2 → ℝ))), F.skeleton 0 = ∅ ∧
      F.skeleton 1 = {q | q 0 = 0 ∧ (q 1 = -1 ∨ q 1 = 1) ∧ q 2 ∈ Icc (0 : ℝ) 1} ∧
      F.skeleton 2 = {q | q 0 = 0 ∧ q 1 ∈ Icc (-1 : ℝ) 1 ∧ q 2 ∈ Icc (0 : ℝ) 1} ∧
      ∀ p ∈ F.skeleton 1, p 2 ∈ Ioo (0 : ℝ) 1 →
        (LocalModel.prodReal (LocalModel.cone (Link.finDiscrete 1))).IsModelAt F.skeleton p := by
  obtain ⟨F, h0, h, -⟩ := exists_foam_prism
    (barChambering 0 (emptyGraphic univ) (by simp [emptyGraphic]))
  refine ⟨F, h0, ?_, ?_, fun p hp hp2 => ?_⟩
  · rw [h 0]
    ext q
    show ![q 0, q 1] ∈ barSkeleton 0 0 ∧ q 2 ∈ Icc (0 : ℝ) 1 ↔ _
    rw [mem_barSkeleton_zero]
    exact and_assoc
  · rw [h 1]
    ext q
    show ![q 0, q 1] ∈ barSkeleton 0 1 ∧ q 2 ∈ Icc (0 : ℝ) 1 ↔ _
    rw [barSkeleton_one]
    exact and_assoc
  · rw [h 0] at hp
    exact (isModelAt_barSkeleton_end 0 hp.1).prodReal h0
      (fun j q => by rw [h j]; exact Iff.rfl) hp2

/-- A chambering foam with an edge at which three faces meet: the tripod times `I`. -/
theorem exists_foam_trivalent_edge :
    ∃ F : ChamberingFoam (emptyGraphic3 {q : Fin 2 → ℝ | q 1 ∈ Icc (-1 : ℝ) 1}),
      F.skeleton 0 = ∅ ∧ F.skeleton 1 = {q | q 0 = 0 ∧ q 1 = 0 ∧ q 2 ∈ Icc (0 : ℝ) 1} ∧
      F.skeleton 2 = {q | (q 1 ∈ Icc (-1 : ℝ) 1 ∧ ((q 0 = 0 ∧ q 1 ≤ 0) ∨
        (q 0 = -q 1 ∧ 0 ≤ q 1) ∨ (q 0 = q 1 ∧ 0 ≤ q 1))) ∧ q 2 ∈ Icc (0 : ℝ) 1} ∧
      ∀ p ∈ F.skeleton 1, p 2 ∈ Ioo (0 : ℝ) 1 →
        (LocalModel.prodReal (LocalModel.cone (Link.finDiscrete 3))).IsModelAt F.skeleton p := by
  obtain ⟨Γ, hΓ⟩ := tripodChambering.exists_skeleton_eq (emptyGraphic band)
    (by simp [emptyGraphic]) (by simp [emptyGraphic]) (fun c => c.elim) fun c => c.elim
  have hΓ' : Γ.skeleton = tripodSkeleton := hΓ
  obtain ⟨F, h0, h, -⟩ := exists_foam_prism Γ
  rw [hΓ'] at h
  have h1 : F.skeleton 1 = {q | q 0 = 0 ∧ q 1 = 0 ∧ q 2 ∈ Icc (0 : ℝ) 1} := by
    rw [h 0, tripodSkeleton_zero]
    ext q
    refine ⟨fun hq => ⟨congrFun (show ![q 0, q 1] = 0 from hq.1) 0,
      congrFun (show ![q 0, q 1] = 0 from hq.1) 1, hq.2⟩, fun hq => ⟨?_, hq.2.2⟩⟩
    show ![q 0, q 1] = 0
    rw [hq.1, hq.2.1]
    ext i; fin_cases i <;> rfl
  refine ⟨F, h0, h1, ?_, fun p hp hp2 => ?_⟩
  · rw [h 1, tripodSkeleton_one]
    rfl
  · rw [h 0, tripodSkeleton_zero] at hp
    refine ConeProduct.IsModelAt.prodReal (s := tripodSkeleton) h0
      (fun j q => by rw [h j]; exact Iff.rfl) ?_ hp2
    rw [show ![p 0, p 1] = 0 from hp.1]
    exact isModelAt_tripodSkeleton_zero


/-- In the source's ambient space `ℝ² × I`, a graphic together with a chambering foam: the fold
surface is the parabola `x = 4y² − 1` times `I`, and the one face of the foam, between the edges
over `(0, −1)` and `(0, 1)`, crosses it.  Together they are subordinate to an open cover of `ℝ³`
with three members, but there are connected sets that miss the foam alone, or the graphic alone,
and lie in no member. -/
theorem exists_isSubordinate_of_graphic_and_foam :
    ∃ (Ψ : Graphic3D univ) (Γ : ChamberingFoam Ψ) (𝒰 : Fin 3 → Set (Fin 3 → ℝ)),
      (⋃ σ, Ψ.sheet σ) = {q | q 0 = 4 * q 1 ^ 2 - 1 ∧ q 2 ∈ Icc (0 : ℝ) 1} ∧
      Γ.skeleton 2 = {q | q 0 = 0 ∧ q 1 ∈ Icc (-1 : ℝ) 1 ∧ q 2 ∈ Icc (0 : ℝ) 1} ∧
      (∀ i, IsOpen (𝒰 i)) ∧ (⋃ i, 𝒰 i) = univ ∧ Γ.IsSubordinate 𝒰 ∧
      (∃ S, IsPreconnected S ∧ S ⊆ prism univ (Icc 0 1) \ Γ.skeleton 2 ∧ ∀ i, ¬ S ⊆ 𝒰 i) ∧
      ∃ S, IsPreconnected S ∧ S ⊆ prism univ (Icc 0 1) \ (⋃ σ, Ψ.sheet σ) ∧ ∀ i, ¬ S ⊆ 𝒰 i := by
  have hf : ContDiff ℝ ∞ fun y : ℝ => 4 * y ^ 2 - 1 := by fun_prop
  have hf' : ∀ y : ℝ, deriv (fun y : ℝ => 4 * y ^ 2 - 1) y = 8 * y := fun y => by
    have h : HasDerivAt (fun y : ℝ => 4 * y ^ 2 - 1) (4 * (2 * y)) y := by
      simpa using (HasDerivAt.const_mul 4 (hasDerivAt_pow 2 y)).sub_const 1
    rw [h.deriv]; ring
  obtain ⟨Γ, hΓ⟩ :=
    (barChambering 0 (emptyGraphic univ) (by simp [emptyGraphic])).exists_skeleton_eq
    (graphGraphic hf) (by
      refine disjoint_left.2 fun q hq hq' => ?_
      have hq1 := mem_barSkeleton_zero.1 hq
      rcases hq' with (h | h) | h
      · obtain ⟨_, ⟨_, rfl⟩, hqc⟩ := h
        have hqc' : q 0 = 4 * q 1 ^ 2 - 1 := hqc
        rcases hq1 with ⟨h0, h1 | h1⟩ <;> rw [h0, h1] at hqc' <;> norm_num at hqc'
      · simp [graphGraphic] at h
      · simp [graphGraphic] at h)
    (by simp [graphGraphic]) (fun c c' h => (h (Subsingleton.elim (α := Unit) c c')).elim)
    fun c p hp h => by
      obtain ⟨⟨hp1, -⟩, hpc⟩ := hp
      have hpb : p ∈ bar 0 := barSkeleton_one 0 ▸ hp1
      have hpc' : p 0 = 4 * p 1 ^ 2 - 1 := hpc
      have hp4 : 4 * p 1 ^ 2 = 1 := by rw [hpb.1] at hpc'; linarith
      have hseg : segment ℝ p 0 ⊆ barSkeleton 0 1 \ barSkeleton 0 0 := by
        rintro _ ⟨a, b, ha, hb, hab, rfl⟩
        have h0 : (a • p + b • (0 : Fin 2 → ℝ)) 0 = 0 := by
          show a * p 0 + b * 0 = 0
          rw [hpb.1]; ring
        have h1 : (a • p + b • (0 : Fin 2 → ℝ)) 1 = a * p 1 := by
          show a * p 1 + b * 0 = a * p 1
          ring
        have ha1 : a ≤ 1 := by linarith
        have hlt : (a * p 1) ^ 2 < 1 := by
          have : a ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg (p 1)]
        rw [barSkeleton_one]
        refine ⟨⟨h0, by rw [h1]; exact abs_le.1 ((sq_lt_one_iff_abs_lt_one _).1 hlt).le⟩,
          fun hq => ?_⟩
        rcases (mem_barSkeleton_zero.1 hq).2 with h' | h' <;> rw [h1] at h' <;> rw [h'] at hlt <;>
          norm_num at hlt
      have hw := mem_tangentConeAt_of_segment_subset hseg
      have hw' : 0 - p ∈ tangentConeAt ℝ (graphCurve fun y : ℝ => 4 * y ^ 2 - 1) p := h ▸ hw
      have hmul := eq_mul_of_mem_tangentConeAt_graphCurve hf hpc hw'
      rw [hf'] at hmul
      have hmul' : 0 - p 0 = 8 * p 1 * (0 - p 1) := hmul
      rw [hpb.1] at hmul'
      nlinarith
  have hΓ1 : Γ.skeleton 1 = bar 0 := (congrFun hΓ 1).trans (barSkeleton_one 0)
  have : IsEmpty (graphGraphic3 hf).Arc := inferInstanceAs (IsEmpty Empty)
  obtain ⟨F, h0, h⟩ := exists_chamberingFoam_prism Γ rfl rfl (graphGraphic3 hf) rfl
    (Equiv.refl Unit) (fun σ => rfl) fun p g g' hg hg' =>
      (fderiv_eq_of_isLocalBranchAt_graph hf hg).trans
        (fderiv_eq_of_isLocalBranchAt_graph hf hg').symm
  have hsheet : (⋃ σ, (graphGraphic3 hf).sheet σ) =
      {q | q 0 = 4 * q 1 ^ 2 - 1 ∧ q 2 ∈ Icc (0 : ℝ) 1} := iUnion_const (ι := Unit) _
  have hF2 : F.skeleton 2 = {q | q 0 = 0 ∧ q 1 ∈ Icc (-1 : ℝ) 1 ∧ q 2 ∈ Icc (0 : ℝ) 1} := by
    rw [h 1, hΓ1]
    ext q
    exact and_assoc
  let 𝒰 : Fin 3 → Set (Fin 3 → ℝ) := ![{q | q 0 < 4 * q 1 ^ 2 - 1 / 2},
    {q | q 0 < 1 / 4 ∧ 4 * q 1 ^ 2 - 2 < q 0}, {q | -1 / 4 < q 0}]
  have hpar : Continuous fun q : Fin 3 → ℝ => 4 * q 1 ^ 2 := by fun_prop
  refine ⟨graphGraphic3 hf, F, 𝒰, hsheet, hF2, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact isOpen_lt (continuous_apply 0) (hpar.sub continuous_const)
    · exact (isOpen_lt (continuous_apply 0) continuous_const).inter
        (isOpen_lt (hpar.sub continuous_const) (continuous_apply 0))
    · exact isOpen_lt continuous_const (continuous_apply 0)
  · refine eq_univ_of_forall fun q => mem_iUnion.2 ?_
    by_cases h2 : -1 / 4 < q 0
    · exact ⟨2, h2⟩
    · by_cases h0 : q 0 < 4 * q 1 ^ 2 - 1 / 2
      · exact ⟨0, h0⟩
      · exact ⟨1, by linarith, by linarith⟩
  · rintro C hC
    have hCc := (isConnected_of_mem_chambers F hC).isPreconnected
    have hCd : ∀ q ∈ C, q 2 ∈ Icc (0 : ℝ) 1 ∧ q ∉ F.skeleton 2 ∧
        q ∉ ⋃ σ, (graphGraphic3 hf).sheet σ := fun q hq => by
      have hq' := ((subset_sUnion_of_mem hC).trans (sUnion_chambers F).subset) hq
      exact ⟨hq'.1.2, fun h => hq'.2 (Or.inl (Or.inl (Or.inl h))),
        fun h => hq'.2 (Or.inl (Or.inl (Or.inr h)))⟩
    rcases hCc.subset_or_subset (u := {q : Fin 3 → ℝ | q 0 < 4 * q 1 ^ 2 - 1})
      (v := {q : Fin 3 → ℝ | 4 * q 1 ^ 2 - 1 < q 0})
      (isOpen_lt (continuous_apply 0) (hpar.sub continuous_const))
      (isOpen_lt (hpar.sub continuous_const) (continuous_apply 0))
      (disjoint_left.2 fun q h h' => lt_asymm (show q 0 < 4 * q 1 ^ 2 - 1 from h) h') fun q hq => by
        obtain ⟨hq2, -, hqs⟩ := hCd q hq
        rw [hsheet] at hqs
        exact lt_or_gt_of_ne fun h => hqs ⟨h, hq2⟩ with hC1 | hC1
    · refine ⟨0, fun q hq => ?_⟩
      have : q 0 < 4 * q 1 ^ 2 - 1 := hC1 hq
      show q 0 < 4 * q 1 ^ 2 - 1 / 2
      linarith
    · have hCx : ∀ q ∈ C, q 0 ≠ 0 := fun q hq h => by
        obtain ⟨hq2, hqF, -⟩ := hCd q hq
        have hq1 : 4 * q 1 ^ 2 - 1 < q 0 := hC1 hq
        rw [hF2] at hqF
        exact hqF ⟨h, abs_le.1 (by
          rw [← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg (q 1)]), hq2⟩
      rcases hCc.subset_or_subset (u := {q : Fin 3 → ℝ | q 0 < 0}) (v := {q : Fin 3 → ℝ | 0 < q 0})
        (isOpen_lt (continuous_apply 0) continuous_const)
        (isOpen_lt continuous_const (continuous_apply 0))
        (disjoint_left.2 fun q h h' => lt_asymm (show q 0 < 0 from h) h') fun q hq =>
          lt_or_gt_of_ne (hCx q hq) with hC2 | hC2
      · refine ⟨1, fun q hq => ⟨?_, ?_⟩⟩
        · have : q 0 < 0 := hC2 hq
          linarith
        · have : 4 * q 1 ^ 2 - 1 < q 0 := hC1 hq
          linarith
      · refine ⟨2, fun q hq => ?_⟩
        have : 0 < q 0 := hC2 hq
        show -1 / 4 < q 0
        linarith
  · refine ⟨range fun x : ℝ => ![x, 2, 0], isPreconnected_range (by fun_prop), ?_, fun i h => ?_⟩
    · rintro _ ⟨x, rfl⟩
      refine ⟨⟨mem_univ _, by simp⟩, fun h => ?_⟩
      rw [hF2] at h
      have : (2 : ℝ) ≤ 1 := h.2.1.2
      norm_num at this
    · fin_cases i
      · have : (20 : ℝ) < 4 * 2 ^ 2 - 1 / 2 := h ⟨20, rfl⟩
        norm_num at this
      · have : (1 : ℝ) < 1 / 4 := (h ⟨1, rfl⟩).1
        norm_num at this
      · have : (-1 / 4 : ℝ) < -1 := h ⟨-1, rfl⟩
        norm_num at this
  · refine ⟨(fun x : ℝ => ![x, 0, 0]) '' Ioi (-1),
      isPreconnected_Ioi.image _ (Continuous.continuousOn (by fun_prop)), ?_, fun i h => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨mem_univ _, by simp⟩, fun h => ?_⟩
      rw [hsheet] at h
      have h' : x = 4 * 0 ^ 2 - 1 := h.1
      have hx' : -1 < x := hx
      norm_num at h'
      linarith
    · fin_cases i
      · have : (0 : ℝ) < 4 * 0 ^ 2 - 1 / 2 := h ⟨0, by norm_num, rfl⟩
        norm_num at this
      · have : (1 : ℝ) < 1 / 4 := (h ⟨1, by norm_num, rfl⟩).1
        norm_num at this
      · have : (-1 / 4 : ℝ) < -1 / 2 := h ⟨-1 / 2, by norm_num, rfl⟩
        norm_num at this

end GenericMap.ProductFoamSanity

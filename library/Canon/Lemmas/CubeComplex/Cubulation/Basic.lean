import Canon.Lemmas.SurfaceSubgroups.Pocset.Action
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Families of walls in a graph

A wall in the vertex set of a graph is a partition into two nonempty halves. A family of halves
that is closed under complements and under the translations of a group is a pocset with an
action. The frontier of a half consists of the vertices with a neighbour on the other side, and
a vertex is deep in its side when it is far from the frontier.

## Main results

* `CubeComplex.WallFamily.base`: the halves containing a given vertex form a base orientation
  when each vertex lies on finitely many frontiers.
* `CubeComplex.WallFamily.isBaseAction`: translations move that orientation only finitely.
* `CubeComplex.WallFamily.exists_frontier_near_of_crosses`: crossing walls with quasiconvex
  frontiers have nearby frontiers.
-/

open scoped Pointwise
open SimpleGraph

namespace CubeComplex

/-- A family of halves of a set that is closed under complements and translations. -/
structure WallFamily (G V : Type*) [Group G] [MulAction G V] where
  /-- The halves. -/
  halves : Set (Set V)
  /-- The other side of a half is a half. -/
  compl_mem : ∀ A ∈ halves, Aᶜ ∈ halves
  /-- A half is nonempty. -/
  nonempty : ∀ A ∈ halves, A.Nonempty
  /-- A translate of a half is a half. -/
  smul_mem : ∀ (g : G), ∀ A ∈ halves, g • A ∈ halves

namespace WallFamily

variable {G V : Type*} [Group G] [MulAction G V] (W : WallFamily G V)

/-- The halves of the family, as a type. -/
def Half : Type _ :=
  {A : Set V // A ∈ W.halves}

/-- Halves are ordered by inclusion. -/
instance : PartialOrder W.Half :=
  inferInstanceAs (PartialOrder {A : Set V // A ∈ W.halves})

/-- The complement of a half. -/
instance : Compl W.Half :=
  ⟨fun A => ⟨A.1ᶜ, W.compl_mem A.1 A.2⟩⟩

/-- Translation of halves. -/
instance : MulAction G W.Half where
  smul g A := ⟨g • A.1, W.smul_mem g A.1 A.2⟩
  one_smul A := Subtype.ext (one_smul G A.1)
  mul_smul g h A := Subtype.ext (mul_smul g h A.1)

variable {W}

/-- The set underlying a complement. -/
@[simp]
theorem coe_compl (A : W.Half) : (Aᶜ).1 = A.1ᶜ :=
  rfl

/-- The set underlying a translate. -/
@[simp]
theorem coe_smul (g : G) (A : W.Half) : (g • A).1 = g • A.1 :=
  rfl

/-- The order of halves is inclusion. -/
theorem le_def {A B : W.Half} : A ≤ B ↔ A.1 ⊆ B.1 :=
  Iff.rfl

/-- Halves form a pocset. -/
instance : SurfaceSubgroups.Pocset.IsPocset W.Half where
  compl_compl A := Subtype.ext (compl_compl A.1)
  compl_le_compl h := le_def.2 (Set.compl_subset_compl.2 (le_def.1 h))
  not_le_compl A h := by
    obtain ⟨v, hv⟩ := W.nonempty A.1 A.2
    exact le_def.1 h hv hv

/-- The other side of a half is nonempty. -/
theorem nonempty_compl (A : W.Half) : A.1ᶜ.Nonempty :=
  W.nonempty _ (W.compl_mem A.1 A.2)

/-- The vertices with a neighbour on the other side of a set. -/
def frontier (Γ : SimpleGraph V) (A : Set V) : Set V :=
  {v | ∃ w, Γ.Adj v w ∧ ¬(v ∈ A ↔ w ∈ A)}

/-- A vertex is at more than distance `R` from the frontier of a set. -/
def Deep (Γ : SimpleGraph V) (R : ℕ) (A : Set V) (v : V) : Prop :=
  ∀ x ∈ frontier Γ A, R < Γ.dist v x

variable (W) in
/-- Geodesics between two points of one frontier stay within distance `κ` of it. -/
def HasQuasiconvexFrontiers (Γ : SimpleGraph V) (κ : ℕ) : Prop :=
  ∀ A ∈ W.halves, ∀ x ∈ frontier Γ A, ∀ y ∈ frontier Γ A, ∀ p : Γ.Walk x y,
    p.length = Γ.dist x y → ∀ v ∈ p.support, ∃ z ∈ frontier Γ A, Γ.dist v z ≤ κ

variable (W) in
/-- Each vertex lies on finitely many frontiers. -/
def IsLocallyFinite (Γ : SimpleGraph V) : Prop :=
  ∀ v, {A | A ∈ W.halves ∧ v ∈ frontier Γ A}.Finite

variable {Γ : SimpleGraph V} {A B : Set V} {R : ℕ}

omit [Group G] [MulAction G V] in
/-- A set and its complement have the same frontier. -/
@[simp]
theorem frontier_compl : frontier Γ Aᶜ = frontier Γ A := by
  ext v
  simp only [frontier, Set.mem_ofPred_eq, Set.mem_compl_iff, not_iff_not]

omit [Group G] [MulAction G V] in
/-- Depth does not depend on the side named. -/
@[simp]
theorem deep_compl {v : V} : Deep Γ R Aᶜ v ↔ Deep Γ R A v := by
  simp only [Deep, frontier_compl]

omit [Group G] [MulAction G V] in
/-- A walk between two sides of a set passes the frontier. -/
theorem exists_mem_support_frontier {u v : V} (p : Γ.Walk u v) (h : ¬(u ∈ A ↔ v ∈ A)) :
    ∃ x ∈ p.support, x ∈ frontier Γ A := by
  induction p with
  | nil => exact absurd Iff.rfl h
  | @cons u w v hadj p ih =>
    by_cases hw : u ∈ A ↔ w ∈ A
    · obtain ⟨x, hx, hx'⟩ := ih fun h' => h (hw.trans h')
      exact ⟨x, by simp [hx], hx'⟩
    · exact ⟨u, by simp, w, hadj, hw⟩

omit [Group G] [MulAction G V] in
/-- The frontier of a set that is neither empty nor everything is nonempty. -/
theorem nonempty_frontier (hG : Γ.Connected) (hA : A.Nonempty) (hA' : Aᶜ.Nonempty) :
    (frontier Γ A).Nonempty := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hA'
  obtain ⟨x, -, hx⟩ := exists_mem_support_frontier (hG.preconnected u v).some
    (fun h => hv (h.1 hu))
  exact ⟨x, hx⟩

omit [Group G] [MulAction G V] in
/-- Points within distance `R` of a point that is deep by `R` are on its side. -/
theorem Deep.mem_iff (hG : Γ.Connected) {v w : V} (h : Deep Γ R A v) (hvw : Γ.dist v w ≤ R) :
    v ∈ A ↔ w ∈ A := by
  classical
  by_contra hne
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v w
  obtain ⟨x, hx, hxA⟩ := exists_mem_support_frontier p hne
  have h1 := (dist_le (p.takeUntil x hx)).trans (p.length_takeUntil_le_length hx)
  have h2 := h x hxA
  omega

/-- The frontier of a half is nonempty. -/
theorem Half.nonempty_frontier (hG : Γ.Connected) (A : W.Half) : (frontier Γ A.1).Nonempty :=
  WallFamily.nonempty_frontier hG (W.nonempty A.1 A.2) (nonempty_compl A)

section Automorphisms

variable (hadj : ∀ (g : G) (v w : V), Γ.Adj v w → Γ.Adj (g • v) (g • w))

include hadj

/-- A group acting by automorphisms preserves distances. -/
theorem dist_smul (hG : Γ.Connected) (g : G) (v w : V) :
    Γ.dist (g • v) (g • w) = Γ.dist v w := by
  have key : ∀ (g : G) (v w : V), Γ.dist (g • v) (g • w) ≤ Γ.dist v w := by
    intro g v w
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v w
    calc Γ.dist (g • v) (g • w)
        ≤ (p.map ⟨(g • ·), fun {a b} h => hadj g a b h⟩).length := dist_le _
      _ = Γ.dist v w := by rw [Walk.length_map, hp]
  refine le_antisymm (key g v w) ?_
  simpa using key g⁻¹ (g • v) (g • w)

/-- The frontier of a translate is the translate of the frontier. -/
theorem frontier_smul (g : G) (A : Set V) : frontier Γ (g • A) = g • frontier Γ A := by
  ext v
  simp only [frontier, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨g⁻¹ • w, hadj g⁻¹ v w hw, h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨g • w, by simpa using hadj g _ _ hw, by simpa using h⟩

/-- Depth is preserved by translation. -/
theorem deep_smul_iff (hG : Γ.Connected) (g : G) {v : V} :
    Deep Γ R (g • A) (g • v) ↔ Deep Γ R A v := by
  simp only [Deep, frontier_smul hadj]
  constructor
  · intro h x hx
    simpa [dist_smul hadj hG] using h (g • x) (Set.smul_mem_smul_set hx)
  · rintro h _ ⟨x, hx, rfl⟩
    simpa [dist_smul hadj hG] using h x hx

end Automorphisms

/-- Finitely many halves have frontier within a bounded distance of a given vertex. -/
theorem IsLocallyFinite.finite_near (hloc : W.IsLocallyFinite Γ)
    (hball : ∀ v n, {w | Γ.dist v w ≤ n}.Finite) (v : V) (R : ℕ) :
    {A : W.Half | ∃ x ∈ frontier Γ A.1, Γ.dist v x ≤ R}.Finite := by
  refine (((hball v R).biUnion fun x _ => hloc x).preimage Subtype.val_injective.injOn).subset ?_
  rintro A ⟨x, hx, hxv⟩
  exact Set.mem_iUnion₂.2 ⟨x, hxv, A.2, hx⟩

/-- Finitely many halves separate two vertices. -/
theorem IsLocallyFinite.finite_separating (hloc : W.IsLocallyFinite Γ) (hG : Γ.Connected)
    (v w : V) : {A : W.Half | ¬(v ∈ A.1 ↔ w ∈ A.1)}.Finite := by
  obtain ⟨p⟩ := hG.preconnected v w
  refine ((p.support.finite_toSet.biUnion fun x _ => hloc x).preimage
    Subtype.val_injective.injOn).subset fun A hA => ?_
  obtain ⟨x, hx, hxA⟩ := exists_mem_support_frontier p hA
  exact Set.mem_iUnion₂.2 ⟨x, hx, A.2, hxA⟩

/-- The halves containing a vertex, as a base orientation. -/
def base (hG : Γ.Connected) (hloc : W.IsLocallyFinite Γ) (o : V) :
    SurfaceSubgroups.Pocset.Base W.Half where
  carrier := {A | o ∈ A.1}
  isOrientation :=
    ⟨fun A => ⟨fun h h' => h' h, fun h => not_not.1 h⟩, fun _ _ ha hab => le_def.1 hab ha⟩
  finite_below A := by
    obtain ⟨v, hv⟩ := nonempty_compl A
    refine (hloc.finite_separating hG o v).subset ?_
    rintro B ⟨hoB, hBA⟩ h
    exact hv (le_def.1 hBA (h.1 hoB))

/-- The orientation at a vertex contains the halves that contain the vertex. -/
@[simp]
theorem mem_base_carrier {hG : Γ.Connected} {hloc : W.IsLocallyFinite Γ} {o : V} {A : W.Half} :
    A ∈ (base hG hloc o).carrier ↔ o ∈ A.1 :=
  Iff.rfl

/-- A group acting on the vertices moves the orientation at a vertex only finitely. -/
instance isBaseAction (hG : Γ.Connected) (hloc : W.IsLocallyFinite Γ) (o : V) :
    SurfaceSubgroups.Pocset.IsBaseAction G (base hG hloc o) where
  smul_le_smul g _ _ h := le_def.2 (Set.smul_set_mono (le_def.1 h))
  smul_compl g A := Subtype.ext (by simp [Set.smul_set_compl])
  finite_smul_diff g := by
    refine (hloc.finite_separating hG (g • o) o).subset ?_
    rintro A ⟨⟨B, hB, rfl⟩, hA⟩ h
    exact hA (h.1 (Set.smul_mem_smul_set hB))

/-- Two crossing halves with quasiconvex frontiers have frontiers within distance `κ`. -/
theorem exists_frontier_near_of_crosses {κ : ℕ} (hG : Γ.Connected)
    (hqc : W.HasQuasiconvexFrontiers Γ κ) {a b : W.Half}
    (h : SurfaceSubgroups.Pocset.Crosses a b) :
    ∃ x ∈ frontier Γ a.1, ∃ y ∈ frontier Γ b.1, Γ.dist x y ≤ κ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [le_def, coe_compl, Set.not_subset, Set.mem_compl_iff, not_not] at h₁ h₂ h₃ h₄
  by_contra hfar
  push Not at hfar
  obtain ⟨x₀, hx₀⟩ := Half.nonempty_frontier hG a
  obtain ⟨y₀, hy₀⟩ := Half.nonempty_frontier hG b
  have one_side : ∀ {a b : W.Half}, (∀ x ∈ frontier Γ a.1, ∀ y ∈ frontier Γ b.1,
      κ < Γ.dist x y) → ∀ x ∈ frontier Γ a.1, ∀ x' ∈ frontier Γ a.1, (x ∈ b.1 ↔ x' ∈ b.1) := by
    intro a b hfar x hx x' hx'
    by_contra hne
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x x'
    obtain ⟨y, hy, hyb⟩ := exists_mem_support_frontier p hne
    obtain ⟨z, hz, hyz⟩ := hqc a.1 a.2 x hx x' hx' p hp y hy
    have := hfar z hz y hyb
    rw [SimpleGraph.dist_comm] at this
    omega
  have sa := one_side hfar
  have sb := one_side fun y hy x hx => SimpleGraph.dist_comm (G := Γ) ▸ hfar x hx y hy
  obtain ⟨z, hza, hzb⟩ : ∃ z, ¬(z ∈ a.1 ↔ y₀ ∈ a.1) ∧ ¬(z ∈ b.1 ↔ x₀ ∈ b.1) := by
    obtain ⟨z₁, hz₁⟩ := h₁
    obtain ⟨z₂, hz₂⟩ := h₂
    obtain ⟨z₃, hz₃⟩ := h₃
    obtain ⟨z₄, hz₄⟩ := h₄
    by_cases hy : y₀ ∈ a.1 <;> by_cases hx : x₀ ∈ b.1
    · exact ⟨z₃, by tauto, by tauto⟩
    · exact ⟨z₄, by tauto, by tauto⟩
    · exact ⟨z₁, by tauto, by tauto⟩
    · exact ⟨z₂, by tauto, by tauto⟩
  let Q : Set V := {v | ¬(v ∈ a.1 ↔ y₀ ∈ a.1) ∧ ¬(v ∈ b.1 ↔ x₀ ∈ b.1)}
  obtain ⟨⟨⟨u, w⟩, huw⟩, -, ⟨hua, hub⟩, hw⟩ := Walk.exists_boundary_dart
    (hG.preconnected z y₀).some Q ⟨hza, hzb⟩ (fun h => h.1 Iff.rfl)
  rcases not_and_or.1 hw with h' | h'
  · exact hub (sa u ⟨w, huw, fun h => h' fun h'' => hua (h.trans h'')⟩ x₀ hx₀)
  · exact hua (sb u ⟨w, huw, fun h => h' fun h'' => hub (h.trans h'')⟩ y₀ hy₀)

end WallFamily

end CubeComplex

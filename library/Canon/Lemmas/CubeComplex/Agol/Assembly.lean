/-
Partly glued assemblies of coloured blocks over a median graph.
-/
import Canon.Lemmas.CubeComplex.Agol.ColouringClass
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Lift
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Assemblies of coloured blocks

Agol builds a special cover by gluing coloured blocks along their faces, the face colours in
decreasing order. An assembly at level `j` is a set of blocks with a free action of the group
and finitely many orbits, an equivariant map to the vertices of the median graph, a colouring
of the walls for each block, and lifts of exactly the edges whose wall has colour at least `j`.
For each smaller colour the two sides of every edge see equally many blocks in each class.
-/

open MulAction

universe u

namespace CubeComplex.Agol

variable {G V P W : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G W]

variable (G V P W) in
/-- A group acting on a median graph, with a map of its hyperplanes to the walls of a graph in
which the images of two hyperplanes at one vertex are adjacent. -/
structure GluingSetting where
  /-- The median graph. -/
  X : HalfspaceSystem V P
  /-- The group acts on the graph. -/
  smul_step : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)
  /-- The graph of walls. -/
  Γ : SimpleGraph W
  /-- The group acts on the graph of walls. -/
  smul_adj : ∀ (g : G) {U U'}, Γ.Adj U U' → Γ.Adj (g • U) (g • U')
  /-- The wall of a hyperplane. -/
  wall : P → W
  /-- The map to the walls is equivariant. -/
  wall_smul : ∀ (g : G) p, wall (g • p) = g • wall p
  /-- Different hyperplanes next to one vertex have adjacent walls. -/
  adj_wall : ∀ {v p q}, (∃ w, X.Step v p w) → (∃ w, X.Step v q w) → p ≠ q →
    Γ.Adj (wall p) (wall q)
  /-- The median graph is locally finite. -/
  finite_next : ∀ v, {p | ∃ w, X.Step v p w}.Finite
  /-- The action is proper. -/
  finite_stabilizer : ∀ v : V, (stabilizer G v : Set G).Finite

variable (D : GluingSetting G V P W)

/-- A hyperplane is next to a vertex when an edge there is dual to it. -/
def GluingSetting.NextTo (v : V) (p : P) : Prop :=
  ∃ w, D.X.Step v p w

theorem GluingSetting.adj_of_nextTo {v : V} {p q : P} (hp : D.NextTo v p) (hq : D.NextTo v q)
    (hpq : p ≠ q) : D.Γ.Adj (D.wall p) (D.wall q) :=
  D.adj_wall hp hq hpq

/-- The automorphism of the graph of walls given by a group element. -/
def GluingSetting.wallIso (g : G) : D.Γ ≃g D.Γ where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := ⟨fun h => by simpa using D.smul_adj g⁻¹ h, fun h => D.smul_adj g h⟩

theorem GluingSetting.nextTo_smul (g : G) {v : V} {p : P} (h : D.NextTo v p) :
    D.NextTo (g • v) (g • p) :=
  h.elim fun w hw => ⟨g • w, D.smul_step g hw⟩

/-- A set of coloured blocks glued along the edges whose walls have colour at least `j`. -/
structure Assembly (n j : ℕ) (S : Type u) [MulAction G S] extends D.X.LiftSystem S where
  /-- The group acts freely on the blocks. -/
  free : ∀ {g : G} {s : S}, g • s = s → g = 1
  /-- There are finitely many orbits of blocks. -/
  finite_orbits : Finite (orbitRel.Quotient G S)
  /-- The vertex under a block depends equivariantly on it. -/
  proj_smul : ∀ (g : G) s, proj (g • s) = g • proj s
  /-- The group carries glued edges to glued edges. -/
  next_smul : ∀ (g : G) {s p t}, next s p t → next (g • s) (g • p) (g • t)
  /-- The colouring of the walls seen from a block. -/
  col : S → W → Fin n
  /-- The colouring depends equivariantly on the block. -/
  col_smul : ∀ (g : G) s U, col (g • s) (g • U) = col s U
  /-- Adjacent walls have different colours. -/
  col_ne : ∀ s {U U'}, D.Γ.Adj U U' → col s U ≠ col s U'
  /-- Exactly the edges of colour at least `j` are glued. -/
  next_iff : ∀ s p, (∃ t, next s p t) ↔ (∃ w, D.X.Step (proj s) p w) ∧ j ≤ (col s (D.wall p) : ℕ)
  /-- Glued blocks agree below the wall between them. -/
  agree : ∀ {s p t}, next s p t → LowerAgree D.Γ (D.wall p) (col s) (col t)
  /-- Across every edge of smaller colour each class has as many blocks on either side. -/
  balanced : ∀ {v p w}, D.X.Step v p w → ∀ c : W → Fin n, (c (D.wall p) : ℕ) < j →
    Nat.card {s // proj s = v ∧ LowerAgree D.Γ (D.wall p) c (col s)} =
      Nat.card {s // proj s = w ∧ LowerAgree D.Γ (D.wall p) c (col s)}
  /-- No element but the identity maps a glued cube to itself. -/
  no_cube_fix : ∀ {g : G} {s : S} {Q : Finset P} {l : List P},
    (∀ q ∈ Q, ∃ t, next s q t) → (Q : Set P).Pairwise D.X.Crosses → (∀ q ∈ Q, g • q ∈ Q) →
    toLiftSystem.IsPath s l (g • s) → (∀ q ∈ l, q ∈ Q) → g = 1

variable {D}

namespace Assembly

variable {n j : ℕ} {S : Type u} [MulAction G S] (A : Assembly D n j S)

theorem lowerAgree_smul (g : G) {U : W} {s t : S}
    (h : LowerAgree D.Γ U (A.col s) (A.col t)) :
    LowerAgree D.Γ (g • U) (A.col (g • s)) (A.col (g • t)) := by
  have hs : ∀ r, A.col (g • r) ∘ D.wallIso g = A.col r :=
    fun r => funext fun U => A.col_smul g r U
  refine (lowerAgree_comp_iff D.Γ (D.wallIso g) _ _ U).1 ?_
  rwa [hs, hs]

theorem nextTo_of_next {s t : S} {p : P} (h : A.next s p t) : D.NextTo (A.proj s) p :=
  ⟨_, A.step h⟩

theorem le_col_of_next {s t : S} {p : P} (h : A.next s p t) : j ≤ (A.col s (D.wall p) : ℕ) :=
  ((A.next_iff s p).1 ⟨t, h⟩).2

theorem isPath_smul (g : G) {s t : S} {l : List P} (h : A.IsPath s l t) :
    A.IsPath (g • s) (l.map (g • ·)) (g • t) := by
  induction h with
  | nil => exact HalfspaceSystem.LiftSystem.IsPath.nil _
  | cons hs _ ih => exact HalfspaceSystem.LiftSystem.IsPath.cons (A.next_smul g hs) ih

theorem joined_smul (g : G) {s t : S} (h : A.Joined s t) : A.Joined (g • s) (g • t) :=
  h.elim fun _ hl => ⟨_, A.isPath_smul g hl⟩

/-- The elements that map the component of a block to itself. -/
def compStab (s : S) : Subgroup G where
  carrier := {g | A.Joined s (g • s)}
  one_mem' := by simpa using A.joined_equivalence.refl s
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq, mul_smul]
    exact A.joined_equivalence.trans hg (A.joined_smul g hh)
  inv_mem' {g} hg := by
    have := A.joined_equivalence.symm (A.joined_smul g⁻¹ hg)
    simpa using this

theorem mem_compStab {s : S} {g : G} : g ∈ A.compStab s ↔ A.Joined s (g • s) :=
  Iff.rfl

/-- Finitely many blocks lie over a vertex. -/
theorem finite_fibre (v : V) : {s | A.proj s = v}.Finite := by
  have := A.finite_orbits
  let q : S → orbitRel.Quotient G S := Quotient.mk''
  have hsub : {s | A.proj s = v} ⊆
      ⋃ o : orbitRel.Quotient G S, {s | A.proj s = v ∧ q s = o} :=
    fun s hs => Set.mem_iUnion.2 ⟨q s, hs, rfl⟩
  refine (Set.finite_iUnion fun o => ?_).subset hsub
  rcases Set.eq_empty_or_nonempty {s | A.proj s = v ∧ q s = o} with h | ⟨s, hs, hso⟩
  · simp [h]
  refine ((D.finite_stabilizer v).image (· • s)).subset ?_
  rintro t ⟨ht, hto⟩
  obtain ⟨g, rfl⟩ : ∃ g : G, g • s = t := Quotient.exact' (hto.trans hso.symm)
  exact ⟨g, by rw [SetLike.mem_coe, mem_stabilizer_iff, ← hs, ← A.proj_smul, ht, hs], rfl⟩

/-- A path of glued edges whose hyperplanes cross `p` carries an edge dual to `p` along, and
keeps its class when its colour is below `j`. -/
theorem carry {s t : S} {p : P} {l : List P} (hl : A.IsPath s l t)
    (hcr : ∀ q ∈ l, D.X.Crosses p q) (hp : D.NextTo (A.proj s) p)
    (hlt : (A.col s (D.wall p) : ℕ) < j) :
    D.NextTo (A.proj t) p ∧ A.col t (D.wall p) = A.col s (D.wall p) ∧
      LowerAgree D.Γ (D.wall p) (A.col s) (A.col t) := by
  induction hl with
  | nil => exact ⟨hp, rfl, (lowerAgree_equivalence D.Γ _).refl _⟩
  | @cons r s t q l hrs _ ih =>
    have hpq := hcr q List.mem_cons_self
    obtain ⟨w, hw⟩ := hp
    obtain ⟨x, hx, -⟩ :=
      HalfspaceSystem.exists_step_square (A.step hrs).symm hw hpq.symm
    have hadj := D.adj_of_nextTo (A.nextTo_of_next hrs) ⟨w, hw⟩ hpq.ne.symm
    have hlow : A.col r (D.wall p) < A.col r (D.wall q) :=
      Fin.lt_def.2 (hlt.trans_le (A.le_col_of_next hrs))
    have hagree := (A.agree hrs).of_adj D.Γ hadj hlow
    obtain ⟨h₁, h₂, h₃⟩ := ih (fun q hq => hcr q (List.mem_cons_of_mem _ hq)) ⟨x, hx⟩
      (by rwa [← hagree.apply_eq])
    exact ⟨h₁, h₂.trans hagree.apply_eq.symm, hagree.trans D.Γ h₃⟩

/-- A component does not cross a hyperplane that has colour below `j` at one of its blocks next
to it. -/
theorem side_eq_of_joined {s t : S} {p : P} (hp : D.NextTo (A.proj s) p)
    (hlt : (A.col s (D.wall p) : ℕ) < j) (h : A.Joined s t) :
    D.X.side p (A.proj s) = D.X.side p (A.proj t) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l, hl, hnd, -⟩ := hl.exists_nodup
  by_contra hne
  have hmem : p ∈ l := by_contra fun hmem => hne (hl.proj.side_eq_of_notMem hmem)
  obtain ⟨m, m₂, rfl⟩ := List.append_of_mem hmem
  obtain ⟨a, h₁, h₂⟩ := hl.split
  obtain ⟨hm, -, hdisj⟩ := List.nodup_append.1 hnd
  cases h₂ with
  | cons hab _ =>
    obtain ⟨w, hw⟩ := hp
    have hcr : ∀ q ∈ m, D.X.Crosses p q := fun q hq =>
      HalfspaceSystem.crosses_of_step_path_step hw.symm h₁.proj (A.step hab)
        (fun h => hdisj p h p List.mem_cons_self rfl) hm hq
    have := (A.carry h₁ hcr ⟨w, hw⟩ hlt).2.1
    exact absurd (A.le_col_of_next hab) (by rw [this]; omega)

/-- Two blocks of one component that are next to a hyperplane of colour below `j` are joined by
a path whose hyperplanes cross it. -/
theorem exists_path_crosses {s t : S} {p : P} (hs : D.NextTo (A.proj s) p)
    (hlt : (A.col s (D.wall p) : ℕ) < j) (ht : D.NextTo (A.proj t) p) (h : A.Joined s t) :
    ∃ l, A.IsPath s l t ∧ l.Nodup ∧ ∀ q ∈ l, D.X.Crosses p q := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l, hl, hnd, -⟩ := hl.exists_nodup
  obtain ⟨w, hw⟩ := hs
  obtain ⟨w', hw'⟩ := ht
  exact ⟨l, hl, hnd, fun q hq => HalfspaceSystem.crosses_of_carrier hw hw'
    (A.side_eq_of_joined ⟨w, hw⟩ hlt ⟨_, hl⟩) hl.proj hnd hq⟩

end Assembly

end CubeComplex.Agol

/-
The components of a class of hyperplanes in a prepared system.
-/
import Canon.Lemmas.CubeComplex.Filling.Regions
import Canon.Lemmas.CubeComplex.Filling.System

/-!
# Components of a class

Fix a class of hyperplanes of a prepared system. Two of its hyperplanes crossed by one core lie
in one component. A component absorbs the cores that cross one of its hyperplanes, and its
underlying set is the union of their cores and of the carriers of its hyperplanes. The group
acts on the regions and on the components of the class, and so on the tree that they form; the
stabiliser of an absorbed core fixes the component.

## Main definitions

* `CubeComplex.Filling.Setting.classSet`, `ClassNode`, `classTree`, `classAction`.
* `CubeComplex.Filling.Setting.InComponent`, `Absorbs`, `componentSet`.
-/

open MulAction

universe u

namespace CubeComplex.Filling.Setting

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  (S : Setting V P ι)

/-- The hyperplanes of one class. -/
def classSet (n : ℕ) : Set P :=
  {p | S.cls p = n}

/-- The components of a class. -/
abbrev ClassComponent (n : ℕ) : Type _ :=
  S.X.Component (S.classSet n) S.core

/-- The regions and the components of a class. -/
abbrev ClassNode (n : ℕ) : Type _ :=
  S.X.Region (S.classSet n) ⊕ S.ClassComponent n

/-- The tree of regions and components of a class. -/
abbrev classTree (n : ℕ) : SimpleGraph (S.ClassNode n) :=
  S.X.componentGraph (S.classSet n) S.core

/-- The region of a vertex, as a node. -/
abbrev regionNode (n : ℕ) (v : V) : S.ClassNode n :=
  .inl (S.X.regionOf (S.classSet n) v)

variable {S} {n : ℕ}

/-- A hyperplane is in a component when it is one of those that form it. -/
def InComponent (κ : S.ClassComponent n) (p : P) : Prop :=
  ∃ h : p ∈ S.classSet n ∧ ∃ v w, S.X.Step v p w,
    S.X.componentOf (S.classSet n) S.core ⟨p, h⟩ = κ

/-- A component absorbs the cores that cross one of its hyperplanes. -/
def Absorbs (κ : S.ClassComponent n) (i : ι) : Prop :=
  ∃ p, InComponent κ p ∧ S.CutsCore p i

/-- The carriers of the hyperplanes of a component with the cores that it absorbs. -/
def componentSet (κ : S.ClassComponent n) : Set V :=
  {v | (∃ p w, InComponent κ p ∧ S.X.Step v p w) ∨ ∃ i, Absorbs κ i ∧ v ∈ S.core i}

/-- Every component has a hyperplane. -/
theorem exists_inComponent (κ : S.ClassComponent n) : ∃ p, InComponent κ p :=
  Quot.inductionOn κ fun p => ⟨p.1, p.2, rfl⟩

/-- A hyperplane is in one component only. -/
theorem InComponent.unique {κ κ' : S.ClassComponent n} {p : P} (h : InComponent κ p)
    (h' : InComponent κ' p) : κ = κ' :=
  h.2.symm.trans h'.2

/-- A core absorbed by two components makes them equal. -/
theorem Absorbs.unique {κ κ' : S.ClassComponent n} {i : ι} (h : Absorbs κ i)
    (h' : Absorbs κ' i) : κ = κ' := by
  obtain ⟨p, ⟨hp, rfl⟩, hpi⟩ := h
  obtain ⟨q, ⟨hq, rfl⟩, hqi⟩ := h'
  exact Quot.sound ⟨i, hpi, hqi⟩

/-- A hyperplane of the class crossing an absorbed core is in the component. -/
theorem Absorbs.inComponent {κ : S.ClassComponent n} {i : ι} (h : Absorbs κ i) {p : P}
    (hp : S.cls p = n) (hstep : ∃ v w, S.X.Step v p w) (hpi : S.CutsCore p i) :
    InComponent κ p := by
  obtain ⟨q, ⟨hq, rfl⟩, hqi⟩ := h
  exact ⟨⟨hp, hstep⟩, Quot.sound ⟨i, hpi, hqi⟩⟩

namespace IsPrepared

variable {δ B R : ℕ} (hS : S.IsPrepared G δ B R)
include hS

/-- The group keeps a class. -/
theorem smul_mem_classSet (g : G) {p : P} (hp : p ∈ S.classSet n) : g • p ∈ S.classSet n :=
  (hS.cls_smul g p).trans hp

/-- A translate of a hyperplane crossing a core crosses the translate of the core. -/
theorem cutsCore_smul (g : G) {p : P} {i : ι} (h : S.CutsCore p i) :
    S.CutsCore (g • p) (g • i) := by
  obtain ⟨v, hv, w, hw, hvw⟩ := h
  exact ⟨_, hS.smul_mem_core g i v hv, _, hS.smul_mem_core g i w hw,
    (HalfspaceSystem.side_smul_ne_iff hS.smul_step g p v w).2 hvw⟩

/-- Hyperplanes of one class do not cross. -/
theorem not_crosses {p q : P} (hp : p ∈ S.classSet n) (hq : q ∈ S.classSet n) :
    ¬S.X.Crosses p q := by
  intro h
  obtain ⟨u, ⟨w, hw⟩, ⟨w', hw'⟩⟩ := h.exists_nextTo
  have := hS.far p q h.ne (hp.trans hq.symm) u w u w' hw hw'
  simp at this

/-- The regions and the components of a class form a tree. -/
theorem isTree_classTree : (S.classTree n).IsTree :=
  have := hS.nonempty
  S.X.isTree_componentGraph (fun _ hp _ hq => hS.not_crosses hp hq) hS.convex_core

variable (n)

/-- The action on the regions and the components of a class. -/
@[reducible] def classAction : MulAction G (S.ClassNode n) :=
  let _ := S.X.regionAction (O := S.classSet n) hS.smul_step fun g _ hp =>
    hS.smul_mem_classSet g hp
  let edge : G → S.X.RegionEdge (S.classSet n) → S.X.RegionEdge (S.classSet n) := fun g p =>
    ⟨g • p.1, hS.smul_mem_classSet g p.2.1, p.2.2.elim fun v h => h.elim fun w hw =>
      ⟨g • v, g • w, hS.smul_step g hw⟩⟩
  { smul := fun g => Sum.map (g • ·) (Quot.map (edge g) fun p q h => h.elim fun i hi =>
      ⟨g • i, hS.cutsCore_smul g hi.1, hS.cutsCore_smul g hi.2⟩)
    one_smul := fun x => by
      rcases x with A | κ
      · exact congrArg Sum.inl (one_smul G A)
      · refine Quot.inductionOn κ fun p => congrArg (fun q => Sum.inr (Quot.mk _ q)) ?_
        exact Subtype.ext (one_smul G p.1)
    mul_smul := fun g h x => by
      rcases x with A | κ
      · exact congrArg Sum.inl (mul_smul g h A)
      · refine Quot.inductionOn κ fun p => congrArg (fun q => Sum.inr (Quot.mk _ q)) ?_
        exact Subtype.ext (mul_smul g h p.1) }

variable {n}

/-- The action on regions is that on their vertices. -/
theorem smul_regionNode (g : G) (v : V) :
    letI := hS.classAction n
    g • S.regionNode n v = S.regionNode n (g • v) :=
  rfl

/-- The component of a translate. -/
theorem smul_inComponent (g : G) {κ : S.ClassComponent n} {p : P} (h : InComponent κ p) :
    ∃ κ' : S.ClassComponent n, InComponent κ' (g • p) ∧
      letI := hS.classAction n
      g • (Sum.inr κ : S.ClassNode n) = Sum.inr κ' := by
  obtain ⟨hp, rfl⟩ := h
  exact ⟨_, ⟨⟨hS.smul_mem_classSet g hp.1,
    hp.2.elim fun v h => h.elim fun w hw => ⟨g • v, g • w, hS.smul_step g hw⟩⟩, rfl⟩, rfl⟩

/-- The stabiliser of an absorbed core fixes the component. -/
theorem stabilizer_le_of_absorbs {κ : S.ClassComponent n} {i : ι} (h : Absorbs κ i) :
    letI := hS.classAction n
    stabilizer G i ≤ stabilizer G (Sum.inr κ : S.ClassNode n) := by
  let _ := hS.classAction n
  intro g hg
  obtain ⟨p, hp, hpi⟩ := h
  obtain ⟨κ', hp', hκ'⟩ := hS.smul_inComponent g hp
  have hgi := hS.cutsCore_smul g hpi
  rw [mem_stabilizer_iff.1 hg] at hgi
  rw [mem_stabilizer_iff, hκ', Absorbs.unique ⟨p, hp, hpi⟩ ⟨_, hp', hgi⟩]

/-- A translate of the set of a component is the set of the translate. -/
theorem smul_mem_componentSet (g : G) {κ κ' : S.ClassComponent n}
    (hκ : letI := hS.classAction n; g • (Sum.inr κ : S.ClassNode n) = Sum.inr κ') {v : V}
    (hv : v ∈ componentSet κ) : g • v ∈ componentSet κ' := by
  let _ := hS.classAction n
  have move : ∀ {p}, InComponent κ p → InComponent κ' (g • p) := fun hp => by
    obtain ⟨κ'', hp', h⟩ := hS.smul_inComponent g hp
    exact Sum.inr.inj (hκ.symm.trans h) ▸ hp'
  rcases hv with ⟨p, w, hp, hs⟩ | ⟨i, ⟨p, hp, hpi⟩, hi⟩
  · exact Or.inl ⟨g • p, g • w, move hp, hS.smul_step g hs⟩
  · exact Or.inr ⟨g • i, ⟨g • p, move hp, hS.cutsCore_smul g hpi⟩, hS.smul_mem_core g i v hi⟩

end IsPrepared

end CubeComplex.Filling.Setting

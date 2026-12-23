import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing.PiOneAction.Claims
import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing.PiOneAction.Along

universe u w

namespace PiOneActionBuild

open ContinuousMap GenLoop
open scoped Topology Topology.Homotopy

section Along

variable {N : Type w} {Y : Type u} [TopologicalSpace Y] {y : Y}

/-- `a · c = d` along the loop `a` itself: `c` and `d` have representatives `γ` and `δ`, and
some homotopy `δ ≃ γ` takes the value `a t` on the boundary of the cube at time `t`.
An internal helper. -/
def SMulRelAlong (a : Path y y) (c d : HomotopyGroup N Y y) : Prop :=
  ∃ γ δ : Ω^ N Y y, (⟦γ⟧ : HomotopyGroup N Y y) = c ∧ (⟦δ⟧ : HomotopyGroup N Y y) = d ∧
    HomotopicAlongPath a (Cube.boundary N) δ.1 γ.1

/-- The relation along a loop is the relation along its class. -/
theorem smulRel_iff {α : FundamentalGroup.Concat Y y} {c d : HomotopyGroup N Y y} :
    HomotopyGroup.SMulRel α c d ↔
      ∃ a : Path y y, FundamentalGroup.Concat.mk a = α ∧ SMulRelAlong a c d := by
  constructor
  · rintro ⟨γ, δ, hγ, hδ, h⟩
    obtain ⟨a, ha, h⟩ := homotopicAlong_iff.1 h
    exact ⟨a, ha, γ, δ, hγ, hδ, h⟩
  · rintro ⟨a, ha, γ, δ, hγ, hδ, h⟩
    exact ⟨γ, δ, hγ, hδ, homotopicAlong_iff.2 ⟨a, ha, h⟩⟩

/-- The relation along a loop gives the relation along its class. -/
theorem SMulRelAlong.smulRel {a : Path y y} {c d : HomotopyGroup N Y y}
    (h : SMulRelAlong a c d) : HomotopyGroup.SMulRel (FundamentalGroup.Concat.mk a) c d :=
  smulRel_iff.2 ⟨a, rfl, h⟩

/-- Products along one loop: from `a · c = c'` and `a · d = d'` along the same loop `a` follows
`a · (c * d) = c' * d'` along `a`, by gluing the two homotopies along any coordinate. -/
theorem SMulRelAlong.mul [DecidableEq N] [Nonempty N] {a : Path y y}
    {c c' d d' : HomotopyGroup N Y y} (hc : SMulRelAlong a c c') (hd : SMulRelAlong a d d') :
    SMulRelAlong a (c * d) (c' * d') := by
  obtain ⟨i⟩ := ‹Nonempty N›
  obtain ⟨γ, δ, rfl, rfl, h⟩ := hc
  obtain ⟨γ', δ', rfl, rfl, h'⟩ := hd
  exact ⟨transAt i γ' γ, transAt i δ' δ, HomotopyGroup.mul_spec.symm,
    HomotopyGroup.mul_spec.symm, homotopicAlongPath_transAt i h' h⟩

/-- Products under the graph: if every class `c` has some `d` with `a · c = d` along every loop
`a`, and the graph is functional, then `α · c = c'` and `α · d = d'` give
`α · (c * d) = c' * d'`. -/
theorem smulRel_mul_mul [DecidableEq N] [Nonempty N]
    (hAlong : ∀ (a : Path y y) (c : HomotopyGroup N Y y), ∃ d, SMulRelAlong a c d)
    (hu : ∀ (α : FundamentalGroup.Concat Y y) (c d d' : HomotopyGroup N Y y),
      HomotopyGroup.SMulRel α c d → HomotopyGroup.SMulRel α c d' → d = d')
    {α : FundamentalGroup.Concat Y y} {c c' d d' : HomotopyGroup N Y y}
    (hc : HomotopyGroup.SMulRel α c c') (hd : HomotopyGroup.SMulRel α d d') :
    HomotopyGroup.SMulRel α (c * d) (c' * d') := by
  obtain ⟨a, rfl, hca⟩ := smulRel_iff.1 hc
  obtain ⟨d'', hd''⟩ := hAlong a d
  have h := hu _ d d'' d' hd''.smulRel hd
  subst h
  exact (hca.mul hd'').smulRel

end Along

section Action

variable {Y : Type u} [TopologicalSpace Y] {y : Y} {n : ℕ}
  (t : FundamentalGroup.Concat Y y → π_ (n + 1) Y y → π_ (n + 1) Y y)
  (ht : ∀ α c, HomotopyGroup.SMulRel α c (t α c))
  (hu : HomotopyGroup.SMulRelUnique Y y (n + 1))

include ht hu

/-- The unit acts trivially. -/
theorem t_one (c : π_ (n + 1) Y y) : t 1 c = c :=
  hu 1 c _ _ (ht 1 c) (smulRel_one c)

/-- The action law `(α * β) · c = α · (β · c)`. -/
theorem t_mul (α β : FundamentalGroup.Concat Y y) (c : π_ (n + 1) Y y) :
    t (α * β) c = t α (t β c) :=
  hu _ c _ _ (ht _ c) (smulRel_mul (ht β c) (ht α (t β c)))

/-- `α⁻¹` undoes `α`. -/
theorem t_inv_mul (α : FundamentalGroup.Concat Y y) (c : π_ (n + 1) Y y) :
    t α⁻¹ (t α c) = c := by
  rw [← t_mul t ht hu, inv_mul_cancel, t_one t ht hu]

/-- `α` undoes `α⁻¹`. -/
theorem t_mul_inv (α : FundamentalGroup.Concat Y y) (c : π_ (n + 1) Y y) :
    t α (t α⁻¹ c) = c := by
  rw [← t_mul t ht hu, mul_inv_cancel, t_one t ht hu]

/-- Each `α` acts multiplicatively, given totality along every loop. -/
theorem t_map_mul
    (hAlong : ∀ (a : Path y y) (c : π_ (n + 1) Y y), ∃ d, SMulRelAlong a c d)
    (α : FundamentalGroup.Concat Y y) (c d : π_ (n + 1) Y y) :
    t α (c * d) = t α c * t α d :=
  hu α _ _ _ (ht α (c * d)) (smulRel_mul_mul hAlong hu (ht α c) (ht α d))

omit hu in
/-- The action of one loop class as a group automorphism of `π_(n+1)(Y, y)`. -/
noncomputable def autOf (hu : HomotopyGroup.SMulRelUnique Y y (n + 1))
    (hAlong : ∀ (a : Path y y) (c : π_ (n + 1) Y y), ∃ d, SMulRelAlong a c d)
    (α : FundamentalGroup.Concat Y y) : MulAut (π_ (n + 1) Y y) where
  toFun := t α
  invFun := t α⁻¹
  left_inv := t_inv_mul t ht hu α
  right_inv := t_mul_inv t ht hu α
  map_mul' := t_map_mul t ht hu hAlong α

omit hu in
/-- The named implication. A function `t` whose values lie in the graph `SMulRel`, together
with the functionality of the graph and its totality along every loop, is the action of
`π₁(Y, y)` on `π_(n+1)(Y, y)` by group automorphisms, with the tree's graph. -/
noncomputable def piOneActionOf (hu : HomotopyGroup.SMulRelUnique Y y (n + 1))
    (hAlong : ∀ (a : Path y y) (c : π_ (n + 1) Y y), ∃ d, SMulRelAlong a c d) :
    HomotopyGroup.PiOneAction Y y n where
  act :=
    { toFun := autOf t ht hu hAlong
      map_one' := MulEquiv.ext (t_one t ht hu)
      map_mul' := fun α β => MulEquiv.ext (t_mul t ht hu α β) }
  smulRel := ht

omit hu in
/-- The action of `piOneActionOf` is `t`. -/
theorem piOneActionOf_act_apply (hu : HomotopyGroup.SMulRelUnique Y y (n + 1))
    (hAlong : ∀ (a : Path y y) (c : π_ (n + 1) Y y), ∃ d, SMulRelAlong a c d)
    (α : FundamentalGroup.Concat Y y) (c : π_ (n + 1) Y y) :
    (piOneActionOf t ht hu hAlong).act α c = t α c :=
  rfl

end Action

section AlongForm

variable {Y : Type u} [TopologicalSpace Y] {y : Y} {n : ℕ}

/-- The named implication in the form a collar construction gives: a function `t` such that,
along every loop `a`, `a · c = t [a] c` holds along `a` itself, and a functional graph. -/
noncomputable def piOneActionOfAlong
    (t : FundamentalGroup.Concat Y y → π_ (n + 1) Y y → π_ (n + 1) Y y)
    (ht : ∀ (a : Path y y) c, SMulRelAlong a c (t (FundamentalGroup.Concat.mk a) c))
    (hu : HomotopyGroup.SMulRelUnique Y y (n + 1)) : HomotopyGroup.PiOneAction Y y n :=
  piOneActionOf t
    (fun α c => by
      obtain ⟨a, rfl⟩ := exists_mk α
      exact (ht a c).smulRel)
    hu (fun a c => ⟨_, ht a c⟩)

end AlongForm

end PiOneActionBuild

namespace PiOneActionBuild

open ContinuousMap GenLoop
open scoped Topology Topology.Homotopy

variable {Y : Type u} [TopologicalSpace Y] {y : Y} {n : ℕ}
  (s : Path y y → Ω^ (Fin (n + 1)) Y y → Ω^ (Fin (n + 1)) Y y)
  (hs : ∀ a γ, HomotopicAlongPath a (Cube.boundary (Fin (n + 1))) (s a γ).1 γ.1)
  (hu : HomotopyGroup.SMulRelUnique Y y (n + 1))

/-- Homotopic loops have the same class in the field's `π₁`. -/
theorem concat_mk_eq {a a' : Path y y} (h : a.Homotopic a') :
    FundamentalGroup.Concat.mk a = FundamentalGroup.Concat.mk a' :=
  congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) (Quotient.sound h)

include hs hu in
/-- The class of `s a γ` depends only on the classes of `a` and `γ`. -/
theorem class_rep_eq {a a' : Path y y} {γ γ' : Ω^ (Fin (n + 1)) Y y} (ha : a.Homotopic a')
    (hγ : GenLoop.Homotopic γ γ') :
    (⟦s a γ⟧ : π_ (n + 1) Y y) = ⟦s a' γ'⟧ := by
  have h1 : HomotopyGroup.SMulRel (FundamentalGroup.Concat.mk a) (⟦γ⟧ : π_ (n + 1) Y y)
      ⟦s a γ⟧ := SMulRelAlong.smulRel ⟨γ, s a γ, rfl, rfl, hs a γ⟩
  have h2 : HomotopyGroup.SMulRel (FundamentalGroup.Concat.mk a) (⟦γ⟧ : π_ (n + 1) Y y)
      ⟦s a' γ'⟧ := by
    rw [concat_mk_eq ha, Quotient.sound hγ]
    exact SMulRelAlong.smulRel ⟨γ', s a' γ', rfl, rfl, hs a' γ'⟩
  exact hu _ _ _ _ h1 h2

/-- The action on classes descended from the construction `s`: `[a] · [γ] = [s a γ]`. -/
def tOfRep (α : FundamentalGroup.Concat Y y) (c : π_ (n + 1) Y y) : π_ (n + 1) Y y :=
  Quotient.lift₂ (s₁ := Path.Homotopic.setoid y y) (s₂ := GenLoop.Homotopic.setoid _ y)
    (fun (a : Path y y) (γ : Ω^ (Fin (n + 1)) Y y) => (⟦s a γ⟧ : π_ (n + 1) Y y))
    (fun _ _ _ _ ha hγ => class_rep_eq s hs hu ha hγ)
    (FundamentalGroup.toPath α.unop) c

/-- The value of the descended action on representatives. -/
theorem tOfRep_mk (a : Path y y) (γ : Ω^ (Fin (n + 1)) Y y) :
    tOfRep s hs hu (FundamentalGroup.Concat.mk a) ⟦γ⟧ = ⟦s a γ⟧ :=
  rfl

/-- The descended action lies in the graph along every loop. -/
theorem smulRelAlong_tOfRep (a : Path y y) (c : π_ (n + 1) Y y) :
    SMulRelAlong a c (tOfRep s hs hu (FundamentalGroup.Concat.mk a) c) := by
  induction c using Quotient.inductionOn with
  | h γ => exact ⟨γ, s a γ, rfl, rfl, hs a γ⟩

/-- The action of `π₁(Y, y)` on `π_(n+1)(Y, y)` from a construction on representatives along
each loop and the functionality of the graph. -/
noncomputable def piOneActionOfRep : HomotopyGroup.PiOneAction Y y n :=
  piOneActionOfAlong (tOfRep s hs hu) (smulRelAlong_tOfRep s hs hu) hu

end PiOneActionBuild

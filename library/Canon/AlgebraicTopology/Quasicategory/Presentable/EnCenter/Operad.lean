import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Topological operads with sets of inputs, and their operators

A topological operad is given with a space of operations for every finite set of inputs.  Its
operators are the maps of finite pointed sets with an operation for every element of the target
other than the base point.

## Main definitions

* `TopCat.OperadData`: topological operads.
* `TopCat.OperadData.Operators`: the space of operators from `⟨m⟩` to `⟨n⟩`.
* `TopCat.OperadData.operatorId`, `TopCat.OperadData.operatorComp`: identities and composition.

See more: Ben-Zvi, Francis, Nadler, *Integral transforms and Drinfeld centers*, Section 5.3.
-/

open CategoryTheory

/-- For maps `φ : S → T` and `ψ : T → U` and an element `t` of the fibre of `ψ` over `u`: the fibre
of `φ` over `t` is the fibre over `t` of the map that `φ` induces between the fibres over `u`. -/
def TopCat.OperadData.fiberEquiv {S T U : Type} (φ : S → T) (ψ : T → U) {u : U}
    (t : {t // ψ t = u}) :
    {s // φ s = t.1} ≃ {s : {s // ψ (φ s) = u} // (⟨φ s.1, s.2⟩ : {t // ψ t = u}) = t} where
  toFun s := ⟨⟨s.1, (congrArg ψ s.2).trans t.2⟩, Subtype.ext s.2⟩
  invFun s := ⟨s.1.1, congrArg Subtype.val s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A topological operad, with a space `F(S)` of operations for every finite set `S` of inputs.

A bijection `S ≃ T` relabels the inputs.  Along a map `φ : S → T` an operation with inputs `T` and,
for every `t`, an operation with inputs `φ⁻¹(t)` are composed to one with inputs `S`: the output of
the operation for `t` becomes the input `t`.  Composition is continuous, compatible with
relabelling and associative, and the operation `one` with one input is its unit.

See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §5.3, unnumbered.
See more: ben-zvi-francis-nadler-integral-transforms p.41 -/
structure TopCat.OperadData : Type 1 where
  /-- The space of operations whose set of inputs is `S`. -/
  ops : (S : Type) → [Finite S] → TopCat.{0}
  /-- Relabelling the inputs. -/
  relabel : ∀ {S T : Type} [Finite S] [Finite T], S ≃ T → C(ops S, ops T)
  /-- The unit. -/
  one : ops Unit
  /-- The composite of an operation and operations for its inputs. -/
  comp : ∀ {S T : Type} [Finite S] [Finite T] (φ : S → T),
    ops T → (∀ t, ops {s // φ s = t}) → ops S
  continuous_comp : ∀ {S T : Type} [Finite S] [Finite T] (φ : S → T),
    Continuous fun p : ops T × (∀ t, ops {s // φ s = t}) => comp φ p.1 p.2
  relabel_refl : ∀ {S : Type} [Finite S] (x : ops S), relabel (Equiv.refl S) x = x
  relabel_trans : ∀ {S T U : Type} [Finite S] [Finite T] [Finite U] (e : S ≃ T) (f : T ≃ U)
    (x : ops S), relabel (e.trans f) x = relabel f (relabel e x)
  relabel_comp : ∀ {S S' T T' : Type} [Finite S] [Finite S'] [Finite T] [Finite T'] {φ : S → T}
    {φ' : S' → T'} (e : S ≃ S') (f : T ≃ T') (h : ∀ s, φ' (e s) = f (φ s)) (x : ops T)
    (y : ∀ t, ops {s // φ s = t}),
    relabel e (comp φ x y) = comp φ' (relabel f x) fun t =>
      relabel (e.subtypeEquiv fun s => by rw [h, f.eq_symm_apply]) (y (f.symm t))
  one_comp : ∀ {S : Type} [Finite S] (x : ops S), comp (fun _ : S => ()) one
    (fun _ => relabel (Equiv.subtypeUnivEquiv fun _ => rfl).symm x) = x
  comp_one : ∀ {S : Type} [Finite S] (x : ops S), comp (fun s : S => s) x
    (fun s => relabel (Equiv.ofUnique Unit {t // t = s}) one) = x
  comp_assoc : ∀ {S T U : Type} [Finite S] [Finite T] [Finite U] (φ : S → T) (ψ : T → U)
    (z : ops U) (y : ∀ u, ops {t // ψ t = u}) (x : ∀ t, ops {s // φ s = t}),
    comp φ (comp ψ z y) x = comp (fun s => ψ (φ s)) z fun u =>
      comp (T := {t // ψ t = u}) (fun s : {s // ψ (φ s) = u} => ⟨φ s.1, s.2⟩) (y u) fun t =>
        relabel (TopCat.OperadData.fiberEquiv φ ψ t) (x t.1)

namespace TopCat.OperadData
variable (F : OperadData)

theorem comp_congr {S T : Type} [Finite S] [Finite T] {φ : S → T} {x : F.ops T}
    {y y' : ∀ t, F.ops {s // φ s = t}} (h : ∀ t, y t = y' t) : F.comp φ x y = F.comp φ x y' := by
  rw [funext h]

/-- The mapping space `∐_{f : J_∗ → I_∗} ∏_{i ∈ I} F(f⁻¹{i})` of the category of operators.
See more: Ben-Zvi–Francis–Nadler, Integral transforms and Drinfeld centers, §5.3, unnumbered. -/
abbrev Operators (m n : ℕ) : Type :=
  Σ f : FinPointed.of m ⟶ FinPointed.of n,
    ∀ i : {i : Option (Fin n) // i ≠ none}, F.ops {j // f.hom.toFun j = i.1}

/-- The identity operator: the identity map with the unit over every element. -/
def operatorId (n : ℕ) : F.Operators n n :=
  ⟨𝟙 (FinPointed.of n), fun i =>
    F.relabel (Equiv.ofUnique Unit {j // j = i.1}) F.one⟩

/-- Composition of operators: over `k`, the operation of `y` over `k` is composed with those of `x`
over the elements that `y` sends to `k`. -/
def operatorComp {l m n : ℕ} (x : F.Operators l m) (y : F.Operators m n) : F.Operators l n :=
  ⟨x.1 ≫ y.1, fun k => F.comp (S := {j // (x.1 ≫ y.1).hom.toFun j = k.1})
    (T := {i // y.1.hom.toFun i = k.1}) (fun j => ⟨x.1.hom.toFun j.1, j.2⟩) (y.2 k) fun i =>
      F.relabel (fiberEquiv x.1.hom.toFun y.1.hom.toFun i)
        (x.2 ⟨i.1, fun h => k.2 (by rw [← i.2, h]; exact y.1.hom.map_point)⟩)⟩

end TopCat.OperadData

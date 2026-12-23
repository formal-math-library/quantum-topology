import Canon.AlgebraicTopology.HomotopyColimit.InjectionMonoid
import Canon.CategoryTheory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.PUnit
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Defs

open CategoryTheory

namespace FinInjOmega

/-- There is no injection `ω → (n)`: `I_ω(ω, (n)) = ∅`. -/
theorem isEmpty_omega_hom_fin (n : ℕ) : IsEmpty (omega ⟶ fin n) :=
  ⟨fun f ↦ not_injective_infinite_finite _ (show ℕ ↪ Fin n from f).injective⟩

/-- The empty set `(0)` is an object of `I_ω`, and it is initial. -/
theorem nonempty_isInitial_fin_zero : Nonempty (Limits.IsInitial (fin 0)) :=
  ⟨Limits.IsInitial.ofUniqueHom (fun _ ↦ show Fin 0 ↪ _ from ⟨Fin.elim0, fun a ↦ a.elim0⟩)
    fun _ _ ↦ Function.Embedding.ext fun a ↦ a.elim0⟩

/-- `I_ω((2), (1)) = ∅`: the morphisms are only the injective maps. -/
theorem isEmpty_fin_two_hom_fin_one : IsEmpty (fin 2 ⟶ fin 1) :=
  ⟨fun f ↦ by simpa using Fintype.card_le_of_embedding (show Fin 2 ↪ Fin 1 from f)⟩

end FinInjOmega

namespace FinInj

/-- `j : I ↪ I_ω` is full and faithful. -/
theorem toFinInjOmega_full_faithful : toFinInjOmega.Full ∧ toFinInjOmega.Faithful :=
  ⟨⟨fun f ↦ ⟨f, rfl⟩⟩, ⟨fun h ↦ h⟩⟩

/-- `j` misses `ω` and `(0)`. -/
theorem toFinInjOmega_obj_ne (a : FinInj) :
    toFinInjOmega.obj a ≠ .omega ∧ toFinInjOmega.obj a ≠ .fin 0 :=
  ⟨fun h ↦ (by cases h), fun h ↦ a.pos.ne' (FinInjOmega.fin.inj h)⟩

end FinInj

namespace InjectionMonoid

/-- The shift `n ↦ n + 1`, an element of `M`. -/
def shift : InjectionMonoid := ⟨(Nat.succ : ℕ → ℕ), Nat.succ_injective⟩

/-- The shift is not invertible in `M`: `M` is not a group. -/
theorem not_isUnit_shift : ¬ IsUnit shift := by
  rintro ⟨u, hu⟩
  have h : (shift * u.inv).1 0 = (1 : InjectionMonoid).1 0 := by
    rw [← hu]; exact congrArg (fun v : InjectionMonoid ↦ v.1 0) u.val_inv
  exact Nat.succ_ne_zero _ h

/-- A non-injective self-map of `ω` is not in `M`. -/
theorem const_not_mem :
    (fun _ ↦ 0 : Function.End ℕ) ∉ Function.End.injectiveSubmonoid ℕ :=
  fun h ↦ Nat.zero_ne_one ((show Function.Injective (fun _ ↦ 0 : ℕ → ℕ) from h)
    (show (fun _ ↦ 0 : ℕ → ℕ) 0 = (fun _ ↦ 0 : ℕ → ℕ) 1 from rfl))

/-- Distinct permutations of `ω` give distinct elements of `M`. -/
theorem ofPerm_injective : Function.Injective ofPerm :=
  fun _ _ h ↦ Equiv.ext fun n ↦ congrArg (fun v : InjectionMonoid ↦ v.1 n) h

/-- `i : BM → I_ω` is full and faithful: `M = I_ω(ω, ω)`. -/
theorem toFinInjOmega_full_faithful : toFinInjOmega.Full ∧ toFinInjOmega.Faithful :=
  ⟨⟨fun f ↦ ⟨⟨⇑(show ℕ ↪ ℕ from f), (show ℕ ↪ ℕ from f).injective⟩, rfl⟩⟩,
    ⟨fun h ↦ Subtype.ext (congrArg (fun e : ℕ ↪ ℕ ↦ (e : ℕ → ℕ)) h)⟩⟩

/-- `i` sends the shift to a non-isomorphism of `ω`: it is injective but misses `0`. -/
theorem not_isIso_toFinInjOmega_map_shift :
    ¬ IsIso (toFinInjOmega.map (X := SingleObj.star _) (Y := SingleObj.star _) shift) := by
  intro h
  let f := toFinInjOmega.map (X := SingleObj.star _) (Y := SingleObj.star _) shift
  obtain ⟨m, hm⟩ : ∃ m, (show ℕ ↪ ℕ from f) m = 0 :=
    ⟨(show ℕ ↪ ℕ from inv f) 0, congrArg (fun e : ℕ ↪ ℕ ↦ e 0) (IsIso.inv_hom_id f)⟩
  exact Nat.succ_ne_zero m hm

end InjectionMonoid

namespace PointedTopCat

/-- The action of the shift on `X^∞`, as a map of spaces. -/
noncomputable abbrev shiftAction (X : PointedTopCat.{0}) :
    X.infinitePowerAction.V ⟶ X.infinitePowerAction.V :=
  X.infinitePowerAction.ρ InjectionMonoid.shift

/-- The shift acts on `X^∞` by `(x₀, x₁, …) ↦ (*, x₀, x₁, …)`. -/
theorem infinitePowerAction_shift (X : PointedTopCat.{0}) (x : X.InfinitePower) (i : ℕ) :
    (show X.InfinitePower from shiftAction X x).1 0 = X.pt ∧
      (show X.InfinitePower from shiftAction X x).1 (i + 1) = x.1 i :=
  ⟨Function.extend_apply' (f := Nat.succ) x.1 (fun _ ↦ X.pt) 0
      fun ⟨a, ha⟩ ↦ Nat.succ_ne_zero a ha,
    Nat.succ_injective.extend_apply x.1 (fun _ ↦ X.pt) i⟩

/-- `(S⁰)^∞` is discrete (colimit topology; the product topology would not be). -/
theorem discreteTopology_infinitePower_bool :
    DiscreteTopology (PointedTopCat.of Bool false).InfinitePower :=
  discreteTopology_iff_forall_isOpen.2 fun _ ↦ isOpen_coinduced.2
    (@isOpen_discrete _ _ (show DiscreteTopology (Σ n, Fin n → Bool) from inferInstance) _)

end PointedTopCat

/-- `B` of the trivial monoid is equivalent to the terminal category. -/
theorem SingleObj.equivalent_punit :
    Equivalent (SingleObj PUnit.{1}) (Discrete PUnit.{1}) :=
  ⟨Functor.star _, (Functor.const _).obj (SingleObj.star _),
    ⟨NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl⟩, ⟨Functor.punitExt _ _⟩⟩

/-- `B` of a nontrivial monoid is not the terminal category: the two endomorphisms of the object
of `B(ℤ/2)` stay distinct. -/
theorem CategoryTheory.SingleObj.not_equivalent_punit_zmod_two :
    ¬ Equivalent (SingleObj (Multiplicative (ZMod 2))) (Discrete PUnit.{1}) := by
  rintro ⟨F, G, ⟨e⟩, -⟩
  have := Functor.Faithful.of_comp_iso e
  have h := F.map_injective (X := SingleObj.star _) (Y := SingleObj.star _)
    (a₁ := (1 : Multiplicative (ZMod 2))) (a₂ := Multiplicative.ofAdd 1) (Subsingleton.elim _ _)
  exact absurd (congrArg Multiplicative.toAdd h) (by decide)

namespace AliasAgreement.Delooping

/-- The one-object category `D_M` of a monoid `M` agrees with Mathlib's `SingleObj M`:
it has exactly one object, its endomorphisms are the elements of `M`, the identity is `1`,
and composition is the multiplication of `M` (in diagrammatic order, `f ≫ g = g * f`). -/
theorem singleObj_agreement (M : Type*) [Monoid M] :
    Nonempty (Unique (CategoryTheory.SingleObj M)) ∧
      (SingleObj.star M ⟶ SingleObj.star M) = M ∧
      ((𝟙 (SingleObj.star M) : SingleObj.star M ⟶ SingleObj.star M) : M) = 1 ∧
      ∀ f g : SingleObj.star M ⟶ SingleObj.star M, ((f ≫ g : SingleObj.star M ⟶ _) : M) =
        (g : M) * (f : M) :=
  ⟨⟨⟨⟨SingleObj.star M⟩, fun _ ↦ rfl⟩⟩, rfl, rfl, fun _ _ ↦ rfl⟩

end AliasAgreement.Delooping

namespace DuggerIOmegaChecks

/-- The object `(1)` of Dugger's `I_ω`. -/
abbrev one : DuggerIOmega := ⟨.fin 1, Nat.one_pos⟩

/-- The object `(2)` of Dugger's `I_ω`. -/
abbrev two : DuggerIOmega := ⟨.fin 2, Nat.two_pos⟩

end DuggerIOmegaChecks

namespace FinInjOmega

/-- Dugger's `I_ω` (objects `(n)`, `n ≥ 1`, and `ω`) has no initial object: `(1)` has two maps
to `(2)`, `(n)` for `n ≥ 2` has none to `(1)`, and `ω` has none to `(1)`. Paired with
`hasInitial_finInjOmega`: the two categories differ exactly by `(0) = ∅`.
Catalogue: ht-def-the-category-i-of-finite-sets-and-monomorphisms. -/
theorem not_hasInitial_duggerIOmega : ¬ Limits.HasInitial DuggerIOmega := by
  have key : ∀ X : DuggerIOmega, Limits.IsInitial X → False := by
    rintro ⟨(_ | _ | n) | _, hX⟩ hI
    · exact lt_irrefl 0 hX
    · let f : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
      let g : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b⟩
      have h := hI.hom_ext (Y := DuggerIOmegaChecks.two)
        (ObjectProperty.homMk f) (ObjectProperty.homMk g)
      have h' : (0 : Fin 2) = 1 := congrArg (fun k ↦ (show Fin 1 ↪ Fin 2 from k.hom) 0) h
      exact absurd h' (by decide)
    · have e : Fin (n + 2) ↪ Fin 1 := (hI.to DuggerIOmegaChecks.one).hom
      have := Fintype.card_le_of_embedding e
      simp at this
    · exact not_injective_infinite_finite _
        (show ℕ ↪ Fin 1 from (hI.to DuggerIOmegaChecks.one).hom).injective
  exact fun _ ↦ key _ Limits.initialIsInitial

/-- `(0) = ∅` is initial in Canon's `I_ω` (not in Dugger's): `FinInjOmega` has an initial
object, against `not_hasInitial_duggerIOmega`. The object is the one of
`nonempty_isInitial_fin_zero`.
Catalogue: ht-def-the-category-i-of-finite-sets-and-monomorphisms. -/
theorem hasInitial_finInjOmega : Limits.HasInitial FinInjOmega :=
  nonempty_isInitial_fin_zero.elim fun h ↦ h.hasInitial

end FinInjOmega

namespace FinInj

/-- Every object in the image of `j : I ↪ I_ω` is one of Dugger's: `j` lands in `DuggerIOmega`.
Catalogue: ht-con-inclusion-j-i-i. -/
theorem toFinInjOmega_isDugger (a : FinInj) : FinInjOmega.IsDugger (toFinInjOmega.obj a) :=
  a.pos

/-- `j` into Dugger's `I_ω`, followed by the inclusion of Dugger's `I_ω` into Canon's, is `j`.
Catalogue: ht-con-inclusion-j-i-i. -/
theorem toDuggerIOmega_comp_ι :
    toDuggerIOmega ⋙ ObjectProperty.ι FinInjOmega.IsDugger = toFinInjOmega :=
  rfl

/-- `j : I ↪ I_ω` into Dugger's `I_ω` is full and faithful.
Catalogue: ht-con-inclusion-j-i-i. -/
theorem toDuggerIOmega_full_faithful : toDuggerIOmega.Full ∧ toDuggerIOmega.Faithful :=
  ⟨⟨fun f ↦ ⟨f.hom, rfl⟩⟩, ⟨fun h ↦ congrArg (fun f ↦ f.hom) h⟩⟩

end FinInj

namespace InjectionMonoid

/-- `i : BM → I_ω` into Dugger's `I_ω`, followed by the inclusion into Canon's, is `i`.
Catalogue: ht-con-inclusion-i-bm-i. -/
theorem toDuggerIOmega_comp_ι :
    toDuggerIOmega ⋙ ObjectProperty.ι FinInjOmega.IsDugger = toFinInjOmega :=
  rfl

end InjectionMonoid

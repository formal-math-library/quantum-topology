/-
Maps and derivations of a prefactorization algebra of elements.
-/
import Canon.FieldTheory.TranslationAction
import Canon.FieldTheory.WeissDescent

/-!
# Derivations of prefactorization algebras of elements

A linear map of the module in which the values of a prefactorization algebra of elements are cut
out gives maps of those values that it keeps; when it obeys the Leibniz rule on the elements they
form a derivation.

## Main definitions

* `PrefactorizationAlgebra.IsAlgebraOfElements.map`: the maps of the values.
* `PrefactorizationAlgebra.IsAlgebraOfElements.derivation`: the derivation.
* `PrefactorizationAlgebra.IsAlgebraOfElements.derivationOn`: the derivation of a function that is
  linear on the elements only.
-/

open TopologicalSpace

noncomputable section

universe u v w

namespace PrefactorizationAlgebra.IsAlgebraOfElements

section Map

variable {R : Type*} [CommRing R] {X : Type w} [TopologicalSpace X] {V : Type u} [AddCommGroup V]
  [Module R V] {F : PrefactorizationAlgebra.{v} R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] V}
  {S : Opens X → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}
  (hF : F.IsAlgebraOfElements e S one mul d)
include hF

/-- The elements of an open in a degree are its elements in the module. -/
theorem apply_mem (U : Opens X) (p : ℤ) (a : (F.obj U).X p) : e U p a ∈ S U p :=
  hF.range_eq U p ▸ Set.mem_range_self a

/-- A function that takes the elements of one open and degree linearly to those of another, as a map
of the values. -/
def mapOn (D : V → V) {U W : Opens X} {p q : ℤ} (h : ∀ a ∈ S U p, D a ∈ S W q)
    (hadd : ∀ a ∈ S U p, ∀ b ∈ S U p, D (a + b) = D a + D b)
    (hsmul : ∀ (c : R), ∀ a ∈ S U p, D (c • a) = c • D a) : (F.obj U).X p →ₗ[R] (F.obj W).X q :=
  have H : ∀ a, ∃ b, e W q b = D (e U p a) := fun a => by
    have h1 := h _ (hF.apply_mem U p a)
    rwa [← hF.range_eq] at h1
  IsLinearMap.mk' (fun a => (H a).choose)
    ⟨fun a b => hF.injective W q (by
      rw [(H _).choose_spec, map_add, hadd _ (hF.apply_mem U p a) _ (hF.apply_mem U p b), map_add,
        (H a).choose_spec, (H b).choose_spec]),
    fun c a => hF.injective W q (by
      rw [(H _).choose_spec, map_smul, hsmul c _ (hF.apply_mem U p a), map_smul,
        (H a).choose_spec])⟩

/-- The map of the values is the given function on the elements. -/
theorem mapOn_apply (D : V → V) {U W : Opens X} {p q : ℤ} (h : ∀ a ∈ S U p, D a ∈ S W q)
    (hadd : ∀ a ∈ S U p, ∀ b ∈ S U p, D (a + b) = D a + D b)
    (hsmul : ∀ (c : R), ∀ a ∈ S U p, D (c • a) = c • D a) (a : (F.obj U).X p) :
    e W q (hF.mapOn D h hadd hsmul a) = D (e U p a) :=
  Exists.choose_spec (p := fun b => e W q b = D (e U p a)) _

/-- A linear map that takes the elements of one open and degree to those of another, as a map of
the values. -/
def map (D : V →ₗ[R] V) {U W : Opens X} {p q : ℤ} (h : ∀ a ∈ S U p, D a ∈ S W q) :
    (F.obj U).X p →ₗ[R] (F.obj W).X q :=
  hF.mapOn D h (fun a _ b _ => map_add D a b) fun c a _ => map_smul D c a

/-- The map of the values is the given one on the elements. -/
theorem map_apply (D : V →ₗ[R] V) {U W : Opens X} {p q : ℤ} (h : ∀ a ∈ S U p, D a ∈ S W q)
    (a : (F.obj U).X p) : e W q (hF.map D h a) = D (e U p a) :=
  hF.mapOn_apply D h _ _ a

end Map

section Derivation

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X] {V : Type*} [AddCommGroup V]
  [Module R V] {F : PrefactorizationAlgebra.{v} R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] V}
  {S : Opens X → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}
  (hF : F.IsAlgebraOfElements e S one mul d) {k : ℤ}
include hF

/-- **The derivation of a function** of degree `k` that is linear on the elements of each open and
degree and obeys the Leibniz rule for those of disjoint opens. -/
def derivationOn (D : V → V) (hD : ∀ U p, ∀ a ∈ S U p, D a ∈ S U (p + k))
    (hadd : ∀ U p, ∀ a ∈ S U p, ∀ b ∈ S U p, D (a + b) = D a + D b)
    (hsmul : ∀ U p (c : R), ∀ a ∈ S U p, D (c • a) = c • D a)
    (hmul : ∀ U W, Disjoint U W → ∀ p q, ∀ a ∈ S U p, ∀ b ∈ S W q,
      D (mul a b) = mul (D a) b + (k * p).negOnePow • mul a (D b)) : F.Derivation k where
  app U p q h := hF.mapOn D (fun a ha => h ▸ hD U p a ha) (hadd U p) (hsmul U p)
  app_extend {U W} hUW p q h a := hF.injective W q <| by
    rw [hF.mapOn_apply, hF.map_extend, hF.map_extend, hF.mapOn_apply]
  app_mul {U U' W} hU hU' hd p q r s hr hs a b := hF.injective W s <| by
    rw [hF.mapOn_apply, hF.map_mul, hmul U U' hd p q _ (hF.apply_mem U p a) _ (hF.apply_mem U' q b),
      map_add, hF.map_mul, hF.mapOn_apply, Units.smul_def, Units.smul_def, map_zsmul, hF.map_mul,
      hF.mapOn_apply]

/-- The derivation is the given function on the elements. -/
theorem derivationOn_app (D : V → V) (hD : ∀ U p, ∀ a ∈ S U p, D a ∈ S U (p + k))
    (hadd : ∀ U p, ∀ a ∈ S U p, ∀ b ∈ S U p, D (a + b) = D a + D b)
    (hsmul : ∀ U p (c : R), ∀ a ∈ S U p, D (c • a) = c • D a)
    (hmul : ∀ U W, Disjoint U W → ∀ p q, ∀ a ∈ S U p, ∀ b ∈ S W q,
      D (mul a b) = mul (D a) b + (k * p).negOnePow • mul a (D b)) (U : Opens X) {p q : ℤ}
    (h : p + k = q) (a : (F.obj U).X p) :
    e U q ((hF.derivationOn D hD hadd hsmul hmul).app U h a) = D (e U p a) :=
  hF.mapOn_apply D (fun a ha => h ▸ hD U p a ha) (hadd U p) (hsmul U p) a

/-- **The derivation of a linear map** of degree `k` that obeys the Leibniz rule on the elements of
each open. -/
def derivation (D : V →ₗ[R] V) (hD : ∀ U p, ∀ a ∈ S U p, D a ∈ S U (p + k))
    (hmul : ∀ U p q, ∀ a ∈ S U p, ∀ b ∈ S U q,
      D (mul a b) = mul (D a) b + (k * p).negOnePow • mul a (D b)) : F.Derivation k :=
  have hS : ∀ {U W : Opens X}, U ≤ W → ∀ {p : ℤ}, ∀ a ∈ S U p, a ∈ S W p := fun {U W} h p a ha => by
    obtain ⟨a, rfl⟩ := (hF.range_eq U p).symm ▸ ha
    exact hF.map_extend h p a ▸ hF.apply_mem W p _
  hF.derivationOn D hD (fun _ _ a _ b _ => map_add D a b) (fun _ _ c a _ => map_smul D c a)
    fun U W _ p q a ha b hb => hmul (U ⊔ W) p q a (hS le_sup_left a ha) b (hS le_sup_right b hb)

/-- The derivation is the given map on the elements. -/
theorem derivation_app (D : V →ₗ[R] V) (hD : ∀ U p, ∀ a ∈ S U p, D a ∈ S U (p + k))
    (hmul : ∀ U p q, ∀ a ∈ S U p, ∀ b ∈ S U q,
      D (mul a b) = mul (D a) b + (k * p).negOnePow • mul a (D b)) (U : Opens X) {p q : ℤ}
    (h : p + k = q) (a : (F.obj U).X p) :
    e U q ((hF.derivation D hD hmul).app U h a) = D (e U p a) :=
  hF.map_apply D (fun a ha => h ▸ hD U p a ha) a

end Derivation

end PrefactorizationAlgebra.IsAlgebraOfElements

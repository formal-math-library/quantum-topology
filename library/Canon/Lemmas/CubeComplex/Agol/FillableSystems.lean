/-
The properties that Agol's induction carries through the fillings.
-/
import Canon.Lemmas.CubeComplex.Agol.Separable
import Canon.Lemmas.CubeComplex.Agol.ProperCofiniteSystem

/-!
# Cubulation and separability as a fillable pair

For word-hyperbolic groups, having a proper cofinite halfspace system and having separable
quasiconvex subgroups are invariant under isomorphism and pass to quasiconvex subgroups; the
second passes to overgroups of finite index and gives residual finiteness. So they form a
fillable pair as soon as some filling below each threshold is cubulated and deep cubulated
fillings keep quasiconvex subgroups separable. Then Agol's induction applies to every group of a
halfspace system.

## Main results

* `CubeComplex.Agol.isFillable_hasProperCofiniteSystem`
* `CubeComplex.Agol.hasSeparableQuasiconvexSubgroups_of_fillings`
-/

open MulAction DehnFilling

universe u

namespace CubeComplex.Agol

/-- Cubulation and separable quasiconvex subgroups form a fillable pair, given the two theorems
on their fillings. -/
theorem isFillable_hasProperCofiniteSystem
    (hbelow : ∀ {H : Type u} [Group H] {α : Type u} [MulAction H α]
      [Finite (orbitRel.Quotient H α)], Group.IsWordHyperbolic H → HasProperCofiniteSystem H →
      (∀ T : Set H, T.Finite → Subgroup.closure T = ⊤ →
        ∀ a : α, (stabilizer H a).IsQuasiconvex T) →
      (∀ a b : α, a ≠ b → ((stabilizer H a ⊓ stabilizer H b : Subgroup H) : Set H).Finite) →
      (∀ a : α, Group.HasSeparableQuasiconvexSubgroups (stabilizer H a)) →
      ∀ F : α → Subgroup H, IsFillingFamily H F →
        ∃ N : α → Subgroup H, IsFillingFamily H N ∧ (∀ a, N a ≤ F a) ∧
          ∀ (K : Subgroup H) [K.Normal], K = ⨆ a, N a → Group.IsWordHyperbolic (H ⧸ K) →
            HasProperCofiniteSystem (H ⧸ K))
    (hdeep : ∀ {H : Type u} [Group H] {α : Type u} [MulAction H α]
      [Finite (orbitRel.Quotient H α)], Group.IsWordHyperbolic H → HasProperCofiniteSystem H →
      Group.HasSeparableQuasiconvexSubgroups H →
      (∀ T : Set H, T.Finite → Subgroup.closure T = ⊤ →
        ∀ a : α, (stabilizer H a).IsQuasiconvex T) →
      (∀ a b : α, a ≠ b → ((stabilizer H a ⊓ stabilizer H b : Subgroup H) : Set H).Finite) →
      ∃ D : α → Subgroup H, IsFillingFamily H D ∧
        ∀ N : α → Subgroup H, IsFillingFamily H N → (∀ a, N a ≤ D a) →
          ∀ (K : Subgroup H) [K.Normal], K = ⨆ a, N a → Group.IsWordHyperbolic (H ⧸ K) →
            HasProperCofiniteSystem (H ⧸ K) → Group.HasSeparableQuasiconvexSubgroups (H ⧸ K)) :
    IsFillable.{u} (fun H _ => HasProperCofiniteSystem H)
      fun H _ => Group.HasSeparableQuasiconvexSubgroups H where
  residuallyFinite hH h := h.residuallyFinite hH
  amb_of_mulEquiv _ h e := h.of_mulEquiv e.symm
  good_of_mulEquiv hH h e := h.of_mulEquiv hH e
  amb_subgroup hH h hT hTg _ hK := h.subgroup hH hT hTg hK
  good_subgroup hH h hT hTg _ hK := h.subgroup hH hT hTg hK
  good_of_finiteIndex hH _ _ h := h.of_finiteIndex hH
  exists_filling_below := hbelow
  exists_deep := hdeep

/-- **Agol's induction.** Given a fillable pair made of cubulation and separability, every
word-hyperbolic group acting properly and cofinitely on a halfspace system has separable
quasiconvex subgroups. -/
theorem hasSeparableQuasiconvexSubgroups_of_fillings
    (hfill : IsFillable.{u} (fun H _ => HasProperCofiniteSystem H)
      fun H _ => Group.HasSeparableQuasiconvexSubgroups H)
    {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] (X : HalfspaceSystem V P)
    (hG : Group.IsWordHyperbolic G)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) [Nonempty V]
    [Finite (orbitRel.Quotient G V)] (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (hused : ∀ p, ∃ v w, X.Step v p w) :
    Group.HasSeparableQuasiconvexSubgroups G :=
  hasSeparableQuasiconvexSubgroups_of_isFillable hfill
    (fun _ V P _ _ _ Y _ hstep hne hfin hnext hstab hused =>
      ⟨V, P, inferInstance, inferInstance, Y, hstep, hne, hfin, hnext, hstab, hused⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h) hG hstep hnext hstab hused

end CubeComplex.Agol

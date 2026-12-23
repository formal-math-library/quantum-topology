/-
The colouring theory with a disjoint union of two sets of colours is a direct sum.
-/
import Canon.Bordism.DirectSum
import Canon.Lemmas.Bordism.Colouring

/-!
# The colouring theory of a disjoint union of sets of colours

The colouring theory with colours `κ ⊕ κ'` is a direct sum of the colouring theories with colours
`κ` and with colours `κ'`.  The projections restrict a function on the colourings to the
colourings with colours in one of the two sets, and the inclusions extend a function by zero.

## Main results

* `BordismB.Colouring.restrictColours`, `BordismB.Colouring.extendColours`: restriction and
  extension by zero along an injective map of colours.
* `BordismB.isDirectSum_colouringTQFT_sum`: the colouring theory with colours `κ ⊕ κ'` is a direct
  sum of the colouring theories with colours `κ` and `κ'`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

variable {m : ℕ} {κ κ' ν : Type}

namespace Colouring

variable (k : Type u) [CommRing k]

/-- Restriction of a function on the colourings with colours `ν` to the colourings with colours
`κ`, along a map `j : κ → ν` of colours. -/
def restrictColours (j : κ → ν) (M : ClosedOrientedManifold m) :
    (LocallyConstant M.carrier ν → k) →ₗ[k] (LocallyConstant M.carrier κ → k) :=
  LinearMap.funLeft k k (LocallyConstant.map j)

/-- Extension by zero of a function on the colourings with colours `κ` to the colourings with
colours `ν`, along a map `j : κ → ν` of colours. -/
def extendColours (j : κ → ν) (M : ClosedOrientedManifold m) :
    (LocallyConstant M.carrier κ → k) →ₗ[k] (LocallyConstant M.carrier ν → k) :=
  Function.ExtendByZero.linearMap k (LocallyConstant.map j)

variable {k}

/-- Composition with an injective map of colours is injective on colourings. -/
theorem map_injective {j : κ → ν} (hj : Function.Injective j) (M : ClosedOrientedManifold m) :
    Function.Injective (LocallyConstant.map j : LocallyConstant M.carrier κ → _) :=
  fun _ _ h => LocallyConstant.ext fun x => hj (LocallyConstant.congr_fun h x)

/-- The extension by zero of a function along an injective map of colours, at a colouring
composed with the map of colours, is the value of the function at the colouring. -/
theorem extendColours_apply_map {j : κ → ν} (hj : Function.Injective j)
    (M : ClosedOrientedManifold m) (g : LocallyConstant M.carrier κ → k)
    (c : LocallyConstant M.carrier κ) :
    extendColours k j M g (c.map j) = g c :=
  (map_injective hj M).extend_apply g 0 c

/-- The extension by zero of a function vanishes at the colourings which are not composed with
the map of colours. -/
theorem extendColours_apply_of_forall_ne (j : κ → ν)
    (M : ClosedOrientedManifold m) (g : LocallyConstant M.carrier κ → k)
    (c : LocallyConstant M.carrier ν) (hc : ∀ c', LocallyConstant.map j c' ≠ c) :
    extendColours k j M g c = 0 :=
  Function.extend_apply' g (0 : LocallyConstant M.carrier ν → k) c fun ⟨c', h⟩ => hc c' h

/-- Restriction of colours is compatible with the comparison maps for a disjoint union. -/
theorem restrictColours_comp_tensorMap (j : κ → ν) (M N : ClosedOrientedManifold m) :
    restrictColours k j (M.sum N) ∘ₗ tensorMap k ν M N =
      tensorMap k κ M N ∘ₗ TensorProduct.map (restrictColours k j M) (restrictColours k j N) := by
  refine TensorProduct.ext' fun f g => ?_
  funext c
  rfl

/-- Extension of colours by zero is compatible with the comparison maps for a disjoint union. -/
theorem extendColours_comp_tensorMap {j : κ → ν} (hj : Function.Injective j)
    (M N : ClosedOrientedManifold m) :
    extendColours k j (M.sum N) ∘ₗ tensorMap k κ M N =
      tensorMap k ν M N ∘ₗ TensorProduct.map (extendColours k j M) (extendColours k j N) := by
  refine TensorProduct.ext' fun f g => ?_
  funext c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, tensorMap_tmul]
  by_cases hc : ∃ c', LocallyConstant.map j c' = c
  · obtain ⟨c', rfl⟩ := hc
    rw [extendColours_apply_map hj, tensorMap_tmul]
    have h1 : (sumEquiv ν M N (c'.map j)).1 = (sumEquiv κ M N c').1.map j := rfl
    have h2 : (sumEquiv ν M N (c'.map j)).2 = (sumEquiv κ M N c').2.map j := rfl
    rw [h1, h2, extendColours_apply_map hj, extendColours_apply_map hj]
  · rw [extendColours_apply_of_forall_ne j _ _ c fun c' h => hc ⟨c', h⟩]
    by_cases h1 : ∃ a, LocallyConstant.map j a = (sumEquiv ν M N c).1
    · by_cases h2 : ∃ b, LocallyConstant.map j b = (sumEquiv ν M N c).2
      · obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        refine absurd ⟨(sumEquiv κ M N).symm (a, b), (sumEquiv ν M N).injective ?_⟩ hc
        refine Prod.ext ?_ ?_
        · rw [← ha]
          rfl
        · rw [← hb]
          rfl
      · rw [extendColours_apply_of_forall_ne j N g _ fun b h => h2 ⟨b, h⟩, mul_zero]
    · rw [extendColours_apply_of_forall_ne j M f _ fun a h => h1 ⟨a, h⟩, zero_mul]

/-- Restriction of colours is compatible with the units. -/
theorem restrictColours_comp_unitMap (j : κ → ν) :
    restrictColours k j (ClosedOrientedManifold.empty m) ∘ₗ unitMap k ν m = unitMap k κ m :=
  rfl

/-- Extension of colours by zero is compatible with the units. -/
theorem extendColours_comp_unitMap {j : κ → ν} (hj : Function.Injective j) :
    extendColours k j (ClosedOrientedManifold.empty m) ∘ₗ unitMap k κ m = unitMap k ν m := by
  refine LinearMap.ext fun r => ?_
  funext c
  obtain ⟨c₀, -⟩ := exists_forall_eq_empty m κ
  obtain ⟨c₁, hc₁⟩ := exists_forall_eq_empty m ν
  rw [hc₁ c, ← hc₁ (c₀.map j), LinearMap.comp_apply, extendColours_apply_map hj]
  rfl

/-- Restriction of colours followed by extension by zero, around the colouring map of a connected
bordism: the value at `ψ` is the sum of the values of `f` at the constant colourings of the
colours `j a` for which `ψ` is constant of colour `j a`. -/
theorem extendColours_colourMap_restrictColours [Fintype κ] {j : κ → ν}
    (hj : Function.Injective j) {M N : ClosedOrientedManifold m} (W : BordismB M N)
    [ConnectedSpace W.carrier] [DecidableEq (LocallyConstant N.carrier ν)]
    (f : LocallyConstant M.carrier ν → k) (ψ : LocallyConstant N.carrier ν) :
    extendColours k j N (colourMap k κ W (restrictColours k j M f)) ψ =
      ∑ a : κ, if LocallyConstant.const N.carrier (j a) = ψ then
        f (LocallyConstant.const M.carrier (j a)) else 0 := by
  classical
  by_cases hψ : ∃ ψ', LocallyConstant.map j ψ' = ψ
  · obtain ⟨ψ', rfl⟩ := hψ
    rw [extendColours_apply_map hj, colourMap_eq_spanMap_const, LinearMap.spanMap_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h : LocallyConstant.const N.carrier a = ψ' ↔
        LocallyConstant.const N.carrier (j a) = ψ'.map j :=
      ⟨fun h => h ▸ rfl, fun h => map_injective hj N h⟩
    by_cases ha : LocallyConstant.const N.carrier a = ψ'
    · rw [if_pos ha, if_pos (h.1 ha)]
      rfl
    · rw [if_neg ha, if_neg fun h' => ha (h.2 h')]
  · rw [extendColours_apply_of_forall_ne j _ _ _ fun c' h => hψ ⟨c', h⟩]
    exact (Finset.sum_eq_zero fun a _ =>
      if_neg fun h => hψ ⟨LocallyConstant.const _ a, h⟩).symm

end Colouring

namespace Colouring

variable (k : Type u) [CommRing k] [Finite κ] [Finite κ'] [Finite ν]

/-- Restriction of colours, as a family of maps from the spaces of the colouring theory with
colours `ν` to the spaces of the colouring theory with colours `κ`. -/
def restrictHom (j : κ → ν) (M : ClosedOrientedManifold m) :
    (colouringTQFT k ν m).obj M ⟶ (colouringTQFT k κ m).obj M :=
  ModuleCat.ofHom (restrictColours k j M)

/-- Extension of colours by zero, as a family of maps from the spaces of the colouring theory
with colours `κ` to the spaces of the colouring theory with colours `ν`. -/
def extendHom (j : κ → ν) (M : ClosedOrientedManifold m) :
    (colouringTQFT k κ m).obj M ⟶ (colouringTQFT k ν m).obj M :=
  ModuleCat.ofHom (extendColours k j M)

end Colouring

namespace Colouring

variable (k : Type u) [Field k] [Finite κ] [Finite κ'] [Finite ν]

open ClosedOrientedManifold

/-- The tensor product over a list of the restrictions of colours is the restriction of colours
on the disjoint union. -/
theorem tensorList_restrictHom (j : κ → ν) (L : List (ClosedOrientedManifold m)) :
    TQFT.tensorList (colouringTQFT k ν m) (colouringTQFT k κ m) (restrictHom k j) L =
      restrictHom k j (sumList L) := by
  induction L with
  | nil =>
    have h : ε (colouringTQFT k κ m).toFunctor =
        ε (colouringTQFT k ν m).toFunctor ≫ restrictHom k j (empty m) :=
      ModuleCat.hom_ext (restrictColours_comp_unitMap j).symm
    change η (colouringTQFT k ν m).toFunctor ≫ ε (colouringTQFT k κ m).toFunctor = _
    rw [h, Functor.Monoidal.η_ε_assoc]
    rfl
  | cons M L ih =>
    cases L with
    | nil => rfl
    | cons N L =>
      have h : (restrictHom k j M ⊗ₘ restrictHom k j (sumList (N :: L))) ≫
          μ (colouringTQFT k κ m).toFunctor M (sumList (N :: L)) =
          μ (colouringTQFT k ν m).toFunctor M (sumList (N :: L)) ≫
            restrictHom k j (M.sum (sumList (N :: L))) :=
        ModuleCat.hom_ext (restrictColours_comp_tensorMap j M (sumList (N :: L))).symm
      change δ (colouringTQFT k ν m).toFunctor M (sumList (N :: L)) ≫
        (restrictHom k j M ⊗ₘ TQFT.tensorList _ _ (restrictHom k j) (N :: L)) ≫
          μ (colouringTQFT k κ m).toFunctor M (sumList (N :: L)) = _
      rw [ih, h, Functor.Monoidal.δ_μ_assoc]
      rfl

/-- The tensor product over a list of the extensions of colours by zero is the extension of
colours by zero on the disjoint union. -/
theorem tensorList_extendHom {j : κ → ν} (hj : Function.Injective j)
    (L : List (ClosedOrientedManifold m)) :
    TQFT.tensorList (colouringTQFT k κ m) (colouringTQFT k ν m) (extendHom k j) L =
      extendHom k j (sumList L) := by
  induction L with
  | nil =>
    have h : ε (colouringTQFT k ν m).toFunctor =
        ε (colouringTQFT k κ m).toFunctor ≫ extendHom k j (empty m) :=
      ModuleCat.hom_ext (extendColours_comp_unitMap hj).symm
    change η (colouringTQFT k κ m).toFunctor ≫ ε (colouringTQFT k ν m).toFunctor = _
    rw [h, Functor.Monoidal.η_ε_assoc]
    rfl
  | cons M L ih =>
    cases L with
    | nil => rfl
    | cons N L =>
      have h : (extendHom k j M ⊗ₘ extendHom k j (sumList (N :: L))) ≫
          μ (colouringTQFT k ν m).toFunctor M (sumList (N :: L)) =
          μ (colouringTQFT k κ m).toFunctor M (sumList (N :: L)) ≫
            extendHom k j (M.sum (sumList (N :: L))) :=
        ModuleCat.hom_ext (extendColours_comp_tensorMap hj M (sumList (N :: L))).symm
      change δ (colouringTQFT k κ m).toFunctor M (sumList (N :: L)) ≫
        (extendHom k j M ⊗ₘ TQFT.tensorList _ _ (extendHom k j) (N :: L)) ≫
          μ (colouringTQFT k ν m).toFunctor M (sumList (N :: L)) = _
      rw [ih, h, Functor.Monoidal.δ_μ_assoc]
      rfl

end Colouring

open Colouring in
/-- The colouring theory with colours `κ ⊕ κ'` is a direct sum of the colouring theories with
colours `κ` and with colours `κ'`: the projections restrict a function on the colourings to the
colourings with colours in one of the two sets, and the inclusions extend by zero. -/
theorem isDirectSum_colouringTQFT_sum (k : Type u) [Field k] (κ κ' : Type) [Finite κ] [Finite κ']
    (m : ℕ) :
    TQFT.IsDirectSum (colouringTQFT k (κ ⊕ κ') m) (colouringTQFT k κ m)
      (colouringTQFT k κ' m) := by
  classical
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite κ'
  refine ⟨restrictHom k Sum.inl, extendHom k Sum.inl, restrictHom k Sum.inr,
    extendHom k Sum.inr, fun M hM => ⟨?_, ?_, ?_⟩, fun L L' _ _ W hW => ?_⟩
  · exact ModuleCat.hom_ext (LinearMap.ext fun g => funext fun c =>
      extendColours_apply_map Sum.inl_injective M g c)
  · exact ModuleCat.hom_ext (LinearMap.ext fun g => funext fun c =>
      extendColours_apply_map Sum.inr_injective M g c)
  · refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun c => ?_)
    change extendColours k Sum.inl M (restrictColours k Sum.inl M f) c +
      extendColours k Sum.inr M (restrictColours k Sum.inr M f) c = f c
    have hc := c.eq_const (Classical.arbitrary M.carrier)
    generalize c (Classical.arbitrary M.carrier) = s at hc
    subst hc
    cases s with
    | inl a =>
      have h : LocallyConstant.const M.carrier (Sum.inl a : κ ⊕ κ') =
          (LocallyConstant.const M.carrier a).map Sum.inl := rfl
      rw [h, extendColours_apply_map Sum.inl_injective, extendColours_apply_of_forall_ne,
        add_zero]
      · rfl
      · intro c' hc'
        exact Sum.inr_ne_inl (LocallyConstant.congr_fun hc' (Classical.arbitrary M.carrier))
    | inr b =>
      have h : LocallyConstant.const M.carrier (Sum.inr b : κ ⊕ κ') =
          (LocallyConstant.const M.carrier b).map Sum.inr := rfl
      rw [h, extendColours_apply_map Sum.inr_injective, extendColours_apply_of_forall_ne,
        zero_add]
      · rfl
      · intro c' hc'
        exact Sum.inl_ne_inr (LocallyConstant.congr_fun hc' (Classical.arbitrary M.carrier))
  · rw [tensorList_restrictHom, tensorList_restrictHom,
      tensorList_extendHom k Sum.inl_injective, tensorList_extendHom k Sum.inr_injective]
    have key : ∀ (f : LocallyConstant (ClosedOrientedManifold.sumList L).carrier (κ ⊕ κ') → k)
        (ψ : LocallyConstant (ClosedOrientedManifold.sumList L').carrier (κ ⊕ κ')),
        colourMap k (κ ⊕ κ') W f ψ =
          extendColours k Sum.inl _ (colourMap k κ W (restrictColours k Sum.inl _ f)) ψ +
            extendColours k Sum.inr _ (colourMap k κ' W (restrictColours k Sum.inr _ f)) ψ := by
      intro f ψ
      rw [extendColours_colourMap_restrictColours Sum.inl_injective,
        extendColours_colourMap_restrictColours Sum.inr_injective, colourMap_eq_spanMap_const,
        LinearMap.spanMap_apply, Fintype.sum_sum_type]
    exact ModuleCat.hom_ext (LinearMap.ext fun f => funext fun ψ => key f ψ)

end BordismB

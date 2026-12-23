/-
The space of morphisms of a higher Segal space as an iterated homotopy fibre product.
-/
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.PathHom

/-!
# The space of morphisms as an iterated homotopy fibre product

Calaque and Scheimbauer (Definition 2.17) write the space of morphisms from `x` to `y` as the
iterated homotopy fibre product of `{x}`, `X_{1, •}` and `{y}` over `X_{0, •}`, along the source and
the target. The library takes one homotopy fibre, of the map to the pairs of objects. Both are the
same diagram.

## Main definitions

* `Checks.MorphismSpace.homSpaceIso`: the isomorphism with the iterated homotopy fibre product.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  NUpleSimplicialSpace

namespace Checks.MorphismSpace

section Spaces

variable {K E B B' : SSet.{u}}

/-- The component in the first factor of a family of paths in a product. -/
theorem pair_map_fst (p : K ⟶ pathSpace B) (q : K ⟶ pathSpace B') :
    pathSpace.pair p q ≫ (ihom Δ[1]).map (fst B B') = p := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, MonoidalClosed.uncurry_curry, lift_fst]

/-- The component in the second factor of a family of paths in a product. -/
theorem pair_map_snd (p : K ⟶ pathSpace B) (q : K ⟶ pathSpace B') :
    pathSpace.pair p q ≫ (ihom Δ[1]).map (snd B B') = q := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, MonoidalClosed.uncurry_curry, lift_snd]

/-- A family of paths in a product is the pair of its components. -/
theorem pair_map (p : K ⟶ pathSpace (B ⊗ B')) :
    pathSpace.pair (p ≫ (ihom Δ[1]).map (fst B B')) (p ≫ (ihom Δ[1]).map (snd B B')) = p := by
  apply MonoidalClosed.uncurry_injective
  rw [pathSpace.pair, MonoidalClosed.uncurry_curry]
  ext : 1 <;> simp [MonoidalClosed.uncurry_natural_right]

variable (s : E ⟶ B) (t : E ⟶ B') (x : Δ[0] ⟶ B) (y : Δ[0] ⟶ B')

/-- The homotopy fibre of a map to a product maps to the iterated homotopy fibre. -/
noncomputable def toIterated :
    hoPullback (lift s t) (lift x y) ⟶ hoPullback (hoPullback.fst s x ≫ t) y :=
  hoPullback.mk
    (hoPullback.mk (hoPullback.fst _ _) (hoPullback.snd _ _)
      (hoPullback.path _ _ ≫ (ihom Δ[1]).map (fst B B'))
      (by rw [Category.assoc, pathSpace.map_ev, ← hoPullback.condition₀_assoc, lift_fst])
      (by rw [Category.assoc, pathSpace.map_ev, ← hoPullback.condition₁_assoc, lift_fst]))
    (hoPullback.snd _ _) (hoPullback.path _ _ ≫ (ihom Δ[1]).map (snd B B'))
    (by rw [hoPullback.mk_fst_assoc, Category.assoc, pathSpace.map_ev,
      ← hoPullback.condition₀_assoc, lift_snd])
    (by rw [Category.assoc, pathSpace.map_ev, ← hoPullback.condition₁_assoc, lift_snd])

/-- The iterated homotopy fibre maps to the homotopy fibre of the map to the product. -/
noncomputable def ofIterated :
    hoPullback (hoPullback.fst s x ≫ t) y ⟶ hoPullback (lift s t) (lift x y) :=
  hoPullback.mk (hoPullback.fst _ _ ≫ hoPullback.fst s x) (hoPullback.snd _ _)
    (pathSpace.pair (hoPullback.fst _ _ ≫ hoPullback.path s x) (hoPullback.path _ _))
    (by
      rw [pathSpace.pair_ev, Category.assoc, Category.assoc, ← hoPullback.condition₀,
        ← hoPullback.condition₀]
      ext : 1 <;> simp)
    (by
      rw [pathSpace.pair_ev, Category.assoc, ← hoPullback.condition₁, ← hoPullback.condition₁,
        ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
          (hoPullback.fst (hoPullback.fst s x ≫ t) y ≫ hoPullback.snd s x) (hoPullback.snd _ _)]
      ext : 1 <;> simp)

/-- The homotopy fibre of a map to a product is the iterated homotopy fibre. -/
noncomputable def iteratedIso :
    hoPullback (lift s t) (lift x y) ≅ hoPullback (hoPullback.fst s x ≫ t) y where
  hom := toIterated s t x y
  inv := ofIterated s t x y
  hom_inv_id := by
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · simp [toIterated, ofIterated]
    · simp [toIterated, ofIterated, pathSpace.comp_pair, pair_map]
  inv_hom_id := by
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      · simp [toIterated, ofIterated]
      · simp [toIterated, ofIterated, pair_map_fst]
    · simp [toIterated, ofIterated, pair_map_snd]

/-- The comparison with the iterated homotopy fibre is natural. -/
theorem map_toIterated {E₁ B₁ B₁' : SSet.{u}} {s₁ : E₁ ⟶ B₁} {t₁ : E₁ ⟶ B₁'} {x₁ : Δ[0] ⟶ B₁}
    {y₁ : Δ[0] ⟶ B₁'} (α : E ⟶ E₁) (β : B ⟶ B₁) (β' : B' ⟶ B₁') (i : (Δ[0] : SSet.{u}) ⟶ Δ[0])
    (hs : s ≫ β = α ≫ s₁) (hx : x ≫ β = i ≫ x₁) (hy : y ≫ β' = i ≫ y₁)
    (h : lift s t ≫ (β ⊗ₘ β') = α ≫ lift s₁ t₁) (h' : lift x y ≫ (β ⊗ₘ β') = i ≫ lift x₁ y₁)
    (ht : (hoPullback.fst s x ≫ t) ≫ β' =
      hoPullback.map α i β hs hx ≫ hoPullback.fst s₁ x₁ ≫ t₁) :
    hoPullback.map α i (β ⊗ₘ β') h h' ≫ toIterated s₁ t₁ x₁ y₁ =
      toIterated s t x y ≫ hoPullback.map (hoPullback.map α i β hs hx) i β' ht hy := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · simp [toIterated]
    · simp [toIterated, ← Functor.map_comp]
  · simp [toIterated, ← Functor.map_comp]

end Spaces

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The source of an arrow. -/
abbrev source : X.curry _⦋1⦌ ⟶ X.curry _⦋0⦌ :=
  X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op

/-- The target of an arrow. -/
abbrev target : X.curry _⦋1⦌ ⟶ X.curry _⦋0⦌ :=
  X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op

/-- **Definition 2.17.** The space of morphisms from `x` to `y` is the iterated homotopy fibre
product of `{x}`, `X_{1, •}` and `{y}` over `X_{0, •}`. -/
noncomputable def homSpaceIso (x y : X.Obj) :
    X.homSpace x y ≅ hoPullbackFunctor
      (hoPullbackFunctor.fst (source X) (X.objPoint x) ≫ target X) (X.objPoint y) :=
  NatIso.ofComponents
    (fun k => iteratedIso ((source X).app k) ((target X).app k) ((X.objPoint x).app k)
      ((X.objPoint y).app k)) fun {k k'} φ =>
    map_toIterated ((source X).app k) ((target X).app k) ((X.objPoint x).app k)
      ((X.objPoint y).app k) (s₁ := (source X).app k') (t₁ := (target X).app k')
      (x₁ := (X.objPoint x).app k') (y₁ := (X.objPoint y).app k') ((X.curry _⦋1⦌).map φ)
      ((X.curry _⦋0⦌).map φ) ((X.curry _⦋0⦌).map φ)
      (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})).map φ)
      ((source X).naturality φ).symm ((X.objPoint x).naturality φ).symm
      ((X.objPoint y).naturality φ).symm
      ((lift (source X) (target X)).naturality φ).symm
      ((lift (X.objPoint x) (X.objPoint y)).naturality φ).symm
      ((hoPullbackFunctor.fst (source X) (X.objPoint x) ≫ target X).naturality φ).symm

end Checks.MorphismSpace

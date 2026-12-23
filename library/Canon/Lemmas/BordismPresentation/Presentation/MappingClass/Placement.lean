/-
Automorphisms of a few neighbouring tori in a row.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Interchange
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.TubeLantern

/-!
# Placement in a row of tori

An automorphism of one of two neighbouring tori, or of the circle between them, is placed in a
row as an automorphism of the two; an automorphism of a pair is placed as one of three
neighbouring tori, and the two ends of a torus as the necks next to it.

## Main definitions

* `MappingClass.tripleAt`: an automorphism of three neighbouring tori, placed in a row.

## Main results

* `joinAt_afterHom`, `joinAt_beforeHom`, `joinAt_insertHom`: the parts of two tori.
* `tripleAt_afterHom`, `tripleAt_beforeHom`: the pairs of three tori.
* `torusAt_sourceHom`, `torusAt_targetHom`: the two necks of a torus.
-/

universe w v u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The first of two tori. -/
theorem joinAt_afterHom (x : Aut (torus D)) : ∀ g k : ℕ, k < g →
    joinAt D g k (afterHom (torus D) (torus D) x) = torusAt D g k x
  | 0, _, hk => absurd hk (by omega)
  | _ + 1, 0, _ => rfl
  | 1, _ + 1, hk => absurd hk (by omega)
  | g + 2, 1, _ => Iso.ext (by
    show (α_ _ _ _).inv ≫ x.hom ▷ torus D ▷ tower D g ≫ (α_ _ _ _).hom =
      x.hom ▷ (torus D ≫ tower D g)
    simp)
  | g + 1, k + 2, hk =>
    congrArg (beforeHom (torus D) (tower D g)) (joinAt_afterHom x g (k + 1) (by omega))

/-- The second of two tori. -/
theorem joinAt_beforeHom (x : Aut (torus D)) : ∀ g k : ℕ, k + 1 < g →
    joinAt D g (k + 1) (beforeHom (torus D) (torus D) x) = torusAt D g (k + 2) x
  | 0, _, hk => absurd hk (by omega)
  | 1, _, hk => absurd hk (by omega)
  | g + 2, 0, _ => Iso.ext (by
    show (α_ _ _ _).inv ≫ (torus D ◁ x.hom) ▷ tower D g ≫ (α_ _ _ _).hom =
      torus D ◁ (x.hom ▷ tower D g)
    simp)
  | g + 2, k + 1, hk =>
    congrArg (beforeHom (torus D) (tower D (g + 1))) (joinAt_beforeHom x (g + 1) k (by omega))

/-- The circle between two tori. -/
theorem joinAt_insertHom (x : Aut (𝟙 D.obj)) : ∀ g k : ℕ, k + 1 < g →
    joinAt D g (k + 1) (insertHom (torus D) (torus D) x) = neckAt D g (k + 1) x
  | 0, _, hk => absurd hk (by omega)
  | 1, _, hk => absurd hk (by omega)
  | g + 2, 0, _ => Iso.ext (by
    show (α_ _ _ _).inv ≫ (torus D ◁ ((λ_ (torus D)).inv ≫ x.hom ▷ torus D ≫
        (λ_ (torus D)).hom)) ▷ tower D g ≫ (α_ _ _ _).hom =
      torus D ◁ ((λ_ (torus D ≫ tower D g)).inv ≫ x.hom ▷ (torus D ≫ tower D g) ≫
        (λ_ (torus D ≫ tower D g)).hom)
    generalize x.hom = y
    bicategory)
  | g + 2, k + 1, hk =>
    congrArg (beforeHom (torus D) (tower D (g + 1))) (joinAt_insertHom x (g + 1) k (by omega))

/-- The neck before a torus. -/
theorem torusAt_sourceHom (x : Aut (𝟙 D.obj)) : ∀ g k : ℕ, k < g →
    torusAt D g (k + 1) (sourceHom (torus D) x) = neckAt D g k x
  | 0, _, hk => absurd hk (by omega)
  | g + 1, 0, _ => Iso.ext (by
    show ((λ_ (torus D)).inv ≫ x.hom ▷ torus D ≫ (λ_ (torus D)).hom) ▷ tower D g =
      (λ_ (torus D ≫ tower D g)).inv ≫ x.hom ▷ (torus D ≫ tower D g) ≫
        (λ_ (torus D ≫ tower D g)).hom
    generalize x.hom = y
    bicategory)
  | g + 1, k + 1, hk =>
    congrArg (beforeHom (torus D) (tower D g)) (torusAt_sourceHom x g k (by omega))

/-- The neck after a torus. -/
theorem torusAt_targetHom (x : Aut (𝟙 D.obj)) : ∀ g k : ℕ, k < g →
    torusAt D g (k + 1) (targetHom (torus D) x) = neckAt D g (k + 1) x
  | 0, _, hk => absurd hk (by omega)
  | g + 1, 0, _ => Iso.ext (by
    have h0 : neckAt D g 0 = (carryHom (λ_ (tower D g))).comp
        (afterHom (𝟙 D.obj) (tower D g)) := by cases g <;> rfl
    show ((ρ_ (torus D)).inv ≫ torus D ◁ x.hom ≫ (ρ_ (torus D)).hom) ▷ tower D g =
      torus D ◁ (neckAt D g 0 x).hom
    rw [h0]
    show _ = torus D ◁ ((λ_ (tower D g)).inv ≫ x.hom ▷ tower D g ≫ (λ_ (tower D g)).hom)
    generalize x.hom = y
    bicategory)
  | g + 1, k + 1, hk =>
    congrArg (beforeHom (torus D) (tower D g)) (torusAt_targetHom x g k (by omega))

/-- An automorphism of the tori `k`, `k + 1` and `k + 2` in the row of `g`; trivial unless
`1 ≤ k` and `k + 2 ≤ g`. -/
def tripleAt : (g : ℕ) → ℕ → (Aut ((torus D ≫ torus D) ≫ torus D) →* Aut (tower D g))
  | 0, _ => 1
  | _ + 1, 0 => 1
  | g + 3, 1 => (carryHom (α_ (torus D ≫ torus D) (torus D) (tower D g) ≪≫
      α_ (torus D) (torus D) (torus D ≫ tower D g))).comp
        (afterHom ((torus D ≫ torus D) ≫ torus D) (tower D g))
  | 1, 1 => 1
  | 2, 1 => 1
  | g + 1, k + 2 => (beforeHom (torus D) (tower D g)).comp (tripleAt g (k + 1))

/-- The first pair of three tori. -/
theorem tripleAt_afterHom (y : Aut (torus D ≫ torus D)) : ∀ g k : ℕ, k + 1 < g →
    tripleAt D g k (afterHom (torus D ≫ torus D) (torus D) y) = joinAt D g k y
  | 0, _, hk => absurd hk (by omega)
  | _ + 1, 0, _ => rfl
  | 1, _ + 1, hk => absurd hk (by omega)
  | 2, 1, hk => absurd hk (by omega)
  | g + 3, 1, _ => Iso.ext (by
    show ((α_ (torus D ≫ torus D) (torus D) (tower D g)) ≪≫
          α_ (torus D) (torus D) (torus D ≫ tower D g)).inv ≫ y.hom ▷ torus D ▷ tower D g ≫
        ((α_ (torus D ≫ torus D) (torus D) (tower D g)) ≪≫
          α_ (torus D) (torus D) (torus D ≫ tower D g)).hom =
      (α_ _ _ _).inv ≫ y.hom ▷ (torus D ≫ tower D g) ≫ (α_ _ _ _).hom
    simp)
  | g + 1, k + 2, hk =>
    congrArg (beforeHom (torus D) (tower D g)) (tripleAt_afterHom y g (k + 1) (by omega))

/-- The second pair of three tori. -/
theorem tripleAt_beforeHom (y : Aut (torus D ≫ torus D)) : ∀ g k : ℕ, k + 2 < g →
    tripleAt D g (k + 1) (carryHom (α_ (torus D) (torus D) (torus D)).symm
      (beforeHom (torus D) (torus D ≫ torus D) y)) = joinAt D g (k + 2) y
  | 0, _, hk => absurd hk (by omega)
  | 1, _, hk => absurd hk (by omega)
  | 2, _, hk => absurd hk (by omega)
  | g + 3, 0, _ => Iso.ext (by
    show ((α_ (torus D ≫ torus D) (torus D) (tower D g)) ≪≫
          α_ (torus D) (torus D) (torus D ≫ tower D g)).inv ≫
        ((α_ _ _ _).hom ≫ torus D ◁ y.hom ≫ (α_ _ _ _).inv) ▷ tower D g ≫
        ((α_ (torus D ≫ torus D) (torus D) (tower D g)) ≪≫
          α_ (torus D) (torus D) (torus D ≫ tower D g)).hom =
      torus D ◁ ((α_ _ _ _).inv ≫ y.hom ▷ tower D g ≫ (α_ _ _ _).hom)
    simp only [Iso.trans_hom, Iso.trans_inv]
    generalize y.hom = z
    bicategory)
  | g + 3, k + 1, hk =>
    congrArg (beforeHom (torus D) (tower D (g + 2))) (tripleAt_beforeHom y (g + 2) k (by omega))

end BordismPresentation.MappingClass

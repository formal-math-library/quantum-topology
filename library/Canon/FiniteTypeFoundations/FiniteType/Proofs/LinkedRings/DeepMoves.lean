/-
Products and carried copies of deep endomorphisms.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BandCable

/-!
# Moves of deep endomorphisms

Deep endomorphisms of one depth are closed under products, and keep the depth under bands before
them and under words of crossings carrying any of the bands elsewhere.

## Main results

* `FiniteTypeFoundations.LinkedRings.IsDeepMap.carryTo`: a word which carries the bands.
* `FiniteTypeFoundations.LinkedRings.wordMap_append`: one pure word after another.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {k : ℕ}

/-- One pure word after another. -/
theorem wordMap_append {w w' : List (ℕ × Bool)} {L : List C} (h : permuteBy w L = L)
    (h' : permuteBy w' L = L) : wordMap (w ++ w') L = wordMap w L ≫ wordMap w' L := by
  refine wordMap_eq ?_
  rw [crossTo_append]
  have k := congrArg (fun y : Σ M : List C, prodList L ⟶ prodList M =>
    afterTo y.2 (crossTo w' y.1)) (crossTo_eq_wordMap h)
  refine k.trans ?_
  show afterTo _ (crossTo w' L) = _
  rw [crossTo_eq_wordMap h']
  rfl

/-- A pure word is an isomorphism. -/
theorem isIso_wordMap {w : List (ℕ × Bool)} {L : List C} (h : permuteBy w L = L) :
    IsIso (wordMap w L) := by
  rw [wordMap, dif_pos h]
  infer_instance

/-- A product of deep endomorphisms. -/
theorem IsDeepMap.comp {L : List C} {f g : prodList L ⟶ prodList L} (hf : IsDeepMap k L f)
    (hg : IsDeepMap k L g) : IsDeepMap k L (f ≫ g) := by
  obtain ⟨x, hx, rfl⟩ := hf
  obtain ⟨y, hy, rfl⟩ := hg
  exact ⟨y * x, mul_mem hy hx, by rw [map_mul]; rfl⟩

/-- Bands before. -/
theorem IsDeepMap.prepend : ∀ (P : List C) {L : List C} {f : prodList L ⟶ prodList L},
    IsDeepMap k L f →
      IsDeepMap k (P ++ L) ((appendIso P L).inv ≫ prodList P ◁ f ≫ (appendIso P L).hom)
  | [], L, f, hf => by
    have e : (appendIso [] L).inv ≫ prodList ([] : List C) ◁ f ≫ (appendIso [] L).hom = f := by
      show (λ_ _).inv ≫ 𝟙_ C ◁ f ≫ (λ_ _).hom = f
      simp
    rw [e]
    exact hf
  | a :: P, L, f, hf => by
    have e : (appendIso (a :: P) L).inv ≫ prodList (a :: P) ◁ f ≫ (appendIso (a :: P) L).hom =
        a ◁ ((appendIso P L).inv ≫ prodList P ◁ f ≫ (appendIso P L).hom) := by
      show (a ◁ (appendIso P L).inv ≫ (α_ a (prodList P) (prodList L)).inv) ≫
        (a ⊗ prodList P) ◁ f ≫ ((α_ a (prodList P) (prodList L)).hom ≫
          a ◁ (appendIso P L).hom) = _
      monoidal
    rw [e]
    exact (IsDeepMap.prepend P hf).cons a

/-- **Crossings which carry the bands keep the depth.** -/
theorem IsDeepMap.carryTo {L M : List C} {f : prodList L ⟶ prodList L} (hf : IsDeepMap k L f)
    {w : List (ℕ × Bool)} {g : prodList L ⟶ prodList M} (hw : crossTo w L = ⟨M, g⟩)
    {f' : prodList M ⟶ prodList M} (hf' : g ≫ f' = f ≫ g) : IsDeepMap k M f' := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj hw
  subst h₁
  obtain rfl := eq_of_heq h₂
  have h := hf.carry w
  rwa [show (carryIso w L).inv ≫ f ≫ (carryIso w L).hom = f' from
    (Iso.inv_comp_eq _).2 hf'.symm] at h

end FiniteTypeFoundations.LinkedRings

end

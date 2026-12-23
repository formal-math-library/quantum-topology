/-
The generators after morphisms commute with the generators before.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.AtomLaws
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Substitution

/-!
# Generators after and before

The comparisons for renumbering, splitting and forgetting after morphisms commute with the
actions of the three generators before morphisms.

## Main results

* `FactorizationHomology.Bridge.HalfPlane.commutes_inertPost_inert` and the eight like it.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {l l' m n r s : ℕ}

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  (σ : DiscCocone k A A orientation)

/-- Equal morphisms have values compared along equal targets. -/
theorem valCast_app {f f' : Mor l n} (e : f = f') (X : Fin l → A) (y : Fin n)
    (u : Fibre f.index y ≃ Fibre f'.index y) (hu : ∀ i, (u i).1 = i.1)
    (hF : f.2 y = Emb.select u u.injective (f'.2 y))
    (hX : (fun i : Fibre f.index y => X i.1) = (fun i : Fibre f'.index y => X i.1) ∘ u) :
    (valCast σ e).app X y = (reindex σ u hF hX).hom := by
  subst e
  obtain rfl : u = Equiv.refl _ := Equiv.ext fun i => Subtype.ext (hu i)
  rw [reindex_refl]
  rfl

variable {σ}

/-- Commuting is checked target by target. -/
theorem commutes_of_app {a : Mor m n} {L : (Fin m → A) ⥤ (Fin n → A)} {θ : PostIso σ a L}
    {b : Mor l' l} {Lb : (Fin l' → A) ⥤ (Fin l → A)} {γ : PreIso σ b Lb}
    (h : ∀ (q : Fin l → Option (Fin m)) (G : ∀ j, Emb (Fibre q j)) (X : Fin l' → A) (y : Fin n),
      (preApp γ (Mor.comp ⟨q, G⟩ a)).app X y ≫ (postApp θ ⟨q, G⟩).app (Lb.obj X) y =
        (assocCast σ b q a y G X).hom ≫ (postApp θ (b.comp ⟨q, G⟩)).app X y ≫
          L.map ((preApp γ ⟨q, G⟩).app X) y) :
    Commutes θ γ := by
  rintro ⟨q, G⟩ X
  funext y
  exact (h q G X y).trans (congrArg (· ≫ _)
    (valCast_app σ (Mor.comp_assoc b ⟨q, G⟩ a).symm X y (assocEquiv b q a y) (fun _ => rfl)
      (compAt_postAt b q a y G) rfl).symm)

variable (σ)

/-- Renumbering after commutes with renumbering before. -/
theorem commutes_inertPost_inert (p : Fin m → Option (Fin n)) (hp : Mor.IsInert p)
    (b : Fin l' → Option (Fin l)) (hb : Mor.IsInert b) :
    Commutes (inertPost σ p hp) (b := Mor.inert b hb) fun _ => inertIso σ b hb :=
  commutes_of_app fun q G X y =>
    congrArg Iso.hom (keep_inert σ (keepsAt_inert p hp y) b hb q G X)

/-- Renumbering after commutes with splitting before. -/
theorem commutes_inertPost_pair (p : Fin m → Option (Fin n)) (hp : Mor.IsInert p) :
    Commutes (inertPost σ p hp) (b := pairMor r) fun _ => pairIso σ r :=
  commutes_of_app fun q G X y => congrArg Iso.hom (keep_pair σ (keepsAt_inert p hp y) q G X)

/-- Renumbering after commutes with forgetting before. -/
theorem commutes_inertPost_drop (p : Fin m → Option (Fin n)) (hp : Mor.IsInert p) :
    Commutes (inertPost σ p hp) (b := dropMor r) fun _ => dropIso σ r :=
  commutes_of_app fun q G X y => congrArg Iso.hom (keep_drop σ (keepsAt_inert p hp y) q G X)

variable (ψ : σ.oneDisc whole ≅ 𝟭 A)

/-- Forgetting after commutes with renumbering before. -/
theorem commutes_dropPost_inert (b : Fin l' → Option (Fin l)) (hb : Mor.IsInert b) :
    Commutes (dropPost σ ψ (r := r)) (b := Mor.inert b hb) fun _ => inertIso σ b hb :=
  commutes_of_app fun q G X y => by
    induction y using Fin.cases with
    | zero =>
      have := isEmpty_fibre_drop r q
      have := isEmpty_fibre_drop r fun i => ((Mor.inert b hb).index i).bind q
      have := (inertEquiv b hb (fun i => (q i).bind (dropMor r).index) 0).isEmpty
      exact congrArg Iso.hom (unitValue_assoc σ ψ
        (inertEquiv b hb (fun i => (q i).bind (dropMor r).index) 0)
        (assocEquiv (Mor.inert b hb) q (dropMor r) 0) _ _ _ _)
    | succ x => exact congrArg Iso.hom (keep_inert σ (keepsAt_drop r x) b hb q G X)

/-- Forgetting after commutes with splitting before. -/
theorem commutes_dropPost_pair :
    Commutes (dropPost σ ψ (r := r)) (b := pairMor s) fun _ => pairIso σ s :=
  commutes_of_app fun q G X y => by
    induction y using Fin.cases with
    | zero =>
      have := isEmpty_fibre_drop r q
      have := isEmpty_fibre_drop r fun i => ((pairMor s).index i).bind q
      have hy : ¬ (q 0).bind (dropMor r).index = some 0 := fun h => IsEmpty.false
        (⟨0, h⟩ : Fibre (fun i => (q i).bind (dropMor r).index) 0)
      have := (pairEquiv s (fun i => (q i).bind (dropMor r).index) 0 hy).isEmpty
      show (pairCell σ s (fun i => (q i).bind (dropMor r).index) 0
        (postFibre (dropMor r) q G) X).hom ≫ _ = _
      rw [pairCell_neg σ s _ 0 hy]
      exact congrArg Iso.hom (unitValue_assoc σ ψ
        (pairEquiv s (fun i => (q i).bind (dropMor r).index) 0 hy)
        (assocEquiv (pairMor s) q (dropMor r) 0) _ _ _ _)
    | succ x => exact congrArg Iso.hom (keep_pair σ (keepsAt_drop r x) q G X)

/-- Forgetting after commutes with forgetting before. -/
theorem commutes_dropPost_drop :
    Commutes (dropPost σ ψ (r := r)) (b := dropMor s) fun _ => dropIso σ s :=
  commutes_of_app fun q G X y => by
    induction y using Fin.cases with
    | zero =>
      have := isEmpty_fibre_drop r q
      have := isEmpty_fibre_drop r fun i => ((dropMor s).index i).bind q
      have hy : ¬ (q 0).bind (dropMor r).index = some 0 := fun h => IsEmpty.false
        (⟨0, h⟩ : Fibre (fun i => (q i).bind (dropMor r).index) 0)
      have := (dropEquiv s (fun i => (q i).bind (dropMor r).index) 0 hy).isEmpty
      show (dropCell σ s (fun i => (q i).bind (dropMor r).index) 0
        (postFibre (dropMor r) q G) X).hom ≫ _ = _
      rw [dropCell_neg σ s _ 0 hy]
      exact congrArg Iso.hom (unitValue_assoc σ ψ
        (dropEquiv s (fun i => (q i).bind (dropMor r).index) 0 hy)
        (assocEquiv (dropMor s) q (dropMor r) 0) _ _ _ _)
    | succ x => exact congrArg Iso.hom (keep_drop σ (keepsAt_drop r x) q G X)

variable [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

/-- Splitting after commutes with renumbering before. -/
theorem commutes_pairPost_inert (b : Fin l' → Option (Fin l)) (hb : Mor.IsInert b) :
    Commutes (pairPost σ ψ (r := r)) (b := Mor.inert b hb) fun _ => inertIso σ b hb :=
  commutes_of_app fun q G X y => by
    induction y using Fin.cases with
    | zero => exact congrArg Iso.hom (split_inert σ ψ b hb q G X)
    | succ x => exact congrArg Iso.hom (keep_inert σ (keepsAt_pair r x) b hb q G X)

/-- Splitting after commutes with splitting before. -/
theorem commutes_pairPost_pair :
    Commutes (pairPost σ ψ (r := r)) (b := pairMor s) fun _ => pairIso σ s :=
  commutes_of_app fun q G X y => by
    induction y using Fin.cases with
    | zero => exact congrArg Iso.hom (split_pair σ ψ q G X)
    | succ x => exact congrArg Iso.hom (keep_pair σ (keepsAt_pair r x) q G X)

/-- Splitting after commutes with forgetting before. -/
theorem commutes_pairPost_drop :
    Commutes (pairPost σ ψ (r := r)) (b := dropMor s) fun _ => dropIso σ s :=
  commutes_of_app fun q G X y => by
    induction y using Fin.cases with
    | zero => exact congrArg Iso.hom (split_drop σ ψ q G X)
    | succ x => exact congrArg Iso.hom (keep_drop σ (keepsAt_pair r x) q G X)

end FactorizationHomology.Bridge.HalfPlane

end

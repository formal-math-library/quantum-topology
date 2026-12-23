/-
Comparisons of values which are equalities on objects commute with corresponding operations.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Cocone
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Pullback

/-!
# Comparisons by equalities

Let values on one system, followed by a functor, be compared with the values pulled back from
another system by isomorphisms which are equalities on all tuples of objects. Then such a
comparison commutes with an operation as soon as the functor takes the operation of the first
values to that of the second at the image family, as arrows.

## Main results

* `DiscSystem.relabel_comm_of_arrow_mk_eq`, `DiscSystem.fuse_comm_of_arrow_mk_eq`,
  `DiscSystem.unit_comm_of_arrow_mk_eq`: the three squares.
-/

open CategoryTheory MonoidalCategory Canon DiscConfiguration

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe uY uZ uA vA uE vE uF vF

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
  [MonoidalCategory A] {E : Type uE} [Category.{vE} E] {E' : Type uF} [Category.{vF} E']
  {φ : Map S T} {Φ : E ⥤ E'} {v : Value S A E} {v' : Value T A E'} (O : Ops v) (O' : Ops v')
  (μ : ∀ r, v.postcomp Φ r ≅ v'.pullback φ r)
  (hμ : ∀ r (e : S.Y r) (X : Fin r → A), ∃ h, ((μ r).hom.app ⟨e⟩).app X = eqToHom h)

omit [MonoidalCategory A] in
private theorem comp_eqToHom_of_arrow_mk_eq {P Q P' Q' : E'} {f : P ⟶ Q} {f' : P' ⟶ Q'}
    (h : Arrow.mk f = Arrow.mk f') {m : Q ⟶ Q'} {n : P ⟶ P'} (hm : ∃ q, m = eqToHom q)
    (hn : ∃ p, n = eqToHom p) : f ≫ m = n ≫ f' := by
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨rfl, rfl⟩ := hn
  simpa using Arrow.mk_injective _ _ h

omit [MonoidalCategory A] in
private theorem arrow_mk_eqToHom_left {P Q R : E'} (p : P = Q) (f : Q ⟶ R) :
    Arrow.mk (eqToHom p ≫ f) = Arrow.mk f := by
  subst p
  simp

theorem arrow_mk_pullback_relabelAt {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : S.Y r)
    (X : Fin r → A) :
    Arrow.mk ((O'.pullback φ).relabelAt τ e X).hom =
      Arrow.mk (O'.relabelAt τ (φ.toMap r e) X).hom := by
  simp [Ops.pullback, Ops.relabelAt, Map.preIso, eqToHom_map, eqToHom_app]
  exact arrow_mk_eqToHom_left _ _

theorem arrow_mk_pullback_fuseAt {r : ℕ} (e : S.Y (r + 1)) (X : Fin (r + 2) → A) :
    Arrow.mk ((O'.pullback φ).fuseAt e X).hom =
      Arrow.mk (O'.fuseAt (φ.toMap (r + 1) e) X).hom := by
  simp [Ops.pullback, Ops.fuseAt, Map.preIso, eqToHom_map, eqToHom_app]
  exact arrow_mk_eqToHom_left _ _

theorem arrow_mk_pullback_unitAt {r : ℕ} (e : S.Y (r + 1)) (X : Fin r → A) :
    Arrow.mk ((O'.pullback φ).unitAt e X).hom =
      Arrow.mk (O'.unitAt (φ.toMap (r + 1) e) X).hom := by
  simp [Ops.pullback, Ops.unitAt, Map.preIso, eqToHom_map, eqToHom_app]
  exact arrow_mk_eqToHom_left _ _

include hμ in
/-- Renumbering commutes with a comparison by equalities. -/
theorem relabel_comm_of_arrow_mk_eq {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : S.Y r) (X : Fin r → A)
    (h : Arrow.mk (Φ.map (O.relabelAt τ e X).hom) =
      Arrow.mk (O'.relabelAt τ (φ.toMap r e) X).hom) :
    ((O.postcomp Φ).relabelAt τ e X).hom ≫ ((μ r).hom.app ⟨e⟩).app X =
      ((μ r).hom.app ⟨_⟩).app (X ∘ τ) ≫ ((O'.pullback φ).relabelAt τ e X).hom :=
  comp_eqToHom_of_arrow_mk_eq (h.trans (arrow_mk_pullback_relabelAt O' τ e X).symm) (hμ _ _ _)
    (hμ _ _ _)

include hμ in
/-- Splitting commutes with a comparison by equalities. -/
theorem fuse_comm_of_arrow_mk_eq {r : ℕ} (e : S.Y (r + 1)) (X : Fin (r + 2) → A)
    (h : Arrow.mk (Φ.map (O.fuseAt e X).hom) =
      Arrow.mk (O'.fuseAt (φ.toMap (r + 1) e) X).hom) :
    ((O.postcomp Φ).fuseAt e X).hom ≫
        ((μ (r + 1)).hom.app ⟨e⟩).app ((DiscTuple.merge A r).obj X) =
      ((μ (r + 2)).hom.app ⟨_⟩).app X ≫ ((O'.pullback φ).fuseAt e X).hom :=
  comp_eqToHom_of_arrow_mk_eq (h.trans (arrow_mk_pullback_fuseAt O' e X).symm) (hμ _ _ _)
    (hμ _ _ _)

include hμ in
/-- Forgetting commutes with a comparison by equalities. -/
theorem unit_comm_of_arrow_mk_eq {r : ℕ} (e : S.Y (r + 1)) (X : Fin r → A)
    (h : Arrow.mk (Φ.map (O.unitAt e X).hom) =
      Arrow.mk (O'.unitAt (φ.toMap (r + 1) e) X).hom) :
    ((O.postcomp Φ).unitAt e X).hom ≫ ((μ (r + 1)).hom.app ⟨e⟩).app (Fin.cons (𝟙_ A) X) =
      ((μ r).hom.app ⟨_⟩).app X ≫ ((O'.pullback φ).unitAt e X).hom :=
  comp_eqToHom_of_arrow_mk_eq (h.trans (arrow_mk_pullback_unitAt O' e X).symm) (hμ _ _ _)
    (hμ _ _ _)

end FactorizationHomology.Bridge.DiscSystem

end

import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Unbending
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Assembly
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ConnectedInjective
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ListValue

/-!
# Faithfulness on cells from the unit to lists of circles

In a bicategory a composite of a list of endomorphisms, each isomorphic to the circle of the next
degree, is isomorphic to the legs of a rotating Frobenius structure, so injectivity on cells out of
the identity into legs gives injectivity into every such composite. Over the standard circles a
functor onto the cells out of the unit is therefore bijective on them, if cells into the unit are
values of forests.

## Main results

* `CobordismLow.FramedFrobenius.nonempty_listHom_iso_legsObj`
* `CobordismLow.FramedFrobenius.bijective_map_listHom`: over the standard circles, bijectivity
  from surjectivity and forests.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace CobordismLow.FramedFrobenius

open Generation (listHom)

/-- The monoidal category of closed framed 1-bordisms. -/
private abbrev Closed := ((FramedPoints.empty : FramedPoints) ⟶ FramedPoints.empty)

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {b : B} [SymmetricCategory (EndMonoidal b)]
  (F : FramedFrobenius (EndMonoidal b)) {σ : ℤ → (b ⟶ b)}
  (hσ : ∀ n, Nonempty ((σ n : EndMonoidal b) ≅ F.X (n + 1)))

include hσ in
/-- A composite of a list of circles is isomorphic to the legs of the next degrees. -/
theorem nonempty_listHom_iso_legsObj : ∀ l : List ℤ,
    Nonempty ((listHom σ l : EndMonoidal b) ≅ F.legsObj (l.map (· + 1)))
  | [] => ⟨Iso.refl _⟩
  | n :: l => ⟨tensorIso (hσ n).some (nonempty_listHom_iso_legsObj l).some⟩

include hσ in
/-- A functor onto the cells from the unit to lists of circles is onto those to legs. -/
theorem surjective_map_legsObj (Φ : EndMonoidal b ⥤ Closed)
    (hsurj : ∀ l, Function.Surjective
      (Φ.map : (𝟙_ (EndMonoidal b) ⟶ listHom σ l) → _)) (ps : List ℤ) :
    Function.Surjective (Φ.map : (𝟙_ (EndMonoidal b) ⟶ F.legsObj ps) → _) := by
  obtain ⟨j⟩ := F.nonempty_listHom_iso_legsObj hσ (ps.map (· - 1))
  have hps : (ps.map (· - 1)).map (· + 1) = ps := by simp [Function.comp_def]
  let k := j ≪≫ eqToIso (congrArg F.legsObj hps)
  intro θ
  obtain ⟨f, hf⟩ := hsurj _ (θ ≫ Φ.map k.inv)
  exact ⟨f ≫ k.hom, by rw [Φ.map_comp, hf, Category.assoc, ← Φ.map_comp, k.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]⟩

include hσ in
/-- Over the circles of each turning, a functor onto the cells from the unit to lists of circles is
bijective on them, if cells into the unit are values of forests. -/
theorem bijective_map_listHom (Φ : EndMonoidal b ⥤ Closed) [Φ.Monoidal]
    {e : ∀ q, Φ.obj (F.X q) ≅ FramedModel.circleTurn (q - 1)} (H : F.OverCircle Φ e)
    (hsurj : ∀ l, Function.Surjective
      (Φ.map : (𝟙_ (EndMonoidal b) ⟶ listHom σ l) → _))
    (hforest : ∀ (qs : List ℤ) (f : F.legsObj qs ⟶ 𝟙_ (EndMonoidal b)),
      ∃ T : Forest qs, T.value F = f)
    (l : List ℤ) : Function.Bijective (Φ.map : (𝟙_ (EndMonoidal b) ⟶ listHom σ l) → _) :=
  have hsurj' := F.surjective_map_legsObj hσ Φ hsurj
  ⟨F.injective_map_out_of_unit Φ H
    (H.equiv_of_map_eval_eq hforest fun qs => F.surjective_map_costates Φ hsurj' qs []) hforest
    (F.nonempty_listHom_iso_legsObj hσ l).some, hsurj l⟩

end CobordismLow.FramedFrobenius

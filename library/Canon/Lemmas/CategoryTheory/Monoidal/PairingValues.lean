import Canon.Lemmas.CategoryTheory.Monoidal.UniversalPairing
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The values of a pairing at points

A pairing `e : R ⊗ M ⟶ W` sends a point `v : 𝟙 ⟶ M` to a map `R ⟶ W`.  This is natural in the
pairing, turns scalars of the unit into scalars of `W` and commutes with monoidal functors.  If
the pairing is universal, a form `f : M ⟶ 𝟙` gives a map `W ⟶ R`, and a map of the modules that
is a sum of products of forms and points has the corresponding sum as transpose.

## Main definitions and results

* `CategoryTheory.pairingValue`: the map at a point.
* `CategoryTheory.map_pairingValue`: monoidal functors commute with it.
* `CategoryTheory.IsTransposeUniversal.exists_formValue`: the map at a form.
* `CategoryTheory.IsTransposeUniversal.eq_sum_pairingValue_comp`: transposes of sums of products.
-/

universe v v' u u'

noncomputable section

namespace CategoryTheory

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R R' M M' W W' : C}

/-- The map of the source of a pairing to its target at a point. -/
def pairingValue (e : R ⊗ M ⟶ W) (v : 𝟙_ C ⟶ M) : R ⟶ W :=
  (ρ_ R).inv ≫ R ◁ v ≫ e

/-- Maps of pairings carry values to values. -/
lemma comp_pairingValue {e : R ⊗ M ⟶ W} {e' : R' ⊗ M' ⟶ W'} (f : R ⟶ R') (g : M ⟶ M') (j : W ⟶ W')
    (h : f ▷ M ≫ R' ◁ g ≫ e' = e ≫ j) (v : 𝟙_ C ⟶ M) :
    f ≫ pairingValue e' (v ≫ g) = pairingValue e v ≫ j := by
  rw [pairingValue, pairingValue, rightUnitor_inv_naturality_assoc,
    MonoidalCategory.whiskerLeft_comp, assoc, ← whisker_exchange_assoc, h, assoc, assoc]

/-- A transpose carries values to values. -/
lemma comp_pairingValue_of_transpose {e : R ⊗ M ⟶ W} {e' : R' ⊗ M' ⟶ W} (f : R' ⟶ R)
    (g : M ⟶ M') (h : f ▷ M ≫ e = R' ◁ g ≫ e') (v : 𝟙_ C ⟶ M) :
    f ≫ pairingValue e v = pairingValue e' (v ≫ g) := by
  rw [pairingValue, pairingValue, rightUnitor_inv_naturality_assoc,
    MonoidalCategory.whiskerLeft_comp, assoc, ← whisker_exchange_assoc, h]

/-- Scalars of the unit become scalars of the target. -/
lemma pairingValue_scalar_comp (e : R ⊗ M ⟶ W) (r : 𝟙_ C ⟶ 𝟙_ C) (v : 𝟙_ C ⟶ M) :
    pairingValue e (r ≫ v) = pairingValue e v ≫ (ρ_ W).inv ≫ W ◁ r ≫ (ρ_ W).hom := by
  rw [pairingValue, pairingValue, assoc, assoc, rightUnitor_inv_naturality_assoc,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality, rightUnitor_naturality_assoc, MonoidalCategory.whiskerLeft_comp,
    assoc]
  simp

/-- The composite of a map at a form with the value at a point. -/
lemma formValue_comp_pairingValue {e : R ⊗ M ⟶ W} {s : W ⟶ R} {f : M ⟶ 𝟙_ C}
    (h : s ▷ M ≫ e = W ◁ f ≫ (ρ_ W).hom) (v : 𝟙_ C ⟶ M) :
    s ≫ pairingValue e v = (ρ_ W).inv ≫ W ◁ (v ≫ f) ≫ (ρ_ W).hom := by
  rw [pairingValue, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, h,
    MonoidalCategory.whiskerLeft_comp, assoc]

/-- A universal pairing has a map at each form. -/
lemma IsTransposeUniversal.exists_formValue {e : R ⊗ M ⟶ W} (h : IsTransposeUniversal e)
    (f : M ⟶ 𝟙_ C) : ∃ s : W ⟶ R, s ▷ M ≫ e = W ◁ f ≫ (ρ_ W).hom :=
  (h W).2 _

section Functor

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- **Monoidal functors commute with values of pairings.** -/
lemma map_pairingValue (e : R ⊗ M ⟶ W) (v : 𝟙_ C ⟶ M) :
    F.map (pairingValue e v) = pairingValue (mapPairing F e) (ε F ≫ F.map v) := by
  simp only [pairingValue, mapPairing, Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_rightUnitor_inv, assoc, Functor.Monoidal.μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp]

/-- Monoidal transformations give maps of the images of a pairing. -/
lemma whiskerRight_comp_mapPairing {F' : C ⥤ D} [F'.Monoidal] (α : F ⟶ F') [NatTrans.IsMonoidal α]
    (e : R ⊗ M ⟶ W) :
    α.app R ▷ F.obj M ≫ F'.obj R ◁ α.app M ≫ mapPairing F' e = mapPairing F e ≫ α.app W := by
  rw [mapPairing, mapPairing, ← tensorHom_def_assoc, ← NatTrans.IsMonoidal.tensor_assoc, assoc,
    α.naturality]

end Functor

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C] (e : R ⊗ M ⟶ W)

/-- The value of a pairing at the points, as an additive map. -/
def pairingValueHom : (𝟙_ C ⟶ M) →+ (R ⟶ W) :=
  AddMonoidHom.mk' (pairingValue e) fun v v' => by
    simp [pairingValue, MonoidalPreadditive.whiskerLeft_add]

variable {e}

/-- **The transpose of a sum of products of forms and points.** -/
lemma IsTransposeUniversal.eq_sum_pairingValue_comp (h : IsTransposeUniversal e)
    {e' : R' ⊗ M' ⟶ W} {ι : Type*} [Fintype ι] (f : ι → (M ⟶ 𝟙_ C)) (g : ι → (𝟙_ C ⟶ M'))
    (s : ι → (W ⟶ R)) (hs : ∀ i, s i ▷ M ≫ e = W ◁ f i ≫ (ρ_ W).hom) {t : M ⟶ M'}
    (ht : t = ∑ i, f i ≫ g i) {z : R' ⟶ R} (hz : z ▷ M ≫ e = R' ◁ t ≫ e') :
    z = ∑ i, pairingValue e' (g i) ≫ s i := (h R').1 (by
  change z ▷ M ≫ e = (∑ i, pairingValue e' (g i) ≫ s i) ▷ M ≫ e
  rw [hz, ht, whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_whiskerRight, assoc, hs, ← whisker_exchange_assoc, rightUnitor_naturality,
    pairingValue, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp, assoc])

end Preadditive

end CategoryTheory

import Canon.Lemmas.CategoryTheory.Monoidal.UniversalPairing
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Universal pairings along a monoidal localisation

Let `L : T ⥤ A` be a monoidal functor with fully faithful right adjoint.  At an object whose unit
is invertible, a pairing is universal as soon as its image is, a duality in `A` gives a pairing of
`T`, and shifting the value of a universal pairing gives a universal pairing.

## Main results

* `CategoryTheory.Triangulated.exists_local_pairing`: a pairing from a local duality.
* `CategoryTheory.Triangulated.isTransposeUniversal_shiftPairing_iff`: shifts.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped ZeroObject

section Local

variable {T : Type u₁} [Category.{v₁} T] [MonoidalCategory T]
  {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {L : T ⥤ A} [L.Monoidal] {R : A ⥤ T} (adj : L ⊣ R)

omit [MonoidalCategory T] [MonoidalCategory A] [L.Monoidal] in
include adj in
/-- A left adjoint is bijective on maps into an object at which the unit is invertible. -/
lemma bijective_map_of_unit_isIso {W : T} (hW : IsIso (adj.unit.app W)) (Z : T) :
    Function.Bijective fun f : Z ⟶ W => L.map f := by
  refine ⟨fun f g (h : L.map f = L.map g) => ?_, fun g => ⟨adj.homEquiv _ _ g ≫ inv (adj.unit.app W),
    (adj.homEquiv _ _).injective ?_⟩⟩
  · rw [← cancel_mono (adj.unit.app W)]
    exact (adj.unit_naturality f).symm.trans ((congrArg (adj.unit.app Z ≫ R.map ·) h).trans
      (adj.unit_naturality g))
  · rw [adj.homEquiv_unit]
    exact (adj.unit_naturality _).trans (by simp)

include adj in
/-- A pairing between objects with invertible units is universal as soon as its image is. -/
theorem isTransposeUniversal_of_unit_isIso {M P W : T} (hP : IsIso (adj.unit.app P))
    (hW : IsIso (adj.unit.app W)) {e : P ⊗ M ⟶ W}
    (h : IsTransposeUniversal (mapPairing L e)) : IsTransposeUniversal e := fun Z => by
  have hinj := bijective_map_of_unit_isIso adj hW (Z ⊗ M)
  refine ⟨fun f g hfg => (bijective_map_of_unit_isIso adj hP Z).1 ((h (L.obj Z)).1 ?_), fun k => ?_⟩
  · have hfg' := congrArg L.map (show f ▷ M ≫ e = g ▷ M ≫ e from hfg)
    rw [map_transpose, map_transpose] at hfg'
    exact (cancel_epi (δ L Z M)).1 hfg'
  · obtain ⟨g, hg⟩ := (h (L.obj Z)).2 (μ L Z M ≫ L.map k)
    obtain ⟨f, rfl⟩ := (bijective_map_of_unit_isIso adj hP Z).2 g
    refine ⟨f, hinj.1 ?_⟩
    change L.map (f ▷ M ≫ e) = L.map k
    rw [map_transpose, show L.map f ▷ L.obj M ≫ mapPairing L e = μ L Z M ≫ L.map k from hg,
      ← assoc, Functor.Monoidal.δ_μ, id_comp]

include adj in
/-- At an object with invertible unit, a pairing into the unit is universal if its image is. -/
theorem isTransposeUniversal_pairingAt_of_unit_isIso {M D : T} {e : D ⊗ M ⟶ 𝟙_ T} {W : T}
    (hW : IsIso (adj.unit.app W)) (hWD : IsIso (adj.unit.app (W ⊗ D)))
    (h : IsTransposeUniversal (pairingAt (mapUnitPairing L e) (L.obj W))) :
    IsTransposeUniversal (pairingAt e W) :=
  isTransposeUniversal_of_unit_isIso adj hWD hW
    (h.of_iso (δ L W D) (𝟙 _) (by rw [mapPairing_pairingAt, comp_id]))

variable [R.Full] [R.Faithful]

include adj in
/-- The universal pairing at an object with invertible unit, from a dual after restriction. -/
theorem exists_local_pairing {M : T} (d : A) [ExactPairing (L.obj M) d] {W : T}
    (hW : IsIso (adj.unit.app W)) (hWd : IsIso (adj.unit.app (W ⊗ R.obj d))) :
    ∃ e : (W ⊗ R.obj d) ⊗ M ⟶ W,
      IsTransposeUniversal (mapPairing L e) ∧ IsTransposeUniversal e := by
  let t : L.obj (W ⊗ R.obj d) ⟶ L.obj W ⊗ d := δ L W (R.obj d) ≫ L.obj W ◁ adj.counit.app d
  let eA := t ▷ L.obj M ≫ pairingAt (ε_ (L.obj M) d) (L.obj W)
  have heA : IsTransposeUniversal eA :=
    (isTransposeUniversal_pairingAt (L.obj M) d (L.obj W)).of_iso t (𝟙 _) (by simp [eA])
  obtain ⟨e, he⟩ := (bijective_map_of_unit_isIso adj hW _).2 (δ L _ M ≫ eA)
  have h : IsTransposeUniversal (mapPairing L e) := by
    have : mapPairing L e = eA := by
      rw [mapPairing, show L.map e = δ L _ M ≫ eA from he, Functor.Monoidal.μ_δ_assoc]
    rwa [this]
  exact ⟨e, h, isTransposeUniversal_of_unit_isIso adj hWd hW h⟩

end Local

section Shift

variable {T : Type u₁} [Category.{v₁} T] [MonoidalCategory T] [HasShift T ℤ] {M : T}
  [(tensorRight M).CommShift ℤ]

/-- The shift of a pairing. -/
noncomputable def shiftPairing {R W : T} (e : R ⊗ M ⟶ W) (n : ℤ) : R⟦n⟧ ⊗ M ⟶ W⟦n⟧ :=
  ((tensorRight M).commShiftIso n).hom.app R ≫ e⟦n⟧'

/-- Shifting commutes with transposition. -/
lemma shift_transpose {R W Z : T} (e : R ⊗ M ⟶ W) (n : ℤ) (f : Z ⟶ R) :
    f⟦n⟧' ▷ M ≫ shiftPairing e n =
      ((tensorRight M).commShiftIso n).hom.app Z ≫ (f ▷ M ≫ e)⟦n⟧' := by
  have h := ((tensorRight M).commShiftIso n).hom.naturality f
  dsimp at h
  rw [shiftPairing, reassoc_of% h, Functor.map_comp]

/-- A pairing is universal iff its shift is. -/
theorem isTransposeUniversal_shiftPairing_iff {R W : T} (e : R ⊗ M ⟶ W) (n : ℤ) :
    IsTransposeUniversal (shiftPairing e n) ↔ IsTransposeUniversal e := by
  -- transposition along the shift, after a shift of the source, is the shift of transposition
  let S (Z : T) : (Z ⟶ R) → (Z⟦n⟧ ⊗ M ⟶ W⟦n⟧) := fun f => f⟦n⟧' ▷ M ≫ shiftPairing e n
  have hmap : ∀ {X Y : T}, Function.Bijective fun f : X ⟶ Y => f⟦n⟧' := fun {X Y} =>
    ⟨(shiftFunctor T n).map_injective, (shiftFunctor T n).map_surjective⟩
  have hS : ∀ Z, Function.Bijective (S Z) ↔ Function.Bijective fun f : Z ⟶ R => f ▷ M ≫ e := by
    intro Z
    have hc : Function.Bijective fun g : Z ⊗ M ⟶ W =>
        ((tensorRight M).commShiftIso n).hom.app Z ≫ g⟦n⟧' :=
      ((((tensorRight M).commShiftIso n).app Z).homCongr (Iso.refl _)).symm.bijective.comp hmap
        |> fun h => by simpa [Function.comp_def] using h
    have heq : S Z = (fun g : Z ⊗ M ⟶ W =>
        ((tensorRight M).commShiftIso n).hom.app Z ≫ g⟦n⟧' ) ∘ fun f : Z ⟶ R => f ▷ M ≫ e :=
      funext fun f => shift_transpose e n f
    rw [heq]
    exact ⟨fun h => ⟨h.1.of_comp, fun y => by
      obtain ⟨x, hx⟩ := h.2 (((tensorRight M).commShiftIso n).hom.app Z ≫ y⟦n⟧' )
      exact ⟨x, hc.1 hx⟩⟩, hc.comp⟩
  refine ⟨fun h Z => (hS Z).1 ((h _).comp hmap), fun h Z => ?_⟩
  let i : (Z⟦-n⟧)⟦n⟧ ≅ Z := (shiftEquiv T n).counitIso.app Z
  have hb : Function.Bijective fun f : Z ⟶ R⟦n⟧ => (i.hom ≫ f) ▷ M ≫ shiftPairing e n := by
    have h' := (hS (Z⟦-n⟧)).2 (h _)
    refine ⟨fun f g hfg => ?_, fun k => ?_⟩
    · obtain ⟨f', hf⟩ := hmap.2 (i.hom ≫ f)
      obtain ⟨g', hg⟩ := hmap.2 (i.hom ≫ g)
      have hf' : f'⟦n⟧' = i.hom ≫ f := hf
      have hg' : g'⟦n⟧' = i.hom ≫ g := hg
      have : f' = g' := h'.1 (by simpa [S, hf', hg'] using hfg)
      exact (cancel_epi i.hom).1 (hf'.symm.trans (this ▸ hg'))
    · obtain ⟨f', hf⟩ := h'.2 k
      exact ⟨i.inv ≫ f'⟦n⟧' , by simpa [S] using hf⟩
  refine ⟨fun f g hfg => hb.1 ?_, fun k => ?_⟩
  · change (i.hom ≫ f) ▷ M ≫ _ = (i.hom ≫ g) ▷ M ≫ _
    rw [comp_whiskerRight, comp_whiskerRight, assoc, assoc]
    exact congrArg (i.hom ▷ M ≫ ·) hfg
  · obtain ⟨f, hf⟩ := hb.2 (i.hom ▷ M ≫ k)
    refine ⟨f, ?_⟩
    rw [← cancel_epi (i.hom ▷ M)]
    simpa using hf

end Shift

end CategoryTheory.Triangulated

import Canon.Lemmas.CategoryTheory.FiberedCategory.UniversalAlong
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Universal arrows from adjoints of transport

Let `π : 𝒳 ⥤ 𝒮` and let `G : A ⥤ B` be transport along `f : R ⟶ S` between models of the fibres
over `R` and `S`.  The units of a left adjoint of `G` are universal along `f`, and a square of
transports with invertible mates gives a square of the base that preserves universal arrows.

## Main definitions and results

* `CategoryTheory.Functor.IsFibreModel`: a functor that is a fibre of `π`.
* `CategoryTheory.Functor.isUniversalAlong_unit`: units are universal.
* `CategoryTheory.Functor.preservesUniversalAlong_of_mate`: invertible mates give preservation.
-/

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] (π : 𝒳 ⥤ 𝒮)

/-- The functor `ι` is faithful, reaches every object over `R` and reaches exactly the morphisms
over the identity of `R` between them. -/
structure IsFibreModel {A : Type u₃} [Category.{v₃} A] (R : 𝒮) (ι : A ⥤ 𝒳) : Prop where
  /-- The morphisms lie over the identity. -/
  isHomLift : ∀ {x y : A} (m : x ⟶ y), π.IsHomLift (𝟙 R) (ι.map m)
  /-- Morphisms over the identity come from `A`. -/
  exists_map_eq : ∀ {x y : A} (ψ : ι.obj x ⟶ ι.obj y), π.IsHomLift (𝟙 R) ψ →
    ∃ m : x ⟶ y, ι.map m = ψ
  /-- The functor is faithful. -/
  map_injective : ∀ {x y : A} {m m' : x ⟶ y}, ι.map m = ι.map m' → m = m'
  /-- Every object over `R` comes from `A`. -/
  exists_obj_eq : ∀ c : 𝒳, π.obj c = R → ∃ x : A, c = ι.obj x

variable {π} {R S : 𝒮} {f : R ⟶ S}
  {A : Type u₃} [Category.{v₃} A] {ιA : A ⥤ 𝒳} {B : Type u₄} [Category.{v₄} B] {ιB : B ⥤ 𝒳}
  {G : A ⥤ B} {L : B ⥤ A}

/-- The unit of a left adjoint of transport along `f` is universal along `f`. -/
theorem isUniversalAlong_unit (hA : π.IsFibreModel R ιA) (hB : π.IsFibreModel S ιB)
    (τ : ∀ y : A, ιA.obj y ⟶ ιB.obj (G.obj y)) (hτ : ∀ y, π.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : A} (m : y ⟶ y'), ιA.map m ≫ τ y' = τ y ≫ ιB.map (G.map m))
    (adj : L ⊣ G) (x : B) :
    π.IsUniversalAlong f (τ (L.obj x)) (ιB.map (adj.unit.app x)) := by
  refine ⟨hτ _, hB.isHomLift _, fun a' b' φ' hφ' k hk => ?_⟩
  obtain ⟨y, rfl⟩ := hA.exists_obj_eq a' (IsHomLift.domain_eq π f φ')
  have := hτ y
  have := hτ (L.obj x)
  obtain ⟨c, hc, hc'⟩ := exists_iso_of_isStronglyCocartesian (π := π) (f := f) (τ y) φ'
  have : π.IsHomLift (𝟙 S) c.inv := IsHomLift.lift_id_inv π S c
  obtain ⟨m, hm⟩ := hB.exists_map_eq (k ≫ c.inv) (isHomLift_id_comp k c.inv)
  have htr : ∀ n, ιB.map (adj.unit.app x) ≫ ιB.map (G.map n) = ιB.map (adj.homEquiv x y n) :=
    fun n => by rw [adj.homEquiv_unit, ιB.map_comp]
  let n := (adj.homEquiv x y).symm m
  have := hB.isHomLift (G.map n)
  refine ⟨ιA.map n, ⟨hA.isHomLift n, ιB.map (G.map n) ≫ c.hom, isHomLift_id_comp _ _, ?_, ?_⟩,
    ?_⟩
  · rw [← reassoc_of% (hnat n), hc']
  · rw [reassoc_of% (htr n), Equiv.apply_symm_apply, hm, Category.assoc, c.inv_hom_id,
      Category.comp_id]
  rintro h ⟨hh, l, hl, hl', hl''⟩
  obtain ⟨n', rfl⟩ := hA.exists_map_eq h hh
  have := hB.isHomLift (G.map n')
  have : π.IsHomLift (𝟙 S) (ιB.map (G.map n') ≫ c.hom) := isHomLift_id_comp _ _
  have hn' : l = ιB.map (G.map n') ≫ c.hom :=
    IsStronglyCocartesian.ext π f (τ (L.obj x)) (𝟙 S) (by
      rw [hl', ← reassoc_of% (hnat n'), hc'])
  congr 1
  refine (Equiv.eq_symm_apply _).2 (hB.map_injective ?_)
  rw [← htr n', hm, ← hl'', hn', Category.assoc, Category.assoc, c.hom_inv_id, Category.comp_id]

variable {R' S' : 𝒮} {f' : R' ⟶ S'} {u : R ⟶ R'} {v : S ⟶ S'}
  {A' : Type u₅} [Category.{v₅} A'] {ιA' : A' ⥤ 𝒳} {B' : Type u₆} [Category.{v₆} B']
  {ιB' : B' ⥤ 𝒳} {G' : A' ⥤ B'} {L' : B' ⥤ A'} {U : A ⥤ A'} {V : B ⥤ B'}

/-- Transports around a square whose mates are invertible: the square of the base preserves
universal arrows. -/
theorem preservesUniversalAlong_of_mate (hA : π.IsFibreModel R ιA) (hB : π.IsFibreModel S ιB)
    (hA' : π.IsFibreModel R' ιA') (hB' : π.IsFibreModel S' ιB')
    (τ : ∀ y : A, ιA.obj y ⟶ ιB.obj (G.obj y)) (hτ : ∀ y, π.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : A} (m : y ⟶ y'), ιA.map m ≫ τ y' = τ y ≫ ιB.map (G.map m))
    (τ' : ∀ y : A', ιA'.obj y ⟶ ιB'.obj (G'.obj y))
    (hτ' : ∀ y, π.IsStronglyCocartesian f' (τ' y))
    (hnat' : ∀ {y y' : A'} (m : y ⟶ y'), ιA'.map m ≫ τ' y' = τ' y ≫ ιB'.map (G'.map m))
    (μ : ∀ y : A, ιA.obj y ⟶ ιA'.obj (U.obj y)) (hμ : ∀ y, π.IsStronglyCocartesian u (μ y))
    (ν : ∀ z : B, ιB.obj z ⟶ ιB'.obj (V.obj z)) (hν : ∀ z, π.IsStronglyCocartesian v (ν z))
    (hnatV : ∀ {z z' : B} (m : z ⟶ z'), ιB.map m ≫ ν z' = ν z ≫ ιB'.map (V.map m))
    (α : ∀ y : A, V.obj (G.obj y) ≅ G'.obj (U.obj y))
    (hα : ∀ y, τ y ≫ ν (G.obj y) ≫ ιB'.map (α y).hom = μ y ≫ τ' (U.obj y))
    (adj : L ⊣ G) (adj' : L' ⊣ G')
    (hmate : ∀ x : B, ∃ m : L'.obj (V.obj x) ≅ U.obj (L.obj x),
      adj'.unit.app (V.obj x) ≫ G'.map m.hom = V.map (adj.unit.app x) ≫ (α (L.obj x)).hom) :
    π.PreservesUniversalAlong f u v f' := by
  refine PreservesUniversalAlong.of_exists fun c hc => ?_
  obtain ⟨x, rfl⟩ := hB.exists_obj_eq c hc
  obtain ⟨m, hm⟩ := hmate x
  refine ⟨_, _, _, _, _, _, _, μ (L.obj x), ν (G.obj (L.obj x)) ≫ ιB'.map (α (L.obj x)).hom, ν x,
    τ' (U.obj (L.obj x)), ιB'.map (V.map (adj.unit.app x) ≫ (α (L.obj x)).hom),
    isUniversalAlong_unit hA hB τ hτ hnat adj x, hμ _, ?_, hν x, hα _, ?_, ?_⟩
  · have := hν (G.obj (L.obj x))
    have := hB'.isHomLift (α (L.obj x)).hom
    have : π.IsStronglyCocartesian (v ≫ 𝟙 S')
        (ν (G.obj (L.obj x)) ≫ ιB'.map (α (L.obj x)).hom) := inferInstance
    simpa only [Category.comp_id] using this
  · rw [ιB'.map_comp, ← Category.assoc, ← hnatV]
    exact Category.assoc _ _ _
  · rw [← hm, ιB'.map_comp]
    have : π.IsHomLift (𝟙 R') (ιA'.mapIso m).hom := hA'.isHomLift m.hom
    have : π.IsHomLift (𝟙 S') (ιB'.mapIso (G'.mapIso m)).hom := hB'.isHomLift _
    exact (isUniversalAlong_unit hA' hB' τ' hτ' hnat' adj' (V.obj x)).of_iso (ιA'.mapIso m)
      (ιB'.mapIso (G'.mapIso m)) (hnat' m.hom).symm

end CategoryTheory.Functor

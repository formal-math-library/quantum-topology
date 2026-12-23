/-
A monoidal functor on the endomorphisms of a generator extends to a pseudofunctor.
-/
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Functor
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Existence
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Extension

/-!
# Extension of monoidal functors from a generator

A monoidal functor from the endomorphisms of `R` to those of `I` is multiplicative with a unit, so
it extends to a pseudofunctor `G`, and the point `𝟙 R` gives an equivalence `I ⟶ G R` that carries
the functor to `G` on the endomorphisms, compatibly with units and composites.

## Main definitions and results

* `CategoryTheory.Bicategory.EndoMap.ofMonoidal`: the multiplicative functor.
* `CategoryTheory.Bicategory.PointFamily.act_id`: the unit acts trivially on a family.
* `CategoryTheory.Bicategory.Realisation.exists_extension_ofMonoidal`: the extension.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {R : M} {I : D} (F : EndMonoidal R ⥤ EndMonoidal I) [F.Monoidal]

namespace EndoMap

/-- A monoidal functor as a multiplicative one. -/
@[simps, reducible]
def ofMonoidal : EndoMap R I where
  functor :=
    { obj := fun c => F.obj c
      map := fun η => F.map η
      map_id := fun c => F.map_id c
      map_comp := fun η θ => F.map_comp η θ }
  comp c d := (Functor.Monoidal.μIso F c d).symm
  comp_naturality_left η d := (Functor.OplaxMonoidal.δ_natural_left F η d).symm
  comp_naturality_right c _ _ η := (Functor.OplaxMonoidal.δ_natural_right F c η).symm
  comp_assoc c d e := (Functor.OplaxMonoidal.associativity F c d e).symm

/-- The comparison of identities of a monoidal functor. -/
abbrev ofMonoidalUnit : (ofMonoidal F).functor.obj (𝟙 R) ≅ 𝟙 I :=
  (Functor.Monoidal.εIso F).symm

theorem ofMonoidal_left_unit (d : R ⟶ R) :
    ((ofMonoidal F).comp (𝟙 R) d).hom ≫ (ofMonoidalUnit F).hom ▷ (ofMonoidal F).functor.obj d ≫
        (λ_ _).hom = (ofMonoidal F).functor.map (λ_ d).hom :=
  (Functor.Monoidal.map_leftUnitor F d).symm

theorem ofMonoidal_right_unit (c : R ⟶ R) :
    ((ofMonoidal F).comp c (𝟙 R)).hom ≫ (ofMonoidal F).functor.obj c ◁ (ofMonoidalUnit F).hom ≫
        (ρ_ _).hom = (ofMonoidal F).functor.map (ρ_ c).hom :=
  (Functor.Monoidal.map_rightUnitor F c).symm

end EndoMap

namespace PointFamily

variable {ψ : EndoMap R I} {X : M} {T : D}

/-- The unit acts trivially on a family. -/
theorem act_id (W : PointFamily ψ X T) (e : ψ.functor.obj (𝟙 R) ≅ 𝟙 I)
    (hel : ∀ d : R ⟶ R, (ψ.comp (𝟙 R) d).hom ≫ e.hom ▷ ψ.functor.obj d ≫ (λ_ _).hom =
      ψ.functor.map (λ_ d).hom) (x : R ⟶ X) :
    (W.act (𝟙 R) x).hom ≫ W.functor.map (λ_ x).hom =
      e.hom ▷ W.functor.obj x ≫ (λ_ _).hom := by
  set L := (W.act (𝟙 R) x).hom ≫ W.functor.map (λ_ x).hom with hL
  -- whiskered by the unit, `L` is the unit of the composite
  have h : ψ.functor.obj (𝟙 R) ◁ L =
      (α_ _ _ _).inv ≫ (e.hom ▷ ψ.functor.obj (𝟙 R) ≫ (λ_ _).hom) ▷ W.functor.obj x := by
    have hc : (ψ.comp (𝟙 R) (𝟙 R)).inv ≫ ψ.functor.map (λ_ (𝟙 R)).hom =
        e.hom ▷ ψ.functor.obj (𝟙 R) ≫ (λ_ _).hom := by
      rw [← hel, Iso.inv_hom_id_assoc]
    rw [← cancel_mono (W.act (𝟙 R) x).hom, hL, Bicategory.whiskerLeft_comp, Category.assoc,
      W.act_naturality_right, ← hc, Category.assoc, ← cancel_epi (α_ _ _ _).hom,
      ← cancel_epi ((ψ.comp (𝟙 R) (𝟙 R)).hom ▷ W.functor.obj x), reassoc_of% (W.act_assoc _ _ x)]
    simp [W.act_naturality_left, ← Functor.map_comp]
    congr 2
    bicategory
  -- and the unit is invertible
  have h' : ψ.functor.obj (𝟙 R) ◁ L =
      e.hom ▷ (ψ.functor.obj (𝟙 R) ≫ W.functor.obj x) ≫ (λ_ _).hom ≫ L ≫ (λ_ _).inv ≫
        e.inv ▷ W.functor.obj x := by
    calc ψ.functor.obj (𝟙 R) ◁ L
        = e.hom ▷ (ψ.functor.obj (𝟙 R) ≫ W.functor.obj x) ≫ 𝟙 I ◁ L ≫
            e.inv ▷ W.functor.obj x := by
          rw [← whisker_exchange_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
            Category.comp_id]
      _ = _ := by simp
  rw [h'] at h
  have h'' : L ≫ (λ_ _).inv ≫ e.inv ▷ W.functor.obj x = 𝟙 _ := by
    rw [← cancel_epi (e.hom ▷ (ψ.functor.obj (𝟙 R) ≫ W.functor.obj x) ≫ (λ_ _).hom),
      Category.assoc, h, Category.comp_id]
    simp
  rw [← cancel_mono ((λ_ (W.functor.obj x)).inv ≫ e.inv ▷ W.functor.obj x)]
  simpa using h''

end PointFamily

namespace Realisation

variable {ψ : EndoMap R I} {r : ∀ X, PointRetraction R X} (P : ∀ X, Realisation ψ (r X))
  (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b))

/-- The point `𝟙 R` of the realisation of `R`. -/
abbrev basePoint : I ⟶ (P R).obj := (P R).points.functor.obj (𝟙 R)

include hD in
/-- The point `𝟙 R` is an equivalence. -/
theorem isEquivalence_basePoint (e : ψ.functor.obj (𝟙 R) ≅ 𝟙 I) :
    IsEquivalence (basePoint P) := by
  obtain ⟨g, ⟨i⟩⟩ := ((P R).restrict_essSurj (hD _ _)).mem_essImage (PointFamily.regular ψ)
  let i₀ : basePoint P ≫ g ≅ ψ.functor.obj (𝟙 R) := PointFamily.appIso i (𝟙 R)
  let j : (PointFamily.regular ψ).postcomp (basePoint P) ≅ (P R).points :=
    PointFamily.isoMk (NatIso.ofComponents
      (fun x => (P R).points.act x (𝟙 R) ≪≫ (P R).points.functor.mapIso (ρ_ x)) fun {x y} θ => by
        change ψ.functor.map θ ▷ _ ≫ ((P R).points.act y (𝟙 R)).hom ≫ _ =
          (((P R).points.act x (𝟙 R)).hom ≫ _) ≫ (P R).points.functor.map θ
        simp [(P R).points.act_naturality_left_assoc, ← Functor.map_comp]) fun c x => by
      change ψ.functor.obj c ◁ (((P R).points.act x (𝟙 R)).hom ≫
          (P R).points.functor.map (ρ_ x).hom) ≫ ((P R).points.act c x).hom =
        ((α_ _ _ _).inv ≫ (ψ.comp c x).inv ▷ _) ≫ ((P R).points.act (c ≫ x) (𝟙 R)).hom ≫
          (P R).points.functor.map (ρ_ (c ≫ x)).hom
      rw [Bicategory.whiskerLeft_comp, Category.assoc, (P R).points.act_naturality_right,
        ← cancel_epi (α_ _ _ _).hom, ← cancel_epi ((ψ.comp c x).hom ▷ _),
        reassoc_of% ((P R).points.act_assoc c x (𝟙 R))]
      simp [← Functor.map_comp]
  have := (P R).restrict_full (T := (P R).obj)
  have := (P R).restrict_faithful (T := (P R).obj)
  refine ⟨g, ⟨(i₀ ≪≫ e).symm⟩, ⟨((P R).restrict (P R).obj).preimageIso ?_⟩⟩
  exact PointFamily.postcompComp _ g (basePoint P) ≪≫ PointFamily.postcompIso i _ ≪≫ j ≪≫
    (PointFamily.isoMk (NatIso.ofComponents (fun x => ρ_ _) fun θ => by simp) fun c x => by
      simp).symm

/-- The square at `𝟙 R` of the extension. -/
def baseSquare (c : R ⟶ R) : ψ.functor.obj c ≫ basePoint P ≅ basePoint P ≫ map P hD c :=
  (P R).points.act c (𝟙 R) ≪≫ (P R).points.functor.mapIso (ρ_ c ≪≫ (λ_ c).symm) ≪≫
    (mapPoint P hD (𝟙 R) c).symm

theorem baseSquare_naturality {c d : R ⟶ R} (η : c ⟶ d) :
    ψ.functor.map η ▷ basePoint P ≫ (baseSquare P hD d).hom =
      (baseSquare P hD c).hom ≫ basePoint P ◁ map₂ P hD η := by
  simp only [baseSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    whiskerLeft_map₂, Iso.inv_hom_id_assoc, (P R).points.act_naturality_left_assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  congr 3
  simp

theorem baseSquare_id (e : ψ.functor.obj (𝟙 R) ≅ 𝟙 I)
    (hel : ∀ d : R ⟶ R, (ψ.comp (𝟙 R) d).hom ≫ e.hom ▷ ψ.functor.obj d ≫ (λ_ _).hom =
      ψ.functor.map (λ_ d).hom) :
    (baseSquare P hD (𝟙 R)).hom ≫ basePoint P ◁ (mapId P hD R).hom =
      e.hom ▷ basePoint P ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  simp only [baseSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    whiskerLeft_mapId, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% ((P R).points.act_id e hel (𝟙 R)), ← Functor.map_comp_assoc]
  simp [unitors_equal]

theorem baseSquare_comp (c d : R ⟶ R) :
    (baseSquare P hD (c ≫ d)).hom ≫ basePoint P ◁ (mapComp P hD c d).hom =
      (ψ.comp c d).hom ▷ basePoint P ≫ (α_ _ _ _).hom ≫
        ψ.functor.obj c ◁ (baseSquare P hD d).hom ≫ (α_ _ _ _).inv ≫
          (baseSquare P hD c).hom ▷ map P hD d ≫ (α_ _ _ _).hom := by
  have hf : ψ.functor.obj c ◁ (mapPoint P hD (𝟙 R) d).hom ≫
        ((P R).points.act c (𝟙 R ≫ d)).hom ≫ (P R).points.functor.map (α_ c (𝟙 R) d).inv =
      ((α_ _ _ _).inv ≫ ((P R).points.act c (𝟙 R)).hom ▷ map P hD d) ≫
        (mapPoint P hD (c ≫ 𝟙 R) d).hom :=
    (mapFamilyIso P hD d).hom.comm c (𝟙 R)
  have hc : (α_ _ _ _).inv ≫ ((P R).points.act c (𝟙 R)).hom ▷ map P hD d =
      ψ.functor.obj c ◁ (mapPoint P hD (𝟙 R) d).hom ≫
        ((P R).points.act c (𝟙 R ≫ d)).hom ≫ (P R).points.functor.map (α_ c (𝟙 R) d).inv ≫
          (mapPoint P hD (c ≫ 𝟙 R) d).inv := by
    rw [reassoc_of% hf, Iso.hom_inv_id, Category.comp_id]
  simp only [baseSquare, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, whiskerLeft_mapComp_hom,
    Iso.inv_hom_id_assoc]
  rw [reassoc_of% hc]
  simp only [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc,
    (P R).points.act_naturality_right_assoc, reassoc_of% ((P R).points.act_assoc c d (𝟙 R))]
  simp only [← mapPoint_inv_naturality_assoc, ← Functor.map_comp_assoc]
  congr 3
  bicategory

include hD in
/-- **A monoidal functor on the endomorphisms of a generator extends to a pseudofunctor.** -/
theorem exists_extension_ofMonoidal (hM : ∀ X, ∃ (r : PointRetraction R X)
      (adj : r.point ⊣ r.back), adj.counit = r.ret) (hsplit : SeparableMonadsSplit D) :
    ∃ (G : M ⥤ᵖ D) (ι : I ⟶ G.obj R) (σ : ∀ c : R ⟶ R, F.obj c ≫ ι ≅ ι ≫ G.map c),
      IsEquivalence ι ∧
      (∀ {c d : R ⟶ R} (η : c ⟶ d),
        F.map η ▷ ι ≫ (σ d).hom = (σ c).hom ≫ ι ◁ G.map₂ η) ∧
      (σ (𝟙 R)).hom ≫ ι ◁ (G.mapId R).hom =
        Functor.OplaxMonoidal.η F ▷ ι ≫ (λ_ ι).hom ≫ (ρ_ ι).inv ∧
      ∀ c d : R ⟶ R, (σ (c ≫ d)).hom ≫ ι ◁ (G.mapComp c d).hom =
        δ F c d ▷ ι ≫ (α_ _ _ _).hom ≫ F.obj c ◁ (σ d).hom ≫
          (α_ _ _ _).inv ≫ (σ c).hom ▷ G.map d ≫ (α_ _ _ _).hom := by
  choose r adj hc using hM
  have P (X : M) : Realisation (EndoMap.ofMonoidal F) (r X) :=
    (nonempty_of_separableMonadsSplit hD (adj X) (hc X) hsplit (EndoMap.ofMonoidalUnit F)
      (EndoMap.ofMonoidal_left_unit F) (EndoMap.ofMonoidal_right_unit F)).some
  exact ⟨pseudofunctor P hD, basePoint P, baseSquare P hD,
    isEquivalence_basePoint P hD (EndoMap.ofMonoidalUnit F),
    fun η => baseSquare_naturality P hD η,
    baseSquare_id P hD (EndoMap.ofMonoidalUnit F) (EndoMap.ofMonoidal_left_unit F),
    baseSquare_comp P hD⟩

end Realisation

end CategoryTheory.Bicategory

end

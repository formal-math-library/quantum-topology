import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.FusionFieldTheory.Labels.GoodCaps
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Squares over units

A cell `w : 𝟙 a ⟶ f ≫ g` through which the unit of an adjunction `f ⊣ g` factors by an
endomorphism of the identity is itself such a unit: endomorphisms of the identity pass through
all endomorphisms of `g`, so a one-sided inverse of the mate of `w` is two-sided. In the two-level
lax coslice this makes a square with degenerate horizontal side over a unit a unit, once the two
short edges of its top are adjoint over that unit. Over a pseudofunctor with lifts of cells of
given target which reflects isomorphisms, the first of these two edges is a lift of a left adjoint
of the vertical part of the second, followed by a left adjoint of its horizontal part.

## Main results

* `FusionFieldTheory.Colour.exists_adjunction_unit_of_factor`: **the unit.**
* `FusionFieldTheory.Colour.exists_lift_factor`: **the first edge from the second.**
* `FusionFieldTheory.Colour.exists_adjunction_unit_of_lift`: **cells over the unit are units.**
-/

open CategoryTheory Bicategory

namespace FusionFieldTheory.Colour

universe w v u w' v' u' w'' v'' u''

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- **A cell through which a unit factors is a unit.** -/
theorem exists_adjunction_unit_of_factor (adj : f ⊣ g) {w : 𝟙 a ⟶ f ≫ g} {h : 𝟙 a ⟶ 𝟙 a}
    (hw : h ≫ w = adj.unit) : ∃ adj' : f ⊣ g, adj'.unit = w := by
  obtain ⟨e, rfl⟩ := (bijective_unit_comp_whiskerLeft adj).2 w
  -- the mate of `h` on the right adjoint
  let d : g ⟶ g := (ρ_ g).inv ≫ g ◁ h ≫ (ρ_ g).hom
  have hd : h ≫ adj.unit = adj.unit ≫ f ◁ d := by
    calc
      _ = 𝟙 _ ⊗≫ (𝟙 a ◁ h ≫ adj.unit ▷ 𝟙 a) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ 𝟙 a ≫ (f ≫ g) ◁ h) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by simp only [d]; bicategory
  have hde : d ≫ e = 𝟙 g := (bijective_unit_comp_whiskerLeft adj).1 (by
    simp only [whiskerLeft_comp, whiskerLeft_id, Category.comp_id]
    rw [← Category.assoc, ← hd, Category.assoc]
    exact hw)
  have hed : e ≫ d = 𝟙 g := by
    rw [← hde]
    simp only [d, Category.assoc]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  exact (exists_adjunction_unit_comp_whiskerLeft_iff adj e).2 ⟨d, hed, hde⟩

variable {B' : Type u'} [Bicategory.{w', v'} B'] (P : B ⥤ᵖ B')

/-- **The first edge from the second.** Let the image of `f` be left adjoint to the composite of
the images of `h` and `v`, with `r ⊣ h` upstairs and `u` left adjoint to the image of `v`. Then
`f` is `v₀ ≫ r` for a lift `v₀` of `u` with a cell to `f ≫ h` whose image is the unit, and this
cell is the unit of `r ⊣ h` beside `v₀`. -/
theorem exists_lift_factor
    (lift : ∀ {x y : B} (f : x ⟶ y) {F : P.obj x ⟶ P.obj y} (θ : F ⟶ P.map f),
      ∃ (f' : x ⟶ y) (φ : f' ⟶ f) (i : P.map f' ≅ F), P.map₂ φ = i.hom ≫ θ)
    (reflect : ∀ {x y : B} {f g : x ⟶ y} (φ : f ⟶ g), IsIso (P.map₂ φ) → IsIso φ)
    {a b m : B} {f : a ⟶ b} {h : b ⟶ m} {v : m ⟶ a} {r : m ⟶ b} (adj : r ⊣ h)
    {u : P.obj a ⟶ P.obj m} (e : u ⊣ P.map v) (A : P.map f ⊣ P.map h ≫ P.map v) :
    ∃ (v₀ : a ⟶ m) (φ : v₀ ⟶ f ≫ h) (i : P.map v₀ ≅ u),
      e.unit ≫ (i.inv ≫ P.map₂ φ ≫ (P.mapComp f h).hom) ▷ P.map v ≫ (α_ _ _ _).hom = A.unit ∧
        ∃ ξ : v₀ ≫ r ≅ f,
          (ρ_ v₀).inv ≫ v₀ ◁ adj.unit ≫ (α_ _ _ _).inv ≫ ξ.hom ▷ h = φ := by
  let adj' := P.mapAdjunction adj
  let C := e.comp adj'
  let ξ := (conjugateIsoEquiv A C).symm (Iso.refl _)
  have hξ : C.unit ≫ ξ.hom ▷ (P.map h ≫ P.map v) = A.unit := by
    have := Adjunction.unit_conjugateEquiv A C ξ.hom
    rw [show conjugateEquiv A C ξ.hom = 𝟙 _ from (conjugateEquiv A C).apply_symm_apply _,
      whiskerLeft_id, Category.comp_id] at this
    exact this.symm
  obtain ⟨v₀, φ, i, hφ⟩ := lift (f ≫ h)
    ((ρ_ u).inv ≫ u ◁ adj'.unit ≫ (α_ _ _ _).inv ≫ ξ.hom ▷ P.map h ≫ (P.mapComp f h).inv)
  refine ⟨v₀, φ, i, ?_, ?_⟩
  · rw [hφ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      comp_whiskerRight]
    rw [← hξ]
    dsimp only [C, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit]
    bicategory
  · let ψ := φ ▷ r ≫ (α_ _ _ _).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom
    have hψ : P.map₂ ψ = (P.mapComp v₀ r).hom ≫ i.hom ▷ P.map r ≫ ξ.hom := by
      simp only [ψ, PrelaxFunctor.map₂_comp]
      rw [P.map₂_whisker_right, hφ, P.map₂_associator, P.map₂_whisker_left,
        P.map₂_right_unitor]
      simp only [Category.assoc, comp_whiskerRight, Iso.inv_hom_id_assoc,
        inv_hom_whiskerRight_assoc]
      congr 2
      calc
        _ = 𝟙 _ ⊗≫ u ◁ adj'.unit ▷ P.map r ⊗≫
            (ξ.hom ▷ (P.map h ≫ P.map r) ≫ P.map f ◁ adj'.counit) ⊗≫ 𝟙 _ := by
          rw [show adj'.counit = (P.mapComp h r).inv ≫ P.map₂ adj.counit ≫ (P.mapId b).hom from rfl]
          bicategory
        _ = 𝟙 _ ⊗≫ u ◁ leftZigzag adj'.unit adj'.counit ⊗≫ ξ.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
        _ = _ := by
          rw [adj'.left_triangle]; bicategory
    have : IsIso ψ := reflect ψ (by rw [hψ]; infer_instance)
    refine ⟨asIso ψ, ?_⟩
    calc
      _ = 𝟙 _ ⊗≫ (v₀ ◁ adj.unit ≫ φ ▷ (r ≫ h)) ⊗≫ f ◁ adj.counit ▷ h ⊗≫ 𝟙 _ := by
        simp only [asIso_hom, ψ]; bicategory
      _ = 𝟙 _ ⊗≫ φ ⊗≫ f ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = _ := by
        rw [adj.right_triangle]; bicategory

variable {B'' : Type u''} [Bicategory.{w'', v''} B''] (S : B ⥤ᵖ B'')

/-- **A cell over the unit is a unit.** Let cells with one target and isomorphic images differ by
an isomorphism, and let `φ : v₀ ⟶ f ≫ h` be as in `exists_lift_factor`. If the image of `v₀` along
`S` is left adjoint to that of `v`, then every cell `w` to `f ≫ f₂` over the unit has the unit of
an adjunction as its image along `S`. -/
theorem exists_adjunction_unit_of_lift
    (uniq : ∀ {x y : B} {s t f : x ⟶ y} (σ : s ⟶ f) (τ : t ⟶ f) (j : P.map s ≅ P.map t),
      P.map₂ σ = j.hom ≫ P.map₂ τ → ∃ c : s ≅ t, c.hom ≫ τ = σ)
    {a b m : B} {f : a ⟶ b} {f₂ : b ⟶ a} {h : b ⟶ m} {v : m ⟶ a} (i₂ : h ≫ v ≅ f₂) {r : m ⟶ b}
    (adj : r ⊣ h) {u : P.obj a ⟶ P.obj m} (e : u ⊣ P.map v) [IsIso e.unit]
    (A : P.map f ⊣ P.map h ≫ P.map v) {v₀ : a ⟶ m} {φ : v₀ ⟶ f ≫ h} (i : P.map v₀ ≅ u)
    (hφ : e.unit ≫ (i.inv ≫ P.map₂ φ ≫ (P.mapComp f h).hom) ▷ P.map v ≫ (α_ _ _ _).hom = A.unit)
    (ξ : v₀ ≫ r ≅ f) (hξ : (ρ_ v₀).inv ≫ v₀ ◁ adj.unit ≫ (α_ _ _ _).inv ≫ ξ.hom ▷ h = φ)
    (w : 𝟙 a ⟶ f ≫ f₂)
    (hw : (P.mapId a).inv ≫ P.map₂ w ≫ (P.mapComp f f₂).hom ≫
      P.map f ◁ (P.map₂ i₂.inv ≫ (P.mapComp h v).hom) = A.unit)
    (A₀ : S.map v₀ ⊣ S.map v) :
    ∃ A' : S.map f ⊣ S.map f₂,
      A'.unit = (S.mapId a).inv ≫ S.map₂ w ≫ (S.mapComp f f₂).hom := by
  let τ := φ ▷ v ≫ (α_ _ _ _).hom ≫ f ◁ i₂.hom
  obtain ⟨c, hc⟩ := uniq w τ (P.mapId a ≪≫ asIso e.unit ≪≫ whiskerRightIso i.symm _ ≪≫
    (P.mapComp v₀ v).symm) (by
      rw [← cancel_epi (P.mapId a).inv, ← cancel_mono ((P.mapComp f f₂).hom ≫
        P.map f ◁ (P.map₂ i₂.inv ≫ (P.mapComp h v).hom)), Category.assoc, hw, ← hφ]
      simp only [τ, PrelaxFunctor.map₂_comp]
      rw [P.map₂_whisker_right, P.map₂_associator, P.map₂_whisker_left]
      simp only [Category.assoc, Iso.trans_hom, asIso_hom, whiskerRightIso_hom, Iso.symm_hom,
        comp_whiskerRight, whiskerLeft_comp, Iso.inv_hom_id_assoc]
      simp [← whiskerLeft_comp_assoc, ← PrelaxFunctor.map₂_comp])
  let A₂ := ((A₀.comp (S.mapAdjunction adj)).ofIsoLeft
    ((S.mapComp v₀ r).symm ≪≫ S.map₂Iso ξ)).ofIsoRight ((S.mapComp h v).symm ≪≫ S.map₂Iso i₂)
  refine exists_adjunction_unit_of_factor A₂
    (h := A₀.unit ≫ (S.mapComp v₀ v).inv ≫ S.map₂ c.inv ≫ (S.mapId a).hom) ?_
  simp only [A₂, Bicategory.Adjunction.ofIsoRight, Bicategory.Adjunction.ofIsoLeft,
    Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit, Pseudofunctor.mapAdjunction,
    ← hc, τ, ← hξ, PrelaxFunctor.map₂_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    ← PrelaxFunctor.map₂_comp_assoc]
  simp only [comp_whiskerRight, whiskerLeft_comp, PrelaxFunctor.map₂_comp]
  have hρ : S.map₂ (ρ_ v₀).inv =
      (ρ_ _).inv ≫ S.map v₀ ◁ (S.mapId m).inv ≫ (S.mapComp v₀ (𝟙 m)).inv := by
    rw [← cancel_epi (S.map₂ (ρ_ v₀).hom), ← PrelaxFunctor.map₂_comp, Iso.hom_inv_id,
      S.map₂_right_unitor]
    simp
  have hα : S.map₂ (α_ v₀ r h).inv = (S.mapComp v₀ (r ≫ h)).hom ≫
      S.map v₀ ◁ (S.mapComp r h).hom ≫ (α_ _ _ _).inv ≫ (S.mapComp v₀ r).inv ▷ S.map h ≫
        (S.mapComp (v₀ ≫ r) h).inv := by
    rw [Pseudofunctor.mapComp_assoc_right_hom_assoc]
    simp
  simp only [S.map₂_whisker_right, S.map₂_whisker_left, S.map₂_associator, hρ, hα,
    Iso.trans_hom, Iso.symm_hom, S.map₂Iso_hom, Category.assoc, comp_whiskerRight,
    Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id]
  bicategory

end FusionFieldTheory.Colour

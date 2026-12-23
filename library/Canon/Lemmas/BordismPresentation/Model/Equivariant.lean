/-
Reflections of bordisms and the cells of the bordism bicategory which commute with them.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.Oriented.BordismData
import Canon.Lemmas.Bordism.Oriented.Companions
import Canon.Lemmas.BordismPresentation.Model.CircleClasses

/-!
# Reflections of bordisms and the cells which commute with them

A reflection of a 1-cell of the bordism bicategory is an involution of its manifold which moves
the points of the two collars along given involutions of the ends, keeping the heights.  Cylinders,
gluings and disjoint unions inherit reflections, and all structure cells of the monoidal
bicategory carry these reflections to each other.  Hence so does every composite of structure
cells with cells that do, which reduces an equation between such composites to the uniqueness of
the isomorphisms of one bordism that commute with its reflection.

## Main definitions

* `BordismPresentation.Model.IsReflection f ρ ρ' τ`: `τ` is a reflection of `f` over `ρ`, `ρ'`.
* `BordismPresentation.Model.cylinderReflection M ρ`: the reflection of the cylinder over `M`.
* `BordismPresentation.Model.IsReflectedCell η ρ ρ' τ τ'`: the cell `η` carries `τ` to `τ'`.
-/

open CategoryTheory Bicategory
open Function
open Manifold (halfLineMk shrunkCollar collarTwist collarTwist_apply collarTwist_of_notMem_range
  injective_shrunkCollar)
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Model

open Oriented Oriented.CobBicat
open BordismB (glueL glueR glue_cases mapGlue cylinderDiffeomorph)
open BordismB.TwoBordism (Class)

variable {m : ℕ} {W X Y Z X' Y' Z' : CobBicat m}

/-- The disjoint union of two involutions is an involution. -/
theorem involutive_sumMap {α β : Type*} {a : α → α} {b : β → β} (ha : Involutive a)
    (hb : Involutive b) : Involutive (Sum.map a b) := by
  rintro (x | x)
  · exact congrArg Sum.inl (ha x)
  · exact congrArg Sum.inr (hb x)

/-- A twist along a collar commutes with an involution which keeps the heights in the collar. -/
theorem collarTwist_comm {N V : Type*} {c : EuclideanHalfSpace 1 × N → V} (hinj : Injective c)
    {τ : V → V} (hτ : Involutive τ) {ρ : N → N} (hc : ∀ t x, τ (c (t, x)) = c (t, ρ x))
    (φ : ℝ → ℝ) (w : V) : collarTwist c φ (τ w) = τ (collarTwist c φ w) := by
  by_cases hw : w ∈ Set.range c
  · obtain ⟨⟨t, x⟩, rfl⟩ := hw
    rw [hc, collarTwist_apply hinj, collarTwist_apply hinj, hc]
  · have hw' : τ w ∉ Set.range c := by
      rintro ⟨⟨t, x⟩, hx⟩
      exact hw ⟨(t, ρ x), by rw [← hc, hx, hτ]⟩
    rw [collarTwist_of_notMem_range hw', collarTwist_of_notMem_range hw]

/-! ### Reflections -/

/-- The map `τ` of the manifold of the 1-cell `f` is a reflection over the maps `ρ` and `ρ'` of
the two ends: it is an involution and keeps the heights in both collars. -/
structure IsReflection (f : X ⟶ Y) (ρ : X.as.carrier → X.as.carrier)
    (ρ' : Y.as.carrier → Y.as.carrier) (τ : BordismB.carrier f → BordismB.carrier f) : Prop where
  /-- A reflection is an involution. -/
  involutive : Involutive τ
  /-- On the incoming collar a reflection is `ρ` at each height. -/
  inCollar_eq : ∀ t x, τ (f.inCollar (t, x)) = f.inCollar (t, ρ x)
  /-- On the outgoing collar a reflection is `ρ'` at each height. -/
  outCollar_eq : ∀ t y, τ (f.outCollar (t, y)) = f.outCollar (t, ρ' y)

section Basic

variable {f : X ⟶ Y} {ρ : X.as.carrier → X.as.carrier} {ρ' : Y.as.carrier → Y.as.carrier}
  {τ : BordismB.carrier f → BordismB.carrier f}

/-- The map of the incoming end under a reflection is an involution. -/
theorem IsReflection.involutive_in (h : IsReflection f ρ ρ' τ) : Involutive ρ := fun x => by
  have := h.involutive (f.inCollar (halfLineMk 0, x))
  rw [h.inCollar_eq, h.inCollar_eq] at this
  exact congrArg Prod.snd (f.injective_inCollar this)

/-- The map of the outgoing end under a reflection is an involution. -/
theorem IsReflection.involutive_out (h : IsReflection f ρ ρ' τ) : Involutive ρ' := fun x => by
  have := h.involutive (f.outCollar (halfLineMk 0, x))
  rw [h.outCollar_eq, h.outCollar_eq] at this
  exact congrArg Prod.snd (f.injective_outCollar this)

/-- Reading the incoming end through a diffeomorphism keeps a reflection. -/
theorem IsReflection.readIn (h : IsReflection f ρ ρ' τ) (φ : Tight X' X)
    {ρ₀ : X'.as.carrier → X'.as.carrier} (hφ : ∀ x, φ.1 (ρ₀ x) = ρ (φ.1 x)) :
    IsReflection (X := X') (Y := Y) (BordismB.readIn f φ) ρ₀ ρ' τ where
  involutive := h.involutive
  inCollar_eq t x := (h.inCollar_eq t (φ.1 x)).trans
    (congrArg (fun y => f.inCollar (t, y)) (hφ x).symm)
  outCollar_eq := h.outCollar_eq

/-- Reading the outgoing end through a diffeomorphism keeps a reflection. -/
theorem IsReflection.readOut (h : IsReflection f ρ ρ' τ) (ψ : Tight Y Y')
    {ρ₁ : Y'.as.carrier → Y'.as.carrier} (hψ : ∀ x, ψ.1 (ρ' x) = ρ₁ (ψ.1 x)) :
    IsReflection (X := X) (Y := Y') (BordismB.readOut f ψ) ρ ρ₁ τ where
  involutive := h.involutive
  inCollar_eq := h.inCollar_eq
  outCollar_eq t y := (h.outCollar_eq t (ψ.1.symm y)).trans
    (congrArg (fun z => f.outCollar (t, z)) (ψ.1.injective
      ((hψ _).trans ((congrArg ρ₁ (ψ.1.apply_symm_apply y)).trans
        (ψ.1.apply_symm_apply (ρ₁ y)).symm))))

end Basic

/-- The reflection of the cylinder over `M` which is `ρ` at each height. -/
def cylinderReflection (M : BordismB.ClosedOrientedManifold m) (ρ : M.carrier → M.carrier)
    (c : (BordismB.cylinder M).carrier) : (BordismB.cylinder M).carrier :=
  (cylinderDiffeomorph M).symm ((cylinderDiffeomorph M c).1, ρ (cylinderDiffeomorph M c).2)

/-- The coordinates of a reflected point of a cylinder. -/
theorem cylinderDiffeomorph_cylinderReflection (M : BordismB.ClosedOrientedManifold m)
    (ρ : M.carrier → M.carrier) (c : (BordismB.cylinder M).carrier) :
    cylinderDiffeomorph M (cylinderReflection M ρ c) =
      ((cylinderDiffeomorph M c).1, ρ (cylinderDiffeomorph M c).2) :=
  (cylinderDiffeomorph M).apply_symm_apply _

/-- The identity has the reflection of the cylinder. -/
theorem isReflection_id {ρ : X.as.carrier → X.as.carrier} (h : Involutive ρ) :
    IsReflection (𝟙 X) ρ ρ (cylinderReflection X.as ρ) where
  involutive c := (cylinderDiffeomorph X.as).injective
    ((cylinderDiffeomorph_cylinderReflection X.as ρ _).trans
      ((congrArg (fun q : _ × X.as.carrier => (q.1, ρ q.2))
        (cylinderDiffeomorph_cylinderReflection X.as ρ c)).trans (Prod.ext rfl (h _))))
  inCollar_eq _ _ := rfl
  outCollar_eq _ _ := rfl

/-- The cylinder read through a diffeomorphism has the reflection of the cylinder. -/
theorem isReflection_companion (φ : Tight X Y) {ρ : X.as.carrier → X.as.carrier}
    {ρ' : Y.as.carrier → Y.as.carrier} (h : Involutive ρ) (hφ : ∀ x, φ.1 (ρ x) = ρ' (φ.1 x)) :
    IsReflection (companion φ) ρ ρ' (cylinderReflection X.as ρ) :=
  (isReflection_id h).readOut φ hφ

/-- A diffeomorphism whose cylinder has the reflection of the cylinder commutes with the maps of
the two ends. -/
theorem IsReflection.companion_comm {φ : Tight X Y} {ρ : X.as.carrier → X.as.carrier}
    {ρ' : Y.as.carrier → Y.as.carrier}
    (h : IsReflection (companion φ) ρ ρ' (cylinderReflection X.as ρ)) (x : X.as.carrier) :
    φ.1 (ρ x) = ρ' (φ.1 x) := by
  have e : ρ (φ.1.symm (φ.1 x)) = φ.1.symm (ρ' (φ.1 x)) :=
    congrArg Prod.snd ((BordismB.cylinder X.as).injective_outCollar
      (a₁ := (halfLineMk 0, ρ (φ.1.symm (φ.1 x))))
      (a₂ := (halfLineMk 0, φ.1.symm (ρ' (φ.1 x))))
      (h.outCollar_eq (halfLineMk 0) (φ.1 x)))
  rw [φ.1.symm_apply_apply] at e
  rw [e, φ.1.apply_symm_apply]

section Glue

variable {f : X ⟶ Y} {g : Y ⟶ Z} {τ : BordismB.carrier f → BordismB.carrier f}
  {υ : BordismB.carrier g → BordismB.carrier g} {ρ₀ : X.as.carrier → X.as.carrier}
  {ρ : Y.as.carrier → Y.as.carrier} {ρ₁ : Z.as.carrier → Z.as.carrier}

/-- The two copies of a point of the common end of a gluing are one point. -/
theorem glueL_seam (f : X ⟶ Y) (g : Y ⟶ Z) (y : Y.as.carrier) :
    glueL f g (f.outCollar (halfLineMk 0, y)) = glueR f g (g.inCollar (halfLineMk 0, y)) :=
  (BordismB.glueInl_eq_glueInr_iff f g _ _).2 ⟨y, rfl, rfl⟩

/-- On the first piece the map of a gluing is the map of that piece. -/
theorem mapGlue_glueL (τ : BordismB.carrier f → BordismB.carrier f)
    (υ : BordismB.carrier g → BordismB.carrier g) (w : BordismB.carrier f) :
    mapGlue τ υ (glueL f g w) = glueL f g (τ w) := by
  have h : ∃ v, glueL f g v = glueL f g w := ⟨w, rfl⟩
  have e : h.choose = w := BordismB.injective_glueInl f g h.choose_spec
  unfold mapGlue
  rw [dif_pos h, e]

/-- On the second piece the map of a gluing of two reflected pieces is the map of that piece. -/
theorem mapGlue_glueR (hf : IsReflection f ρ₀ ρ τ) (hg : IsReflection g ρ ρ₁ υ)
    (w : BordismB.carrier g) : mapGlue τ υ (glueR f g w) = glueR f g (υ w) := by
  by_cases h : ∃ v, glueL f g v = glueR f g w
  · obtain ⟨v, hv⟩ := h
    obtain ⟨y, rfl, rfl⟩ := (BordismB.glueInl_eq_glueInr_iff f g v w).1 hv
    rw [← glueL_seam, mapGlue_glueL, hf.outCollar_eq, hg.inCollar_eq, glueL_seam]
  · unfold mapGlue
    rw [dif_neg h]
    refine congrArg (fun z => glueR f g (υ z)) (BordismB.injective_glueInr f g ?_)
    exact ((glue_cases f g (glueR f g w)).resolve_left
      fun ⟨v, hv⟩ => h ⟨v, hv.symm⟩).choose_spec.symm

/-- The gluing of two reflected bordisms is reflected. -/
theorem IsReflection.comp (hf : IsReflection f ρ₀ ρ τ) (hg : IsReflection g ρ ρ₁ υ) :
    IsReflection (f ≫ g) ρ₀ ρ₁ (mapGlue τ υ) where
  involutive x := by
    rcases glue_cases f g x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [mapGlue_glueL, mapGlue_glueL, hf.involutive]
    · rw [mapGlue_glueR hf hg, mapGlue_glueR hf hg, hg.involutive]
  inCollar_eq t x := (mapGlue_glueL τ υ _).trans (congrArg (glueL f g) (hf.inCollar_eq t x))
  outCollar_eq t y :=
    (mapGlue_glueR hf hg _).trans (congrArg (glueR f g) (hg.outCollar_eq t y))

end Glue

/-- The disjoint union of two reflected bordisms is reflected. -/
theorem IsReflection.sum {f : X ⟶ Y} {g : X' ⟶ Y'} {ρ : X.as.carrier → X.as.carrier}
    {ρ₁ : Y.as.carrier → Y.as.carrier} {ρ' : X'.as.carrier → X'.as.carrier}
    {ρ₁' : Y'.as.carrier → Y'.as.carrier} {τ : BordismB.carrier f → BordismB.carrier f}
    {υ : BordismB.carrier g → BordismB.carrier g} (hf : IsReflection f ρ ρ₁ τ)
    (hg : IsReflection g ρ' ρ₁' υ) :
    IsReflection ((tensorAssociator m).tensorHom f g) (Sum.map ρ ρ') (Sum.map ρ₁ ρ₁')
      (Sum.map τ υ) where
  involutive := involutive_sumMap hf.involutive hg.involutive
  inCollar_eq t x := by
    rcases x with x | x
    · exact congrArg Sum.inl (hf.inCollar_eq t x)
    · exact congrArg Sum.inr (hg.inCollar_eq t x)
  outCollar_eq t x := by
    rcases x with x | x
    · exact congrArg Sum.inl (hf.outCollar_eq t x)
    · exact congrArg Sum.inr (hg.outCollar_eq t x)

/-- The associator of three reflected objects has the reflection of the cylinder. -/
theorem isReflection_assocApp {a : X.as.carrier → X.as.carrier} {b : Y.as.carrier → Y.as.carrier}
    {c : Z.as.carrier → Z.as.carrier} (ha : Involutive a) (hb : Involutive b) (hc : Involutive c) :
    IsReflection ((tensorAssociator m).assocApp X Y Z) (Sum.map (Sum.map a b) c)
      (Sum.map a (Sum.map b c))
      (cylinderReflection (sum (sum X Y) Z).as (Sum.map (Sum.map a b) c)) :=
  isReflection_companion (Tight.sumAssoc X Y Z)
    (involutive_sumMap (involutive_sumMap ha hb) hc) (by rintro ((x | x) | x) <;> rfl)

/-! ### Cells which carry reflections to reflections -/

/-- The 2-cell `η` carries the reflection `τ` of its source to the reflection `τ'` of its target:
both are reflections over `ρ` and `ρ'`, and the class of `η` commutes with them. -/
def IsReflectedCell {f g : X ⟶ Y} (η : f ⟶ g) (ρ : X.as.carrier → X.as.carrier)
    (ρ' : Y.as.carrier → Y.as.carrier) (τ : BordismB.carrier f → BordismB.carrier f)
    (τ' : BordismB.carrier g → BordismB.carrier g) : Prop :=
  IsReflection f ρ ρ' τ ∧ IsReflection g ρ ρ' τ' ∧
    Class.IsEquivariant (M := X.as) (N := Y.as) η τ τ'

section Cells

variable {f g h : X ⟶ Y} {ρ : X.as.carrier → X.as.carrier} {ρ' : Y.as.carrier → Y.as.carrier}
  {τ : BordismB.carrier f → BordismB.carrier f} {τ' : BordismB.carrier g → BordismB.carrier g}
  {τ'' : BordismB.carrier h → BordismB.carrier h}

/-- An isomorphism of bordisms which carries one reflection to another gives a reflected cell. -/
theorem isReflectedCell_mapCyl (hf : IsReflection f ρ ρ' τ) (hg : IsReflection g ρ ρ' τ')
    (p : BordismB.CollarDiffeo (M := X.as) (N := Y.as) f g) (hp : ∀ x, p (τ x) = τ' (p x)) :
    IsReflectedCell (mapCyl p).hom ρ ρ' τ τ' :=
  ⟨hf, hg, ⟨p, Class.isMappingCylinder_ofDiffeo p, hp⟩⟩

/-- A reflected cell is the cell of an isomorphism which carries one reflection to the other. -/
theorem IsReflectedCell.exists_mapCyl {η : f ⟶ g} (hη : IsReflectedCell η ρ ρ' τ τ') :
    ∃ p : BordismB.CollarDiffeo (M := X.as) (N := Y.as) f g,
      η = (mapCyl p).hom ∧ ∀ x, p (τ x) = τ' (p x) := by
  exact hη.2.2.exists_eq_ofDiffeo

/-- An identity cell carries every reflection to itself. -/
theorem isReflectedCell_id (hf : IsReflection f ρ ρ' τ) : IsReflectedCell (𝟙 f) ρ ρ' τ τ :=
  ⟨hf, hf, ⟨id, (Class.ofDiffeo_refl f ▸
    Class.isMappingCylinder_ofDiffeo (BordismB.CollarDiffeo.refl f) :), fun _ => rfl⟩⟩

/-- Composites of reflected cells are reflected. -/
theorem IsReflectedCell.comp {η : f ⟶ g} {θ : g ⟶ h} (hη : IsReflectedCell η ρ ρ' τ τ')
    (hθ : IsReflectedCell θ ρ ρ' τ' τ'') : IsReflectedCell (η ≫ θ) ρ ρ' τ τ'' := by
  obtain ⟨p, rfl, hp⟩ := hη.exists_mapCyl
  obtain ⟨q, rfl, hq⟩ := hθ.exists_mapCyl
  rw [mapCyl_trans_hom]
  exact isReflectedCell_mapCyl hη.1 hθ.2.1 (p.trans q)
    fun x => (congrArg q (hp x)).trans (hq (p x))

/-- The inverse of a reflected invertible cell is reflected. -/
theorem IsReflectedCell.inv {e : f ≅ g} (h : IsReflectedCell e.hom ρ ρ' τ τ') :
    IsReflectedCell e.inv ρ ρ' τ' τ := by
  obtain ⟨p, he, hp⟩ := h.exists_mapCyl
  rw [congrArg Iso.inv (Iso.ext he : e = mapCyl p)]
  exact isReflectedCell_mapCyl h.2.1 h.1 p.symm fun x => p.toDiffeomorph.injective
    ((p.toDiffeomorph.apply_symm_apply _).trans
      ((congrArg τ' (p.toDiffeomorph.apply_symm_apply x)).symm.trans (hp (p.symm x)).symm))

/-- Composites of reflected invertible cells are reflected. -/
theorem IsReflectedCell.trans {e : f ≅ g} {e' : g ≅ h}
    (h₁ : IsReflectedCell e.hom ρ ρ' τ τ') (h₂ : IsReflectedCell e'.hom ρ ρ' τ' τ'') :
    IsReflectedCell (e ≪≫ e').hom ρ ρ' τ τ'' :=
  h₁.comp h₂

end Cells

section Whisker

variable {ρ : X.as.carrier → X.as.carrier} {ρ₁ : Y.as.carrier → Y.as.carrier}
  {ρ₂ : Z.as.carrier → Z.as.carrier}

/-- Whiskering a reflected cell with a reflected 1-cell on the left gives a reflected cell. -/
theorem isReflectedCell_whiskerLeft {f : X ⟶ Y} {g g' : Y ⟶ Z} {η : g ⟶ g'}
    {τ : BordismB.carrier f → BordismB.carrier f} {υ : BordismB.carrier g → BordismB.carrier g}
    {υ' : BordismB.carrier g' → BordismB.carrier g'} (hf : IsReflection f ρ ρ₁ τ)
    (hη : IsReflectedCell η ρ₁ ρ₂ υ υ') :
    IsReflectedCell (f ◁ η) ρ ρ₂ (mapGlue τ υ) (mapGlue τ υ') := by
  obtain ⟨p, rfl, hp⟩ := hη.exists_mapCyl
  rw [mapCyl_whiskerLeft]
  refine isReflectedCell_mapCyl (X := X) (Y := Z) (hf.comp hη.1) (hf.comp hη.2.1) _ fun x => ?_
  rcases glue_cases f g x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [mapGlue_glueL, BordismB.glueDiffeo_glueL, BordismB.glueDiffeo_glueL, mapGlue_glueL]
    rfl
  · rw [mapGlue_glueR hf hη.1, BordismB.glueDiffeo_glueR, BordismB.glueDiffeo_glueR,
      mapGlue_glueR hf hη.2.1, hp]

/-- Whiskering a reflected cell with a reflected 1-cell on the right gives a reflected cell. -/
theorem isReflectedCell_whiskerRight {f f' : X ⟶ Y} {g : Y ⟶ Z} {η : f ⟶ f'}
    {τ : BordismB.carrier f → BordismB.carrier f}
    {τ' : BordismB.carrier f' → BordismB.carrier f'}
    {υ : BordismB.carrier g → BordismB.carrier g} (hg : IsReflection g ρ₁ ρ₂ υ)
    (hη : IsReflectedCell η ρ ρ₁ τ τ') :
    IsReflectedCell (η ▷ g) ρ ρ₂ (mapGlue τ υ) (mapGlue τ' υ) := by
  obtain ⟨p, rfl, hp⟩ := hη.exists_mapCyl
  rw [mapCyl_whiskerRight]
  refine isReflectedCell_mapCyl (X := X) (Y := Z) (hη.1.comp hg) (hη.2.1.comp hg) _ fun x => ?_
  rcases glue_cases f g x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [mapGlue_glueL, BordismB.glueDiffeo_glueL, BordismB.glueDiffeo_glueL, mapGlue_glueL, hp]
  · rw [mapGlue_glueR hη.1 hg, BordismB.glueDiffeo_glueR, BordismB.glueDiffeo_glueR,
      mapGlue_glueR hη.2.1 hg]
    rfl

end Whisker

/-! ### The associator and the unitors of the bicategory -/

section Coherence

/-- The associator of gluings carries the reflection of one iterated gluing to that of the
other. -/
theorem isReflectedCell_associator {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    {ρ : W.as.carrier → W.as.carrier} {ρ₁ : X.as.carrier → X.as.carrier}
    {ρ₂ : Y.as.carrier → Y.as.carrier} {ρ₃ : Z.as.carrier → Z.as.carrier}
    {a : BordismB.carrier f → BordismB.carrier f} {b : BordismB.carrier g → BordismB.carrier g}
    {c : BordismB.carrier h → BordismB.carrier h} (hf : IsReflection f ρ ρ₁ a)
    (hg : IsReflection g ρ₁ ρ₂ b) (hh : IsReflection h ρ₂ ρ₃ c) :
    IsReflectedCell (α_ f g h).hom ρ ρ₃ (mapGlue (mapGlue a b) c) (mapGlue a (mapGlue b c)) := by
  refine isReflectedCell_mapCyl ((hf.comp hg).comp hh) (hf.comp (hg.comp hh))
    (BordismB.assocDiffeo f g h) fun x => ?_
  rcases glue_cases (f ≫ g) h x with ⟨v, rfl⟩ | ⟨w, rfl⟩
  · rcases glue_cases f g v with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [mapGlue_glueL, mapGlue_glueL]
      exact (BordismB.assocDiffeo_left f g h _).trans ((mapGlue_glueL _ _ w).symm.trans
        (congrArg _ (BordismB.assocDiffeo_left f g h w).symm))
    · rw [mapGlue_glueL, mapGlue_glueR hf hg]
      exact (BordismB.assocDiffeo_middle f g h _).trans
        ((congrArg _ (mapGlue_glueL _ _ w)).symm.trans
        ((mapGlue_glueR hf (hg.comp hh) _).symm.trans
          (congrArg _ (BordismB.assocDiffeo_middle f g h w).symm)))
  · rw [mapGlue_glueR (hf.comp hg) hh]
    exact (BordismB.assocDiffeo_right f g h _).trans
      ((congrArg _ (mapGlue_glueR hg hh w)).symm.trans
      ((mapGlue_glueR hf (hg.comp hh) _).symm.trans
        (congrArg _ (BordismB.assocDiffeo_right f g h w).symm)))

/-- The inverse associator of gluings carries the reflection of one iterated gluing to that of
the other. -/
theorem isReflectedCell_associator_inv {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z}
    {ρ : W.as.carrier → W.as.carrier} {ρ₁ : X.as.carrier → X.as.carrier}
    {ρ₂ : Y.as.carrier → Y.as.carrier} {ρ₃ : Z.as.carrier → Z.as.carrier}
    {a : BordismB.carrier f → BordismB.carrier f} {b : BordismB.carrier g → BordismB.carrier g}
    {c : BordismB.carrier h → BordismB.carrier h} (hf : IsReflection f ρ ρ₁ a)
    (hg : IsReflection g ρ₁ ρ₂ b) (hh : IsReflection h ρ₂ ρ₃ c) :
    IsReflectedCell (α_ f g h).inv ρ ρ₃ (mapGlue a (mapGlue b c)) (mapGlue (mapGlue a b) c) :=
  (isReflectedCell_associator hf hg hh).inv

variable {f : X ⟶ Y} {ρ : X.as.carrier → X.as.carrier} {ρ' : Y.as.carrier → Y.as.carrier}
  {τ : BordismB.carrier f → BordismB.carrier f}

/-- The squeeze of a cylinder into the incoming collar commutes with the reflections. -/
theorem leftUnitDiffeo_mapGlue (h : IsReflection f ρ ρ' τ) (x : BordismB.carrier (𝟙 X ≫ f)) :
    BordismB.leftUnitDiffeo f 1 one_pos (mapGlue (cylinderReflection X.as ρ) τ x) =
      τ (BordismB.leftUnitDiffeo f 1 one_pos x) := by
  rcases glue_cases (𝟙 X) f x with ⟨c, rfl⟩ | ⟨w, rfl⟩
  · refine (congrArg _ (mapGlue_glueL _ _ c)).trans ?_
    refine (BordismB.leftUnitDiffeo_glueL f one_pos _).trans ?_
    refine Eq.trans ?_ (congrArg τ (BordismB.leftUnitDiffeo_glueL f one_pos c)).symm
    exact (congrArg (fun q => shrunkCollar f.inCollar 1 (BordismB.cylinderChartUp
      Unoriented.BordismB.stdReparam X.as.carrier q))
      (cylinderDiffeomorph_cylinderReflection X.as ρ c)).trans (h.inCollar_eq _ _).symm
  · refine (congrArg _ (mapGlue_glueR (isReflection_id h.involutive_in) h w)).trans ?_
    refine (BordismB.leftUnitDiffeo_glueR f one_pos _).trans ?_
    refine Eq.trans ?_ (congrArg τ (BordismB.leftUnitDiffeo_glueR f one_pos w)).symm
    exact collarTwist_comm (injective_shrunkCollar f.injective_inCollar one_pos) h.involutive
      (ρ := ρ) (fun t x => h.inCollar_eq _ x) _ w

/-- The squeeze of a cylinder into the outgoing collar commutes with the reflections. -/
theorem rightUnitDiffeo_mapGlue (h : IsReflection f ρ ρ' τ) (x : BordismB.carrier (f ≫ 𝟙 Y)) :
    BordismB.rightUnitDiffeo f 1 one_pos (mapGlue τ (cylinderReflection Y.as ρ') x) =
      τ (BordismB.rightUnitDiffeo f 1 one_pos x) := by
  rcases glue_cases f (𝟙 Y) x with ⟨w, rfl⟩ | ⟨c, rfl⟩
  · refine (congrArg _ (mapGlue_glueL _ _ w)).trans ?_
    refine (BordismB.rightUnitDiffeo_glueL f one_pos _).trans ?_
    refine Eq.trans ?_ (congrArg τ (BordismB.rightUnitDiffeo_glueL f one_pos w)).symm
    exact collarTwist_comm (injective_shrunkCollar f.injective_outCollar one_pos) h.involutive
      (ρ := ρ') (fun t x => h.outCollar_eq _ x) _ w
  · refine (congrArg _ (mapGlue_glueR h (isReflection_id h.involutive_out) c)).trans ?_
    refine (BordismB.rightUnitDiffeo_glueR f one_pos _).trans ?_
    refine Eq.trans ?_ (congrArg τ (BordismB.rightUnitDiffeo_glueR f one_pos c)).symm
    exact (congrArg (fun q => shrunkCollar f.outCollar 1 (BordismB.cylinderChartDown
      Unoriented.BordismB.stdReparam Y.as.carrier q))
      (cylinderDiffeomorph_cylinderReflection Y.as ρ' c)).trans (h.outCollar_eq _ _).symm

/-- The left unitor carries reflection to reflection. -/
theorem isReflectedCell_leftUnitor (h : IsReflection f ρ ρ' τ) :
    IsReflectedCell (λ_ f).hom ρ ρ' (mapGlue (cylinderReflection X.as ρ) τ) τ :=
  isReflectedCell_mapCyl ((isReflection_id h.involutive_in).comp h) h _ (leftUnitDiffeo_mapGlue h)

/-- The inverse left unitor carries reflection to reflection. -/
theorem isReflectedCell_leftUnitor_inv (h : IsReflection f ρ ρ' τ) :
    IsReflectedCell (λ_ f).inv ρ ρ' τ (mapGlue (cylinderReflection X.as ρ) τ) :=
  (isReflectedCell_leftUnitor h).inv

/-- The right unitor carries reflection to reflection. -/
theorem isReflectedCell_rightUnitor (h : IsReflection f ρ ρ' τ) :
    IsReflectedCell (ρ_ f).hom ρ ρ' (mapGlue τ (cylinderReflection Y.as ρ')) τ :=
  isReflectedCell_mapCyl (h.comp (isReflection_id h.involutive_out)) h _
    (rightUnitDiffeo_mapGlue h)

/-- The inverse right unitor carries reflection to reflection. -/
theorem isReflectedCell_rightUnitor_inv (h : IsReflection f ρ ρ' τ) :
    IsReflectedCell (ρ_ f).inv ρ ρ' τ (mapGlue τ (cylinderReflection Y.as ρ')) :=
  (isReflectedCell_rightUnitor h).inv

end Coherence

/-! ### The tensor product -/

section Tensor

variable {ρ : X.as.carrier → X.as.carrier} {ρ₁ : Y.as.carrier → Y.as.carrier}
  {ρ₂ : Z.as.carrier → Z.as.carrier} {ρ' : X'.as.carrier → X'.as.carrier}
  {ρ₁' : Y'.as.carrier → Y'.as.carrier} {ρ₂' : Z'.as.carrier → Z'.as.carrier}

/-- The disjoint union of reflected cells is reflected. -/
theorem isReflectedCell_tensorHomIso {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} {e : f ≅ g} {e' : f' ≅ g'}
    {τ : BordismB.carrier f → BordismB.carrier f} {υ : BordismB.carrier g → BordismB.carrier g}
    {τ' : BordismB.carrier f' → BordismB.carrier f'}
    {υ' : BordismB.carrier g' → BordismB.carrier g'} (h : IsReflectedCell e.hom ρ ρ₁ τ υ)
    (h' : IsReflectedCell e'.hom ρ' ρ₁' τ' υ') :
    IsReflectedCell ((tensorAssociator m).tensorHomIso e e').hom (Sum.map ρ ρ') (Sum.map ρ₁ ρ₁')
      (Sum.map τ τ') (Sum.map υ υ') := by
  obtain ⟨p, hp, hτ⟩ := h.exists_mapCyl
  obtain ⟨p', hp', hτ'⟩ := h'.exists_mapCyl
  refine ⟨h.1.sum h'.1, h.2.1.sum h'.2.1, ⟨p.sum p', ?_, ?_⟩⟩
  · have e₁ : ((tensorAssociator m).tensorHomIso e e').hom = Class.ofDiffeo (p.sum p') :=
      (congrArg₂ (fun a b => Class.sum a b) hp hp').trans (Class.sum_ofDiffeo p p')
    rw [e₁]
    exact Class.isMappingCylinder_ofDiffeo _
  · rintro (x | x)
    · exact congrArg Sum.inl (hτ x)
    · exact congrArg Sum.inr (hτ' x)

/-- The comparison of a disjoint union of cylinders with a cylinder carries reflection to
reflection. -/
theorem isReflectedCell_tensorIdIso (h : Involutive ρ) (h' : Involutive ρ') :
    IsReflectedCell ((tensorAssociator m).tensorIdIso X X').hom (Sum.map ρ ρ') (Sum.map ρ ρ')
      (Sum.map (cylinderReflection X.as ρ) (cylinderReflection X'.as ρ'))
      (cylinderReflection (sum X X').as (Sum.map ρ ρ')) := by
  refine ⟨(isReflection_id h).sum (isReflection_id h'),
    isReflection_id (X := sum X X') (involutive_sumMap h h'),
    ⟨BordismB.cylinderSumIso X.as X'.as, ?_, ?_⟩⟩
  · rw [show ((tensorAssociator m).tensorIdIso X X').hom = _ from tensorMapId_hom X X']
    exact Class.isMappingCylinder_ofDiffeo _
  · rintro (c | c) <;> rfl

/-- The tensorator carries reflection to reflection. -/
theorem isReflectedCell_tensorator {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {a : BordismB.carrier f → BordismB.carrier f} {b : BordismB.carrier g → BordismB.carrier g}
    {a' : BordismB.carrier f' → BordismB.carrier f'}
    {b' : BordismB.carrier g' → BordismB.carrier g'} (hf : IsReflection f ρ ρ₁ a)
    (hg : IsReflection g ρ₁ ρ₂ b) (hf' : IsReflection f' ρ' ρ₁' a')
    (hg' : IsReflection g' ρ₁' ρ₂' b') :
    IsReflectedCell (tensorator (tensorAssociator m).tensor f g f' g').hom (Sum.map ρ ρ')
      (Sum.map ρ₂ ρ₂') (mapGlue (Sum.map a a') (Sum.map b b'))
      (Sum.map (mapGlue a b) (mapGlue a' b')) := by
  refine ⟨(hf.sum hf').comp (hg.sum hg'), (hf.comp hg).sum (hf'.comp hg'),
    ⟨BordismB.sumGlueDiffeo f f' g g', Class.isMappingCylinder_ofDiffeo _, fun x => ?_⟩⟩
  rcases glue_cases (homSum f f') (homSum g g') x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · refine (congrArg _ (mapGlue_glueL _ _ w)).trans ?_
    refine (BordismB.sumGlueDiffeo_glueL f f' g g' _).trans
      (Eq.trans ?_ (congrArg _ (BordismB.sumGlueDiffeo_glueL f f' g g' w)).symm)
    rcases w with w | w
    · exact congrArg Sum.inl (mapGlue_glueL a b w).symm
    · exact congrArg Sum.inr (mapGlue_glueL a' b' w).symm
  · refine (congrArg _ (mapGlue_glueR (hf.sum hf') (hg.sum hg') w)).trans ?_
    refine (BordismB.sumGlueDiffeo_glueR f f' g g' _).trans
      (Eq.trans ?_ (congrArg _ (BordismB.sumGlueDiffeo_glueR f f' g g' w)).symm)
    rcases w with w | w
    · exact congrArg Sum.inl (mapGlue_glueR hf hg w).symm
    · exact congrArg Sum.inr (mapGlue_glueR hf' hg' w).symm

end Tensor

/-! ### The cylinders of diffeomorphisms -/

section Companion

variable {ρ : X.as.carrier → X.as.carrier} {ρ₁ : Y.as.carrier → Y.as.carrier}

/-- The squeeze of the cylinder of a diffeomorphism into an outgoing collar carries reflection to
reflection. -/
theorem isReflectedCell_outUnit {f : X ⟶ Y} {τ : BordismB.carrier f → BordismB.carrier f}
    {ρ₂ : Z.as.carrier → Z.as.carrier} (h : IsReflection f ρ ρ₁ τ) (ψ : Tight Y Z)
    (hψ : ∀ x, ψ.1 (ρ₁ x) = ρ₂ (ψ.1 x)) :
    IsReflectedCell (outUnit ψ f).hom ρ ρ₂ (mapGlue τ (cylinderReflection Y.as ρ₁)) τ :=
  isReflectedCell_mapCyl (X := X) (Y := Z) (h.comp (isReflection_companion ψ h.involutive_out hψ))
    (h.readOut ψ hψ) _ (rightUnitDiffeo_mapGlue h)

/-- The squeeze of the cylinder of a diffeomorphism into an incoming collar carries reflection to
reflection. -/
theorem isReflectedCell_inUnit {g : Y ⟶ Z} {τ : BordismB.carrier g → BordismB.carrier g}
    {ρ₂ : Z.as.carrier → Z.as.carrier} (φ : Tight X Y) (hρ : Involutive ρ)
    (hφ : ∀ x, φ.1 (ρ x) = ρ₁ (φ.1 x)) (h : IsReflection g ρ₁ ρ₂ τ) :
    IsReflectedCell (inUnit φ g).hom ρ ρ₂ (mapGlue (cylinderReflection X.as ρ) τ) τ := by
  have hY := (isReflection_id h.involutive_in).readIn φ hφ
  have h₁ : IsReflectedCell (companionCylinder φ).hom ρ ρ₁ (cylinderReflection X.as ρ)
      (cylinderReflection Y.as ρ₁) :=
    isReflectedCell_mapCyl (isReflection_companion φ hρ hφ) hY (companionDiffeo φ) fun c =>
      congrArg (fun y => (cylinderDiffeomorph Y.as).symm ((cylinderDiffeomorph X.as c).1, y))
        (hφ (cylinderDiffeomorph X.as c).2)
  exact IsReflectedCell.trans (isReflectedCell_whiskerRight h h₁)
    (isReflectedCell_mapCyl (X := X) (Y := Z) (hY.comp h) (h.readIn φ hφ) _
      (leftUnitDiffeo_mapGlue h))

variable {f : X ⟶ Y} {g : Y ⟶ Z} {φ : Tight X Y} {ψ : Tight Y Z}
  {τ : BordismB.carrier f → BordismB.carrier f} {υ : BordismB.carrier g → BordismB.carrier g}

/-- Two cells onto cylinders of diffeomorphisms which carry reflections to those of the cylinders
give one for the composite. -/
theorem isReflectedCell_markComp {ρ₂ : Z.as.carrier → Z.as.carrier} {i : f ≅ companion φ}
    {j : g ≅ companion ψ} (hi : IsReflectedCell i.hom ρ ρ₁ τ (cylinderReflection X.as ρ))
    (hj : IsReflectedCell j.hom ρ₁ ρ₂ υ (cylinderReflection Y.as ρ₁)) :
    IsReflectedCell (markComp i j).hom ρ ρ₂ (mapGlue τ υ) (cylinderReflection X.as ρ) := by
  have hc : IsReflectedCell (companionComp φ ψ).hom ρ ρ₂
      (mapGlue (cylinderReflection X.as ρ) (cylinderReflection Y.as ρ₁))
      (cylinderReflection X.as ρ) := by
    rw [companionComp_hom]
    exact isReflectedCell_outUnit hi.2.1 ψ hj.2.1.companion_comm
  exact (isReflectedCell_whiskerRight hj.1 hi).trans
    ((isReflectedCell_whiskerLeft hi.2.1 hj).trans hc)

/-- Two cells onto cylinders of diffeomorphisms which carry reflections to those of the cylinders
give one for the disjoint union. -/
theorem isReflectedCell_markSum {g : X' ⟶ Y'} {ψ : Tight X' Y'}
    {υ : BordismB.carrier g → BordismB.carrier g} {ρ' : X'.as.carrier → X'.as.carrier}
    {ρ₁' : Y'.as.carrier → Y'.as.carrier} {i : f ≅ companion φ} {j : g ≅ companion ψ}
    (hi : IsReflectedCell i.hom ρ ρ₁ τ (cylinderReflection X.as ρ))
    (hj : IsReflectedCell j.hom ρ' ρ₁' υ (cylinderReflection X'.as ρ')) :
    IsReflectedCell (markSum i j).hom (Sum.map ρ ρ') (Sum.map ρ₁ ρ₁') (Sum.map τ υ)
      (cylinderReflection (sum X X').as (Sum.map ρ ρ')) := by
  refine IsReflectedCell.trans (isReflectedCell_tensorHomIso hi hj) ⟨hi.2.1.sum hj.2.1, ?_,
    ⟨companionSumDiffeo φ ψ, ?_, ?_⟩⟩
  · refine isReflection_companion (φ.sum ψ)
      (involutive_sumMap hi.2.1.involutive_in hj.2.1.involutive_in) ?_
    rintro (x | x)
    · exact congrArg Sum.inl (hi.2.1.companion_comm x)
    · exact congrArg Sum.inr (hj.2.1.companion_comm x)
  · rw [companionSum_hom]
    exact Class.isMappingCylinder_ofDiffeo _
  · rintro (c | c) <;> rfl

/-- The comparison of two cylinders of one diffeomorphism carries reflection to reflection. -/
theorem isReflectedCell_compareMarks {f f' : X ⟶ Y} {φ ψ : Tight X Y}
    {τ : BordismB.carrier f → BordismB.carrier f}
    {τ' : BordismB.carrier f' → BordismB.carrier f'} {i : f ≅ companion φ} {j : f' ≅ companion ψ}
    (h : φ = ψ) (hi : IsReflectedCell i.hom ρ ρ₁ τ (cylinderReflection X.as ρ))
    (hj : IsReflectedCell j.hom ρ ρ₁ τ' (cylinderReflection X.as ρ)) :
    IsReflectedCell (compareMarks i j h).hom ρ ρ₁ τ τ' := by
  subst h
  exact hi.trans (IsReflectedCell.trans (e := eqToIso rfl) (e' := j.symm)
    (isReflectedCell_id hi.2.1) hj.inv)

end Companion

/-! ### The monoidal structure cells -/

/-- The naturality square of the associator carries reflection to reflection. -/
theorem isReflectedCell_assocNat {X₁ X₂ X₃ Y₁ Y₂ Y₃ : CobBicat m} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    {h : X₃ ⟶ Y₃} {a₁ : X₁.as.carrier → X₁.as.carrier} {a₂ : X₂.as.carrier → X₂.as.carrier}
    {a₃ : X₃.as.carrier → X₃.as.carrier} {b₁ : Y₁.as.carrier → Y₁.as.carrier}
    {b₂ : Y₂.as.carrier → Y₂.as.carrier} {b₃ : Y₃.as.carrier → Y₃.as.carrier}
    {τ₁ : BordismB.carrier f → BordismB.carrier f} {τ₂ : BordismB.carrier g → BordismB.carrier g}
    {τ₃ : BordismB.carrier h → BordismB.carrier h} (h₁ : IsReflection f a₁ b₁ τ₁)
    (h₂ : IsReflection g a₂ b₂ τ₂) (h₃ : IsReflection h a₃ b₃ τ₃) :
    IsReflectedCell ((tensorAssociator m).assocNat f g h).hom (Sum.map (Sum.map a₁ a₂) a₃)
      (Sum.map b₁ (Sum.map b₂ b₃))
      (mapGlue (Sum.map (Sum.map τ₁ τ₂) τ₃)
        (cylinderReflection (sum (sum Y₁ Y₂) Y₃).as (Sum.map (Sum.map b₁ b₂) b₃)))
      (mapGlue (cylinderReflection (sum (sum X₁ X₂) X₃).as (Sum.map (Sum.map a₁ a₂) a₃))
        (Sum.map τ₁ (Sum.map τ₂ τ₃))) := by
  have hL := (h₁.sum h₂).sum h₃
  have hR := h₁.sum (h₂.sum h₃)
  have comm : ∀ {A B C : CobBicat m} (a : A.as.carrier → A.as.carrier)
      (b : B.as.carrier → B.as.carrier) (c : C.as.carrier → C.as.carrier) (x),
      (Tight.sumAssoc A B C).1 (Sum.map (Sum.map a b) c x) =
        Sum.map a (Sum.map b c) ((Tight.sumAssoc A B C).1 x) := by
    rintro A B C a b c ((x | x) | x) <;> rfl
  have h₁' := isReflectedCell_outUnit hL (Tight.sumAssoc Y₁ Y₂ Y₃) (comm b₁ b₂ b₃)
  have h₃' := (isReflectedCell_inUnit (Tight.sumAssoc X₁ X₂ X₃) hL.involutive_in
    (comm a₁ a₂ a₃) hR).inv
  let hs := isCellMap_of_isOver (φ := Tight.sumAssoc X₁ X₂ X₃) (ψ := Tight.sumAssoc Y₁ Y₂ Y₃)
    (BordismB.isOver_sumAssocBordism f g h)
  have h₂' := isReflectedCell_mapCyl (hL.readOut (Tight.sumAssoc Y₁ Y₂ Y₃) (comm b₁ b₂ b₃))
    (hR.readIn (Tight.sumAssoc X₁ X₂ X₃) (comm a₁ a₂ a₃)) (squareDiffeo hs) fun x => by
      refine (squareDiffeo_apply hs _).trans (Eq.trans ?_
        (congrArg (Sum.map τ₁ (Sum.map τ₂ τ₃)) (squareDiffeo_apply hs x)).symm)
      rcases x with (x | x) | x <;> rfl
  exact h₁'.comp (h₂'.comp h₃')

/-- The pentagonator carries reflection to reflection. -/
theorem isReflectedCell_pentagonator {A B C D : CobBicat m} {a : A.as.carrier → A.as.carrier}
    {b : B.as.carrier → B.as.carrier} {c : C.as.carrier → C.as.carrier}
    {d : D.as.carrier → D.as.carrier} (ha : Involutive a) (hb : Involutive b) (hc : Involutive c)
    (hd : Involutive d) :
    IsReflectedCell ((pentagonator m).app A B C D).hom
      (Sum.map (Sum.map (Sum.map a b) c) d) (Sum.map a (Sum.map b (Sum.map c d)))
      (mapGlue
        (Sum.map (cylinderReflection (sum (sum A B) C).as (Sum.map (Sum.map a b) c))
          (cylinderReflection D.as d))
        (mapGlue (cylinderReflection (sum (sum A (sum B C)) D).as
            (Sum.map (Sum.map a (Sum.map b c)) d))
          (Sum.map (cylinderReflection A.as a)
            (cylinderReflection (sum (sum B C) D).as (Sum.map (Sum.map b c) d)))))
      (mapGlue
        (cylinderReflection (sum (sum (sum A B) C) D).as (Sum.map (Sum.map (Sum.map a b) c) d))
        (cylinderReflection (sum (sum A B) (sum C D)).as (Sum.map (Sum.map a b) (Sum.map c d)))) :=
  isReflectedCell_compareMarks ((monoidalCompanions m).pentagon_app A B C D)
    (isReflectedCell_markComp
      (isReflectedCell_markSum (isReflectedCell_id (isReflection_assocApp ha hb hc))
        (isReflectedCell_id (isReflection_id hd)))
      (isReflectedCell_markComp
        (isReflectedCell_id (isReflection_assocApp ha (involutive_sumMap hb hc) hd))
        (isReflectedCell_markSum (isReflectedCell_id (isReflection_id ha))
          (isReflectedCell_id (isReflection_assocApp hb hc hd)))))
    (isReflectedCell_markComp
      (isReflectedCell_id (isReflection_assocApp (involutive_sumMap ha hb) hc hd))
      (isReflectedCell_id (isReflection_assocApp ha hb (involutive_sumMap hc hd))))

end BordismPresentation.Model

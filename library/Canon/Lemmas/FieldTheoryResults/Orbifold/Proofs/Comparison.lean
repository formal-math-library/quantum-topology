/-
A criterion for an orbifold theory to be a given Reshetikhin–Turaev theory.
-/
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.StateSum

/-!
# Comparing an orbifold with a theory of another category

Let the spaces of a theory of extended surfaces be embedded in the spaces of the dual surfaces,
with the images of the cylinders as images, compatibly with bordisms, disjoint unions and the
empty surface.  Then every orbifold is monoidally isomorphic to that theory, whatever inclusions
it was described with.

## Main results

* `FieldTheoryResults.Orbifold.ofExtended_sum`: surfaces without marked points are closed under unions.
* `FieldTheoryResults.Orbifold.exists_iso_of_existsUnique_lift`: two descriptions of a limit of spaces.
* `FieldTheoryResults.Orbifold.IsStateSum.isMonoidallyIsomorphic`: the criterion.
-/

open scoped Manifold
open BordismB CategoryTheory MonoidalCategory DGGPR DefectTQFT

noncomputable section

universe v u u'

namespace FieldTheoryResults.Orbifold

/-- The decorated surface of a union of surfaces without marked points is the union of theirs. -/
theorem ofExtended_sum {C : Type u} (S S' : ExtendedSurface) :
    (DecoratedSurface.ofExtended (C := C) S).sum (DecoratedSurface.ofExtended S') =
      DecoratedSurface.ofExtended (S.sum S') := by
  simp only [DecoratedSurface.sum, DecoratedSurface.ofExtended]
  congr 1
  exact (congrArg₂ (· ∪ ·) (Set.image_empty _) (Set.image_empty _)).trans (Set.union_empty ∅)

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r} {V : StateValues D Z} {C' : Type u'} [Category.{v} C']
  [MonoidalCategory C'] [BraidedCategory C'] [RightRigidCategory C'] [Preadditive C']
  [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k} {Z' : RTTheory k θ' r'}

/-- A limit of spaces under maps `F i j` is isomorphic to every space with compatible injective maps
to them whose images are those of the maps `F i i`. -/
theorem exists_iso_of_existsUnique_lift {ι : Type*} [Nonempty ι] {X : ι → ModuleCat.{v} k}
    {F : ∀ i j, X i ⟶ X j} {A B : ModuleCat.{v} k} {p : ∀ i, A ⟶ X i} {q : ∀ i, B ⟶ X i}
    (hp : ∀ i j, p i ≫ F i j = p j)
    (hA : ∀ {A' : ModuleCat.{v} k} (f : ∀ i, A' ⟶ X i), (∀ i j, f i ≫ F i j = f j) →
      ∃! g : A' ⟶ A, ∀ i, g ≫ p i = f i)
    (hq : ∀ i j, q i ≫ F i j = q j) (hinj : ∀ i, Function.Injective (q i).hom)
    (hrange : ∀ i, LinearMap.range (q i).hom = LinearMap.range (F i i).hom) :
    ∃ e : A ≅ B, ∀ i, e.hom ≫ q i = p i := by
  inhabit ι
  have hmono : Mono (q default) := (ModuleCat.mono_iff_injective _).2 (hinj default)
  have hpq : LinearMap.range (p default).hom ≤ LinearMap.range (q default).hom := by
    rw [hrange, ← hp default default, ModuleCat.hom_comp]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨e, he⟩ : ∃ e : A ⟶ B, e ≫ q default = p default := by
    refine ⟨ModuleCat.ofHom ((LinearEquiv.ofInjective _ (hinj default)).symm.toLinearMap ∘ₗ
      (p default).hom.codRestrict _ fun x => hpq ⟨x, rfl⟩), ?_⟩
    ext x
    exact congrArg Subtype.val
      (LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective (q default).hom (hinj default)) _)
  have he' : ∀ i, e ≫ q i = p i := fun i => by rw [← hq default i, reassoc_of% he, hp]
  obtain ⟨g, hg, -⟩ := hA q hq
  refine ⟨⟨e, g, (hA p hp).unique (fun i => ?_) fun i => Category.id_comp _, ?_⟩, he'⟩
  · rw [Category.assoc, hg, he']
  · rw [← cancel_mono (q default), Category.assoc, he', hg, Category.id_comp]

/-- The maps of an orbifold theory to the spaces of the dual surfaces, by the values of a consistent
state sum. -/
theorem IsStateSum.exists_incl (hV : IsStateSum D Z V) (O : OrbifoldRTTheory D Z) :
    ∃ i : ∀ (S : ExtendedSurface) (τ : OrderedTriangulation S.surface),
        O.obj S ⟶ Z.obj (D.dualSurface S τ),
      (∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S') τ τ',
        O.map W ≫ i S' τ' = i S τ ≫ V W τ τ') ∧
      (∀ S τ τ', i S τ ≫ V (trivialCylinder S) τ τ' = i S τ') ∧
      (∀ (S : ExtendedSurface) {A : ModuleCat.{v} k}
        (f : ∀ τ : OrderedTriangulation S.surface, A ⟶ Z.obj (D.dualSurface S τ)),
        (∀ τ τ', f τ ≫ V (trivialCylinder S) τ τ' = f τ') →
          ∃! g : A ⟶ O.obj S, ∀ τ, g ≫ i S τ = f τ) ∧
      (∀ (S S' : ExtendedSurface) (τ : OrderedTriangulation S.surface)
        (τ' : OrderedTriangulation S'.surface) (τ'' : OrderedTriangulation (S.sum S').surface),
        (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) →
        ∀ h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'',
          (O.μ S S').hom ≫ i (S.sum S') τ'' =
            (i S τ ⊗ₘ i S' τ') ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h)) ∧
      ∀ (τ : OrderedTriangulation ExtendedSurface.empty.surface)
        (h : DecoratedSurface.empty = D.dualSurface ExtendedSurface.empty τ),
        O.unit.hom ≫ i ExtendedSurface.empty τ = Z.unit.hom ≫ eqToHom (congrArg Z.obj h) := by
  refine ⟨O.incl, fun W τ τ' => ?_, fun S τ τ' => ?_, fun S _ f hf =>
    O.existsUnique_lift S _ f fun τ τ' =>
      ⟨hV.exists_foam (BordismB.cylinder S.surface) τ τ', fun t G hG => ?_⟩, O.μ_incl, O.unit_incl⟩
  · obtain ⟨⟨t, G, hG⟩, h⟩ := O.map_incl W τ τ'
    exact (h t G hG).trans (congrArg (O.incl _ τ ≫ ·) (hV.map_foam W τ τ' t G hG))
  · obtain ⟨⟨t, G, hG⟩, h⟩ := O.incl_transition S τ τ'
    exact (congrArg (O.incl S τ ≫ ·) (hV.map_foam (trivialCylinder S) τ τ' t G hG).symm).trans
      (h t G hG)
  · exact (congrArg (f τ ≫ ·) (hV.map_foam (trivialCylinder S) τ τ' t G hG)).trans (hf τ τ')

/-- **The comparison criterion.**  If the spaces of `Z'` embed into those of the dual surfaces
with the images of the cylinders as images, compatibly with the values of all bordisms, with
unions and with the unit, then every orbifold is monoidally isomorphic to `Z'`. -/
theorem IsStateSum.isMonoidallyIsomorphic (hV : IsStateSum D Z V)
    (j : ∀ (S : ExtendedSurface) (τ : OrderedTriangulation S.surface),
      Z'.obj (DecoratedSurface.ofExtended S) ⟶ Z.obj (D.dualSurface S τ))
    (hinj : ∀ S τ, Function.Injective (j S τ).hom)
    (hrange : ∀ S τ, LinearMap.range (j S τ).hom =
      LinearMap.range (V (trivialCylinder S) τ τ).hom)
    (hnat : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
      Z'.map (plainBordism W) ≫ j S' τ' = j S τ ≫ V W τ τ')
    (hsum : ∀ (S S' : ExtendedSurface) (τ : OrderedTriangulation S.surface)
      (τ' : OrderedTriangulation S'.surface) (τ'' : OrderedTriangulation (S.sum S').surface),
      (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) →
      ∀ h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'',
        (j S τ ⊗ₘ j S' τ') ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) =
          (Z'.μ _ _).hom ≫ eqToHom (congrArg Z'.obj (ofExtended_sum S S')) ≫ j (S.sum S') τ'')
    (hunit : ∀ (τ : OrderedTriangulation ExtendedSurface.empty.surface)
      (h : DecoratedSurface.empty = D.dualSurface ExtendedSurface.empty τ),
      Z'.unit.hom ≫ j ExtendedSurface.empty τ = Z.unit.hom ≫ eqToHom (congrArg Z.obj h))
    (O : OrbifoldRTTheory D Z) : O.IsMonoidallyIsomorphic Z' := by
  have hmono : ∀ S τ, Mono (j S τ) := fun S τ => (ModuleCat.mono_iff_injective _).2 (hinj S τ)
  obtain ⟨i, hOmap, hi, hlift, hμi, hui⟩ := hV.exists_incl O
  have hid : ∀ S, Z'.map (plainBordism (trivialCylinder S)) = 𝟙 _ := by
    intro S
    have := hmono S (hV.base S)
    rw [← cancel_mono (j S (hV.base S)), hnat, Category.id_comp]
    ext x
    obtain ⟨y, hy⟩ := (hrange S (hV.base S)).le ⟨x, rfl⟩
    change (V (trivialCylinder S) _ _).hom ((j S (hV.base S)).hom x) = (j S (hV.base S)).hom x
    rw [← hy]
    exact congrArg (fun f => (ModuleCat.Hom.hom f) y) (hV.cylinder_comp _ _ _ _)
  choose e he' using fun S : ExtendedSurface =>
    have := hV.exists_triangulation S
    exists_iso_of_existsUnique_lift (F := V (trivialCylinder S)) (p := i S) (q := j S) (hi S)
      (hlift S)
      (fun τ τ' => by rw [← hnat, hid, Category.id_comp]) (hinj S) (hrange S)
  refine ⟨e, fun {S S'} W => ?_, fun S S' => ⟨ofExtended_sum S S', ?_⟩, ?_⟩
  · have := hmono S' (hV.base S')
    rw [← cancel_mono (j S' (hV.base S')), Category.assoc, Category.assoc, he',
      hnat W (hV.base S) (hV.base S'), ← Category.assoc (e S).hom, he',
      hOmap W (hV.base S) (hV.base S')]
  · obtain ⟨τ'', hsum'', h⟩ := hV.exists_sum S S' (hV.base S) (hV.base S')
    have hμ := hμi S S' _ _ τ'' hsum'' h
    have := hmono (S.sum S') τ''
    rw [← cancel_mono (j (S.sum S') τ'')]
    simp only [Category.assoc]
    rw [he', hμ, ← hsum S S' _ _ τ'' hsum'' h, tensorHom_comp_tensorHom_assoc, he', he']
  · have h := hV.dualSurface_empty (hV.base ExtendedSurface.empty)
    have hu := hui _ h
    have := hmono ExtendedSurface.empty (hV.base ExtendedSurface.empty)
    refine (cancel_mono (j ExtendedSurface.empty (hV.base ExtendedSurface.empty))).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [he', hu]
    exact (hunit _ h).symm

end FieldTheoryResults.Orbifold

end

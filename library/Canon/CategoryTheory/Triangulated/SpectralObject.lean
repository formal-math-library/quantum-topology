import Canon.CategoryTheory.Triangulated.Filtered
import Canon.CategoryTheory.Triangulated.TStructure.Defs
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
import Mathlib.CategoryTheory.Triangulated.Adjunction

universe w v u v₁ v₂ u₁ u₂

open CategoryTheory Limits Opposite Pretriangulated

/-- `ℤ̄ = ℤ ∪ {-∞, +∞}`. -/
local notation "ℤ∞" => WithBot (WithTop ℤ)

namespace CochainComplex.Filtered

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The spectral object of a finitely filtered complex `(K, F)`: on `op j ⟶ op i` (`i ≤ j`) the
quotient `F^i/F^j` in `DA` (the cone of `F^j ⟶ F^i`), with the distinguished triangles
`F^j/F^k → F^i/F^k → F^i/F^j → F^j/F^k[1]` for `i ≤ j ≤ k`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.3).
Catalogue: rt-con-spectral-object. -/
noncomputable def spectralObject (X : Filtered C) :
    Triangulated.SpectralObject (DerivedCategory C) ℤ∞ᵒᵖ :=
  ((HomotopyCategory.spectralObjectMappingCone C).precomp X.obj).mapTriangulatedFunctor
    DerivedCategory.Qh

variable (C) in
/-- `X ↦ spectralObject X` as a functor to Mathlib's category of spectral objects: a morphism
`f` of filtered complexes acts on `F^i/F^j` by the map of cones induced by `f` on `F^j ⟶ F^i`,
and these maps commute with the degree-1 maps `F^i/F^j → F^j/F^k[1]` (naturality of the
connecting map of `mappingConeCompTriangle`, i.e. of `spectralObjectMappingCone`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.3).
Catalogue: rt-con-spectral-object. -/
noncomputable def spectralObjectFunctor :
    Filtered C ⥤ Triangulated.SpectralObject (DerivedCategory C) ℤ∞ᵒᵖ :=
  { obj X := (HomotopyCategory.spectralObjectMappingCone C).precomp X.obj
    map {X Y} f := Triangulated.SpectralObject.Hom.mk
      (hom :=
        { app D := (HomotopyCategory.spectralObjectMappingCone C).ω₁.map
            (ComposableArrows.homMk₁ (f.hom.app _) (f.hom.app _) (f.hom.naturality _))
          naturality D D' φ := by
            simp only [Triangulated.SpectralObject.precomp, Functor.comp_map,
              ← Functor.map_comp]
            congr 1
            refine ComposableArrows.hom_ext₁ ?_ ?_ <;> exact f.hom.naturality _ })
      (comm := fun {i j k} a b ↦ by
        let E := HomotopyCategory.spectralObjectMappingCone C
        let α : ∀ D : ComposableArrows ℤ∞ᵒᵖ 1,
            (X.obj.mapComposableArrows 1).obj D ⟶ (Y.obj.mapComposableArrows 1).obj D :=
          fun D ↦ ComposableArrows.homMk₁ (f.hom.app _) (f.hom.app _) (f.hom.naturality _)
        let w := Functor.whiskerLeft (ComposableArrows.mk₂ a b) f.hom
        have hX : (E.precomp X.obj).δ a b =
            E.ω₁.map (X.obj.mapComposableArrowsObjMk₁Iso b).hom ≫
              E.δ'.app ((X.obj.mapComposableArrows 2).obj (ComposableArrows.mk₂ a b)) ≫
              (E.ω₁.map (X.obj.mapComposableArrowsObjMk₁Iso a).inv)⟦(1 : ℤ)⟧' := rfl
        have hY : (E.precomp Y.obj).δ a b =
            E.ω₁.map (Y.obj.mapComposableArrowsObjMk₁Iso b).hom ≫
              E.δ'.app ((Y.obj.mapComposableArrows 2).obj (ComposableArrows.mk₂ a b)) ≫
              (E.ω₁.map (Y.obj.mapComposableArrowsObjMk₁Iso a).inv)⟦(1 : ℤ)⟧' := rfl
        have k₁ : (X.obj.mapComposableArrowsObjMk₁Iso b).hom ≫
            (ComposableArrows.functorArrows _ 1 2 2).map w =
            α (ComposableArrows.mk₁ b) ≫ (Y.obj.mapComposableArrowsObjMk₁Iso b).hom := by
          refine ComposableArrows.hom_ext₁ ?_ ?_ <;>
            exact (Category.id_comp _).trans (Category.comp_id _).symm
        have k₀ : (ComposableArrows.functorArrows _ 0 1 2).map w ≫
            (Y.obj.mapComposableArrowsObjMk₁Iso a).inv =
            (X.obj.mapComposableArrowsObjMk₁Iso a).inv ≫ α (ComposableArrows.mk₁ a) := by
          refine ComposableArrows.hom_ext₁ ?_ ?_ <;>
            exact (Category.comp_id _).trans (Category.id_comp _).symm
        have k₁' : E.ω₁.map (X.obj.mapComposableArrowsObjMk₁Iso b).hom ≫
            E.ω₁.map ((ComposableArrows.functorArrows _ 1 2 2).map w) =
            E.ω₁.map (α (ComposableArrows.mk₁ b)) ≫
              E.ω₁.map (Y.obj.mapComposableArrowsObjMk₁Iso b).hom :=
          (E.ω₁.map_comp _ _).symm.trans ((congrArg E.ω₁.map k₁).trans (E.ω₁.map_comp _ _))
        have k₀' : (E.ω₁.map ((ComposableArrows.functorArrows _ 0 1 2).map w))⟦(1 : ℤ)⟧' ≫
            (E.ω₁.map (Y.obj.mapComposableArrowsObjMk₁Iso a).inv)⟦(1 : ℤ)⟧' =
            (E.ω₁.map (X.obj.mapComposableArrowsObjMk₁Iso a).inv)⟦(1 : ℤ)⟧' ≫
              (E.ω₁.map (α (ComposableArrows.mk₁ a)))⟦(1 : ℤ)⟧' :=
          (Functor.map_comp _ _ _).symm.trans (congrArg (CategoryTheory.shiftFunctor
            (HomotopyCategory C (ComplexShape.up ℤ)) (1 : ℤ)).map
            ((E.ω₁.map_comp _ _).symm.trans ((congrArg E.ω₁.map k₀).trans
              (E.ω₁.map_comp _ _)))) |>.trans (Functor.map_comp _ _ _)
        have hn : E.ω₁.map ((ComposableArrows.functorArrows _ 1 2 2).map w) ≫
            E.δ'.app ((Y.obj.mapComposableArrows 2).obj (ComposableArrows.mk₂ a b)) =
            E.δ'.app ((X.obj.mapComposableArrows 2).obj (ComposableArrows.mk₂ a b)) ≫
              (E.ω₁.map ((ComposableArrows.functorArrows _ 0 1 2).map w))⟦(1 : ℤ)⟧' :=
          E.δ'.naturality w
        change (E.precomp X.obj).δ a b ≫ (E.ω₁.map (α (ComposableArrows.mk₁ a)))⟦(1 : ℤ)⟧' =
          E.ω₁.map (α (ComposableArrows.mk₁ b)) ≫ (E.precomp Y.obj).δ a b
        exact (hX =≫ _).trans <| (Category.assoc _ _ _).trans <|
          (_ ≫= Category.assoc _ _ _).trans <| (_ ≫= _ ≫= k₀'.symm).trans <|
          (_ ≫= ((Category.assoc _ _ _).symm.trans ((hn =≫ _).trans
            (Category.assoc _ _ _)))).symm.trans <|
          ((Category.assoc _ _ _).symm.trans ((k₁' =≫ _).trans (Category.assoc _ _ _))).trans <|
          _ ≫= hY.symm)
    map_id X := by
      refine Triangulated.SpectralObject.hom_ext (NatTrans.ext (funext fun D ↦ ?_))
      exact ((HomotopyCategory.spectralObjectMappingCone C).ω₁.congr_map
        (ComposableArrows.hom_ext₁ rfl rfl)).trans
          ((HomotopyCategory.spectralObjectMappingCone C).ω₁.map_id _)
    map_comp f g := by
      refine Triangulated.SpectralObject.hom_ext (NatTrans.ext (funext fun D ↦ ?_))
      refine ((HomotopyCategory.spectralObjectMappingCone C).ω₁.congr_map
        (ComposableArrows.hom_ext₁ ?_ ?_)).trans
          ((HomotopyCategory.spectralObjectMappingCone C).ω₁.map_comp _ _) <;> rfl } ⋙
  DerivedCategory.Qh.mapTriangulatedSpectralObject _

end CochainComplex.Filtered

namespace FilteredDerivedCategory

open CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The functors `F^i/F^j : DFA ⥤ DA` (`-∞ ≤ i ≤ j ≤ +∞`), all at once: `(K, F)` goes to the
functor `(op j ⟶ op i) ↦ F^i/F^j` on arrows of `ℤ̄ᵒᵖ`, whose action on morphisms of arrows is the
transition maps `F^i/F^j ⟶ F^k/F^l` (`k ≤ i`, `l ≤ j`). On a filtered complex it is
`(spectralObject X).ω₁`; it descends since a filtered quasi-isomorphism is a quasi-isomorphism on
every `F^i` (by `ω ∘ F^i`), hence on every cone.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.3).
Catalogue: rt-con-spectral-object. -/
noncomputable def subquotientFunctor :
    FilteredDerivedCategory C ⥤ ComposableArrows ℤ∞ᵒᵖ 1 ⥤ DerivedCategory C :=
  Localization.Construction.lift ((IsFiniteFiltration C).ι ⋙ Functor.whiskeringRight _ _ _ ⋙
      (Functor.whiskeringRight _ _ _).obj (HomotopyCategory.composableArrowsFunctor C ⋙
        HomotopyCategory.quotient C _ ⋙ DerivedCategory.Qh))
    (fun X Y f hf ↦ by
      have := MorphismProperty.Q_inverts _ f hf
      have hω : (Filtered.quasiIso C).Q ⋙ forget C = (IsFiniteFiltration C).ι ⋙
          (evaluation ℤ∞ᵒᵖ (CochainComplex C ℤ)).obj (op ⊥) ⋙ DerivedCategory.Q :=
        Localization.Construction.fac _ _
      have key : ∀ t : ℤ∞, IsIso (DerivedCategory.Q.map (f.hom.app (op t))) := by
        intro t
        induction t using WithBot.recBotCoe with
        | bot =>
          have h : IsIso (((Filtered.quasiIso C).Q ⋙ forget C).map f) :=
            Functor.map_isIso (forget C) ((Filtered.quasiIso C).Q.map f)
          rw [hω] at h
          exact h
        | coe s =>
          induction s using WithTop.recTopCoe with
          | top =>
            obtain ⟨-, -, bX, -, hbX⟩ := X.2
            obtain ⟨-, -, bY, -, hbY⟩ := Y.2
            have := isIso_of_source_target_iso_zero (f.hom.app (op ((⊤ : WithTop ℤ) : ℤ∞)))
              (hbX _ (WithBot.coe_le_coe.2 le_top)).isoZero
              (hbY _ (WithBot.coe_le_coe.2 le_top)).isoZero
            infer_instance
          | coe n =>
            have h : IsIso (((Filtered.quasiIso C).Q ⋙ filtrationPart C n ⋙ forget C).map f) :=
              Functor.map_isIso (filtrationPart C n ⋙ forget C) ((Filtered.quasiIso C).Q.map f)
            have hF : (Filtered.quasiIso C).Q ⋙ filtrationPart C n =
                Filtered.filtrationPart n ⋙ (Filtered.quasiIso C).Q :=
              Localization.Construction.fac _ _
            rw [← Functor.assoc, hF, Functor.assoc, hω] at h
            change IsIso (DerivedCategory.Q.map
              (f.hom.app (op (max ⊥ ((n : WithTop ℤ) : ℤ∞))))) at h
            rwa [max_eq_right bot_le] at h
      have (D : ComposableArrows ℤ∞ᵒᵖ 1) : IsIso
          ((((IsFiniteFiltration C).ι ⋙ Functor.whiskeringRight _ _ _ ⋙
            (Functor.whiskeringRight _ _ _).obj (HomotopyCategory.composableArrowsFunctor C ⋙
              HomotopyCategory.quotient C _ ⋙ DerivedCategory.Qh)).map f).app D) := by
        have e₀ := (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso C) _).2
          (key (D.obj 0).unop)
        have e₁ := (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso C) _).2
          (key (D.obj 1).unop)
        exact isIso₃_of_isIso₁₂ (DerivedCategory.Qh.mapTriangle.map
          ((HomotopyCategory.quotient _ _).mapTriangle.map (mappingCone.triangleMap _ _ _ _
            (ComposableArrows.naturality' (Functor.whiskerLeft D f.hom) 0 1))))
          (DerivedCategory.Qh.map_distinguished _
            (HomotopyCategory.mappingCone_triangleh_distinguished _))
          (DerivedCategory.Qh.map_distinguished _
            (HomotopyCategory.mappingCone_triangleh_distinguished _)) e₀ e₁
      exact NatIso.isIso_of_isIso_app _)

/-- The spectral object of BBD (3.1.2.3) as a functor on `DFA`: the quotients `F^i/F^j`, their
transition maps and the degree-1 maps `F^i/F^j → F^j/F^k[1]`, all natural in `(K, F) ∈ DFA`, with
values in Mathlib's category of spectral objects of `DA` indexed by `ℤ̄ᵒᵖ`. It is
`Filtered.spectralObjectFunctor` descended along `Q`: a filtered quasi-isomorphism acts by
isomorphisms on every `F^i/F^j` (it is inverted by `Q ⋙ subquotientFunctor`), and a morphism of
spectral objects with invertible components is invertible.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, Formula (3.1.2.3).
Catalogue: rt-con-spectral-object. -/
noncomputable def spectralObjectFunctor :
    FilteredDerivedCategory C ⥤ Triangulated.SpectralObject (DerivedCategory C) ℤ∞ᵒᵖ :=
  Localization.Construction.lift (Filtered.spectralObjectFunctor C) (fun X Y f hf ↦ by
    have := MorphismProperty.Q_inverts _ f hf
    have h : IsIso (((Filtered.quasiIso C).Q ⋙ subquotientFunctor C).map f) :=
      Functor.map_isIso (subquotientFunctor C) ((Filtered.quasiIso C).Q.map f)
    rw [show (Filtered.quasiIso C).Q ⋙ subquotientFunctor C = _ from
      Localization.Construction.fac _ _] at h
    let α := (Filtered.spectralObjectFunctor C).map f
    have e : α.hom = ((IsFiniteFiltration C).ι ⋙ Functor.whiskeringRight _ _ _ ⋙
        (Functor.whiskeringRight _ _ _).obj (HomotopyCategory.composableArrowsFunctor C ⋙
          HomotopyCategory.quotient C _ ⋙ DerivedCategory.Qh)).map f :=
      NatTrans.ext (funext fun _ ↦ DerivedCategory.Qh.congr_map
        ((HomotopyCategory.spectralObjectMappingCone C).ω₁.congr_map
          (ComposableArrows.hom_ext₁ rfl rfl)))
    have : IsIso α.hom := by rw [e]; exact h
    refine ⟨⟨{ hom := inv α.hom, comm := fun a b ↦ ?_ }, ?_, ?_⟩⟩
    · rw [← cancel_epi (α.hom.app (ComposableArrows.mk₁ b)), ← α.comm_assoc]
      simp only [NatIso.isIso_inv_app, Functor.map_inv, IsIso.hom_inv_id, Category.comp_id,
        IsIso.hom_inv_id_assoc]
    · ext1; exact IsIso.hom_inv_id _
    · ext1; exact IsIso.inv_hom_id _)

end FilteredDerivedCategory

namespace CategoryTheory.Triangulated.TStructure

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type u₂} [Category.{v₂} D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  (e : D ≌ D') [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ] [e.CommShift ℤ]
  [e.IsTriangulated]

/-- The t-structure on `D` transported from `t'` on `D'` along a triangulated equivalence
`e : D ≌ D'`: `X ∈ D^{≤n}` iff `e X ∈ D'^{≤n}`, and likewise for `≥ n`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke
eigensheaves*, p. 253, prose (following Lemma 7.4.4).
Catalogue: rt-def-identified-derived-category-d-sec-two-t-structures. -/
def transport (t' : TStructure D') : TStructure D where
  le n X := t'.le n (e.functor.obj X)
  ge n X := t'.ge n (e.functor.obj X)
  le_isClosedUnderIsomorphisms n := ⟨fun i h ↦ (t'.le n).prop_of_iso (e.functor.mapIso i) h⟩
  ge_isClosedUnderIsomorphisms n := ⟨fun i h ↦ (t'.ge n).prop_of_iso (e.functor.mapIso i) h⟩
  le_shift n a n' h X hX := (t'.le n').prop_of_iso ((e.functor.commShiftIso a).symm.app X)
    (t'.le_shift n a n' h _ hX)
  ge_shift n a n' h X hX := (t'.ge n').prop_of_iso ((e.functor.commShiftIso a).symm.app X)
    (t'.ge_shift n a n' h _ hX)
  zero' _ _ f hX hY := e.functor.map_injective (by rw [Functor.map_zero]; exact t'.zero' _ hX hY)
  le_zero_le _ h := t'.le_zero_le _ h
  ge_one_le _ h := t'.ge_one_le _ h
  exists_triangle_zero_one A := by
    obtain ⟨X, Y, hX, hY, f, g, h, hT⟩ := t'.exists_triangle_zero_one (e.functor.obj A)
    refine ⟨e.inverse.obj X, e.inverse.obj Y, (t'.le 0).prop_of_iso (e.counitIso.app X).symm hX,
      (t'.ge 1).prop_of_iso (e.counitIso.app Y).symm hY, e.inverse.map f ≫ e.unitIso.inv.app A,
      e.unitIso.hom.app A ≫ e.inverse.map g,
      e.inverse.map h ≫ (e.inverse.commShiftIso (1 : ℤ)).hom.app X, ?_⟩
    refine isomorphic_distinguished _ (e.inverse.map_distinguished _ hT) _
      (Triangle.isoMk _ _ (Iso.refl _) (e.unitIso.app A) (Iso.refl _) ?_ ?_ ?_)
    · change (e.inverse.map f ≫ e.unitIso.inv.app A) ≫ e.unitIso.hom.app A =
        𝟙 (e.inverse.obj X) ≫ e.inverse.map f
      simp only [Functor.comp_obj, Functor.id_obj, Category.assoc, Iso.inv_hom_id_app,
        Category.comp_id, Category.id_comp]
    · change (e.unitIso.hom.app A ≫ e.inverse.map g) ≫ 𝟙 (e.inverse.obj Y) =
        e.unitIso.hom.app A ≫ e.inverse.map g
      rw [Category.comp_id]
    · change (e.inverse.map h ≫ (e.inverse.commShiftIso (1 : ℤ)).hom.app X) ≫
          (shiftFunctor D (1 : ℤ)).map (𝟙 (e.inverse.obj X)) =
        𝟙 (e.inverse.obj Y) ≫ e.inverse.map h ≫ (e.inverse.commShiftIso (1 : ℤ)).hom.app X
      simp only [Functor.comp_obj, Functor.map_id, Category.comp_id, Category.id_comp]

/-- `D sec` with its two t-structures: `D sec+` (carrying `t₊`, core `sec+`) identified with
`D sec-` (carrying `t₋`, core `sec-`) through `c₊ = e.functor`, `c₋ = e.inverse`; the second
t-structure is `t₋` transported along `c₊`. Cohomology functors `H±` are `TStructure.homology`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
p. 253, prose (following Lemma 7.4.4).
Catalogue: rt-def-identified-derived-category-d-sec-two-t-structures. -/
def pairOfEquivalence (tPlus : TStructure D) (tMinus : TStructure D') :
    TStructure D × TStructure D :=
  (tPlus, tMinus.transport e)

end CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.ObjectProperty

open Triangulated

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (P : ObjectProperty D) [P.IsTriangulated] (t₁ t₂ : TStructure D)

/-- `P` (the objects of `Dtot`) is a triangulated subcategory of `D` (= `D sec`) on which `t₁` and
`t₂` (the `±` t-structures) induce one t-structure: `t₁` induces a t-structure on `P`, the two
agree on objects of `P`, and the induced t-structure is non-degenerate.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
7.4.7.
Catalogue: rt-def-t-category-dtot-core-mtot. -/
structure HasCommonInducedTStructure : Prop where
  hasInduced : P.HasInducedTStructure t₁
  le_iff (n : ℤ) (X : D) (hX : P X) : t₁.le n X ↔ t₂.le n X
  ge_iff (n : ℤ) (X : D) (hX : P X) : t₁.ge n X ↔ t₂.ge n X
  isNonDegenerate : letI := hasInduced; (P.tStructure t₁).IsNonDegenerate

/-- The t-category `Dtot`: the full subcategory `P` with the t-structure induced by both `t₁` and
`t₂`; its heart is `Mtot`, and `H : Dtot ⥤ Mtot` is its `TStructure.homology 0`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
7.4.7.
Catalogue: rt-def-t-category-dtot-core-mtot. -/
noncomputable def commonTStructure (h : P.HasCommonInducedTStructure t₁ t₂) :
    TStructure P.FullSubcategory :=
  letI := h.hasInduced
  P.tStructure t₁

end CategoryTheory.ObjectProperty

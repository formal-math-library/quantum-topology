import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.Universal
import Canon.Lemmas.ClassicalLanglands.Mukai.SeesawProduct
import Mathlib.AlgebraicGeometry.SpreadingOut

/-!
# Spreading and gluing classifying morphisms

Let `P` be an additive family on `A × B` trivial only at the origin and `c` the class of a family
on `A × Y` trivial along the section. A morphism to `B` from the local scheme at a point of a
locally Noetherian `Y` along which `P` gives `c` extends to a neighbourhood of the point with the
same property; morphisms on the members of an open cover with this property glue.

## Main results

* `AlgebraicGeometry.exists_nbhd_along_eq`: spreading out.
* `AlgebraicGeometry.exists_along_eq_of_locally`: gluing.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Opposite
  Limits

noncomputable section

namespace AlgebraicGeometry

open Scheme (LineClass)
open Scheme.LineClass Scheme.Modules ClassicalLanglands DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A B R Y : Over (Spec (CommRingCat.of k))}

/-- A class with a generator over `A × W` is trivial along the morphisms into `W`. -/
theorem along_eq_one_of_isGenerator {M : (A ⊗ Y).left.Modules} (hM : M.IsInvertible)
    {W : Y.left.Opens} {e : Γ(M, (snd A Y).left ⁻¹ᵁ W)} (he : IsGenerator M e) (r : R ⟶ Y)
    (hr : ∀ x, r.left x ∈ W) : along (A ◁ r) (LineClass.mk M hM) = 1 := by
  have htop : (⊤ : (A ⊗ R).left.Opens) ≤ (A ◁ r).left ⁻¹ᵁ ((snd A Y).left ⁻¹ᵁ W) := fun s _ => by
    change (snd A Y).left ((A ◁ r).left s) ∈ W
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, whiskerLeft_snd, Over.comp_left,
      Scheme.Hom.comp_apply]
    exact hr _
  have hgen : IsGenerator ((Scheme.Modules.pullback (A ◁ r).left).obj M)
      (((Scheme.Modules.pullback (A ◁ r).left).obj M).res htop
        (pullbackSectionHom (A ◁ r).left M le_rfl e)) :=
    (he.pullbackSection _ hM.isQuasicoherent).res htop
  obtain ⟨φ, -⟩ := hgen.exists_iso_unit
  exact mk_eq_one_iff.2 ⟨φ⟩

/-- A class trivial along an open subscheme has a generator over it. -/
theorem exists_isGenerator_of_along_openInclusion_eq_one {M : (A ⊗ Y).left.Modules}
    (hM : M.IsInvertible) (U : Y.left.Opens)
    (h : along (A ◁ openInclusion U) (LineClass.mk M hM) = 1) :
    ∃ e : Γ(M, (snd A Y).left ⁻¹ᵁ U), IsGenerator M e := by
  let g := (A ◁ openInclusion U).left
  have hsq := isPullback_whiskerLeft_left (A := A) (openInclusion U)
  have : IsOpenImmersion (openInclusion U).left := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsOpenImmersion g :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq.flip inferInstance
  obtain ⟨φ⟩ := mk_eq_one_iff.1 h
  obtain ⟨e, he⟩ := exists_isGenerator_of_pullback_iso_unit g φ
  have hrange : g.opensRange = (snd A Y).left ⁻¹ᵁ U := by
    refine SetLike.coe_injective ?_
    change Set.range g = (snd A Y).left ⁻¹' (U : Set Y.left)
    rw [← U.range_ι]
    change Set.range (A ◁ openInclusion U).left = _
    rw [← hsq.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
      Set.range_comp, Set.range_eq_univ.2 hsq.isoPullback.hom.surjective, Set.image_univ,
      Scheme.Pullback.range_fst]
    rfl
  exact hrange ▸ ⟨e, he⟩

variable [GrpObj A] [IsAlgClosed k] [IsAbelianVariety A]

/-- A class trivial along the section and near every point of the parameters is trivial. -/
theorem eq_one_of_locally (c : (A ⊗ Y).left.LineClass)
    (hsec : along (sectionAlong η[A] Y) c = 1)
    (h : ∀ y : Y.left, ∃ U : Y.left.Opens, y ∈ U ∧ along (A ◁ openInclusion U) c = 1) :
    c = 1 := by
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  obtain ⟨M, hM, rfl⟩ := mk_surjective c
  obtain ⟨τ⟩ := mk_eq_one_iff.1 hsec
  refine mk_eq_one_iff.2 (nonempty_iso_unit_of_locally (snd A Y).left (sectionAlong η[A] Y).left
    (by rw [← Over.comp_left, sectionAlong, lift_snd, Over.id_left]) hM τ
    (fun W hW => bijective_app_snd (IsAbelianVariety.bijective_appTop A) hW) fun y => ?_)
  obtain ⟨U, hyU, hU⟩ := h y
  exact ⟨U, hyU, exists_isGenerator_of_along_openInclusion_eq_one hM U hU⟩

variable [CharZero k] [GrpObj B] [LocallyOfFiniteType B.hom] {P : RigidifiedLineBundle η[A] B}

omit [CharZero k] [GrpObj B] in
set_option maxHeartbeats 1000000 in
-- morphisms into products are slow to unify
/-- **Spreading out**: a morphism from the local scheme at a point along which `P` gives `c`
extends to a neighbourhood of the point with the same property. -/
theorem exists_nbhd_along_eq [IsLocallyNoetherian Y.left] (c : (A ⊗ Y).left.LineClass) (z : Y.left)
    {Z : Over (Spec (CommRingCat.of k))} (j : Z ⟶ Y) (f : Z ⟶ B)
    (u : (algSpec (CommRingCat.of k)).obj (op (stalkRing Y z)) ⟶ Z) (hu : u ≫ j = stalkPoint Y z)
    (hf : along (A ◁ f) P.lineClass = along (A ◁ j) c) :
    ∃ U : Y.left.Opens, z ∈ U ∧ ∃ g : Over.mk (U.ι ≫ Y.hom) ⟶ B,
      along (A ◁ g) P.lineClass = along (A ◁ openInclusion U) c := by
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  let fz : Spec (Y.left.presheaf.stalk z) ⟶ B.left := (u ≫ f).left
  have hfz : fz ≫ B.hom = Y.left.fromSpecStalk z ≫ Y.hom :=
    (Over.w (u ≫ f)).trans (Over.w (stalkPoint Y z)).symm
  obtain ⟨U, hzU, g, hg, hgw⟩ := spread_out_of_isGermInjective' Y.hom B.hom fz hfz
  let Y' : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ Y.hom)
  let g' : Y' ⟶ B := Over.homMk g hgw
  let z' : Y'.left := ⟨z, hzU⟩
  have hz' : (stalkPoint Y' z').left ≫ U.ι = Spec.map (U.ι.stalkMap z') ≫ Y.left.fromSpecStalk z :=
    (Scheme.SpecMap_stalkMap_fromSpecStalk U.ι (x := z')).symm
  let w : (algSpec (CommRingCat.of k)).obj (op (stalkRing Y' z')) ⟶
      (algSpec (CommRingCat.of k)).obj (op (stalkRing Y z)) :=
    Over.homMk (Spec.map (U.ι.stalkMap z')) (by
      rw [← Over.w (stalkPoint Y z), ← Over.w (stalkPoint Y' z'), ← Category.assoc]
      exact (congrArg (· ≫ Y.hom) hz'.symm).trans (Category.assoc _ _ _))
  have hw : stalkPoint Y' z' ≫ openInclusion U = w ≫ stalkPoint Y z := Over.OverMorphism.ext hz'
  have hwg : stalkPoint Y' z' ≫ g' = w ≫ u ≫ f := Over.OverMorphism.ext (by
    change U.toScheme.fromSpecStalk z' ≫ g = Spec.map (U.ι.stalkMap z') ≫ fz
    rw [hg, Scheme.Opens.fromSpecStalkOfMem, Category.assoc, ← Spec.map_comp_assoc,
      IsIso.inv_hom_id, Spec.map_id]
    exact (Category.id_comp _).symm)
  let d := along (A ◁ openInclusion U) c / along (A ◁ g') P.lineClass
  obtain ⟨M, hM, hMd⟩ := mk_surjective d
  have hd : along (A ◁ stalkPoint Y' z') d = 1 := by
    rw [along_div, along_along, along_along, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, hw, hwg, ← hu, ← Category.assoc, ← Category.assoc,
      MonoidalCategory.whiskerLeft_comp A (w ≫ u) j,
      MonoidalCategory.whiskerLeft_comp A (w ≫ u) f, ← along_along, ← along_along, hf, div_self']
  rw [← hMd] at hd
  have : IsLocallyNoetherian Y'.left := isLocallyNoetherian_of_isOpenImmersion U.ι
  obtain ⟨W, hzW, e, he⟩ := exists_isGenerator_preimage (IsAbelianVariety.bijective_appTop A) hM
    (mk_eq_one_iff.1 hd)
  let U' : Y.left.Opens := U.ι ''ᵁ W
  have hle : U' ≤ U := U.ι_image_le W
  let r : Over.mk (U'.ι ≫ Y.hom) ⟶ Y' :=
    Over.homMk (Y.left.homOfLE hle) (by simp [Y'])
  have hr : r ≫ openInclusion U = openInclusion U' :=
    Over.OverMorphism.ext (Y.left.homOfLE_ι hle)
  have hrW : ∀ x, r.left x ∈ W := fun x => by
    obtain ⟨y, hy, hyx⟩ := (x.2 : x.1 ∈ U.ι ''ᵁ W)
    have : r.left x = y := U.ι.isOpenEmbedding.injective (by
      refine Eq.trans ?_ hyx.symm
      exact congrArg (fun q : U'.toScheme ⟶ Y.left => q x) (Y.left.homOfLE_ι hle))
    exact this ▸ hy
  refine ⟨U', ⟨z', hzW, rfl⟩, r ≫ g', ?_⟩
  have h1 := along_eq_one_of_isGenerator hM he r hrW
  rw [hMd, along_div, along_along, along_along, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, hr, div_eq_one] at h1
  exact h1.symm

set_option maxHeartbeats 1000000 in
-- morphisms into products are slow to unify
/-- **Gluing**: classifying morphisms on the members of an open cover glue. -/
theorem exists_along_eq_of_locally (hT : P.IsTensorLaw)
    (hzero : ∀ y : 𝟙_ _ ⟶ B, along (A ◁ y) P.lineClass = 1 → y = 1)
    (c : (A ⊗ Y).left.LineClass) (hsec : along (sectionAlong η[A] Y) c = 1)
    (h : ∀ y : Y.left, ∃ U : Y.left.Opens, y ∈ U ∧ ∃ g : Over.mk (U.ι ≫ Y.hom) ⟶ B,
      along (A ◁ g) P.lineClass = along (A ◁ openInclusion U) c) :
    ∃ f : Y ⟶ B, along (A ◁ f) P.lineClass = c := by
  choose U hyU g hg using h
  let 𝒰 : Y.left.OpenCover := Y.left.openCoverOfIsOpenCover U
    (eq_top_iff.2 fun y _ => Opens.mem_iSup.2 ⟨y, hyU y⟩)
  have hcompat : ∀ y y' : Y.left, pullback.fst (U y).ι (U y').ι ≫ (g y).left =
      pullback.snd (U y).ι (U y').ι ≫ (g y').left := fun y y' => by
    let S : Over (Spec (CommRingCat.of k)) :=
      Over.mk (pullback.fst (U y).ι (U y').ι ≫ (U y).ι ≫ Y.hom)
    let a : S ⟶ Over.mk ((U y).ι ≫ Y.hom) := Over.homMk (pullback.fst _ _) rfl
    let a' : S ⟶ Over.mk ((U y').ι ≫ Y.hom) :=
      Over.homMk (pullback.snd _ _) (by simp [S, ← pullback.condition_assoc])
    have haa' : a ≫ openInclusion (U y) = a' ≫ openInclusion (U y') :=
      Over.OverMorphism.ext pullback.condition
    exact congrArg Over.Hom.left (hT.eq_of_along_eq hzero (f := a ≫ g y) (g := a' ≫ g y') (by
      rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, ← along_along,
        ← along_along, hg, hg, along_along, along_along, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, haa']))
  let f₀ : Y.left ⟶ B.left := 𝒰.glueMorphisms (fun y => (g y).left) hcompat
  have hf₀ : ∀ y, (U y).ι ≫ f₀ = (g y).left := fun y => 𝒰.ι_glueMorphisms _ hcompat y
  let f : Y ⟶ B := Over.homMk f₀ (𝒰.hom_ext _ _ fun y => by
    rw [← Category.assoc]
    exact (congrArg (· ≫ B.hom) (hf₀ y)).trans (Over.w (g y)))
  refine ⟨f, (div_eq_one.1 (eq_one_of_locally _ ?_ fun y => ⟨U y, hyU y, ?_⟩)).symm⟩
  · rw [along_div, hsec, along_along, show sectionAlong η[A] Y ≫ A ◁ f =
      f ≫ sectionAlong η[A] B from Over.OverMorphism.ext (sectionAlong_naturality η[A] f),
      ← along_along, show along (sectionAlong η[A] B) P.lineClass = 1 from
        mk_eq_one_iff.2 ⟨P.rigidification⟩, along_one, div_one]
  · have hfy : openInclusion (U y) ≫ f = g y := Over.OverMorphism.ext (hf₀ y)
    rw [along_div, along_along (A ◁ openInclusion (U y)) (A ◁ f),
      ← MonoidalCategory.whiskerLeft_comp, hfy, hg, div_self']

end AlgebraicGeometry

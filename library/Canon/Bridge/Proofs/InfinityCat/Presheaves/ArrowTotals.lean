import Canon.Bridge.Proofs.InfinityCat.IndCompletion.CompactArrows
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs
import Canon.Bridge.Proofs.InfinityCat.Presheaves.CorepresentedTotals
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ExtendedColimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.SpacesTotals
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UliftTotals
import Canon.Lemmas.InfinityCat.NerveSlice

/-!
# Arrows from the representables into a colimit of presheaves

An object whose maps are corepresented by a functor to spaces that keeps a small colimit has, over
the diagram of the colimit, all the arrows into its cocone up to weak equivalence.  In presheaves
the values of a Yoneda embedding are corepresented by evaluation, which keeps small colimits; the
same holds after lifting to a larger universe, which is what a pointwise left extension along the
lifted embedding asks in order to preserve small colimits.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.5 and Proposition 5.1.6.8.

## Main results

* `InfinityCat.isWeakEquivalence_vertexFibreMap_ulift_of_isUniversalArrow`
* `InfinityFoundations.isWeakEquivalence_vertexFibreMap_of_isYonedaEmbedding`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

universe v w u

noncomputable section

namespace SSet.cone

/-- Composition with a map carries the map out of a cone to the one of the composite cylinder. -/
theorem desc_comp {K X Y : SSet.{u}} {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : ι₁ ≫ k = const z)
    (G : X ⟶ Y) (hk' : ι₁ ≫ k ≫ G = const (G.app _ z)) :
    desc k z hk ≫ G = desc (k ≫ G) (G.app _ z) hk' := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  change G.app m (if h : stdSimplex.asOrderHom x.height 0 = 0 then k.app m (x.below h, x.height)
      else X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op z) =
    if h : stdSimplex.asOrderHom x.height 0 = 0 then (k ≫ G).app m (x.below h, x.height)
      else Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (G.app _ z)
  by_cases h : stdSimplex.asOrderHom x.height 0 = 0
  · rw [dif_pos h, dif_pos h]
    rfl
  · rw [dif_neg h, dif_neg h]
    exact NatTrans.naturality_apply G _ z

end SSet.cone

namespace InfinityCat

/-- The fat slice under a vertex of a lift is the lift of the fat slice, over the lift. -/
theorem exists_altSliceUnder_ulift_iso {P : SSet.{u}} (a : P _⦋0⦌) :
    ∃ φ : SSet.uliftFunctor.{v}.obj (altSliceUnder a) ≅
        altSliceUnder (ULift.up a : (SSet.uliftFunctor.{v}.obj P) _⦋0⦌),
      φ.hom ≫ altSlice.forget _ = SSet.uliftFunctor.{v}.map (altSlice.forget _) := by
  let e := Ulift.simplexIso.{v, u} ⦋0⦌
  let p := SSet.uliftFunctor.{v}.map (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P)
  let p' : (Δ[0] : SSet.{max u v}) ⟶ SSet.uliftFunctor.{v}.obj P := SSet.const (ULift.up a)
  have hp : e.inv ≫ p = p' := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have hp' : e.hom ≫ p' = p := by rw [← hp, e.hom_inv_id_assoc]
  let ψ : altSlice p ≅ altSlice p' :=
    ⟨altSlice.precompOf e.inv hp, altSlice.precompOf e.hom hp', by
      ext n s
      refine Subtype.ext (Prod.ext ?_ rfl)
      change ((e.hom ▷ _) ▷ Δ[1]) ≫ ((e.inv ▷ _) ▷ Δ[1]) ≫ s.1.1 = s.1.1
      simp only [← comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight, e.hom_inv_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp], by
      ext n s
      refine Subtype.ext (Prod.ext ?_ rfl)
      change ((e.inv ▷ _) ▷ Δ[1]) ≫ ((e.hom ▷ _) ▷ Δ[1]) ≫ s.1.1 = s.1.1
      simp only [← comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight, e.inv_hom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]⟩
  exact ⟨altSlice.uliftIso.{v} _ ≪≫ ψ,
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩

/-- Over the base change of a map the two forms of the restriction along a map of bases are weak
equivalences together. -/
theorem isWeakEquivalence_fst_snd_iff_map {E P Q R : SSet.{u}} (p : E ⟶ P) (t : Q ⟶ P)
    (b : R ⟶ Q) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p t) b) ↔
      HigherCat.IsWeakEquivalence (pullback.map p (b ≫ t) p t (𝟙 _) b (𝟙 _) (by simp)
        (by simp)) := by
  let e := pullbackLeftPullbackSndIso p t b
  have hfac : e.hom ≫ pullback.map p (b ≫ t) p t (𝟙 _) b (𝟙 _) (by simp) (by simp) =
      pullback.fst (pullback.snd p t) b := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, pullbackLeftPullbackSndIso_hom_fst]
    · rw [Category.assoc, pullback.lift_snd, pullbackLeftPullbackSndIso_hom_snd_assoc,
        pullback.condition]
  have he := HigherCat.isWeakEquivalence_of_isIso e.hom
  rw [← hfac]
  exact ⟨fun h ↦ he.of_comp_left h, fun h ↦ he.comp h⟩

/-- Over an object `c` the restriction of the arrows from `j c` along a map of bases is the base
change along it of any base change of the objects under `j c`. -/
theorem isWeakEquivalence_vertexFibreMap_reindex_iff {C P A T T' : SSet.{u}} (j : C ⟶ P)
    (t : T ⟶ P) (b : T' ⟶ T) (c : C _⦋0⦌) {aA : A ⟶ altSliceUnder (j.app _ c)} {q : A ⟶ T}
    (hA : IsPullback aA q (altSlice.forget _) t) :
    Canon.IsWeakEquivalence (vertexFibreMap (arrowsInto.reindex (j := j) (t := t) b rfl)
        (arrowsInto.reindex_src _ _) (SSet.const c)) ↔
      HigherCat.IsWeakEquivalence (pullback.fst q b) := by
  obtain ⟨g, -, hg⟩ := exists_isPullback_vertexFibre_src (j := j) t c
  let ε := hA.isoIsPullback _ _ hg
  have hε : ε.hom ≫ arrowsInto.fibreTgt j t (SSet.const c) = q :=
    hA.isoIsPullback_hom_snd _ _ hg
  have sq : IsPullback (pullback.fst q b ≫ ε.hom) (pullback.snd q b)
      (arrowsInto.fibreTgt j t (SSet.const c)) b :=
    (IsPullback.of_hasPullback q b).of_iso (Iso.refl _) ε (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [hε]) (by simp)
  let i := (arrowsInto.isPullback_vertexFibreMap j t b c).isoIsPullback _ _ sq
  rw [HigherCat.Bridge.isWeakEquivalence_iff,
    show vertexFibreMap (arrowsInto.reindex (j := j) (t := t) b rfl) (arrowsInto.reindex_src _ _)
        (SSet.const c) = i.hom ≫ pullback.fst q b ≫ ε.hom from
      ((arrowsInto.isPullback_vertexFibreMap j t b c).isoIsPullback_hom_fst _ _ sq).symm]
  have hi := HigherCat.isWeakEquivalence_of_isIso i.hom
  have he := HigherCat.isWeakEquivalence_of_isIso ε.hom
  exact ⟨fun h ↦ he.of_comp_right (hi.of_comp_left h), fun h ↦ hi.comp (h.comp he)⟩

variable {C P : SSet.{w + 1}} [SSet.Quasicategory P]

/-- If the maps out of `j c` are corepresented by a functor to spaces that keeps a small colimit
cocone, the arrows from the lift of `j c` into the lifted diagram are weakly equivalent to those
into the cone. -/
theorem isWeakEquivalence_vertexFibreMap_ulift_of_isUniversalArrow (j : C ⟶ P) (c : C _⦋0⦌)
    {G : P ⟶ kanComplexNerve.{w}} {η : SSet.Edge kanComplexNerve.point (G.app _ (j.app _ c))}
    (hη : IsUniversalArrow G η) {K : SSet.{max (w + 1) v}} (hK : ∀ n, Small.{w} (K.obj n))
    (hG : ∀ L : SSet.{w + 1}, (∀ n, Small.{w} (L.obj n)) → PreservesColimitsOfShape L G)
    {k : K ⊗ Δ[1] ⟶ SSet.uliftFunctor.{v, w + 1}.obj P}
    {x : (SSet.uliftFunctor.{v, w + 1}.obj P) _⦋0⦌} (hk : IsColimitCocone k x) :
    Canon.IsWeakEquivalence (vertexFibreMap
      (arrowsInto.reindex (j := SSet.uliftFunctor.{v, w + 1}.map j)
        (t := cone.desc k x hk.choose) (cone.base K) rfl)
      (arrowsInto.reindex_src _ _) (SSet.const (ULift.up c))) := by
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨x⟩ := x
  obtain ⟨K₀, hK₀, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w, v, w + 1} K
  obtain ⟨k₀, hk₀⟩ := exists_uliftCylinder_eq (e.hom ▷ Δ[1] ≫ k)
  have hcol := (isColimitCocone_iff_of_uliftCylinder_eq e hk₀ x).1 hk
  have hGk := hG K₀ hK₀ k₀ x hcol
  let t := cone.desc k₀ x hcol.choose
  let t' := cone.desc k (ULift.up x) hk.choose
  let a := j.app _ c
  let πP := altSlice.forget (SSet.const a : (Δ[0] : SSet.{w + 1}) ⟶ P)
  let πS := altSlice.forget (SSet.const kanComplexNerve.point.{w} :
    (Δ[0] : SSet.{w + 1}) ⟶ kanComplexNerve.{w})
  -- the totals in spaces
  have key : ∀ (r : cone K₀ ⟶ kanComplexNerve.{w}),
      r = cone.desc (k₀ ≫ G) _ hGk.choose →
        HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd πS r) (cone.base K₀)) := by
    rintro r rfl
    exact (isWeakEquivalence_fst_snd_iff_map πS _ (cone.base K₀)).2
      (isWeakEquivalence_pullback_map_base_of_isColimitCocone hK₀ (k₀ ≫ G) _ hGk)
  have hS' := key (t ≫ G) (cone.desc_comp hcol.choose G hGk.choose)
  -- the arrows out of the object
  have hP : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd πP t) (cone.base K₀)) :=
    hη.isWeakEquivalence_totals (IsPullback.of_hasPullback πP t)
      (IsPullback.of_hasPullback πS (t ≫ G)) hS'
  -- their lift
  have hP' := (isWeakEquivalence_fst_snd_iff_map _ t' (cone.base K)).2
    ((isWeakEquivalence_pullback_map_base_ulift_iff e πP hcol.choose hk.choose hk₀).2
      ((isWeakEquivalence_fst_snd_iff_map πP t (cone.base K₀)).1 hP))
  obtain ⟨φ, hφ⟩ := exists_altSliceUnder_ulift_iso.{v} a
  have hA : IsPullback (pullback.fst (SSet.uliftFunctor.{v, w + 1}.map πP) t' ≫ φ.hom)
      (pullback.snd (SSet.uliftFunctor.{v, w + 1}.map πP) t') (altSlice.forget _) t' :=
    (IsPullback.of_hasPullback _ t').of_iso (Iso.refl _) φ (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [hφ, πP]) (by simp)
  exact (isWeakEquivalence_vertexFibreMap_reindex_iff (SSet.uliftFunctor.{v, w + 1}.map j) t'
    (cone.base K) (ULift.up c) hA).2 hP'

end InfinityCat

namespace InfinityFoundations

open InfinityCat

/-- Over every object, the arrows from a lifted Yoneda embedding into a small colimit diagram of
lifted presheaves are weakly equivalent to those into the cone. -/
theorem isWeakEquivalence_vertexFibreMap_of_isYonedaEmbedding {C : SSet.{w + 1}}
    [SSet.Quasicategory C] [∀ n, Small.{w} (C.obj n)] {j : C ⟶ SSet.presheaves.{w} C}
    (hj : IsYonedaEmbedding j) {K : SSet.{max (w + 1) v}} (hK : ∀ n, Small.{w} (K.obj n))
    {k : K ⊗ Δ[1] ⟶ SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C)}
    {x : (SSet.uliftFunctor.{v, w + 1}.obj (SSet.presheaves.{w} C)) _⦋0⦌}
    (hk : InfinityCat.IsColimitCocone k x)
    (s : (Δ[0] : SSet.{max (w + 1) v}) ⟶ SSet.uliftFunctor.{v, w + 1}.obj C) :
    Canon.IsWeakEquivalence (vertexFibreMap
      (arrowsInto.reindex (j := SSet.uliftFunctor.{v, w + 1}.map j)
        (t := cone.desc k x hk.choose) (cone.base K) rfl)
      (arrowsInto.reindex_src _ _) s) := by
  have : kanComplexNerve.{w}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have : SSet.Quasicategory C.op := JoyalHorn.quasicategory_op
  obtain ⟨⟨c⟩, rfl⟩ : ∃ c, s = SSet.const c :=
    ⟨SSet.yonedaEquiv s, by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  obtain ⟨y, rfl⟩ : ∃ y : C.op _⦋0⦌, opObjEquiv y = c := ⟨_, opObjEquiv.apply_symm_apply c⟩
  obtain ⟨v, hm, -, η, -, hη⟩ := exists_corepresented hj hasColimitsAlong_vertex
    (fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ) y
  exact isWeakEquivalence_vertexFibreMap_ulift_of_isUniversalArrow j _ hη hK
    (fun L hL ↦ preservesColimitsOfShape_evalAt_presheaves hL y) hk

end InfinityFoundations

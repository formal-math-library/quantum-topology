import Canon.AlgebraicTopology.Spectrum.Tested
import Canon.Lemmas.ComplementaryLemmas.FunctionSpectrum.Tested
import Canon.Lemmas.ComplementaryLemmas.LinearSmash.OfAction
import Canon.Lemmas.FoundationalLemmas.LinearIsometries.Existence

/-!
# The linear isometries monad on tested spectra

If a spectrum `X` is tested by compact Hausdorff spaces, then so is `𝕃X = ℒ(1) ⋉ X`.

## Main results

* `ComplementaryLemmas.LinearSmash.isTested_free`: `𝕃X` is tested if `X` is.
-/

universe u

open CategoryTheory OnePoint Topology CoordinateFree
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas.LinearSmash

open FoundationalLemmas.ThomBundle FoundationalLemmas.ThomSection FunctionSpectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

section Sections

variable {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  (ξ : C(K, LinearIsometrySpace U U)) (Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U))
  {X : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
  (f : ∀ k, X ⟶ Y.obj.pullback (ξ k).toLinearIsometry)

variable (hf : ∀ V (P : Type u) [TopologicalSpace P] [CompactSpace P] [T2Space P]
  (z : C(P, X.space V)), Continuous fun q : OnePoint (Bundle ξ V (imageSpan ξ V)) × P =>
    thomValue (map_le_imageSpan ξ V) (fun k => (f k).map V (z q.2)) q.1)

/-- The section of the family at a point. -/
def sectionLevel (V : (IndexingSet.univ : IndexingSet U)) (x : X.space V) :
    FoundationalLemmas.ThomSection.Level ξ Y V :=
  ⟨⟨thomValue (map_le_imageSpan ξ V) fun k => (f k).map V x,
    (hf V PUnit (.const _ x)).comp (Continuous.prodMk_left PUnit.unit)⟩, rfl⟩

theorem evalLevel_sectionLevel (V : (IndexingSet.univ : IndexingSet U)) (x : X.space V) (k : K) :
    evalLevel ξ Y V k (sectionLevel ξ Y f hf V x) = (f k).map V x := by
  refine (Y.property _ _ (map_le_imageSpan ξ V k)).injective
    (Subtype.ext (ContinuousMap.ext fun w => ?_))
  refine (structureMap_evalLevel ξ Y V k _ w).trans ?_
  induction w using OnePoint.rec with
  | infty => exact (Y.obj.structureMap_infty _ _ _ _).symm
  | coe w => rfl

/-- A family of maps on a tested prespectrum that is continuous along compact Hausdorff spaces is a
map to the sections. -/
def toSections (hX : ComplementaryLemmas.IsTested X) : X ⟶ (sections ξ Y).obj :=
  have hb (V) : sectionLevel ξ Y f hf V (X.base V) = (sections ξ Y).obj.base V :=
    FoundationalLemmas.ThomSection.level_ext ξ Y fun k =>
      (evalLevel_sectionLevel ξ Y f hf V _ k).trans
        (((f k).map_base V).trans ((eval ξ Y k).map_base V).symm)
  have hs (V W h x a) : sectionLevel ξ Y f hf W (X.structureMap V W h (x, a)) =
      (sections ξ Y).obj.structureMap V W h (sectionLevel ξ Y f hf V x, a) :=
    FoundationalLemmas.ThomSection.level_ext ξ Y fun k => by
      refine (evalLevel_sectionLevel ξ Y f hf W _ k).trans ?_
      refine ((f k).map_structureMap V W h (x, a)).trans ?_
      refine Eq.trans ?_ ((eval ξ Y k).map_structureMap V W h _).symm
      exact congrArg (fun y => (Y.obj.pullback (ξ k).toLinearIsometry).structureMap V W h (y, a))
        (evalLevel_sectionLevel ξ Y f hf V x k).symm
  have hc (V P) [TopologicalSpace P] [CompactSpace P] [T2Space P] (z : C(P, X.space V)) :
      Continuous fun p => sectionLevel ξ Y f hf V (z p) :=
    (ContinuousMap.continuous_of_continuous_uncurry (fun p => (sectionLevel ξ Y f hf V (z p)).1)
      ((hf V P z).comp continuous_swap)).subtype_mk _
  { map := fun V =>
      ⟨sectionLevel ξ Y f hf V, hX (sections ξ Y) (sectionLevel ξ Y f hf) hb hs hc V⟩
    map_base := hb
    map_structureMap := fun V W h p => hs V W h p.1 p.2 }

end Sections

variable {X : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
  {Y : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
  (g : TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) X Y.obj)

/-- The members of a twisted map, as maps to the tested spectrum. -/
def toTestedHom (hX : ComplementaryLemmas.IsTested X) (t : LinearIsometrySpace U U) :
    X ⟶ (tested Y).obj.pullback t.toLinearIsometry where
  map V := ⟨fun x => ⟨(g.hom t).map V x⟩,
    hX ((Spectrum.pullback t.toLinearIsometry).obj (tested Y)) (fun V x => ⟨(g.hom t).map V x⟩)
      (fun V => TestedLevel.ext ((g.hom t).map_base V))
      (fun V W h x a => TestedLevel.ext ((g.hom t).map_structureMap V W h (x, a)))
      (fun V _ _ _ _ z =>
        continuous_testedLevel (((g.hom t).map V).continuous.comp z.continuous)) V⟩
  map_base V := TestedLevel.ext ((g.hom t).map_base V)
  map_structureMap V W h p := TestedLevel.ext ((g.hom t).map_structureMap V W h p)

attribute [local instance] FoundationalLemmas.LinearIsometries.t2Space_linearIsometrySpace

/-- A twisted map of a tested prespectrum to a spectrum is one to the tested spectrum. -/
def toTested (hX : ComplementaryLemmas.IsTested X) :
    TwistedHom (ContinuousMap.id (LinearIsometrySpace U U)) X (tested Y).obj where
  hom := toTestedHom g hX
  continuous_thom K hK V W hW := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    let ξ := FoundationalLemmas.LinearIsometries.setInclusion K
    have hf (V) (P : Type u) [TopologicalSpace P] [CompactSpace P] [T2Space P]
        (z : C(P, X.space V)) : Continuous fun q : OnePoint (Bundle ξ V (imageSpan ξ V)) × P =>
          thomValue (X := tested Y) (map_le_imageSpan ξ V)
            (fun k : K => (toTestedHom g hX k.1).map V (z q.2)) q.1 := by
      refine continuous_testedLevel ((continuous_congr fun q => ?_).1
        ((g.continuous_thom K hK V (imageSpan ξ V) fun k hk => map_le_imageSpan ξ V ⟨k, hk⟩).comp
          (((FoundationalLemmas.LinearIsometries.bundleHomeomorph K V
            (imageSpan ξ V)).onePointCongr.continuous.comp continuous_fst).prodMk
              (z.continuous.comp continuous_snd))))
      obtain ⟨q, p⟩ := q
      induction q using OnePoint.rec <;> rfl
    refine (continuous_congr fun q => ?_).1 ((continuous_thom_of_hom ξ (tested Y)
      (toSections ξ (tested Y) (fun k : K => toTestedHom g hX k.1) hf hX) V W
        fun k => hW k k.2).comp (((FoundationalLemmas.LinearIsometries.bundleHomeomorph K V
          W).symm.onePointCongr.continuous.comp continuous_fst).prodMk continuous_snd))
    obtain ⟨q, x⟩ := q
    induction q using OnePoint.rec with
    | infty => rfl
    | coe q =>
      exact congrArg (fun y => (tested Y).obj.structureMap _ W (hW _ q.2.1)
        (y, OnePoint.some ⟨q.1.2, q.1.2.2, q.2.2⟩))
          (evalLevel_sectionLevel ξ (tested Y) _ hf V x ⟨q.1.1, q.2.1⟩)

/-- A retract of a tested prespectrum is tested. -/
theorem isTested_of_retract {X Y : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)}
    (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X) (hY : ComplementaryLemmas.IsTested Y) :
    ComplementaryLemmas.IsTested X := by
  intro Z φ hb hs hc V
  have hr (V) (x : X.space V) : r.map V (s.map V x) = x :=
    congrArg (fun f : X ⟶ X => f.map V x) h
  refine ((hY Z (fun V y => φ V (r.map V y)) (fun V => ?_) (fun V W h y a => ?_)
    (fun V P _ _ _ z => hc V P ((r.map V).comp z)) V).comp (s.map V).continuous).congr fun x =>
      congrArg (φ V) (hr V x)
  · exact (congrArg (φ V) (r.map_base V)).trans (hb V)
  · exact (congrArg (φ W) (r.map_structureMap V W h (y, a))).trans (hs V W h _ a)

/-- The linear isometries monad preserves tested spectra. -/
theorem isTested_free (𝕃 : LinearIsometriesMonad.{u, u} U)
    {X : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)} (hX : ComplementaryLemmas.IsTested X.obj) :
    ComplementaryLemmas.IsTested (𝕃.toMonad.obj X).obj := by
  obtain ⟨s, hs, -⟩ := 𝕃.universal X (tested (𝕃.toMonad.obj X)) (toTested (𝕃.ι X) hX)
  let r : tested (𝕃.toMonad.obj X) ⟶ 𝕃.toMonad.obj X := ObjectProperty.homMk (fromTested _)
  have h : s ≫ r = 𝟙 _ := (𝕃.universal X _ (𝕃.ι X)).unique
    (fun t V => ContinuousMap.ext fun x => congrArg TestedLevel.val
      (congrArg (fun f : C(_, _) => f x) (hs t V))) fun t V => rfl
  exact isTested_of_retract s.hom r.hom (congrArg (fun f => f.hom) h) (isTested_tested _)

end ComplementaryLemmas.LinearSmash

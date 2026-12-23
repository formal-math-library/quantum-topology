/-
Counts and modules along a stabilisation in the region of the basepoint.
-/
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Index
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Restriction

/-!
# Counts along a stabilisation

For structures that agree off the region of the basepoint, adding the constant strip at the new
crossing is a bijection of the curves, with the same index and the same chords.  So the counts are
equal and the type A modules are literally the same.

## Main definitions

* `BorderedFloer.BaseStabilisation.extendImage`: the image of the extended curve.
* `BorderedFloer.BaseStabilisation.pushDomain`: the domain on the stabilised surface.

## Main results

* `BorderedFloer.BaseStabilisation.curveCount_eq`: the counts are equal.
* `BorderedFloer.BaseStabilisation.isTypeAModule`: so are the type A modules.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.BaseStabilisation

open AnalyticBorderedDiagram TrivialStrip

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  (e : BaseStabilisation H H')

open Classical in
/-- A function on the old surface read on the stabilised one, zero on the new circles. -/
def pushDomain (n : H.Surface → ℤ) (b : H'.Surface) : ℤ :=
  if b ∈ e.map.target then n (e.map.symm b) else 0

/-- At a value of the identification it has the value of the given function. -/
theorem pushDomain_map (n : H.Surface → ℤ) {a : H.Surface} (ha : a ∈ e.map.source) :
    e.pushDomain n (e.map a) = n a := by
  rw [pushDomain, if_pos (e.map.map_source ha), e.map.left_inv ha]

/-- The domain of a map that avoids the region of the basepoint vanishes there. -/
theorem domain_baseRegion {H : AnalyticBorderedDiagram Z} {X : Type} {u : X → H.Surface}
    {n : H.Surface → ℤ} (hn : H.IsDomain u n) (hu : ∀ q, u q ∉ H.baseRegion) {a : H.Surface}
    (ha : a ∈ H.baseRegion) : n a = 0 := by
  obtain ⟨hc, B, hB, hn⟩ := hn
  have hoff : a ∉ H.alphaSet ∪ H.betaSet := fun h => notMem_baseRegion H h ha
  obtain ⟨b, hb, hbB⟩ := DomainCorners.exists_mem_component hoff hB
  rw [← hc a hoff b hb, hn b fun h => h.elim (connectedComponentIn_subset _ _ hb) hbB]
  have he : u ⁻¹' {b} = ∅ := eq_empty_of_forall_notMem fun q hq =>
    hu q ((mem_singleton_iff.1 hq).symm ▸ component_subset_baseRegion H ha hb)
  simp [he]

/-- Reading back a domain that vanishes at the point of the sum gives it back. -/
theorem pullDomain_pushDomain {n : H.Surface → ℤ} (h0 : n e.point = 0) :
    e.pullDomain (e.pushDomain n) = n := by
  funext a
  by_cases ha : a ∈ e.map.source
  · rw [e.pullDomain_apply _ ha, e.pushDomain_map n ha]
  · rw [pullDomain, if_neg ha]
    rw [e.source_eq, notMem_compl_iff, mem_singleton_iff] at ha
    rw [ha, h0]

section Domains

variable {X : Type} {u : X → H.Surface} {n : H.Surface → ℤ}
  (hn : H.IsDomain u n) (hu : ∀ q, u q ∉ H.baseRegion)
include hn hu

/-- **Domains are extended.** -/
theorem isDomain_sum : H'.IsDomain (e.sumMap u) (e.pushDomain n) := by
  obtain ⟨hc, B, hB, hcount⟩ := hn
  refine ⟨fun b hb c hc' => ?_, e.map '' B, hB.image _, fun b hb => ?_⟩
  · obtain ⟨a, ⟨ha, has⟩, rfl⟩ := e.compl_curves_eq.subset hb
    rw [e.component_eq ha has] at hc'
    obtain ⟨d, ⟨hd, hds⟩, rfl⟩ := hc'
    rw [e.pushDomain_map n has, e.pushDomain_map n hds]
    exact hc a ha d hd
  · obtain ⟨a, ⟨ha, has⟩, rfl⟩ := e.compl_curves_eq.subset fun h => hb (Or.inl h)
    rw [e.pushDomain_map n has,
      hcount a (fun h => h.elim ha fun h' => hb (Or.inr (mem_image_of_mem _ h')))]
    have hpre : e.sumMap u ⁻¹' {e.map a} = Sum.inl '' (u ⁻¹' {a}) := by
      ext (q | z)
      · refine ⟨fun h => ⟨q, e.map.injOn (e.mem_source (hu q)) has h, rfl⟩, ?_⟩
        rintro ⟨r, hr, hrq⟩
        rw [← Sum.inl_injective hrq]
        exact congrArg e.map hr
      · refine ⟨fun h => absurd (h : e.crossing = e.map a).symm (e.map_ne_crossing has), ?_⟩
        rintro ⟨r, -, hr⟩
        exact absurd hr (by simp)
    rw [hpre, ncard_image_of_injective _ Sum.inl_injective]

/-- The index of the extended domain. -/
theorem embeddedIndex_pushDomain (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H'.embeddedIndex (e.generatorEquiv x) (e.generatorEquiv y) (e.pushDomain n) ρs =
      H.embeddedIndex x y n ρs := by
  have hz : ∀ b ∈ H'.baseRegion, e.pushDomain n b = 0 := by
    intro b hb
    rw [e.baseRegion_eq] at hb
    obtain ⟨a, ⟨ha, has⟩, rfl⟩ := hb
    rw [e.pushDomain_map n has, domain_baseRegion hn hu ha]
  rw [e.embeddedIndex_eq (e.isDomain_sum hn hu).1 hz,
    e.pullDomain_pushDomain (domain_baseRegion hn hu e.point_mem)]

end Domains

/-- **Domains are restricted.** -/
theorem isDomain_restrict {X : Type} {u : X → H'.Surface} {n : H'.Surface → ℤ}
    (hn : H'.IsDomain u n) (hu : ∀ q, u q ∉ H'.baseRegion) {U : Set X}
    (hU : ∀ q, q ∈ U ↔ u q ∈ e.map '' H.baseRegionᶜ) :
    H.IsDomain (fun q : U => e.map.symm (u q)) (e.pullDomain n) := by
  have hz : ∀ b ∈ H'.baseRegion, n b = 0 := fun b hb => domain_baseRegion hn hu hb
  obtain ⟨hc, B, hB, hcount⟩ := hn
  refine ⟨e.pullDomain_const hc hz, e.map.symm '' B ∪ {e.point},
    (hB.image _).union (countable_singleton _), fun a ha => ?_⟩
  have has : a ∈ e.map.source := by
    rw [e.source_eq]
    exact fun h => ha (Or.inr (Or.inr h))
  have hoff : e.map a ∉ H'.alphaSet ∪ H'.betaSet := fun h => ha
    (Or.inl (h.imp (e.map_mem_alphaSet_iff has).1 (e.map_mem_betaSet_iff has).1))
  have hB' : e.map a ∉ B := fun h =>
    ha (Or.inr (Or.inl ⟨_, h, e.map.left_inv has⟩))
  rw [e.pullDomain_apply n has, hcount _ fun h => h.elim hoff hB']
  have himg : Subtype.val '' ((fun q : U => e.map.symm (u q)) ⁻¹' {a}) = u ⁻¹' {e.map a} := by
    ext q
    constructor
    · rintro ⟨⟨r, hr⟩, hra, rfl⟩
      obtain ⟨c, hc', hce⟩ := (hU r).1 hr
      have : e.map.symm (u r) = a := hra
      rw [← hce, e.map.left_inv (e.mem_source hc')] at this
      exact (hce.symm.trans (congrArg e.map this) : u r = e.map a)
    · intro hq
      have hq' : u q = e.map a := hq
      refine ⟨⟨q, (hU q).2 ?_⟩, ?_, rfl⟩
      · refine (e.notMem_baseRegion_iff.1 (hu q)).resolve_right fun hn' => ?_
        exact e.map_notMem_newCurves has (hq' ▸ hn')
      · show e.map.symm (u q) = a
        rw [hq', e.map.left_inv has]
  rw [← himg, ncard_image_of_injective _ Subtype.val_injective]

/-- The subset of the product with the new surface that a curve image becomes. -/
def extendImage (C : Set (H.Surface × ℂ)) : Set (H'.Surface × ℂ) :=
  (fun w : H.Surface × ℂ => (e.map w.1, w.2)) '' C ∪
    {e.crossing} ×ˢ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1}

/-- The subset can be read back. -/
theorem preimage_extendImage {C : Set (H.Surface × ℂ)} (hC : ∀ w ∈ C, w.1 ∈ e.map.source) :
    {w : H.Surface × ℂ | w.1 ∈ e.map.source ∧ (e.map w.1, w.2) ∈ e.extendImage C} = C := by
  ext ⟨a, z⟩
  refine ⟨?_, fun h => ⟨hC _ h, Or.inl ⟨_, h, rfl⟩⟩⟩
  rintro ⟨ha, ⟨⟨b, z'⟩, hb, he⟩ | ⟨h, -⟩⟩
  · simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    obtain rfl : b = a := e.map.injOn (hC _ hb) ha h1
    exact hb
  · exact absurd (mem_singleton_iff.1 h) (e.map_ne_crossing ha)

/-- Translating commutes with extending. -/
theorem image_translate_extendImage (C : Set (H.Surface × ℂ)) (r : ℝ) :
    (fun w : H'.Surface × ℂ => (w.1, w.2 + r * Complex.I)) '' e.extendImage C =
      e.extendImage ((fun w : H.Surface × ℂ => (w.1, w.2 + r * Complex.I)) '' C) := by
  rw [extendImage, extendImage, image_union, image_image, image_image]
  congr 1
  ext ⟨a, z⟩
  constructor
  · rintro ⟨⟨b, z'⟩, ⟨hb, hz'⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    exact ⟨hb, by simpa using hz'⟩
  · rintro ⟨ha, hz⟩
    exact ⟨(a, z - r * Complex.I), ⟨ha, by simpa using hz⟩, by simp⟩

/-- So the orbits correspond. -/
theorem translates_extendImage (C : Set (H.Surface × ℂ)) :
    H'.translates (e.extendImage C) = e.extendImage '' H.translates C := by
  simp only [translates, ← range_comp, Function.comp_def, e.image_translate_extendImage]

variable {J : H.StructureFamily} {J' : H'.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- The points of a curve image lie over the domain of the identification. -/
theorem mem_source_of_mem_translates {n : H.Surface → ℤ} {C : Set (H.Surface × ℂ)}
    (hC : C ∈ H.curves J x y n ρs) {D : Set (H.Surface × ℂ)} (hD : D ∈ H.translates C)
    {w : H.Surface × ℂ} (hw : w ∈ D) : w.1 ∈ e.map.source := by
  obtain ⟨X, tX, cX, Pm, Pp, E, u, v, hc, -, rfl⟩ := hC
  obtain ⟨r, rfl⟩ := hD
  obtain ⟨_, ⟨q, -, rfl⟩, rfl⟩ := hw
  exact e.mem_source (hc.avoids q)

/-- **Curves are extended.** -/
theorem extendImage_mem_curves (hJJ : StructuresAgreeOn e.map H.baseRegionᶜ J J')
    {n : H.Surface → ℤ} {C : Set (H.Surface × ℂ)} (hC : C ∈ H.curves J x y n ρs) :
    e.extendImage C ∈
      H'.curves J' (e.generatorEquiv x) (e.generatorEquiv y) (e.pushDomain n) ρs ∧
      H'.embeddedIndex (e.generatorEquiv x) (e.generatorEquiv y) (e.pushDomain n) ρs =
        H.embeddedIndex x y n ρs := by
  obtain ⟨X, tX, cX, Pm, Pp, E, u, v, hc, hn, rfl⟩ := hC
  exact ⟨⟨X ⊕ Canon.Models.CayleyDisc.Surface, inferInstance, inferInstance, _, _, _, e.sumMap u,
    sumStrip v, e.isCurve_sum hJJ hc, e.isDomain_sum hn hc.avoids,
    (e.image_sum u v Pm Pp E).symm⟩, e.embeddedIndex_pushDomain hn hc.avoids x y ρs⟩

/-- **Every curve of the stabilised diagram is an extended one.** -/
theorem exists_eq_extendImage (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J')
    (hpos : DomainCount.IsPositive J') (hJJ : StructuresAgreeOn e.map H.baseRegionᶜ J J')
    {n : H'.Surface → ℤ} {C' : Set (H'.Surface × ℂ)}
    (hC : C' ∈ H'.curves J' (e.generatorEquiv x) (e.generatorEquiv y) n ρs) :
    ∃ C ∈ H.curves J x y (e.pullDomain n) ρs, C' = e.extendImage C ∧
      H.embeddedIndex x y (e.pullDomain n) ρs =
        H'.embeddedIndex (e.generatorEquiv x) (e.generatorEquiv y) n ρs := by
  obtain ⟨X, tX, cX, Pm, Pp, E, u, v, hc, hn, rfl⟩ := hC
  refine ⟨_, ⟨e.oldOpens hc, inferInstance, inferInstance, _, _, _, _, _,
    e.isCurve_restrict hc hJ hpos hJJ,
    e.isDomain_restrict hn hc.avoids (U := e.overOld u) fun q => Iff.rfl, rfl⟩,
    e.image_restrict hc hJ hpos, ?_⟩
  exact (e.embeddedIndex_eq hn.1 (fun b hb => domain_baseRegion hn hc.avoids hb) x y ρs).symm

/-- The counts of images are equal. -/
theorem imageCount_eq (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J') (hpos : DomainCount.IsPositive J')
    (hJJ : StructuresAgreeOn e.map H.baseRegionᶜ J J') (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H'.imageCount J' (e.generatorEquiv x) (e.generatorEquiv y) ρs = H.imageCount J x y ρs := by
  set S := {O : Set (Set (H.Surface × ℂ)) | ∃ n, H.embeddedIndex x y n ρs = 1 ∧
    O ∈ H.imageModuliSpace J x y n ρs}
  have hinj : InjOn (image e.extendImage) S := by
    have key : ∀ O ∈ S, (fun D => {w : H.Surface × ℂ |
        w.1 ∈ e.map.source ∧ (e.map w.1, w.2) ∈ D}) '' (e.extendImage '' O) = O := by
      rintro O ⟨n, -, C, hC, rfl⟩
      rw [image_image]
      exact (image_congr fun D hD => e.preimage_extendImage fun w hw =>
        e.mem_source_of_mem_translates hC hD hw).trans (image_id' _)
    exact fun O hO O' hO' h => (key O hO).symm.trans ((congrArg _ h).trans (key O' hO'))
  unfold imageCount
  refine congrArg Nat.cast ?_
  rw [← hinj.ncard_image]
  refine congrArg Set.ncard (Set.ext fun O => ⟨?_, ?_⟩)
  · rintro ⟨n, hn, C', hC', rfl⟩
    obtain ⟨C, hC, rfl, hi⟩ := e.exists_eq_extendImage hJ hpos hJJ hC'
    exact ⟨_, ⟨_, hi.trans hn, C, hC, rfl⟩, (e.translates_extendImage C).symm⟩
  · rintro ⟨_, ⟨n, hn, C, hC, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := e.extendImage_mem_curves hJJ hC
    exact ⟨_, h2.trans hn, _, h1, e.translates_extendImage C⟩

/-- **The counts are equal.** -/
theorem curveCount_eq (hJ : J ∈ H.admissibleStructures) (hJ' : J' ∈ H'.admissibleStructures)
    (hJJ : StructuresAgreeOn e.map H.baseRegionᶜ J J') (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    H'.curveCount J' (e.generatorEquiv x) (e.generatorEquiv y) ρs = H.curveCount J x y ρs := by
  rw [curveCount_eq_imageCount hJ, curveCount_eq_imageCount hJ']
  obtain ⟨V, -, hJa, hsplit⟩ := hJ'
  exact e.imageCount_eq hJa (fun t ht => (hsplit t ht).1) hJJ x y ρs

open Classical in
/-- The operations are equal. -/
theorem typeAOperation_eq (hJ : J ∈ H.admissibleStructures) (hJ' : J' ∈ H'.admissibleStructures)
    (hJJ : StructuresAgreeOn e.map H.baseRegionᶜ J J')
    (x y : H.Generator) (as : List (MatchedAlgebra Z)) :
    H'.typeAOperation J' (e.generatorEquiv x) as (e.generatorEquiv y) =
      H.typeAOperation J x as y := by
  rw [typeAOperation, typeAOperation]
  simp only [e.curveCount_eq hJ hJ' hJJ, e.occupied_generatorEquiv,
    e.generatorEquiv.apply_eq_iff_eq]

/-- **The type A modules are the same.** -/
theorem isTypeAModule (hJ' : J' ∈ H'.admissibleStructures)
    (hJJ : StructuresAgreeOn e.map H.baseRegionᶜ J J') {M : AInfinityModule (borderedDGA Z)}
    (hM : H.IsTypeAModule J M) : H'.IsTypeAModule J' M := by
  obtain ⟨hJ, g, hg, ho⟩ := hM
  exact ⟨hJ', g.trans e.generatorEquiv,
    fun a => (hg a).trans (e.occupied_generatorEquiv _).symm,
    fun as a b => (ho as a b).trans (e.typeAOperation_eq hJ hJ' hJJ _ _ as).symm⟩

end BorderedFloer.BaseStabilisation

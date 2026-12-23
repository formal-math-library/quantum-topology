/-
The planes over a flat plane in a finite covering.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.CoverBound
import Canon.Lemmas.CassonGordon.SliceCover.PlaneHomology
import Canon.Lemmas.Duality.KroneckerDual
import Canon.Lemmas.TopManifold.FlatComplementEnd
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The planes over a flat plane in a finite covering

A closed flat plane in the base of a regular covering with finite group lifts to disjoint closed
flat planes, one for each element of the group, and putting back one rectangle of each changes
no homology.  Over `ℚ` it then changes no cohomology either.

## Main results

* `CassonGordon.exists_planeLifts`.
* `CassonGordon.bijective_incl_preimage_planeAdjoin`.
* `CassonGordon.bijective_cohomology_of_bijective_homology`.
* `CassonGordon.isPathConnected_compl_of_forall_diff`.
-/

open Set Function Topology TopManifold SingularHomology CategoryTheory AlgebraicTopology

noncomputable section

universe v

namespace CassonGordon

/-- A set with connected punctured neighbourhoods at its points does not disconnect. -/
theorem isPathConnected_compl_of_forall_diff {U : Type*} [TopologicalSpace U]
    [PreconnectedSpace U] [LocallyPathConnectedSpace U] {Z : Set U} (hZ : IsClosed Z)
    (hne : Zᶜ.Nonempty)
    (hloc : ∀ z ∈ Z, ∀ W ∈ 𝓝 z, ∃ V ⊆ W, IsOpen V ∧ z ∈ V ∧ IsPathConnected (V \ Z)) :
    IsPathConnected Zᶜ := by
  obtain ⟨a, ha⟩ := hne
  set K := {y | JoinedIn Zᶜ a y}
  have hopen : IsOpen (closure K) := by
    refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
    by_cases hxZ : x ∈ Z
    · obtain ⟨V, -, hV, hxV, hVp⟩ := hloc x hxZ univ Filter.univ_mem
      obtain ⟨k, hkV, hk⟩ := mem_closure_iff.1 hx V hV hxV
      have hsub : V \ Z ⊆ K := fun y hy =>
        hk.trans ((hVp.joinedIn k ⟨hkV, hk.target_mem⟩ y hy).mono fun _ h => h.2)
      refine ⟨V, fun y hy => mem_closure_iff.2 fun O hO hyO => ?_, hV, hxV⟩
      by_cases hyZ : y ∈ Z
      · obtain ⟨V', hV', -, -, hV'p⟩ := hloc y hyZ (V ∩ O) ((hV.inter hO).mem_nhds ⟨hy, hyO⟩)
        obtain ⟨w, hw⟩ := hV'p.nonempty
        exact ⟨w, (hV' hw.1).2, hsub ⟨(hV' hw.1).1, hw.2⟩⟩
      · exact ⟨y, hyO, hsub ⟨hy, hyZ⟩⟩
    · have ho := hZ.isOpen_compl.pathComponentIn x
      obtain ⟨k, hkW, hk⟩ := mem_closure_iff.1 hx _ ho (mem_pathComponentIn_self hxZ)
      exact ⟨_, fun y hy => subset_closure (hk.trans (hkW.symm.trans hy)), ho,
        mem_pathComponentIn_self hxZ⟩
  have huniv := IsClopen.eq_univ ⟨isClosed_closure, hopen⟩
    ⟨a, subset_closure (JoinedIn.refl ha)⟩
  refine ⟨a, ha, fun {y} hy => ?_⟩
  have ho := hZ.isOpen_compl.pathComponentIn y
  obtain ⟨k, hkW, hk⟩ := mem_closure_iff.1 (huniv.symm ▸ mem_univ y : y ∈ closure K) _ ho
    (mem_pathComponentIn_self hy)
  exact hk.trans hkW.symm

/-- Flat charts pull back along a local homeomorphism to a set which near the point is the
preimage. -/
theorem hasFlatChartAt_of_isLocalHomeomorph {U Y : Type} [TopologicalSpace U] [TopologicalSpace Y]
    {q : U → Y} (hq : IsLocalHomeomorph q) {n k : ℕ} {Z : Set Y} {P O : Set U} {u : U}
    (hO : IsOpen O) (hu : u ∈ O) (hP : ∀ y ∈ O, y ∈ P ↔ q y ∈ Z)
    (h : HasFlatChartAt n k Z (q u)) : HasFlatChartAt n k P u := by
  obtain ⟨Φ, hΦu, hΦ⟩ := h
  obtain ⟨e, hue, he⟩ := hq u
  refine ⟨(e.restrOpen O hO).trans Φ, ⟨⟨hue, hu⟩, ?_⟩,
    image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
  · show e u ∈ Φ.source
    rwa [← he]
  · obtain ⟨⟨-, hyO⟩, hyΦ⟩ := hy
    show y ∈ P ↔ Φ (e y) ∈ coordPlane n k
    rw [hP y hyO, show q y = e y from congrFun he y]
    exact mem_iff_of_image_source_inter_eq Φ hΦ hyΦ

section Subtype

variable {R : Type v} [CommRing R] (M : ModuleCat.{0} R) {X : Type} [TopologicalSpace X]

/-- An inclusion bijective on homology inside a subspace is so in the space. -/
theorem bijective_incl_of_subtype {A W : Set X} (h : A ⊆ W) (k : ℕ)
    (b : Function.Bijective (subspaceHomologyIncl M
      (subset_univ (Subtype.val ⁻¹' A : Set ↥W)) k)) :
    Function.Bijective (subspaceHomologyIncl M h k) := by
  let φA := singularHomologyLinearEquivOfHomeomorph M k (preimageValHomeomorph h)
  let φW := singularHomologyLinearEquivOfHomeomorph M k (Homeomorph.Set.univ ↥W)
  have key : ∀ x, subspaceHomologyIncl M h k (φA x) =
      φW (subspaceHomologyIncl M (subset_univ (Subtype.val ⁻¹' A : Set ↥W)) k x) := fun x => by
    show _ = ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map _).hom _)
    simp only [φA, subspaceHomologyIncl_eq]
    show ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map _).hom)
      ((((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map _).hom x) = _
    simp only [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp]
    rfl
  have e : (subspaceHomologyIncl M h k : _ → _) ∘ φA =
      φW ∘ subspaceHomologyIncl M (subset_univ (Subtype.val ⁻¹' A : Set ↥W)) k := funext key
  exact (Function.Bijective.of_comp_iff _ φA.bijective).1 (e ▸ φW.bijective.comp b)

end Subtype

/-- Over `ℚ` a map bijective on homology is bijective on cohomology. -/
theorem bijective_cohomology_of_bijective_homology {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) (k : ℕ)
    (h : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom f)).hom) :
    Function.Bijective (singularCohomologyB.map ℚ ℚ k f) := by
  let φ := LinearEquiv.ofBijective _ h
  have key : ∀ a, singularCohomologyRatEquivDual A k (singularCohomologyB.map ℚ ℚ k f a) =
      φ.dualMap (singularCohomologyRatEquivDual B k a) := fun a => LinearMap.ext fun c => by
    rw [singularCohomologyRatEquivDual_apply, LinearEquiv.dualMap_apply,
      singularCohomologyRatEquivDual_apply, singularCohomologyB.kronecker_map]
    congr 1
    exact (congrArg (fun g => g.hom c) (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).mapIso
      (ULift.moduleEquiv.symm : ℚ ≃ₗ[ℚ] ULift.{0} ℚ).toModuleIso).hom.naturality
        (TopCat.ofHom f))).symm
  have e : (singularCohomologyRatEquivDual A k : _ → _) ∘ singularCohomologyB.map ℚ ℚ k f =
      φ.dualMap ∘ singularCohomologyRatEquivDual B k := funext key
  exact (Function.Bijective.of_comp_iff' (singularCohomologyRatEquivDual A k).bijective _).1
    (e ▸ φ.dualMap.bijective.comp (singularCohomologyRatEquivDual B k).bijective)

variable {Y Uh G : Type} [TopologicalSpace Y] [TopologicalSpace Uh] [T2Space Uh] [Group G]
  [MulAction G Uh] {q : C(Uh, Y)} (hq : IsQuotientCoveringMap q G) {F : ℝ × ℝ → Y}
  (hF : IsClosedEmbedding F)

include hq hF in
/-- **The lifted planes.** -/
theorem exists_planeLifts :
    ∃ Fl : G → ℝ × ℝ → Uh, (∀ g, IsClosedEmbedding (Fl g)) ∧ (∀ g z, q (Fl g z) = F z) ∧
      (Pairwise fun g h => Disjoint (range (Fl g)) (range (Fl h))) ∧
      ∀ W, q ⁻¹' (F '' W) = ⋃ g, Fl g '' W := by
  have hcs := hq.isCancelSMul
  have := hq.toContinuousConstSMul
  obtain ⟨u₀, hu₀⟩ := hq.surjective (F 0)
  obtain ⟨F₀, ⟨-, hF₀⟩, -⟩ :=
    hq.isCoveringMap.existsUnique_continuousMap_lifts ⟨F, hF.continuous⟩ (0 : ℝ × ℝ) u₀ hu₀
  have hqF : ∀ (g : G) z, q (g • F₀ z) = F z := fun g z =>
    (hq.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩).trans (congrFun hF₀ z)
  refine ⟨fun g z => g • F₀ z, fun g => ?_, hqF, fun g h hgh => ?_, fun W => ?_⟩
  · have hc : Continuous fun z => g • F₀ z := F₀.continuous.const_smul g
    refine .of_continuous_injective_isClosedMap hc
      (fun a b e => hF.injective ((hqF g a).symm.trans ((congrArg q e).trans (hqF g b))))
      (isProperMap_of_comp_of_t2 hc q.continuous ?_).isClosedMap
    rw [show q ∘ (fun z => g • F₀ z) = F from funext (hqF g)]
    exact hF.isProperMap
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    obtain rfl := hF.injective ((hqF h b).symm.trans ((congrArg q hb).trans (hqF g a)))
    exact hgh (IsCancelSMul.right_cancel _ _ _ hb).symm
  · ext u
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · rintro ⟨z, hz, hzu⟩
      obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (hzu.symm.trans (congrFun hF₀ z).symm)
      exact ⟨g, z, hz, hg⟩
    · rintro ⟨g, z, hz, rfl⟩
      exact ⟨z, hz, (hqF g z).symm⟩

variable [Finite G] (hflat : ∀ z, HasFlatChartAt 4 2 (range F) (F z)) {Fl : G → ℝ × ℝ → Uh}
  (hFl : ∀ g, IsClosedEmbedding (Fl g)) (hqFl : ∀ g z, q (Fl g z) = F z)
  (hdisj : Pairwise fun g h => Disjoint (range (Fl g)) (range (Fl h)))
  (hpre : ∀ W, q ⁻¹' (F '' W) = ⋃ g, Fl g '' W)

omit [T2Space Uh] in
include hq hflat hFl hqFl hdisj hpre in
/-- The lifted planes are flat, also in any open set containing one. -/
theorem hasFlatChartAt_planeLift {W : Set Uh} (hW : IsOpen W) (g : G) (z : ℝ × ℝ)
    (hz : Fl g z ∈ W) :
    HasFlatChartAt 4 2 (Subtype.val ⁻¹' range (Fl g) : Set ↥W) ⟨Fl g z, hz⟩ := by
  refine hasFlatChartAt_of_isLocalHomeomorph (q := q ∘ Subtype.val)
    (O := Subtype.val ⁻¹' (⋃ h : {h : G // h ≠ g}, range (Fl h))ᶜ)
    (hq.isCoveringMap.isLocalHomeomorph.comp hW.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    ((isClosed_iUnion_of_finite fun h : {h : G // h ≠ g} =>
      (hFl h).isClosed_range).isOpen_compl.preimage continuous_subtype_val) ?_ (fun y hy => ?_)
    (show HasFlatChartAt 4 2 (range F) (q (Fl g z)) from (hqFl g z).symm ▸ hflat z)
  · exact fun h => (mem_iUnion.1 h).elim fun h hh =>
      (hdisj h.2).ne_of_mem hh (mem_range_self z) rfl
  · show y.1 ∈ range (Fl g) ↔ q y.1 ∈ range F
    refine ⟨fun ⟨a, ha⟩ => ⟨a, by rw [← ha, hqFl]⟩, fun h => ?_⟩
    obtain ⟨h', a, -, ha⟩ : ∃ h' a, a ∈ (univ : Set (ℝ × ℝ)) ∧ Fl h' a = y.1 := by
      have h1 : y.1 ∈ q ⁻¹' (F '' univ) := by rwa [image_univ]
      rw [hpre] at h1
      exact mem_iUnion.1 h1
    by_cases hh : h' = g
    · exact ⟨a, hh ▸ ha⟩
    · refine absurd ?_ (show y.1 ∉ ⋃ h : {h : G // h ≠ g}, range (Fl h) from hy)
      exact mem_iUnion.2 ⟨⟨h', hh⟩, a, ha⟩

include hq hF hflat in
/-- **Putting back the lifted planes.**  The preimage of `planeAdjoin F R`, `R` an open
rectangle, has the homology of the covering space. -/
theorem bijective_incl_preimage_planeAdjoin {R : Type v} [CommRing R] (M : ModuleCat.{0} R)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (k : ℕ) :
    Function.Bijective (subspaceHomologyIncl M
      (subset_univ (q ⁻¹' planeAdjoin F (openRect a b c d))) k) := by
  classical
  obtain ⟨Fl, hFl, hqFl, hdisj, hpre⟩ := exists_planeLifts hq hF
  let R₀ := openRect a b c d
  let A : Finset G → Set Uh := fun S => (⋃ h : {h : G // h ∉ S}, Fl h '' R₀ᶜ)ᶜ
  have hAopen : ∀ S, IsOpen (A S) := fun S => (isClosed_iUnion_of_finite
    fun h : {h : G // h ∉ S} => (hFl h).isClosedMap _
      (isOpen_openRect a b c d).isClosed_compl).isOpen_compl
  have hA₀ : q ⁻¹' planeAdjoin F R₀ = A ∅ := by
    rw [planeAdjoin, show (range F)ᶜ ∪ F '' R₀ = (F '' R₀ᶜ)ᶜ by
      rw [hF.injective.compl_image_eq, compl_compl, union_comm], preimage_compl, hpre]
    refine congrArg compl (Subset.antisymm ?_ ?_)
    · exact iUnion_subset fun g => subset_iUnion (fun h : {h : G // h ∉ (∅ : Finset G)} =>
        Fl h '' R₀ᶜ) ⟨g, Finset.notMem_empty g⟩
    · exact iUnion_subset fun h => subset_iUnion (fun g => Fl g '' R₀ᶜ) h.1
  suffices h : ∀ S, ∃ hs : A ∅ ⊆ A S, Function.Bijective (subspaceHomologyIncl M hs k) by
    let _ := Fintype.ofFinite G
    obtain ⟨hs, hb⟩ := h Finset.univ
    have huniv : A Finset.univ = univ := by
      simp [A]
    exact bijective_incl_trans M hA₀.subset (subset_univ _) k (bijective_incl_of_eq M hA₀ k)
      (bijective_incl_trans M hs huniv.subset k hb (bijective_incl_of_eq M huniv k))
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨subset_rfl, bijective_incl_of_eq M rfl k⟩
  | insert g S hg ih =>
    obtain ⟨hs, hb⟩ := ih
    have hmono : A S ⊆ A (insert g S) := compl_subset_compl.2 (iUnion_subset fun h =>
      subset_iUnion (fun h : {h : G // h ∉ S} => Fl h '' R₀ᶜ)
        ⟨h.1, fun hh => h.2 (Finset.mem_insert_of_mem hh)⟩)
    -- the plane of `g` lies in the larger set
    have hmem : ∀ z, Fl g z ∈ A (insert g S) := fun z hz => by
      obtain ⟨h, a, -, ha⟩ := mem_iUnion.1 hz
      exact (hdisj fun e : h.1 = g => h.2 (e.symm ▸ Finset.mem_insert_self g S)).ne_of_mem
        (mem_range_self a) (mem_range_self z) ha
    let f : ℝ × ℝ → ↥(A (insert g S)) := fun z => ⟨Fl g z, hmem z⟩
    have hrange : range f = Subtype.val ⁻¹' range (Fl g) := by
      ext y
      exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
    have hf : IsClosedEmbedding f :=
      ⟨(hFl g).isEmbedding.codRestrict _ hmem,
        hrange ▸ (hFl g).isClosed_range.preimage continuous_subtype_val⟩
    have hval : (Subtype.val ⁻¹' A S : Set ↥(A (insert g S))) = planeAdjoin f R₀ := by
      rw [planeAdjoin, show (range f)ᶜ ∪ f '' R₀ = (f '' R₀ᶜ)ᶜ by
        rw [hf.injective.compl_image_eq, compl_compl, union_comm]]
      refine Set.ext fun y => not_congr ⟨fun h => ?_, ?_⟩
      · obtain ⟨h, a, ha, hay⟩ := mem_iUnion.1 h
        by_cases hgh : h.1 = g
        · exact ⟨a, ha, Subtype.ext (show Fl g a = y.1 from hgh ▸ hay)⟩
        · refine absurd ?_
            (show y.1 ∉ ⋃ h : {h : G // h ∉ insert g S}, Fl h '' R₀ᶜ from y.2)
          exact mem_iUnion.2
            ⟨⟨h.1, fun hh => (Finset.mem_insert.1 hh).elim hgh h.2⟩, a, ha, hay⟩
      · rintro ⟨a, ha, rfl⟩
        exact mem_iUnion.2 ⟨⟨g, hg⟩, a, ha, rfl⟩
    have hb' := bijective_incl_planeAdjoin_univ M hf (fun z => hrange.symm ▸
      hasFlatChartAt_planeLift hq hflat hFl hqFl hdisj hpre (hAopen _) g z (hmem z)) hab hcd k
    refine ⟨hs.trans hmono, bijective_incl_trans M hs hmono k hb
      (bijective_incl_of_subtype M hmono k ?_)⟩
    exact bijective_incl_trans M hval.subset (subset_univ _) k (bijective_incl_of_eq M hval k) hb'

omit [T2Space Uh] [Finite G] in
include hq hF hflat in
/-- **The planes do not disconnect.** -/
theorem isPathConnected_preimage_compl_range [PreconnectedSpace Uh] [LocallyPathConnectedSpace Uh]
    (hne : (range F)ᶜ.Nonempty) : IsPathConnected (q ⁻¹' (range F)ᶜ) := by
  rw [preimage_compl]
  refine isPathConnected_compl_of_forall_diff (hF.isClosed_range.preimage q.continuous) ?_
    fun u hu W hW => ?_
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨u, rfl⟩ := hq.surjective y
    exact ⟨u, hy⟩
  · obtain ⟨z, hz⟩ : q u ∈ range F := hu
    exact (hasFlatChartAt_of_isLocalHomeomorph hq.isCoveringMap.isLocalHomeomorph isOpen_univ
      (mem_univ u) (fun _ _ => Iff.rfl) (hz ▸ hflat z)).exists_isOpen_isPathConnected_diff
        le_rfl (show q u ∈ range F from ⟨z, hz⟩) hW

end CassonGordon

/-
Reduction systems of closed surfaces as families of isotopy classes of curves.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.ForgetPuncture
import Canon.Lemmas.Checks.SurfaceCurves.Proofs.PantsCount
import Canon.Lemmas.Surface.PlaneChartsCurve
import Canon.Surface.NielsenThurstonTypes

/-!
# Reduction systems of closed surfaces

In the survey of Birman and Brendle (p. 72) a curve of a closed surface is an isotopy class, two
curves are disjoint when they are distinct and have disjoint representatives, and a reduction system
consists of nontrivial curves any two of which are disjoint.  `Surface.IsEssentialMulticurve`
asks for a finite family of actual curves which are disjoint all at once.  The two agree: the
classes can be represented at once, and there are only finitely many of them.

## Main statements

* `Checks.isEssentialCurve_iff_not_isContractibleCurve`: the nontrivial curves.
* `Checks.existsUnique_mem_of_isEssentialMulticurve`: a multicurve has one member in each of its
  classes.
* `Checks.exists_isEssentialMulticurve_iff`: the families of classes that come from multicurves.
-/

open Set Function Topology Surface
open scoped Manifold ContDiff

namespace Checks

/-- A closed surface has plane charts. -/
private theorem hasPlaneCharts_of_isOfType {X : Type*} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) : Port.HasPlaneCharts X := fun x => by
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hX
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g)))
  obtain ⟨c, hc⟩ := StandardModel.exists_chart g (e x)
  exact ⟨e.toOpenPartialHomeomorph.trans (c.trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph),
    trivial, hc, trivial⟩

/-- The essential curves of a closed surface are its simple closed curves that are not contractible:
the nontrivial curves. -/
theorem isEssentialCurve_iff_not_isContractibleCurve {X : Type*} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) {C : Set X} :
    IsEssentialCurve C ↔ IsSimpleClosedCurve C ∧ ¬ IsContractibleCurve C := by
  have := hX.compactSpace
  have := hX.t2Space
  refine ⟨fun h => ⟨h.1, fun hc => h.2.1
    (hc.boundsDisk_of_hasPlaneCharts (hasPlaneCharts_of_isOfType hX))⟩, fun h => ⟨h.1, fun hb => h.2
    hb.isContractibleCurve, not_isPeripheralLoop_of_compactSpace _⟩⟩

/-- Each member of an essential multicurve is the only one in its isotopy class. -/
theorem existsUnique_mem_of_isEssentialMulticurve {X : Type*} [TopologicalSpace X]
    {𝒞 : Set (Set X)} (h : IsEssentialMulticurve 𝒞) {a : EssentialCurveClass X}
    (ha : ∃ C ∈ 𝒞, C ∈ a) : ∃! C, C ∈ 𝒞 ∧ C ∈ a := by
  obtain ⟨C, hC, hCa⟩ := ha
  refine ⟨C, ⟨hC, hCa⟩, fun D hD => by_contra fun hne => ?_⟩
  exact (h.2.2.2 hD.1 hC hne).2 (EssentialCurveClass.isotopicB_of_mem hD.2 hCa)

/-- Finitely many classes of a closed surface that are pairwise disjoint have representatives that
are disjoint all at once. -/
private theorem exists_members {X : Type*} [TopologicalSpace X] {g : ℕ} (hX : IsOfType X g 0 0)
    {V : Set (EssentialCurveClass X)} (hV : V.Finite) (hd : V.Pairwise (curveGraph X).Adj) :
    ∃ c : EssentialCurveClass X → Set X, (∀ a, c a ∈ a) ∧
      V.Pairwise fun a b => Disjoint (c a) (c b) := by
  classical
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hX
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g)))
  obtain ⟨c, hc, hcd⟩ := exists_disjoint_members (hV.toFinset.image (curveGraphCongr e))
  refine ⟨fun a => e.symm '' (c (curveGraphCongr e a)).range, fun a => ?_, fun a ha b hb hab =>
    (hcd _ (Finset.mem_image_of_mem _ (hV.mem_toFinset.2 ha)) _
      (Finset.mem_image_of_mem _ (hV.mem_toFinset.2 hb)) ((curveGraphCongr e).map_adj_iff.2
        (hd ha hb hab))).image e.symm.injective.injOn (subset_univ _) (subset_univ _)⟩
  have h := EssentialCurveClass.mem_congrFun e.symm (hc (curveGraphCongr e a))
  rwa [show EssentialCurveClass.congrFun e.symm (curveGraphCongr e a) = a from
    EssentialCurveClass.congrFun_symm e a] at h

/-- Pairwise disjoint classes of a closed surface are finite in number. -/
theorem finite_of_pairwise_adj {X : Type*} [TopologicalSpace X] {g : ℕ} (hX : IsOfType X g 0 0)
    {V : Set (EssentialCurveClass X)} (hd : V.Pairwise (curveGraph X).Adj) : V.Finite := by
  classical
  have hs : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hX hs
  by_contra hV
  have : Infinite V := infinite_coe_iff.2 hV
  let f : Fin (max 1 (3 * g - 3) + 1) ↪ V := Fin.valEmbedding.trans (Infinite.natEmbedding V)
  let a : Fin (max 1 (3 * g - 3) + 1) → EssentialCurveClass (standard g) :=
    fun i => curveGraphCongr e (f i).1
  obtain ⟨c, hc, hcd⟩ := exists_disjoint_members (Finset.univ.image a)
  have ha : ∀ i, a i ∈ Finset.univ.image a := fun i => Finset.mem_image_of_mem a (Finset.mem_univ i)
  refine (card_le_of_pairwise (standardOrientation g) hs (c := fun i => (c (a i)).range)
    (fun i => (isEssentialCurve_iff_not_isContractibleCurve hs).1 (hc _).1) fun i j hij =>
      ?_).not_gt (Nat.lt_succ_self _)
  have h : (curveGraph (standard g)).Adj (a i) (a j) := (curveGraphCongr e).map_adj_iff.2
    (hd (f i).2 (f j).2 fun h => hij (f.injective (Subtype.ext h)))
  exact ⟨hcd _ (ha i) _ (ha j) h, fun hA => h.1 (EssentialCurveClass.eq_of_mem
    (EssentialCurveClass.mem_of_isotopicB (hc _) (hc _).1 (.of_ambientIsotopic hA)) (hc _))⟩

/-- **Reduction systems.** The families of isotopy classes that are represented by an essential
multicurve of a closed surface are the non-empty families of nontrivial curves any two of which are
disjoint, in the sense that they have disjoint representatives. -/
theorem exists_isEssentialMulticurve_iff {X : Type*} [TopologicalSpace X] {g : ℕ}
    (hX : IsOfType X g 0 0) {V : Set (EssentialCurveClass X)} :
    (∃ 𝒞 : Set (Set X), IsEssentialMulticurve 𝒞 ∧ V = {a | ∃ C ∈ 𝒞, C ∈ a}) ↔
      V.Nonempty ∧ V.Pairwise fun a b => ∃ C D : Set X, C ∈ a ∧ D ∈ b ∧ Disjoint C D := by
  constructor
  · rintro ⟨𝒞, ⟨⟨C, hC⟩, -, he, hd⟩, rfl⟩
    refine ⟨⟨_, C, hC, he C hC, rfl⟩, ?_⟩
    rintro a ⟨A, hA, hAa⟩ b ⟨B, hB, hBb⟩ hab
    exact ⟨A, B, hAa, hBb, (hd hA hB fun h =>
      hab (EssentialCurveClass.eq_of_mem hAa (h ▸ hBb))).1⟩
  · rintro ⟨hne, hd⟩
    have hd' : V.Pairwise (curveGraph X).Adj := fun a ha b hb hab => ⟨hab, hd ha hb hab⟩
    have hV := finite_of_pairwise_adj hX hd'
    obtain ⟨c, hc, hcd⟩ := exists_members hX hV hd'
    refine ⟨c '' V, ⟨hne.image c, hV.image c, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨a, -, rfl⟩
      exact (hc a).1
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      have hne : a ≠ b := fun h => hab (congrArg c h)
      exact ⟨hcd ha hb hne, fun h => hne (EssentialCurveClass.eq_of_mem
        (EssentialCurveClass.mem_of_isotopicB (hc a) (hc b).1 h) (hc b))⟩
    · ext a
      constructor
      · exact fun ha => ⟨c a, mem_image_of_mem c ha, hc a⟩
      · rintro ⟨_, ⟨b, hb, rfl⟩, hba⟩
        exact EssentialCurveClass.eq_of_mem (hc b) hba ▸ hb

end Checks

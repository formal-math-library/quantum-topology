/-
The Euler characteristic of a surface cut into discs by the projection of a link.
-/
import Canon.Bridge.Proofs.Topology.GraphCoverEuler
import Canon.Bridge.Proofs.Virtual.StableClasses

/-!
# The Euler characteristic of a surface under a link

The projection of a link to a closed surface is cut by finitely many points, the crossings among
them, into open arcs.  Each arc taken out of the surface raises the Euler characteristic by one and
each point lowers it by one.  As two ends of arcs meet at an ordinary point and four at a crossing,
there are as many arcs as points and crossings.

## Main results

* `Checks.VirtualGenus.hasEulerChar_compl_shadowImage`: the complement of the projection has the
  Euler characteristic of the surface plus the number of crossings.
* `Checks.VirtualGenus.hasEulerChar_of_isCellular`: if the projection cuts the surface into open
  discs, the Euler characteristic is the number of discs less that of crossings.
-/

noncomputable section

open Set Filter Function Metric Topology Canon
open scoped Manifold ContDiff

namespace Checks.VirtualGenus

variable {X : Type} [TopologicalSpace X]

/-- The Euler characteristic of one of two open sets follows from those of the other one, of their
union and of their intersection. -/
theorem hasEulerChar_of_union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) {a b c : ℤ}
    (h : HasEulerChar ↥(A ∪ B) a) (hb : HasEulerChar B b) (hc : HasEulerChar ↥(A ∩ B) c) :
    HasEulerChar A (a - b + c) := by
  obtain ⟨e, he⟩ := HasEulerChar.exists_of_cover (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (eq_univ_of_forall fun x => x.2) h
    (hc.of_homeomorph (preimageSubsetHomeomorph (inter_subset_left.trans subset_union_left)).symm)
  replace he := he.of_homeomorph (preimageSubsetHomeomorph subset_union_left)
  obtain rfl := h.unique (he.union_of_inter hA hB hb hc)
  rwa [show e + b - c - b + c = e by ring]

/-- Removing a point from an open set of a surface lowers the Euler characteristic by one. -/
theorem hasEulerChar_sdiff_singleton [T1Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {O : Set X} (hO : IsOpen O) {p : X} (hp : p ∈ O) {χ : ℤ} (h : HasEulerChar O χ) :
    HasEulerChar ↥(O \ {p}) (χ - 1) := by
  -- a plane round the point
  obtain ⟨d, hd, hd0, hdO⟩ : ∃ d : ℂ → X, IsOpenEmbedding d ∧ d 0 = p ∧ range d ⊆ O := by
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) p
    obtain ⟨r, hr, hrc⟩ := Metric.isOpen_iff.1 (c.isOpen_inter_preimage_symm hO) (c p)
      ⟨c.map_source (mem_chart_source _ p), by simpa [c] using hp⟩
    let b := OpenPartialHomeomorph.univBall (c p) r
    have hb : ∀ v, b v ∈ c.target ∩ c.symm ⁻¹' O := fun v => hrc <|
      OpenPartialHomeomorph.univBall_target (c p) hr ▸ b.map_source (by simp [b])
    exact ⟨(b.trans c.symm) ∘ Complex.orthonormalBasisOneI.repr,
      ((b.trans c.symm).isOpenEmbedding (eq_univ_of_forall fun v => ⟨by simp [b], (hb v).1⟩)).comp
        Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding,
      by simp [b, c], range_subset_iff.2 fun v => (hb _).2⟩
  -- without the point it is an annulus
  have hI : (O \ {p}) ∩ range d = d '' {0}ᶜ := by
    rw [image_compl_eq_range_sdiff_image hd.injective, image_singleton, hd0, inter_comm,
      ← inter_sdiff_assoc, inter_eq_left.2 hdO]
  have hU : O = O \ {p} ∪ range d := by
    refine subset_antisymm (fun x hx => ?_) (union_subset sdiff_subset hdO)
    exact (em (x = p)).symm.imp (⟨hx, ·⟩) fun h => ⟨0, hd0.trans h.symm⟩
  have : ContractibleSpace ↥(Ioi (0 : ℝ)) := (convex_Ioi _).contractibleSpace nonempty_Ioi
  have h0 : HasEulerChar ↥(d '' {0}ᶜ) 0 :=
    ((hasEulerChar_circle.of_homeomorph (Homeomorph.setCongr rfl : _ ≃ₜ ↥(sphere (0 : ℂ) 1))
      ).prod_contractible.of_homeomorph (homeomorphUnitSphereProd ℂ).symm).of_homeomorph
        (hd.isEmbedding.homeomorphImage _)
  rw [← add_zero (χ - 1)]
  exact hasEulerChar_of_union (hO.sdiff isClosed_singleton) hd.isOpen_range (hU ▸ h)
    (hasEulerChar_range_of_contractible hd.isEmbedding) (hI ▸ h0)

/-- Removing finitely many points of a surface lowers the Euler characteristic by their number. -/
theorem hasEulerChar_compl_finset [T1Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {χ : ℤ}
    (h : HasEulerChar X χ) (V : Finset X) : HasEulerChar ↥((V : Set X)ᶜ) (χ - V.card) := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, compl_empty, Finset.card_empty, Nat.cast_zero, sub_zero]
    exact h.of_homeomorph (Homeomorph.Set.univ X).symm
  | insert a V ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, ← sub_sub, Finset.coe_insert, insert_eq,
      compl_union, inter_comm, ← Set.sdiff_eq]
    exact hasEulerChar_sdiff_singleton V.finite_toSet.isClosed.isOpen_compl ha ih

/-- A space with an Euler characteristic has finitely many components. -/
theorem finite_connectedComponents {χ : ℤ} (h : HasEulerChar X χ) :
    Finite (ConnectedComponents X) := by
  obtain ⟨r, -, hr, -⟩ := h
  have hfin : Finite (ZerothHomotopy X) := Cardinal.mk_lt_aleph0_iff.1 <|
    (rank_reducedHomology_addPoint (X := X)).symm.trans (hr 0) ▸ Cardinal.natCast_lt_aleph0
  let f : ZerothHomotopy X → ConnectedComponents X := Quotient.lift ConnectedComponents.mk
    fun a b (hab : Joined a b) => ConnectedComponents.coe_eq_coe'.2
      (pathComponent_subset_component b hab.symm)
  exact Finite.of_surjective f fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨Quotient.mk _ x, rfl⟩

/-- The Euler characteristic of a space all of whose components have Euler characteristic one is
their number. -/
theorem hasEulerChar_card_connectedComponents [LocallyConnectedSpace X]
    [Finite (ConnectedComponents X)] (h : ∀ x : X, HasEulerChar ↥(connectedComponent x) 1) :
    HasEulerChar X (Nat.card (ConnectedComponents X)) := by
  classical
  have := Fintype.ofFinite (ConnectedComponents X)
  have hpre : ∀ x : X, ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} =
      connectedComponent x := fun x => connectedComponents_preimage_singleton
  have key := HasEulerChar.biUnion_finset (X := X) (Finset.univ : Finset (ConnectedComponents X))
    (A := fun c => ConnectedComponents.mk ⁻¹' {c}) (χ := fun _ => 1)
    (fun c _ => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact hpre x ▸ isOpen_connectedComponent)
    (fun c _ d _ hcd => Disjoint.preimage _ (disjoint_singleton.2 hcd))
    (fun c _ => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact (h x).of_homeomorph (Homeomorph.setCongr (hpre x).symm))
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_one] at key
  exact key.of_homeomorph ((Homeomorph.setCongr (eq_univ_of_forall fun x => by simp)).trans
    (Homeomorph.Set.univ X))

/-- `T` is an open neighbourhood of the arc `α` of the set `Z`: it meets `Z` in `α` alone, has
Euler characteristic one, and falls into two such parts off `Z`. -/
def IsArcNeighbourhood (Z α T : Set X) : Prop :=
  IsOpen T ∧ T ∩ Z = α ∧ HasEulerChar T 1 ∧ HasEulerChar ↥(T \ Z) 2

/-- A rectangle is a neighbourhood of its middle line. -/
theorem exists_isArcNeighbourhood (φ : OpenPartialHomeomorph (ℝ × ℝ) X) {a b r : ℝ}
    (hab : a < b) (hr : 0 < r) (hs : Ioo a b ×ˢ Ioo (-r) r ⊆ φ.source) {Z : Set X}
    (hZ : ∀ z ∈ Ioo a b ×ˢ Ioo (-r) r, φ z ∈ Z ↔ z.2 = 0) :
    ∃ T : Set X, IsArcNeighbourhood Z ((fun u => φ (u, 0)) '' Ioo a b) T := by
  have hχ : ∀ c d, c < d → Ioo a b ×ˢ Ioo c d ⊆ φ.source →
      HasEulerChar ↥(φ '' (Ioo a b ×ˢ Ioo c d)) 1 := fun c d hcd hsub => by
    have : ContractibleSpace ↥(Ioo a b ×ˢ Ioo c d) :=
      ((convex_Ioo a b).prod (convex_Ioo c d)).contractibleSpace
        ((nonempty_Ioo.2 hab).prod (nonempty_Ioo.2 hcd))
    exact hasEulerChar_of_contractible.of_homeomorph
      (φ.homeomorphOfImageSubsetSource hsub rfl)
  have hopen : ∀ c d, Ioo a b ×ˢ Ioo c d ⊆ φ.source → IsOpen (φ '' (Ioo a b ×ˢ Ioo c d)) :=
    fun c d => φ.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo)
  have hup : Ioo a b ×ˢ Ioo 0 r ⊆ Ioo a b ×ˢ Ioo (-r) r :=
    prod_mono subset_rfl (Ioo_subset_Ioo_left (by linarith))
  have hdown : Ioo a b ×ˢ Ioo (-r) 0 ⊆ Ioo a b ×ˢ Ioo (-r) r :=
    prod_mono subset_rfl (Ioo_subset_Ioo_right hr.le)
  refine ⟨φ '' (Ioo a b ×ˢ Ioo (-r) r), hopen _ _ hs, ?_, hχ _ _ (by linarith) hs, ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨z.1, hz.1, congrArg φ (Prod.ext rfl ((hZ z hz).1 hy).symm)⟩
    · rintro ⟨u, hu, rfl⟩
      have hz : (u, (0 : ℝ)) ∈ Ioo a b ×ˢ Ioo (-r) r := ⟨hu, by simpa using hr⟩
      exact ⟨⟨_, hz, rfl⟩, (hZ _ hz).2 rfl⟩
  · have hd : Disjoint (φ '' (Ioo a b ×ˢ Ioo 0 r)) (φ '' (Ioo a b ×ˢ Ioo (-r) 0)) := by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
      have := φ.injOn (hs (hdown hw)) (hs (hup hz)) h
      subst this
      exact (hz.2.1.trans hw.2.2).false
    have h := HasEulerChar.union (hopen _ _ (hup.trans hs)) (hopen _ _ (hdown.trans hs)) hd
      (hχ _ _ hr (hup.trans hs)) (hχ _ _ (by linarith) (hdown.trans hs))
    refine h.of_homeomorph (Homeomorph.setCongr ?_)
    ext y
    constructor
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨⟨z, hup hz, rfl⟩, fun h => hz.2.1.ne' ((hZ z (hup hz)).1 h)⟩
      · exact ⟨⟨z, hdown hz, rfl⟩, fun h => hz.2.2.ne ((hZ z (hdown hz)).1 h)⟩
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      rcases lt_trichotomy z.2 0 with h | h | h
      · exact .inr ⟨z, ⟨hz.1, hz.2.1, h⟩, rfl⟩
      · exact absurd ((hZ z hz).2 h) hy
      · exact .inl ⟨z, ⟨hz.1, h, hz.2.2⟩, rfl⟩

/-- Taking out disjoint arcs raises the Euler characteristic by their number. -/
theorem hasEulerChar_compl_of_arcs {ι : Type*} {Z : Set X} (hZ : IsClosed Z) {α T : ι → Set X}
    (A : Finset ι) (hT : ∀ p ∈ A, IsArcNeighbourhood Z (α p) (T p))
    (hd : (A : Set ι).PairwiseDisjoint α) {χ : ℤ} (h : HasEulerChar ↥(Zᶜ ∪ ⋃ p ∈ A, T p) χ) :
    HasEulerChar ↥Zᶜ (χ + A.card) := by
  classical
  induction A using Finset.induction generalizing χ with
  | empty =>
    simpa using h.of_homeomorph (Homeomorph.setCongr
      (by simp : Zᶜ ∪ ⋃ p ∈ (∅ : Finset ι), T p = Zᶜ))
  | @insert p A hp ih =>
    have hA : ∀ q ∈ A, IsArcNeighbourhood Z (α q) (T q) := fun q hq =>
      hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨hpo, hpα, hp1, hp2⟩ := hT p (Finset.mem_insert_self p A)
    have hU : IsOpen (Zᶜ ∪ ⋃ q ∈ A, T q) :=
      hZ.isOpen_compl.union (isOpen_biUnion fun q hq => (hA q hq).1)
    have hunion : Zᶜ ∪ ⋃ q ∈ insert p A, T q = (Zᶜ ∪ ⋃ q ∈ A, T q) ∪ T p := by
      rw [Finset.set_biUnion_insert, union_comm (T p), union_assoc]
    have hinter : (Zᶜ ∪ ⋃ q ∈ A, T q) ∩ T p = T p \ Z := by
      refine Subset.antisymm ?_ fun y hy => ⟨.inl hy.2, hy.1⟩
      rintro y ⟨hy | hy, hyp⟩
      · exact ⟨hyp, hy⟩
      obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy
      refine ⟨hyp, fun hyZ => ?_⟩
      exact disjoint_left.1 (hd (Finset.mem_insert_self p A) (Finset.mem_insert_of_mem hq)
        (by rintro rfl; exact hp hq)) (hpα.subset ⟨hyp, hyZ⟩) ((hA q hq).2.1.subset ⟨hyq, hyZ⟩)
    rw [hunion] at h
    rw [Finset.card_insert_of_notMem hp, show χ + ((A.card + 1 : ℕ) : ℤ) = χ - 1 + 2 + A.card by
      push_cast; ring]
    exact ih hA (hd.subset (by simp)) (hasEulerChar_of_union hU hpo h hp1 (hinter ▸ hp2))

/-- A finite set of numbers in `[0, 1)`, zero among them, cuts the rest into open intervals. -/
theorem exists_next {F : Set ℝ} (hfin : F.Finite) (h0 : 0 ∈ F) (hF : F ⊆ Ico 0 1) :
    ∃ next : ℝ → ℝ, (∀ a ∈ F, a < next a ∧ next a ≤ 1 ∧ ∀ u ∈ Ioo a (next a), u ∉ F) ∧
      ∀ x ∈ Ico (0 : ℝ) 1, x ∉ F → ∃ a ∈ F, x ∈ Ioo a (next a) := by
  have key : ∀ a ∈ F, ∃ b ∈ insert 1 F ∩ Ioi a, ∀ c ∈ insert 1 F ∩ Ioi a, b ≤ c := fun a ha =>
    exists_min_image _ id ((hfin.insert 1).inter_of_left _) ⟨1, .inl rfl, (hF ha).2⟩
  choose! next hnext hmin using key
  refine ⟨next, fun a ha => ⟨(hnext a ha).2, hmin a ha 1 ⟨.inl rfl, (hF ha).2⟩, fun u hu huF =>
    (hmin a ha u ⟨.inr huF, hu.1⟩).not_gt hu.2⟩, fun x hx hxF => ?_⟩
  obtain ⟨a, ⟨ha, hax⟩, hmax⟩ := exists_max_image (F ∩ Iic x) id (hfin.inter_of_left _)
    ⟨0, h0, hx.1⟩
  refine ⟨a, ha, lt_of_le_of_ne hax (by rintro rfl; exact hxF ha), ?_⟩
  obtain ⟨h | h, ha'⟩ := hnext a ha
  · exact h ▸ hx.2
  · exact not_le.1 fun hle => (hmax _ ⟨h, hle⟩).not_gt ha'

variable {S : ClosedOrientedManifold 2} {L : Canon.SurfaceLink S}

/-- A smooth map of the plane, injective with bijective differentials on an open set, is an open
embedding of that set. -/
theorem exists_openPartialHomeomorph_of_injOn {f : ℝ × ℝ → S.carrier} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f U) (hinj : InjOn f U)
    (hb : ∀ y ∈ U, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f y)) :
    ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) S.carrier, φ.source = U ∧ ⇑φ = f := by
  refine ⟨.ofContinuousOpenRestrict (hinj.toPartialEquiv f U) hf.continuousOn (fun V hV => ?_) hU,
    rfl, rfl⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨y, hy⟩, hyW, rfl⟩
  show _ ∈ 𝓝 (f y)
  rw [← (map_nhds_and_contMDiffAt_invFunOn hU hf hinj hy (hb y hy)).1]
  refine mem_map.2 ?_
  filter_upwards [hU.mem_nhds hy, hW.mem_nhds hyW] with w hw hwW
  exact ⟨⟨w, hw⟩, hwW, rfl⟩

/-- Near each parameter of a regular projection the stretches without double points have
neighbourhoods. -/
theorem exists_isArcNeighbourhood_near (hL : L.IsGeneric) (i : Fin L.numComponents) (t : ℝ) :
    ∃ ε > 0, ∀ a b, a < b → t - ε < a → b < t + ε → (∀ u ∈ Ioo a b, ¬L.IsDoublePoint (i, u)) →
      ∃ T, IsArcNeighbourhood L.shadowImage (L.shadow i '' Ioo a b) T := by
  have hmove : ∀ a b : ℝ, (fun u => L.shadow i (t + u)) '' Ioo (a - t) (b - t) =
      L.shadow i '' Ioo a b := fun a b => by
    rw [← image_image (L.shadow i) (t + ·), image_const_add_Ioo]
    simp
  by_cases ht : L.IsDoublePoint (i, t)
  · obtain ⟨q, hq, hne, hsh⟩ := ht
    obtain ⟨ψ, r, h⟩ := hL.exists_isCrossingMap (p := (i, t)) (q := q) hsh.symm
      fun h => hne h.symm
    obtain ⟨φ, hφs, hφ⟩ := exists_openPartialHomeomorph_of_injOn isOpen_ball h.smoothOn h.injOn
      h.bijective
    refine ⟨r, h.pos, fun a b hab ha hb hfree => ?_⟩
    have hball : ∀ z ∈ Ioo (a - t) (b - t) ×ˢ Ioo (-r) r, z ∈ ball (0 : ℝ × ℝ) r := fun z hz =>
      mem_ball_zero_prod.2 ⟨abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, abs_lt.2 hz.2⟩
    obtain ⟨T, hT, hTZ, h1, h2⟩ := exists_isArcNeighbourhood φ (a := a - t) (b := b - t)
      (r := r) (by linarith) h.pos (hφs ▸ hball) (Z := L.shadowImage) fun z hz => by
        rw [hφ]
        refine ⟨fun hzZ => ?_, fun hz0 => ?_⟩
        · obtain ⟨j, u, hu⟩ := mem_iUnion.1 hzZ
          rcases h.eq_shadow z (hball z hz) (j, u) hu with ⟨h', -⟩ | ⟨h', -⟩
          · exact h'
          · exact absurd ⟨q, hq, hne, hsh⟩ (hfree t ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩)
        · rw [show z = (z.1, 0) from Prod.ext rfl hz0,
            h.left _ (mem_ball_zero_prod.1 (hball z hz)).1]
          exact mem_iUnion.2 ⟨i, _, rfl⟩
    refine ⟨T, hT, hTZ.trans ?_, h1, h2⟩
    rw [← hmove]
    refine image_congr fun u hu => ?_
    rw [hφ]
    exact h.left _ (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  · obtain ⟨r, ψ, hr, h⟩ := hL.exists_isSideChart ht false
    obtain ⟨φ, hφs, hφ⟩ := exists_openPartialHomeomorph_of_injOn isOpen_ball h.contMDiffOn h.injOn
      fun y hy => h.bijective_mfderiv hy
    refine ⟨r, hr, fun a b hab ha hb hfree => ?_⟩
    have hball : ∀ z ∈ Ioo (a - t) (b - t) ×ˢ Ioo (-r) r, (z.2, z.1) ∈ ball (0 : ℝ × ℝ) r :=
      fun ⟨x, y⟩ hz => mem_ball_zero_prod.2
        ⟨abs_lt.2 hz.2, abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩⟩
    have hax : ∀ y : ℝ, |y| < r → L.shadow i (t + y) = ψ (0, y) := fun y hy => by
      simpa [SurfaceLink.sideSign] using h.axis y hy
    obtain ⟨T, hT, hTZ, h1, h2⟩ := exists_isArcNeighbourhood
      ((Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph.trans φ) (a := a - t) (b := b - t)
      (r := r) (by linarith) hr (fun z hz => ⟨mem_univ _, hφs.ge (hball z hz)⟩)
      (Z := L.shadowImage) fun z hz => by
        rw [OpenPartialHomeomorph.coe_trans, hφ]
        refine ⟨fun hzZ => ?_, fun hz0 => ?_⟩
        · obtain ⟨j, u, hu⟩ := mem_iUnion.1 hzZ
          exact (h.only j u _ (hball z hz) hu).1
        · show ψ (z.2, z.1) ∈ _
          rw [hz0, ← hax z.1 (mem_ball_zero_prod.1 (hball z hz)).2]
          exact mem_iUnion.2 ⟨i, _, rfl⟩
    refine ⟨T, hT, hTZ.trans ?_, h1, h2⟩
    rw [← hmove]
    refine image_congr fun u hu => ?_
    rw [OpenPartialHomeomorph.coe_trans, hφ]
    exact (hax _ (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)).symm

/-- The short stretches of a regular projection without double points have neighbourhoods. -/
theorem exists_isArcNeighbourhood_of_short (hL : L.IsGeneric) (i : Fin L.numComponents) :
    ∃ δ > 0, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b, a < b → b < a + δ →
      (∀ u ∈ Ioo a b, ¬L.IsDoublePoint (i, u)) →
      ∃ T, IsArcNeighbourhood L.shadowImage (L.shadow i '' Ioo a b) T := by
  choose ε hε hT using exists_isArcNeighbourhood_near hL i
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := Icc (0 : ℝ) 1) isCompact_Icc
    (c := fun t : ℝ => ball t (ε t)) (fun t => isOpen_ball)
    fun t _ => mem_iUnion.2 ⟨t, mem_ball_self (hε t)⟩
  refine ⟨δ, hδ, fun a ha b hab hb hfree => ?_⟩
  obtain ⟨t, ht⟩ := h a ha
  have h₁ := ht (mem_ball_self hδ)
  have h₂ := ht (show b ∈ ball a δ by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.ball_eq_Ioo] at h₁ h₂
  exact hT t a b hab h₁.1 h₂.2 hfree

/-- Two parameters in `[0, 1)` over one point are double points or equal. -/
theorem isDoublePoint_of_mem_Ico {p q : Fin L.numComponents × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Ico (0 : ℝ) 1) (hne : p ≠ q) (h : L.shadow p.1 p.2 = L.shadow q.1 q.2) :
    L.IsDoublePoint p := by
  refine ⟨q, hq, fun ⟨he, k, hk⟩ => hne (Prod.ext he.symm ?_), h.symm⟩
  have h1 : (k : ℝ) < 1 := by linarith [hp.2, hq.1]
  have h2 : (-1 : ℝ) < k := by linarith [hp.1, hq.2]
  obtain rfl : k = 0 := by
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  simpa using hk

/-- Taking the projection out of the surface raises the Euler characteristic by the number of
crossings. -/
theorem hasEulerChar_compl_shadowImage {G : GaussDiagram} (hG : G.IsGaussDiagramOf L) {χ : ℤ}
    (hχ : HasEulerChar S.carrier χ) : HasEulerChar ↥L.shadowImageᶜ (χ + G.numArrows) := by
  classical
  obtain ⟨hL, w, hw, hdouble, hover, -⟩ := hG
  -- a fine set of places that holds the double points
  choose δ hδ hT using exists_isArcNeighbourhood_of_short hL
  obtain ⟨N, hN, hN0⟩ := ((eventually_all.2 fun i =>
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const (hδ i)).and
      (eventually_gt_atTop 0)).exists
  have hN0' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set D : Finset (Fin L.numComponents × ℝ) := Finset.univ.image w with hD
  set A : Finset (Fin L.numComponents × ℝ) :=
    D ∪ Finset.univ ×ˢ (Finset.range N).image (fun k : ℕ => (k : ℝ) / N) with hA
  have hDmem : ∀ p, p ∈ D ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p := fun p => by
    rw [← hdouble]; simp [hD]
  have hAmem : ∀ p, p ∈ A ↔ p ∈ D ∨ ∃ k < N, (k : ℝ) / N = p.2 := fun p => by
    simp [hA]
  have hAI : ∀ p ∈ A, p.2 ∈ Ico (0 : ℝ) 1 := fun p hp => by
    rcases (hAmem p).1 hp with h | ⟨k, hk, h⟩
    · exact ((hDmem p).1 h).1
    · exact h ▸ ⟨by positivity, (div_lt_one hN0').2 (by exact_mod_cast hk)⟩
  have hfree : ∀ p : Fin L.numComponents × ℝ, p.2 ∈ Ico (0 : ℝ) 1 → p ∉ A → ¬L.IsDoublePoint p :=
    fun p hp hpA hd => hpA ((hAmem p).2 (.inl ((hDmem p).2 ⟨hp, hd⟩)))
  -- the stretches between them
  choose next hnext hcover using fun i : Fin L.numComponents =>
    exists_next (F := {t | (i, t) ∈ A})
      (A.finite_toSet.preimage (Prod.mk_right_injective i).injOn)
      ((hAmem _).2 (.inr ⟨0, hN0, by simp⟩)) fun t ht => hAI _ ht
  have hshort : ∀ p ∈ A, next p.1 p.2 < p.2 + δ p.1 := fun p hp => by
    by_contra! hlong
    have h₁ := Nat.lt_floor_add_one (p.2 * N)
    have h₂ := Nat.floor_le (mul_nonneg (hAI p hp).1 hN0'.le)
    have h₃ : ((⌊p.2 * N⌋₊ + 1 : ℕ) : ℝ) / N ∈ Ioo p.2 (next p.1 p.2) := by
      push_cast
      refine ⟨(lt_div_iff₀ hN0').2 h₁, lt_of_lt_of_le ?_ hlong⟩
      rw [add_div]
      exact add_lt_add_of_le_of_lt ((div_le_iff₀ hN0').2 h₂) (hN p.1)
    refine (hnext p.1 p.2 hp).2.2 _ h₃ ((hAmem _).2 (.inr ⟨_, ?_, rfl⟩))
    exact_mod_cast (div_lt_one hN0').1 (h₃.2.trans_le (hnext p.1 p.2 hp).2.1)
  have hmemI : ∀ p ∈ A, ∀ u ∈ Ioo p.2 (next p.1 p.2), u ∈ Ico (0 : ℝ) 1 := fun p hp u hu =>
    ⟨(hAI p hp).1.trans hu.1.le, hu.2.trans_le (hnext p.1 p.2 hp).2.1⟩
  have hnot : ∀ p ∈ A, ∀ u ∈ Ioo p.2 (next p.1 p.2), (p.1, u) ∉ A := fun p hp =>
    (hnext p.1 p.2 hp).2.2
  have hT' : ∀ p ∈ A, ∃ T, IsArcNeighbourhood L.shadowImage
      (L.shadow p.1 '' Ioo p.2 (next p.1 p.2)) T := fun p hp =>
    hT p.1 p.2 (Ico_subset_Icc_self (hAI p hp)) _ (hnext p.1 p.2 hp).1 (hshort p hp)
      fun u hu => hfree (p.1, u) (hmemI p hp u hu) (hnot p hp u hu)
  choose! T hT'' using hT'
  have hsame : ∀ p ∈ A, ∀ u ∈ Ioo p.2 (next p.1 p.2), ∀ q : Fin L.numComponents × ℝ,
      q.2 ∈ Ico (0 : ℝ) 1 → L.shadow p.1 u = L.shadow q.1 q.2 → q = (p.1, u) :=
    fun p hp u hu q hq h => by_contra fun hne => hfree (p.1, u) (hmemI p hp u hu) (hnot p hp u hu)
      (isDoublePoint_of_mem_Ico (hmemI p hp u hu) hq (Ne.symm hne) h)
  set V : Finset S.carrier := A.image fun p => L.shadow p.1 p.2 with hV
  have hcard : A.card = V.card + G.numArrows := by
    set B : Finset (Fin L.numComponents × ℝ) := Finset.univ.image fun a => w (a, false) with hB
    have hwA : ∀ x, w x ∈ A := fun x => (hAmem _).2 (.inl (Finset.mem_image_of_mem w (by simp)))
    have hBA : B ⊆ A := Finset.image_subset_iff.2 fun a _ => hwA _
    have hBcard : B.card = G.numArrows := by
      rw [hB, Finset.card_image_of_injective _ fun a b h => congrArg Prod.fst (hw h)]
      simp
    have hVB : V = (A \ B).image fun p => L.shadow p.1 p.2 := by
      refine Finset.Subset.antisymm (fun y hy => ?_)
        (Finset.image_subset_image Finset.sdiff_subset)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      by_cases hpB : p ∈ B
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hpB
        refine Finset.mem_image.2 ⟨w (a, true), Finset.mem_sdiff.2 ⟨hwA _, fun h => ?_⟩,
          (hover a).1⟩
        obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
        simpa using hw hb
      · exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨hp, hpB⟩)
    have hinj : InjOn (fun p : Fin L.numComponents × ℝ => L.shadow p.1 p.2) ↑(A \ B) := by
      intro p hp q hq h
      by_contra hne
      obtain ⟨hpA, hpB⟩ := Finset.mem_sdiff.1 hp
      obtain ⟨hqA, hqB⟩ := Finset.mem_sdiff.1 hq
      obtain ⟨⟨a, b⟩, rfl⟩ := (hdouble p).2 ⟨hAI p hpA, isDoublePoint_of_mem_Ico (hAI p hpA)
        (hAI q hqA) hne h⟩
      cases b
      · exact hpB (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      rcases hL.double (w (a, true)) q (w (a, false)) (hAI _ hpA) (hAI _ hqA) (hAI _ (hwA _)) h
        (hover a).1 with h' | h' | h'
      · exact hne h'
      · simpa using hw h'
      · exact hqB (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
    rw [hVB, Finset.card_image_of_injOn hinj, ← hBcard, Finset.card_sdiff_add_card_eq_card hBA]
  have hunion : L.shadowImageᶜ ∪ ⋃ p ∈ A, T p = (V : Set S.carrier)ᶜ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro y hy hyV
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hyV)
      rcases hy with hy | hy
      · exact hy (mem_iUnion.2 ⟨q.1, q.2, rfl⟩)
      obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
      obtain ⟨u, hu, h⟩ := (hT'' p hp).2.1.subset ⟨hyp, mem_iUnion.2 ⟨q.1, q.2, rfl⟩⟩
      exact hnot p hp u hu (hsame p hp u hu q (hAI q hq) h ▸ hq)
    · by_cases hyZ : y ∈ L.shadowImage
      swap
      · exact .inl hyZ
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hyZ
      have ht : L.shadow i (Int.fract t) = L.shadow i t :=
        L.shadow_eq_of_sameParam (L.sameParam_fract (i, t))
      have htA : (i, Int.fract t) ∉ A := fun h =>
        hy (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, h, ht⟩))
      obtain ⟨a, ha, hta⟩ := hcover i (Int.fract t) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ htA
      exact .inr (mem_iUnion₂.2 ⟨(i, a), ha,
        ((hT'' (i, a) ha).2.1.superset ⟨Int.fract t, hta, ht⟩).1⟩)
  have h := hasEulerChar_compl_of_arcs L.isCompact_shadowImage.isClosed A hT'' ?_
    ((hasEulerChar_compl_finset hχ V).of_homeomorph (Homeomorph.setCongr hunion.symm))
  · rw [hcard] at h
    convert h using 1
    push_cast
    ring
  · intro p hp q hq hne
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
    have he := hsame p hp u hu (q.1, v) (hmemI q hq v hv) h.symm
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact hnot _ hp b ⟨hab, hv.1.trans hu.2⟩ hq
    · exact hne rfl
    · exact hnot _ hq a ⟨hab, hu.1.trans hv.2⟩ hp

/-- The Euler characteristic of a surface that the projection of a link cuts into open discs is
the number of discs less that of crossings. -/
theorem hasEulerChar_of_isCellular {G : GaussDiagram} (hG : G.IsGaussDiagramOf L)
    (hc : L.IsCellular) : Finite (ConnectedComponents ↥L.shadowImageᶜ) ∧
      HasEulerChar S.carrier (Nat.card (ConnectedComponents ↥L.shadowImageᶜ) - G.numArrows) := by
  obtain ⟨χ, hχ, -⟩ := S.exists_hasEulerChar
  have h := hasEulerChar_compl_shadowImage hG hχ
  have hfin := finite_connectedComponents h
  refine ⟨hfin, ?_⟩
  have : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : LocallyConnectedSpace ↥L.shadowImageᶜ :=
    L.isOpen_compl_shadowImage.locallyConnectedSpace
  have hcard := h.unique (hasEulerChar_card_connectedComponents fun x => ?_)
  · rwa [← hcard, add_sub_cancel_right]
  · obtain ⟨φ, hφ, hφd, hφr⟩ := hc x.1 x.2
    have hemb : IsOpenEmbedding φ :=
      .of_continuous_injective_isOpenMap hφd.contMDiff.continuous hφ hφd.isOpenMap
    have : HasEulerChar (EuclideanSpace ℝ (Fin 2)) 1 := hasEulerChar_of_contractible
    refine this.of_homeomorph (hemb.isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr (hφr.trans (connectedComponentIn_eq_image x.2))).trans
        (IsEmbedding.subtypeVal.homeomorphImage _).symm))

end Checks.VirtualGenus

end

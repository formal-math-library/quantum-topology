/-
A band between bordered ends that carry its group is a product compatible with a given side.
-/
import Canon.Manifold3.Fibration.Proofs.BandModel
import Canon.Manifold3.Fibration.Proofs.Product

/-!
# A band with a prescribed side is a product

Let a smooth map to the circle of a compact irreducible 3-manifold be regular, boundary included,
at the ends of an arc, and let each end be connected and meet the boundary.  If the band over the
arc is connected and both ends are bijective on fundamental groups into it, then every product
structure of the part of the boundary over the arc extends to one of the band.

Route: an end that meets the boundary lies in no ball, so the band is irreducible without any
injectivity into the manifold.

## Main results

* `FarFloer.FibredDetection.isIrreducible_band_of_boundary`
* `FarFloer.FibredDetection.exists_band_product_of_side`
-/

open Set Topology Metric Real Function Circle
open scoped unitInterval Manifold ContDiff

namespace FarFloer.FibredDetection

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {F : C(M, Circle)}
  (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ)) {a b : ℝ} (hab : a < b) (hb : b < a + 1)
  (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
    ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0)
  (hM : Manifold3.IsIrreducible M)
  (hW : IsConnected (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)))
  (hconn : ∀ c, c = a ∨ c = b → IsConnected (F ⁻¹' {Circle.exp (2 * π * c)}))
  (hmeet : ∀ c, c = a ∨ c = b →
    ((𝓡∂ 3).boundary M ∩ F ⁻¹' {Circle.exp (2 * π * c)}).Nonempty)

include hF hab hb hreg hM hW hconn hmeet in
/-- **A band between ends that meet the boundary is irreducible**, if the manifold is: such an end
lies in the open part of no ball. -/
theorem isIrreducible_band_of_boundary :
    Manifold3.IsIrreducible ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) := by
  obtain ⟨⟨y, hy⟩, hWp⟩ := hW
  set W := F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)
  have hcy : connectedComponentIn W y = W := hWp.connectedComponentIn hy
  have hEW : ∀ c, c = a ∨ c = b →
      connectedComponentIn W y ∩ F ⁻¹' {Circle.exp (2 * π * c)} =
        F ⁻¹' {Circle.exp (2 * π * c)} := fun c hc => by
    rw [hcy]
    exact inter_eq_right.2 fun x hx =>
      ⟨c, by rcases hc with rfl | rfl <;> constructor <;> linarith, hx.symm⟩
  have h := isIrreducible_component_of_not_subset_ball hF hab hb hreg hy hM
    (fun c hc => (hEW c hc).symm ▸ (hconn c hc).isPreconnected) fun c hc f hf z hz hsub => ?_
  · rw [hcy] at h
    exact h.toManifold3
  rw [hEW c hc] at hz hsub
  have hM3 : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  classical
  let F' : EuclideanSpace ℝ (Fin 3) → M := fun v =>
    if hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then f ⟨v, hv⟩ else z
  have hF' : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, F' p = f p := fun p =>
    dif_pos p.2
  have hc' : ContinuousOn F' (ball 0 1) := by
    refine ContinuousOn.mono ?_ ball_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.continuous.congr fun p => (hF' p).symm
  obtain ⟨w, hwb, hwc⟩ := hmeet c hc
  obtain ⟨p, hp, hpw⟩ := hsub hwc
  have hwi : w ∈ Canon.manifoldInterior 3 M :=
    (Canon.isOpen_image_and_subset_manifoldInterior hM3 isOpen_ball hc' fun v hv u hu h => by
      rw [hF' ⟨v, ball_subset_closedBall hv⟩, hF' ⟨u, ball_subset_closedBall hu⟩] at h
      exact congrArg Subtype.val (hf.injective h)).2
        ⟨p, mem_ball_zero_iff.2 hp, (hF' p).trans hpw⟩
  rw [← Canon.manifoldBoundary_eq_boundary] at hwb
  exact hwb hwi

omit [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A set homeomorphic to an irreducible manifold with two ends that carry its group and a
product side is a product that extends the side. -/
private theorem exists_product_extending {W A B : Set M} [CompactSpace ↥A] [ConnectedSpace ↥A]
    [ChartedSpace (EuclideanHalfSpace 2) ↥A] [IsManifold (𝓡∂ 2) ∞ ↥A]
    [CompactSpace ↥B] [ConnectedSpace ↥B]
    [ChartedSpace (EuclideanHalfSpace 2) ↥B] [IsManifold (𝓡∂ 2) ∞ ↥B]
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (hX : Manifold3.IsIrreducible X) (κ : ↥W ≃ₜ X) (hAW : A ⊆ W) (hBW : B ⊆ W)
    (hAB : Disjoint A B)
    (hbW : ∀ y : ↥W, y ∈ Canon.manifoldBoundary 3 ↥W ↔
      ((y : M) ∈ A ∨ (y : M) ∈ (𝓡∂ 3).boundary M) ∨ (y : M) ∈ B)
    (hbA : ∀ p : ↥A, p ∈ (𝓡∂ 2).boundary ↥A ↔ (p : M) ∈ (𝓡∂ 3).boundary M)
    (hbB : ∀ p : ↥B, p ∈ (𝓡∂ 2).boundary ↥B ↔ (p : M) ∈ (𝓡∂ 3).boundary M)
    (hne : ((𝓡∂ 3).boundary M ∩ A).Nonempty)
    (hbijA : ∀ p, Bijective (FundamentalGroup.map (ContinuousMap.inclusion hAW) p))
    (hbijB : ∀ p, Bijective (FundamentalGroup.map (ContinuousMap.inclusion hBW) p))
    (side : C(↥((𝓡∂ 3).boundary M ∩ A) × I, M)) (hside : Injective side)
    (hs0 : ∀ x, side (x, 0) = x) (hsr : range side = (𝓡∂ 3).boundary M ∩ W)
    (hs1 : range (fun x => side (x, 1)) = (𝓡∂ 3).boundary M ∩ B)
    (hside₀ : ∀ q, side q ∈ A → q.2 = 0) (hside₁ : ∀ q, side q ∈ B → q.2 = 1) :
    ∃ H : C(↥A × I, M), Injective H ∧ range H = W ∧ (∀ x, H (x, 0) = x) ∧
      (∀ (x : ↥((𝓡∂ 3).boundary M ∩ A)) (t : I), H (⟨x, x.2.2⟩, t) = side (x, t)) ∧
      range (fun x => H (x, 1)) = B := by
  let i₀ : C(↥A, X) := (κ : C(↥W, X)).comp (ContinuousMap.inclusion hAW)
  let i₁ : C(↥B, X) := (κ : C(↥W, X)).comp (ContinuousMap.inclusion hBW)
  have hi₀ : IsEmbedding i₀ := κ.isEmbedding.comp (IsEmbedding.inclusion hAW)
  have hi₁ : IsEmbedding i₁ := κ.isEmbedding.comp (IsEmbedding.inclusion hBW)
  have hκ : ∀ y, Bijective (FundamentalGroup.map (κ : C(↥W, X)) y) :=
    FundamentalGroup.map_homeomorph_bijective κ
  have hπ₀ : ∀ p, Bijective (FundamentalGroup.map i₀ p) := fun p => by
    rw [funext fun g =>
      FundamentalGroup.map_comp_apply (κ : C(↥W, X)) (ContinuousMap.inclusion hAW) p g]
    exact (hκ _).comp (hbijA p)
  have hπ₁ : ∀ p, Bijective (FundamentalGroup.map i₁ p) := fun p => by
    rw [funext fun g =>
      FundamentalGroup.map_comp_apply (κ : C(↥W, X)) (ContinuousMap.inclusion hBW) p g]
    exact (hκ _).comp (hbijB p)
  have hv₀ : ∀ y : ↥W, κ y ∈ range i₀ ↔ (y : M) ∈ A := fun y =>
    ⟨fun ⟨p, hp⟩ => κ.injective hp ▸ p.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩
  have hv₁ : ∀ y : ↥W, κ y ∈ range i₁ ↔ (y : M) ∈ B := fun y =>
    ⟨fun ⟨p, hp⟩ => κ.injective hp ▸ p.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩
  have hdisj : Disjoint (range i₀) (range i₁) := disjoint_left.2 fun z hz₀ hz₁ => by
    obtain ⟨y, rfl⟩ := κ.surjective z
    exact disjoint_left.1 hAB ((hv₀ y).1 hz₀) ((hv₁ y).1 hz₁)
  -- the side, read in the model
  have hsW : ∀ q, side q ∈ W := fun q => (hsr.subset (mem_range_self q)).2
  let q₀ : C(↥((𝓡∂ 2).boundary ↥A), ↥((𝓡∂ 3).boundary M ∩ A)) :=
    ⟨fun p => ⟨p.1, (hbA _).1 p.2, p.1.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hq₀ : Bijective q₀ :=
    ⟨fun p p' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :)),
      fun x => ⟨⟨⟨x, x.2.2⟩, (hbA _).2 x.2.1⟩, rfl⟩⟩
  let sW : C(↥((𝓡∂ 2).boundary ↥A) × I, ↥W) :=
    ⟨fun u => ⟨side (q₀ u.1, u.2), hsW _⟩,
      (side.continuous.comp (q₀.continuous.prodMap continuous_id)).subtype_mk _⟩
  let sd : C(↥((𝓡∂ 2).boundary ↥A) × I, X) := (κ : C(↥W, X)).comp sW
  have hrange : range sd = κ '' {y | (y : M) ∈ (𝓡∂ 3).boundary M} := by
    show range (κ ∘ sW) = _
    rw [range_comp]
    refine congrArg (κ '' ·) (Subset.antisymm (range_subset_iff.2 fun u =>
      (hsr.subset (mem_range_self _)).1) fun y hy => ?_)
    obtain ⟨⟨x, t⟩, hxt⟩ := hsr.superset ⟨hy, y.2⟩
    obtain ⟨p, rfl⟩ := hq₀.2 x
    exact ⟨(p, t), Subtype.ext hxt⟩
  have hbd : (𝓡∂ 3).boundary X = range i₀ ∪ range sd ∪ range i₁ := by
    rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary κ, hrange]
    ext z
    obtain ⟨y, rfl⟩ := κ.surjective z
    rw [κ.injective.mem_set_image, hbW, mem_union, mem_union, hv₀, hv₁,
      κ.injective.mem_set_image]
    rfl
  have hP : ((𝓡∂ 2).boundary ↥A).Nonempty := by
    obtain ⟨x, hx, hxa⟩ := hne
    exact ⟨⟨x, hxa⟩, (hbA _).2 hx⟩
  obtain ⟨H, hH0, hHs, hH1⟩ := Manifold3.exists_homeomorph_prod_of_boundary
    hX hP i₀ i₁ hi₀ hi₁ hdisj sd
    (fun u v h => by
      have h' := Prod.ext_iff.1 (hside (congrArg Subtype.val (κ.injective h) :))
      exact Prod.ext (hq₀.1 h'.1) h'.2)
    (fun p => congrArg κ (Subtype.ext (hs0 (q₀ p))))
    (by
      ext z
      obtain ⟨y, rfl⟩ := κ.surjective z
      constructor
      · rintro ⟨p, hp⟩
        have h := hs1.subset (mem_range_self (q₀ p))
        exact ⟨⟨side (q₀ p, 1), h.2⟩, (hbB _).2 h.1, hp⟩
      · rintro ⟨w, hw, hwy⟩
        obtain ⟨x, hx⟩ := hs1.superset ⟨(hbB w).1 hw, w.2⟩
        obtain ⟨p, rfl⟩ := hq₀.2 x
        exact ⟨p, (congrArg κ (Subtype.ext hx)).trans hwy⟩)
    (fun u hu => hside₀ _ ((hv₀ (sW u)).1 hu)) (fun u hu => hside₁ _ ((hv₁ (sW u)).1 hu))
    hbd hπ₀ hπ₁
  let G : C(↥A × I, M) := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, M)).comp
    ((κ.symm : C(X, ↥W)).comp (H : C(↥A × I, X)))
  refine ⟨G, fun p q h => H.injective (κ.symm.injective (Subtype.ext h)), ?_, fun x => ?_,
    fun x t => ?_, ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun p => (κ.symm (H p)).2) fun z hz => ?_
    refine ⟨H.symm (κ ⟨z, hz⟩), ?_⟩
    show ((κ.symm (H (H.symm _))) : M) = z
    rw [H.apply_symm_apply, κ.symm_apply_apply]
  · show ((κ.symm (H (x, 0))) : M) = x
    rw [hH0]
    exact congrArg Subtype.val (κ.symm_apply_apply (⟨x, hAW x.2⟩ : ↥W))
  · obtain ⟨p, rfl⟩ := hq₀.2 x
    show ((κ.symm (H ((p : ↥A), t))) : M) = side (q₀ p, t)
    rw [hHs p t]
    exact congrArg Subtype.val (κ.symm_apply_apply (sW (p, t)))
  · refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun z hz => ?_
    · obtain ⟨p, hp⟩ := hH1.subset (mem_range_self x)
      show ((κ.symm (H (x, 1))) : M) ∈ B
      rw [show H (x, 1) = i₁ p from hp.symm]
      exact (congrArg Subtype.val (κ.symm_apply_apply (⟨p, hBW p.2⟩ : ↥W))).symm ▸ p.2
    · obtain ⟨x, hx⟩ := hH1.superset (mem_range_self (⟨z, hz⟩ : ↥B))
      refine ⟨x, ?_⟩
      show ((κ.symm (H (x, 1))) : M) = z
      rw [show H (x, 1) = _ from hx]
      exact congrArg Subtype.val (κ.symm_apply_apply (⟨z, hBW hz⟩ : ↥W))

include hF hab hb hreg hM hW hconn hmeet in
/-- **A band with a prescribed side is a product** from its lower end, starting at the inclusion,
equal to the given product on the boundary and ending on the upper end. -/
theorem exists_band_product_of_side
    (hbij : ∀ c, c = a ∨ c = b → ∀ (h : F ⁻¹' {Circle.exp (2 * π * c)} ⊆
        F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) x,
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) x))
    (side : C(↥((𝓡∂ 3).boundary M ∩ F ⁻¹' {Circle.exp (2 * π * a)}) × I, M))
    (hside : Injective side) (hs0 : ∀ x, side (x, 0) = x)
    (hsr : range side =
      (𝓡∂ 3).boundary M ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))
    (hs1 : range (fun x => side (x, 1)) =
      (𝓡∂ 3).boundary M ∩ F ⁻¹' {Circle.exp (2 * π * b)})
    (hside₀ : ∀ q, F (side q) = Circle.exp (2 * π * a) → q.2 = 0)
    (hside₁ : ∀ q, F (side q) = Circle.exp (2 * π * b) → q.2 = 1) :
    ∃ H : C(↥(F ⁻¹' {Circle.exp (2 * π * a)}) × I, M), Injective H ∧
      range H = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) ∧
      (∀ x, H (x, 0) = x) ∧
      (∀ (x : ↥((𝓡∂ 3).boundary M ∩ F ⁻¹' {Circle.exp (2 * π * a)})) (t : I),
        H (⟨x, x.2.2⟩, t) = side (x, t)) ∧
      range (fun x => H (x, 1)) = F ⁻¹' {Circle.exp (2 * π * b)} := by
  have hirr := isIrreducible_band_of_boundary hF hab hb hreg hM hW hconn hmeet
  have hW3 := isTopologicalManifoldWithBoundary_band hF hab hb hreg
  have hirr' := hirr.toOther (.ofOther hW3)
  have := isCompact_iff_compactSpace.1
    (isClosed_band (F := F) (a := a) (b := b)).isCompact
  have := isConnected_iff_connectedSpace.1 hW
  obtain ⟨X, _, _, _, _, _, ⟨κ⟩⟩ := hW3.exists_halfSpaceModel
  have : ConnectedSpace X := κ.surjective.connectedSpace κ.continuous
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hSA := isSmoothTwoSidedSurface_fibre hF _ (hreg a (.inl rfl))
  have hSB := isSmoothTwoSidedSurface_fibre hF _ (hreg b (.inr rfl))
  obtain ⟨csA, hA, -, -⟩ := hSA.exists_smoothAtlas
  obtain ⟨csB, hB, -, -⟩ := hSB.exists_smoothAtlas
  have := isCompact_iff_compactSpace.1 hSA.1.isCompact
  have := isConnected_iff_connectedSpace.1 (hconn a (.inl rfl))
  have := isCompact_iff_compactSpace.1 hSB.1.isCompact
  have := isConnected_iff_connectedSpace.1 (hconn b (.inr rfl))
  refine exists_product_extending (hirr'.of_homeomorph κ).toManifold3 κ
    (fun x hx => ⟨a, ⟨le_rfl, hab.le⟩, hx.symm⟩) (fun x hx => ⟨b, ⟨hab.le, le_rfl⟩, hx.symm⟩)
    (disjoint_left.2 fun x hxa hxb => ?_) (fun y => ?_) (fun p => ?_) (fun p => ?_)
    (hmeet a (.inl rfl)) (hbij a (.inl rfl) _) (hbij b (.inr rfl) _) side hside hs0 hsr hs1
    hside₀ hside₁
  · obtain ⟨n, hn⟩ := MappingTorusB.exp_two_pi_mul_eq_iff.1
      ((show F x = _ from hxa).symm.trans hxb)
    have h1 : (0 : ℝ) < n := by linarith
    have h1' : (n : ℝ) < 1 := by linarith
    have : 0 < n := by exact_mod_cast h1
    have : n < 1 := by exact_mod_cast h1'
    omega
  · rw [mem_manifoldBoundary_band_iff hF hab hb hreg, Canon.manifoldBoundary_eq_boundary]
    simp only [mem_preimage, mem_singleton_iff]
    tauto
  · rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.manifoldBoundary_eq_boundary]
    exact hSA.mem_boundary_iff p
  · rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.manifoldBoundary_eq_boundary]
    exact hSB.mem_boundary_iff p

end FarFloer.FibredDetection

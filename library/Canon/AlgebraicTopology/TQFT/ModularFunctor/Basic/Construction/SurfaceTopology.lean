import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star
import Mathlib.Order.CompletePartialOrder


noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]


namespace SurfaceTopology

section General
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma lpc_iUnion {ι : Type} [Finite ι] (C : ι → Set E) (hc : ∀ i, Convex ℝ (C i))
    (hcl : ∀ i, IsClosed (C i)) : LocallyPathConnectedSpace (⋃ i, C i) := by
  have hR : ∀ x : (⋃ i, C i : Set E), ∃ R > 0,
      ∀ i, x.1 ∉ C i → Disjoint (Metric.ball x.1 R) (C i) := by
    intro x
    have hW : IsOpen (⋂ i, ⋂ (_ : x.1 ∉ C i), (C i)ᶜ) :=
      isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => (hcl i).isOpen_compl
    have hxW : x.1 ∈ ⋂ i, ⋂ (_ : x.1 ∉ C i), (C i)ᶜ := by
      simp only [mem_iInter, mem_compl_iff]; exact fun i h => h
    obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.1 hW x.1 hxW
    refine ⟨R, hR, fun i hi => Set.disjoint_left.2 fun y hy hyC => ?_⟩
    exact (mem_iInter₂.1 (hb hy) i hi) hyC
  choose R hR0 hRd using hR
  refine LocallyPathConnectedSpace.of_bases (p := fun x r => 0 < r ∧ r ≤ R x)
    (s := fun x r => Metric.ball x r) (fun x => Metric.nhds_basis_ball.restrict fun r hr =>
      ⟨min r (R x), lt_min hr (hR0 x), min_le_right _ _,
        Metric.ball_subset_ball (min_le_left _ _)⟩) fun x r ⟨hr, hrR⟩ => ?_
  rw [IsInducing.subtypeVal.isPathConnected_iff]
  refine ⟨x.1, ⟨x, Metric.mem_ball_self hr, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 y.2
  have hy' : y.1 ∈ Metric.ball x.1 r := by
    simpa [Metric.mem_ball, Subtype.dist_eq] using hy
  have hxi : x.1 ∈ C i := by
    by_contra h
    exact Set.disjoint_left.1 (hRd x i h) (Metric.ball_subset_ball hrR hy') hi
  refine JoinedIn.of_segment_subset fun z hz => ?_
  have hz' : z ∈ C i ∩ Metric.ball x.1 r :=
    ((hc i).inter (convex_ball _ _)).segment_subset ⟨hxi, Metric.mem_ball_self hr⟩ ⟨hi, hy'⟩ hz
  exact ⟨⟨z, mem_iUnion.2 ⟨i, hz'.1⟩⟩, by
    simpa [Metric.mem_ball, Subtype.dist_eq] using hz'.2, rfl⟩

lemma polyTop {X : Type} [TopologicalSpace X] {f : X → E} (hf : IsEmbedding f) {ι : Type}
    [Finite ι] (S : ι → Finset E) (hr : range f = ⋃ i, convexHull ℝ (S i : Set E)) :
    CompactSpace X ∧ LocallyPathConnectedSpace X := by
  have hK : ∀ i, IsCompact (convexHull ℝ (S i : Set E)) :=
    fun i => (S i).finite_toSet.isCompact_convexHull ℝ
  refine ⟨⟨?_⟩, ?_⟩
  · rw [hf.isCompact_iff, image_univ, hr]
    exact isCompact_iUnion hK
  · have := lpc_iUnion (fun i => convexHull ℝ (S i : Set E)) (fun _ => convex_convexHull ℝ _)
      fun i => (hK i).isClosed
    exact (hf.toHomeomorph.trans (Homeomorph.setCongr hr)).isOpenEmbedding
      |>.locallyPathConnectedSpace

end General


abbrev eq3 : (Fin (2 + 1) →₀ ℝ) ≃ₗ[ℝ] (Fin (2 + 1) → ℝ) :=
  Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (2 + 1))

def Φ (x : stdPLCircle) : Fin (2 + 1) → ℝ := eq3 (x : Fin (2 + 1) →₀ ℝ)

lemma isEmbedding_Φ : IsEmbedding Φ :=
  ⟨⟨rfl⟩, fun _ _ h => Subtype.ext (eq3.injective h)⟩

lemma continuous_Φ : Continuous Φ := isEmbedding_Φ.continuous

lemma image_hull (s : Finset (Fin (2 + 1) →₀ ℝ)) :
    convexHull ℝ (↑(s.image eq3) : Set (Fin (2 + 1) → ℝ)) = eq3 '' convexHull ℝ (s : Set _) := by
  rw [Finset.coe_image, ← LinearEquiv.coe_toLinearMap, LinearMap.image_convexHull]

lemma Φ_mem_iff (x : stdPLCircle) (s : Finset (Fin (2 + 1) →₀ ℝ)) :
    Φ x ∈ convexHull ℝ (↑(s.image eq3) : Set (Fin (2 + 1) → ℝ)) ↔
      (x : Fin (2 + 1) →₀ ℝ) ∈ convexHull ℝ (s : Set _) := by
  rw [image_hull]
  exact eq3.injective.mem_set_image

lemma range_Φ : range Φ = ⋃ s : (stdSimplexBoundary 2).faces,
    convexHull ℝ (↑(s.1.image eq3) : Set (Fin (2 + 1) → ℝ)) := by
  ext z
  simp only [mem_range, mem_iUnion]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
    exact ⟨⟨s, hs⟩, (Φ_mem_iff x s).2 hx⟩
  · rintro ⟨s, hz⟩
    rw [image_hull] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨⟨w, mem_iUnion₂.2 ⟨s.1, s.2, hw⟩⟩, rfl⟩

lemma coord_cont (j : Fin (2 + 1)) :
    Continuous fun x : stdPLCircle => (x : Fin (2 + 1) →₀ ℝ) j :=
  (continuous_apply j).comp continuous_Φ

lemma joined_vtx (x : stdPLCircle) : Joined (vtx 0) x := by
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
  obtain ⟨T, ⟨⟨j, hj⟩, -⟩, hT⟩ := id hs
  have hjs : Finsupp.single j (1 : ℝ) ∈ s := by
    rw [← hT]; exact Finset.mem_image_of_mem _ hj
  have h1 : Joined (vtx 0) (vtx j) := by
    by_cases h : (0 : Fin (2 + 1)) = j
    · subst h; exact Joined.refl _
    · exact ⟨edge 0 j h⟩
  refine h1.trans ?_
  have hsub : segment ℝ (Φ (vtx j)) (Φ x) ⊆ range Φ := by
    rw [show Φ (vtx j) = eq3 (Finsupp.single j 1) from rfl, Φ, ← LinearEquiv.coe_toLinearMap,
      ← LinearMap.coe_toAffineMap, ← image_segment]
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ convexHull ℝ (s : Set _) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Finset.mem_coe.2 hjs)) hx hw
    exact ⟨⟨w, mem_iUnion₂.2 ⟨s, hs, hw'⟩⟩, rfl⟩
  have key : ∀ a, isEmbedding_Φ.toHomeomorph.symm ⟨Φ a, mem_range_self a⟩ = a :=
    fun a => isEmbedding_Φ.toHomeomorph.symm_apply_eq.2 rfl
  have := (JoinedIn.of_segment_subset hsub).joined_subtype.map
    isEmbedding_Φ.toHomeomorph.symm.continuous
  rwa [key, key] at this

lemma faces_finite : (stdSimplexBoundary 2).faces.Finite :=
  (Set.finite_range fun T : Finset (Fin (2 + 1)) =>
    T.image fun i => Finsupp.single i (1 : ℝ)).subset
    fun _ ⟨T, _, hT⟩ => ⟨T, hT⟩


lemma affine_eq {F : Type} [AddCommGroup F] [Module ℝ F]
    (g : (Fin (2 + 1) →₀ ℝ) →ᵃ[ℝ] F) (v : Fin (2 + 1) →₀ ℝ) :
    g v = ∑ j, v j • (g (Finsupp.single j 1) - g 0) + g 0 := by
  have h1 : ∀ w, g.linear w = g w - g 0 := fun w => by simpa using g.linearMap_vsub w 0
  have hv : v = ∑ j, v j • Finsupp.single j (1 : ℝ) := by
    ext i; simp
  have h2 : g.linear v = ∑ j, v j • g.linear (Finsupp.single j 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]; simp only [map_smul]
  rw [← sub_eq_iff_eq_add, ← h1 v, h2]
  simp only [h1]

lemma continuous_affine {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (Fin (2 + 1) →₀ ℝ) →ᵃ[ℝ] F) :
    Continuous fun x : stdPLCircle => g (x : Fin (2 + 1) →₀ ℝ) := by
  have : (fun x : stdPLCircle => g (x : Fin (2 + 1) →₀ ℝ)) = fun x : stdPLCircle =>
      ∑ j, (x : Fin (2 + 1) →₀ ℝ) j • (g (Finsupp.single j 1) - g 0) + g 0 :=
    funext fun x : stdPLCircle => affine_eq g x.1
  rw [this]
  exact (continuous_finsetSum _ fun j _ => (coord_cont j).smul continuous_const).add
    continuous_const

lemma isClosed_piece (s : Finset (Fin (2 + 1) →₀ ℝ)) :
    IsClosed {x : stdPLCircle | (x : Fin (2 + 1) →₀ ℝ) ∈ convexHull ℝ (s : Set _)} := by
  have : {x : stdPLCircle | (x : Fin (2 + 1) →₀ ℝ) ∈ convexHull ℝ (s : Set _)} =
      Φ ⁻¹' convexHull ℝ (↑(s.image eq3) : Set (Fin (2 + 1) → ℝ)) := by
    ext x; exact (Φ_mem_iff x s).symm
  rw [this]
  exact ((s.image eq3).finite_toSet.isCompact_convexHull ℝ).isClosed.preimage continuous_Φ

lemma param_cont (Y : ExtendedSurface) (i : Y.boundaryIndex) : Continuous (Y.param i) := by
  obtain ⟨-, T, hT, hTs, hg⟩ := Y.param_isPLMap i
  have := hT.to_subtype
  have hf : Continuous fun x =>
      (Y.pl.homeo.symm (Y.param i x) : EuclideanSpace ℝ (Fin Y.pl.N)) := by
    refine (locallyFinite_of_finite fun s : T.faces =>
      {x : stdPLCircle | (x : Fin (2 + 1) →₀ ℝ) ∈ convexHull ℝ (s.1 : Set _)}).continuous
      ?_ (fun s => isClosed_piece s.1) fun s => ?_
    · refine eq_univ_of_forall fun x => ?_
      have hx : (x : Fin (2 + 1) →₀ ℝ) ∈ T.space := by rw [hTs]; exact x.2
      obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨⟨s, hs⟩, hx⟩
    · obtain ⟨g, hg⟩ := hg s.1 s.2
      exact (continuous_affine g).continuousOn.congr fun x hx => hg x hx
  have h2 : Continuous fun x => Y.pl.homeo.symm (Y.param i x) := continuous_induced_rng.2 hf
  convert Y.pl.homeo.continuous.comp h2 using 1
  funext x
  exact (Y.pl.homeo.apply_symm_apply _).symm

end SurfaceTopology

open DijkgraafWitten.SurfaceTopology in
theorem surfTop0 : SurfTop0 := by
  intro Y
  have := Y.pl.isCombinatorialManifoldWithBoundary.1.to_subtype
  obtain ⟨h1, h2⟩ : CompactSpace Y.pl.complex.space ∧
      LocallyPathConnectedSpace Y.pl.complex.space := polyTop IsEmbedding.subtypeVal
    (fun s : Y.pl.complex.faces => s.1)
    (by rw [Subtype.range_coe]; exact biUnion_eq_iUnion _ _)
  exact ⟨Y.pl.homeo.compactSpace, Y.pl.homeo.symm.isEmbedding.t2Space,
    Y.pl.homeo.symm.isOpenEmbedding.locallyPathConnectedSpace, param_cont Y⟩

open DijkgraafWitten.SurfaceTopology in
theorem circTop' : CircTop := by
  have := faces_finite.to_subtype
  obtain ⟨h1, h2⟩ := polyTop isEmbedding_Φ _ range_Φ
  exact ⟨h1, isEmbedding_Φ.t2Space, ⟨⟨vtx 0⟩, fun x y => (joined_vtx x).symm.trans (joined_vtx y)⟩,
    h2⟩


namespace SurfaceTopology.Circles

lemma vtx_apply (j i : Fin (2 + 1)) :
    ((vtx j : stdPLCircle) : Fin (2 + 1) →₀ ℝ) i = if j = i then 1 else 0 := by
  simp [vtx, Finsupp.single_apply]

lemma vtx_ne {j k : Fin (2 + 1)} (hjk : j ≠ k) : vtx j ≠ vtx k := fun h => by
  have := congrArg (fun x : stdPLCircle => (x : Fin (2 + 1) →₀ ℝ) j) h
  simp [vtx_apply, Ne.symm hjk] at this

lemma edge_ne_vtx {i k j : Fin (2 + 1)} (hik : i ≠ k) (hji : j ≠ i) (hjk : j ≠ k)
    (t : unitInterval) : edge i k hik t ≠ vtx j := fun h => by
  have := congrArg (fun x : stdPLCircle => (x : Fin (2 + 1) →₀ ℝ) j) h
  simp only [vtx_apply] at this
  change (AffineMap.lineMap (Finsupp.single i (1 : ℝ)) (Finsupp.single k (1 : ℝ)) (t : ℝ) :
    Fin (2 + 1) →₀ ℝ) j = 1 at this
  simp [AffineMap.lineMap_apply_module, hji.symm, hjk.symm] at this

lemma mid_absurd (f : stdPLCircle → ℝ) (hf : Continuous f) (hinj : Function.Injective f)
    (i j k : Fin (2 + 1)) (hik : i ≠ k) (hji : j ≠ i) (hjk : j ≠ k)
    (h : f (vtx i) ≤ f (vtx j) ∧ f (vtx j) ≤ f (vtx k)) : False := by
  have hc : Continuous (f ∘ edge i k hik) := hf.comp (edge i k hik).continuous
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hc (show f (vtx j) ∈ _ by
    simpa [Function.comp_def] using h)
  exact edge_ne_vtx hik hji hjk t (hinj ht)

lemma no_inj (f : stdPLCircle → ℝ) (hf : Continuous f) (hinj : Function.Injective f) :
    False := by
  have h01 : f (vtx 0) ≠ f (vtx 1) := fun h => vtx_ne (by decide) (hinj h)
  have h12 : f (vtx 1) ≠ f (vtx 2) := fun h => vtx_ne (by decide) (hinj h)
  have h02 : f (vtx 0) ≠ f (vtx 2) := fun h => vtx_ne (by decide) (hinj h)
  have M := mid_absurd f hf hinj
  rcases lt_or_gt_of_ne h01 with _ | _ <;> rcases lt_or_gt_of_ne h12 with _ | _ <;>
    rcases lt_or_gt_of_ne h02 with _ | _ <;>
    first
    | exact M 0 1 2 (by decide) (by decide) (by decide) ⟨by linarith, by linarith⟩
    | exact M 2 1 0 (by decide) (by decide) (by decide) ⟨by linarith, by linarith⟩
    | exact M 1 0 2 (by decide) (by decide) (by decide) ⟨by linarith, by linarith⟩
    | exact M 2 0 1 (by decide) (by decide) (by decide) ⟨by linarith, by linarith⟩
    | exact M 0 2 1 (by decide) (by decide) (by decide) ⟨by linarith, by linarith⟩
    | exact M 1 2 0 (by decide) (by decide) (by decide) ⟨by linarith, by linarith⟩

variable (Y : ExtendedSurface)

def gmap (i : Y.boundaryIndex) (t : stdPLCircle) : EuclideanSpace ℝ (Fin Y.pl.N) :=
  (Y.pl.homeo.symm (Y.param i t) : EuclideanSpace ℝ (Fin Y.pl.N))

def Vx : Set (EuclideanSpace ℝ (Fin Y.pl.N)) :=
  {v | ∃ s ∈ (Y.pl.complex.boundary 2).faces, v ∈ s}

lemma faces_finite : (Y.pl.complex.boundary 2).faces.Finite :=
  Y.pl.isCombinatorialManifoldWithBoundary.1.subset fun _ h => h.1

lemma Vx_finite : (Vx Y).Finite := by
  have : Vx Y = ⋃ s ∈ (Y.pl.complex.boundary 2).faces, (s : Set _) := by
    ext v; simp [Vx]
  rw [this]
  exact (faces_finite Y).biUnion fun s _ => s.finite_toSet

lemma card_le {s : Finset (EuclideanSpace ℝ (Fin Y.pl.N))}
    (hs : s ∈ (Y.pl.complex.boundary 2).faces) : s.card ≤ 2 := by
  obtain ⟨-, u, -, hsu, hu, -⟩ := hs
  exact (Finset.card_le_card hsu).trans hu.le

lemma gmap_mem (i : Y.boundaryIndex) (t : stdPLCircle) :
    gmap Y i t ∈ (Y.pl.complex.boundary 2).space := by
  have : Y.param i t ∈ ⋃ j, range (Y.param j) := mem_iUnion.2 ⟨i, t, rfl⟩
  rw [Y.iUnion_range_param] at this
  obtain ⟨x, hx, hxe⟩ := this
  rw [gmap, ← hxe, Homeomorph.symm_apply_apply]
  exact hx

lemma gmap_inj (i : Y.boundaryIndex) : Function.Injective (gmap Y i) := fun _ _ h =>
  Y.param_injective i (Y.pl.homeo.symm.injective (Subtype.ext h))

lemma gmap_cont (h1 : SurfTop0) (i : Y.boundaryIndex) : Continuous (gmap Y i) :=
  continuous_subtype_val.comp (Y.pl.homeo.symm.continuous.comp ((h1 Y).2.2.2 i))

lemma inter_hull {s s' : Finset (EuclideanSpace ℝ (Fin Y.pl.N))}
    (hs : s ∈ (Y.pl.complex.boundary 2).faces) (hs' : s' ∈ (Y.pl.complex.boundary 2).faces)
    (hne : s ≠ s') {x : EuclideanSpace ℝ (Fin Y.pl.N)} (hx : x ∈ convexHull ℝ (s : Set _))
    (hx' : x ∈ convexHull ℝ (s' : Set _)) : x ∈ Vx Y := by
  have hx2 := (Y.pl.complex.boundary 2).inter_subset_convexHull hs hs' ⟨hx, hx'⟩
  rw [← Finset.coe_inter] at hx2
  have hcard : (s ∩ s').card ≤ 1 := by
    by_contra hc
    push Not at hc
    have e1 : s ∩ s' = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by linarith [card_le Y hs])
    have e2 : s ∩ s' = s' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by linarith [card_le Y hs'])
    exact hne (e1.symm.trans e2)
  obtain ⟨v, hv⟩ : (s ∩ s').Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    simp [hc] at hx2
  have hsub : ((s ∩ s' : Finset _) : Set (EuclideanSpace ℝ (Fin Y.pl.N))) ⊆ {v} := by
    intro w hw
    exact Finset.card_le_one.1 hcard w hw v hv
  have := convexHull_mono (𝕜 := ℝ) hsub hx2
  rw [convexHull_singleton, mem_singleton_iff] at this
  exact ⟨s, hs, this ▸ (Finset.mem_inter.1 hv).1⟩

lemma seg_sub {n : ℕ} {p q x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ segment ℝ p q) :
    ∃ b : ℝ, x - p = b • (q - p) := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hx
  refine ⟨b, ?_⟩
  obtain rfl : a = 1 - b := by linarith
  module

lemma seg_inj {n : ℕ} {p q x y : EuclideanSpace ℝ (Fin n)} (hpq : p ≠ q)
    (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p q)
    (h : inner ℝ (x - p) (q - p) = inner ℝ (y - p) (q - p)) : x = y := by
  obtain ⟨b, hb⟩ := seg_sub hx
  obtain ⟨b', hb'⟩ := seg_sub hy
  rw [hb, hb', real_inner_smul_left, real_inner_smul_left] at h
  have hne : inner ℝ (q - p) (q - p) ≠ 0 := fun h0 =>
    hpq (sub_eq_zero.1 (inner_self_eq_zero.1 h0)).symm
  have := mul_right_cancel₀ hne h
  rw [this] at hb
  exact sub_left_injective (hb.trans hb'.symm)

lemma hits_vertex (h1 : SurfTop0) (h2 : CircTop) (i : Y.boundaryIndex) :
    ∃ t, gmap Y i t ∈ Vx Y := by
  by_contra hno
  push Not at hno
  have : PathConnectedSpace stdPLCircle := h2.2.2.1
  set F := (Y.pl.complex.boundary 2).faces
  let C : Finset (EuclideanSpace ℝ (Fin Y.pl.N)) → Set stdPLCircle :=
    fun s => gmap Y i ⁻¹' convexHull ℝ (s : Set _)
  have hC : ∀ s, IsClosed (C s) := fun s =>
    (s.finite_toSet.isClosed_convexHull ℝ).preimage (gmap_cont Y h1 i)
  obtain ⟨s0, hs0, ht0⟩ := mem_space_iff.1 (gmap_mem Y i (vtx 0))
  have hcompl : (C s0)ᶜ = ⋃ s ∈ {s | s ∈ F ∧ s ≠ s0}, C s := by
    ext t
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro ht
      obtain ⟨s, hs, hts⟩ := mem_space_iff.1 (gmap_mem Y i t)
      exact ⟨s, ⟨hs, fun h => ht (h ▸ hts)⟩, hts⟩
    · rintro ⟨s, ⟨hs, hne⟩, hts⟩ ht
      exact hno t (inter_hull Y hs hs0 hne hts ht)
  have hcl : IsClopen (C s0) := ⟨hC s0, by
    rw [← isClosed_compl_iff, hcompl]
    exact ((faces_finite Y).subset fun _ h => h.1).isClosed_biUnion fun s _ => hC s⟩
  have huniv := hcl.eq_univ ⟨vtx 0, ht0⟩
  have hc1 : s0.card ≠ 1 := by
    intro h
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.coe_singleton, convexHull_singleton] at ht0
    exact hno _ ⟨{v}, hs0, Finset.mem_singleton.2 ht0⟩
  have hc0 : 0 < s0.card :=
    Finset.card_pos.2 ((Y.pl.complex.boundary 2).nonempty_of_mem_faces hs0)
  have hc2 : s0.card = 2 := by have := card_le Y hs0; omega
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hc2
  have hseg : ∀ t, gmap Y i t ∈ segment ℝ p q := fun t => by
    have := Set.eq_univ_iff_forall.1 huniv t
    simpa [C, convexHull_pair] using this
  refine no_inj (fun t => inner ℝ (gmap Y i t - p) (q - p))
    (((gmap_cont Y h1 i).sub continuous_const).inner continuous_const) fun a b h => ?_
  exact gmap_inj Y i (seg_inj hpq (hseg a) (hseg b) h)

end SurfaceTopology.Circles

namespace SurfaceTopology.Circles
theorem finIdx (h1 : SurfTop0) (h2 : CircTop) : FinIdx := fun Y => by
  choose t ht using fun i => hits_vertex Y h1 h2 i
  have : Finite (Vx Y) := (Vx_finite Y).to_subtype
  refine Finite.of_injective (fun i => (⟨gmap Y i (t i), ht i⟩ : Vx Y)) ?_
  intro i j hij
  by_contra hne
  have h' : gmap Y i (t i) = gmap Y j (t j) :=
    congrArg (fun x : Vx Y => (x : EuclideanSpace ℝ (Fin Y.pl.N))) hij
  have heq : Y.param i (t i) = Y.param j (t j) :=
    Y.pl.homeo.symm.injective (Subtype.ext h')
  exact Set.disjoint_left.1 (Y.param_disjoint hne) ⟨t i, rfl⟩ (heq ▸ ⟨t j, rfl⟩)
end SurfaceTopology.Circles

namespace SurfaceTopology.Circles
theorem surfTop (h1 : SurfTop0) (h3 : FinIdx) : SurfTop := fun Y =>
  ⟨(h1 Y).1, (h1 Y).2.1, (h1 Y).2.2.1, h3 Y, (h1 Y).2.2.2⟩

end SurfaceTopology.Circles

end DijkgraafWitten

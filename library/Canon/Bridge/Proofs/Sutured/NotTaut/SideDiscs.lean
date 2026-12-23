/-
The components of a side of the sutures as surfaces, and those that are discs.
-/
import Canon.Bridge.Proofs.Surface.EulerChar
import Canon.Bridge.Proofs.Sutured.NotTaut.BorderedPart
import Canon.Bridge.Proofs.Topology.GraphCoverEuler
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.DiscClassification
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# The components of a side

A component of a side is a bordered part of the boundary.  If every component of the boundary
meets an annulus then the side has a complexity and an Euler characteristic, which differ by the
number of discs, and every disc component has exactly one edge.  A component is a disc as soon as
one of its edges is null homotopic in the side.

## Main results

* `Sutured.SuturedManifold.IsSide.isBorderedPart`: components are bordered parts.
* `Sutured.SuturedManifold.IsSide.exists_hasChiMinus`: complexity and Euler characteristic.
* `Sutured.SuturedManifold.IsSide.exists_disc_union_band`: a disc with a band of its collar.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- A loop of a component of a set that is null homotopic in the set is so in the component. -/
theorem nullhomotopic_connectedComponentIn {X : Type*} [TopologicalSpace X] {P : Set X} {x : X}
    {f : C(Circle, connectedComponentIn P x)}
    (hf : ((⟨inclusion (connectedComponentIn_subset P x),
      continuous_inclusion _⟩ : C(connectedComponentIn P x, P)).comp f).Nullhomotopic) :
    f.Nullhomotopic := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  have hsub : ∀ p, (H p : X) ∈ connectedComponentIn P x := fun p => by
    have h0 : (H (0, 1) : X) = (f 1 : X) := congrArg Subtype.val (H.apply_zero 1)
    have hr : IsPreconnected (range fun q => (H q : X)) :=
      isPreconnected_range (continuous_subtype_val.comp H.continuous)
    refine (connectedComponentIn_eq (f 1).2).superset ?_
    rw [← h0]
    exact hr.subset_connectedComponentIn (mem_range_self (0, (1 : Circle)))
      (range_subset_iff.2 fun q => (H q).2) (mem_range_self p)
  refine ⟨⟨y, ?_⟩, ⟨{ toFun := fun p => ⟨H p, hsub p⟩
                      continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
                      map_zero_left := fun z => Subtype.ext (congrArg Subtype.val (H.apply_zero z) :)
                      map_one_left := fun z => Subtype.ext (congrArg Subtype.val (H.apply_one z) :) }⟩⟩
  have h1 := hsub (1, 1)
  rwa [show (H (1, 1) : X) = y from congrArg Subtype.val (H.apply_one 1)] at h1

/-- The circle at height `t` in a collar. -/
def levelLoop (i : Fin γ.numAnnuli) (t : ℝ) : C(Circle, M) :=
  ⟨fun z => γ.collar i (z, t), (γ.collar i).contMDiff.continuous.comp (by fun_prop)⟩

/-- The circles of a collar are homotopic. -/
theorem levelLoop_homotopic (i : Fin γ.numAnnuli) (t t' : ℝ) :
    (γ.levelLoop i t).Homotopic (γ.levelLoop i t') :=
  ⟨{ toFun := fun p => γ.collar i (p.2, (1 - (p.1 : ℝ)) * t + (p.1 : ℝ) * t')
     continuous_toFun := (γ.collar i).contMDiff.continuous.comp (by fun_prop)
     map_zero_left := fun z => by simp [levelLoop]
     map_one_left := fun z => by simp [levelLoop] }⟩

theorem levelLoop_nullhomotopic_congr {i : Fin γ.numAnnuli} {t : ℝ} (t' : ℝ)
    (h : (γ.levelLoop i t).Nullhomotopic) : (γ.levelLoop i t').Nullhomotopic :=
  h.imp fun _ hy => (γ.levelLoop_homotopic i t' t).trans hy

namespace IsSide

variable {γ} {σ : ℝ} {P : Set M} (hP : γ.IsSide σ P)

include hP

/-- The edge of a side in a collar. -/
def edgeLoop (i : Fin γ.numAnnuli) : C(Circle, P) :=
  ⟨fun z => ⟨γ.collar i (z, σ), hP.mem_edge i z⟩, (γ.levelLoop i σ).continuous.subtype_mk _⟩

/-- The part of a collar in a side lies in the component of the edge. -/
theorem collar_mem_component {i : Fin γ.numAnnuli} {p : Circle × ℝ} (hp : 1 ≤ σ * p.2) :
    γ.collar i p ∈ connectedComponentIn P (γ.collar i (1, σ)) := by
  let A : Set (Circle × ℝ) := univ ×ˢ ((fun t => σ * t) ⁻¹' Ici 1)
  have hA : IsPreconnected (γ.collar i '' A) :=
    (isPreconnected_univ.prod ((convex_Ici (1 : ℝ)).linear_preimage
      (σ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))).isPreconnected).image _
      (γ.collar i).contMDiff.continuous.continuousOn
  exact hA.subset_connectedComponentIn ⟨(1, σ), ⟨trivial, hP.sq_eq_one.ge⟩, rfl⟩
    (by rintro _ ⟨q, hq, rfl⟩; exact (hP.mem_iff i q).2 hq.2) ⟨p, ⟨trivial, hp⟩, rfl⟩

theorem edge_mem_component (i : Fin γ.numAnnuli) (z : Circle) :
    γ.collar i (z, σ) ∈ connectedComponentIn P (γ.collar i (1, σ)) :=
  hP.collar_mem_component hP.sq_eq_one.ge

/-- A component is a neighbourhood in the boundary of its points off the annuli. -/
theorem mem_nhds_connectedComponentIn {x y : M} (hy : y ∈ connectedComponentIn P x)
    (ha : y ∉ γ.annuli) : connectedComponentIn P x ∈ 𝓝[(𝓡∂ 3).boundary M] y := by
  have := hP.locallyConnectedSpace
  have hyP : y ∈ P := connectedComponentIn_subset P x hy
  refine nhdsWithin_le_of_mem (hP.mem_nhds_boundary y hyP ha) ?_
  rw [connectedComponentIn_eq hy, ← preimage_coe_mem_nhds_subtype (a := ⟨y, hyP⟩),
    connectedComponentIn_eq_image hyP, preimage_image_eq _ Subtype.val_injective]
  exact isOpen_connectedComponent.mem_nhds mem_connectedComponent

/-- **Components of a side are bordered parts.** -/
theorem isBorderedPart {x : M} (hx : x ∈ P) :
    γ.IsBorderedPart σ 1 {i | γ.collar i (1, σ) ∈ connectedComponentIn P x}
      (connectedComponentIn P x) where
  sq_eq_one := hP.sq_eq_one
  isCompact := by
    rw [connectedComponentIn_eq_image hx]
    have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  isConnected := ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  subset_boundary := (connectedComponentIn_subset _ _).trans hP.subset_boundary
  mem_iff i hi p := ⟨fun h => (hP.mem_iff i p).1 (connectedComponentIn_subset _ _ h),
    fun h => by rw [connectedComponentIn_eq hi]; exact hP.collar_mem_component h⟩
  mem_nhds_or y hy := by
    by_cases ha : y ∈ γ.annuli
    · obtain ⟨i, z, rfl⟩ :=
        hP.exists_eq_collar_of_mem_annuli (connectedComponentIn_subset _ _ hy) ha
      refine .inr ⟨i, ?_, z, by rw [mul_one]⟩
      show γ.collar i (1, σ) ∈ connectedComponentIn P x
      rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq (hP.edge_mem_component i z)]
      exact mem_connectedComponentIn (hP.mem_edge i 1)
    · exact .inl (hP.mem_nhds_connectedComponentIn hy ha)

/-- A component has some type with at least one boundary circle. -/
theorem exists_isOfType_component
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    {x : M} (hx : x ∈ P) :
    ∃ g n, 1 ≤ n ∧ Surface.IsOfType ↥(connectedComponentIn P x) g n 0 := by
  obtain ⟨g, n, ht, hn, -⟩ := (hP.isBorderedPart hx).exists_isOfType
  obtain ⟨i, z, hiz⟩ := hP.exists_collar_mem_connectedComponentIn hb hx
  refine ⟨g, n, hn ⟨i, ?_⟩, ht⟩
  show γ.collar i (1, σ) ∈ connectedComponentIn P x
  rw [connectedComponentIn_eq hiz, ← connectedComponentIn_eq (hP.edge_mem_component i z)]
  exact mem_connectedComponentIn (hP.mem_edge i 1)

/-- A disc component has only one edge. -/
theorem eq_of_mem_disc {i j : Fin γ.numAnnuli}
    (hd : Nonempty (connectedComponentIn P (γ.collar i (1, σ)) ≃ₜ closedBall (0 : ℂ) 1))
    (hj : γ.collar j (1, σ) ∈ connectedComponentIn P (γ.collar i (1, σ))) : j = i :=
  hd.elim fun e => (hP.isBorderedPart (hP.mem_edge i 1)).eq_of_homeomorph_closedBall e hj
    (mem_connectedComponentIn (hP.mem_edge i 1))

/-- An edge of a disc component is null homotopic in `M`. -/
theorem levelLoop_nullhomotopic_of_disc {i : Fin γ.numAnnuli}
    (hd : Nonempty (connectedComponentIn P (γ.collar i (1, σ)) ≃ₜ closedBall (0 : ℂ) 1))
    (t : ℝ) : (γ.levelLoop i t).Nullhomotopic := by
  obtain ⟨e⟩ := hd
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let l : C(Circle, connectedComponentIn P (γ.collar i (1, σ))) :=
    ⟨fun z => ⟨γ.collar i (z, σ), hP.edge_mem_component i z⟩,
      (γ.levelLoop i σ).continuous.subtype_mk _⟩
  have : ContractibleSpace (connectedComponentIn P (γ.collar i (1, σ))) :=
    e.contractibleSpace
  exact γ.levelLoop_nullhomotopic_congr t
    (((id_nullhomotopic _).comp_left l).comp_right
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(connectedComponentIn P (γ.collar i (1, σ)), M)))

/-- A component with an edge that is null homotopic in the side is a disc. -/
theorem nonempty_homeomorph_closedBall_of_nullhomotopic {i : Fin γ.numAnnuli}
    (h : (hP.edgeLoop i).Nullhomotopic) :
    Nonempty (connectedComponentIn P (γ.collar i (1, σ)) ≃ₜ closedBall (0 : ℂ) 1) := by
  have hQ := hP.isBorderedPart (hP.mem_edge i 1)
  have hi : i ∈ {j | γ.collar j (1, σ) ∈ connectedComponentIn P (γ.collar i (1, σ))} :=
    mem_connectedComponentIn (hP.mem_edge i 1)
  obtain ⟨f, hf, hr, -⟩ := hQ.exists_disc hi (nullhomotopic_connectedComponentIn (by
    convert h using 1
    ext z
    simp [IsBorderedPart.circle, edgeLoop]
    rfl))
  exact ⟨(hf.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-- A disc component with the band `a ≤ σ t ≤ 1` of its collar is a bordered part. -/
theorem isBorderedPart_union_band {i : Fin γ.numAnnuli}
    (hd : Nonempty (connectedComponentIn P (γ.collar i (1, σ)) ≃ₜ closedBall (0 : ℂ) 1))
    {a : ℝ} (ha : a ≤ 1) :
    γ.IsBorderedPart σ a {i}
      (connectedComponentIn P (γ.collar i (1, σ)) ∪
        γ.collar i '' (univ ×ˢ ((fun t => σ * t) '' Icc a 1))) := by
  set K := connectedComponentIn P (γ.collar i (1, σ))
  set W := (fun t => σ * t) '' Icc a 1
  have hK := hP.isBorderedPart (hP.mem_edge i 1)
  have hi : γ.collar i (1, σ) ∈ K := mem_connectedComponentIn (hP.mem_edge i 1)
  have hσ := hP.sq_eq_one
  have hW : ∀ t, t ∈ W ↔ a ≤ σ * t ∧ σ * t ≤ 1 := fun t => by
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [← mul_assoc, hσ, one_mul]
      exact hs
    · exact fun h => ⟨σ * t, h, show σ * (σ * t) = t by rw [← mul_assoc, hσ, one_mul]⟩
  have hWc : IsPreconnected W := isPreconnected_Icc.image _ (by fun_prop)
  have hmem : ∀ p, γ.collar i p ∈ K ∪ γ.collar i '' (univ ×ˢ W) ↔ a ≤ σ * p.2 := fun p => by
    constructor
    · rintro (h | ⟨q, hq, hqp⟩)
      · linarith [(hK.mem_iff i hi p).1 h]
      · rw [← (γ.collar_isEmbedding i).injective hqp]
        exact ((hW _).1 hq.2).1
    · intro h
      rcases le_total 1 (σ * p.2) with h1 | h1
      · exact .inl ((hK.mem_iff i hi p).2 h1)
      · exact .inr ⟨p, ⟨trivial, (hW _).2 ⟨h, h1⟩⟩, rfl⟩
  refine ⟨hσ, hK.isCompact.union
    ((isCompact_univ.prod (isCompact_Icc.image (by fun_prop))).image
      (γ.collar i).contMDiff.continuous), ?_, ?_,
    fun j hj => by obtain rfl := hj; exact hmem, fun y hy => ?_⟩
  · have hσW : σ ∈ W := ⟨1, ⟨ha, le_rfl⟩, mul_one σ⟩
    exact hK.isConnected.union ⟨γ.collar i (1, σ), hi, ⟨(1, σ), ⟨trivial, hσW⟩, rfl⟩⟩
      ⟨⟨_, mem_image_of_mem _ (show ((1 : Circle), σ) ∈ univ ×ˢ W from ⟨trivial, hσW⟩)⟩,
        (isPreconnected_univ.prod hWc).image _ (γ.collar i).contMDiff.continuous.continuousOn⟩
  · exact union_subset hK.subset_boundary ((image_subset_range _ _).trans (γ.collar_subset i))
  · by_cases hyK : y ∈ K ∧ y ∉ γ.annuli
    · exact .inl (Filter.mem_of_superset (hP.mem_nhds_connectedComponentIn hyK.1 hyK.2)
        subset_union_left)
    -- the point is in the collar
    obtain ⟨p, rfl⟩ : ∃ p, γ.collar i p = y := by
      rcases hy with hy | ⟨p, -, rfl⟩
      · obtain ⟨j, z, rfl⟩ := hP.exists_eq_collar_of_mem_annuli
          (connectedComponentIn_subset _ _ hy) (by_contra fun ha => hyK ⟨hy, ha⟩)
        obtain rfl : j = i := hP.eq_of_mem_disc hd (by
          show γ.collar j (1, σ) ∈ K
          rw [show K = _ from connectedComponentIn_eq hy,
            ← connectedComponentIn_eq (hP.edge_mem_component j z)]
          exact mem_connectedComponentIn (hP.mem_edge j 1))
        exact ⟨_, rfl⟩
      · exact ⟨p, rfl⟩
    rcases ((hmem p).1 hy).lt_or_eq with hlt | heq
    · left
      let κ : Circle × ℝ → (𝓡∂ 3).boundary M := fun q =>
        ⟨γ.collar i q, γ.collar_subset i (mem_range_self q)⟩
      have hκ : IsOpenEmbedding κ := γ.isOpenEmbedding_collar i
      have h1 : κ '' {q | a < σ * q.2} ∈ 𝓝 (κ p) :=
        (hκ.isOpenMap _ (isOpen_lt continuous_const (by fun_prop))).mem_nhds ⟨p, hlt, rfl⟩
      refine Filter.mem_of_superset (mem_nhds_subtype_iff_nhdsWithin.1 h1) ?_
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact (hmem q).2 (show a < σ * q.2 from hq).le
    · refine .inr ⟨i, rfl, p.1, ?_⟩
      rw [show σ * a = p.2 by rw [heq, ← mul_assoc, hσ, one_mul]]

/-- The band `-1 ≤ σ t ≤ 1` is the annulus. -/
theorem image_Icc_eq : (fun t => σ * t) '' Icc (-1 : ℝ) 1 = Icc (-1) 1 := by
  rcases mul_self_eq_one_iff.1 hP.sq_eq_one with rfl | rfl <;> simp

/-- A disc component with such a band is an embedded disc whose rim is the end of the band. -/
theorem exists_disc_union_band {i : Fin γ.numAnnuli}
    (hd : Nonempty (connectedComponentIn P (γ.collar i (1, σ)) ≃ₜ closedBall (0 : ℂ) 1))
    {a : ℝ} (ha : a ≤ 1) :
    ∃ f : closedBall (0 : ℂ) 1 → M, IsEmbedding f ∧
      range f = connectedComponentIn P (γ.collar i (1, σ)) ∪
        γ.collar i '' (univ ×ˢ ((fun t => σ * t) '' Icc a 1)) ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = range fun z => γ.collar i (z, σ * a) := by
  have hQ := hP.isBorderedPart_union_band hd ha
  refine hQ.exists_disc rfl ?_
  obtain ⟨e⟩ := hd
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (connectedComponentIn P (γ.collar i (1, σ))) := e.contractibleSpace
  let l : C(Circle, connectedComponentIn P (γ.collar i (1, σ))) :=
    ⟨fun z => ⟨γ.collar i (z, σ), hP.edge_mem_component i z⟩,
      (γ.levelLoop i σ).continuous.subtype_mk _⟩
  have hom : (hQ.circle rfl).Homotopic
      ((⟨inclusion subset_union_left, continuous_inclusion _⟩ :
        C(connectedComponentIn P (γ.collar i (1, σ)), _)).comp l) :=
    ⟨{ toFun := fun q => ⟨γ.collar i (q.2, σ * ((1 - (q.1 : ℝ)) * a + (q.1 : ℝ))),
        (hQ.mem_iff i rfl _).2 (by
          show a ≤ σ * (σ * _)
          rw [← mul_assoc σ σ, hP.sq_eq_one, one_mul]
          nlinarith [q.1.2.1])⟩
       continuous_toFun :=
        ((γ.collar i).contMDiff.continuous.comp (by fun_prop)).subtype_mk _
       map_zero_left := fun z => Subtype.ext (by simp [IsBorderedPart.circle])
       map_one_left := fun z => Subtype.ext (by simp [l]; rfl) }⟩
  exact (((id_nullhomotopic _).comp_left l).comp_right _).imp fun _ hy => hom.trans hy

open Classical in
/-- **Complexity and Euler characteristic of a side.** -/
theorem exists_hasChiMinus
    (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    {J : Finset (Fin γ.numAnnuli)}
    (hJ : ∀ i, i ∈ J ↔
      Nonempty (connectedComponentIn P (γ.collar i (1, σ)) ≃ₜ closedBall (0 : ℂ) 1)) :
    ∃ c : ℕ, Surface.HasChiMinus ↥P c ∧ Canon.HasEulerChar ↥P (-(c : ℤ) + J.card) := by
  have := hP.locallyConnectedSpace
  let comp : Fin γ.numAnnuli → Set M := fun i => connectedComponentIn P (γ.collar i (1, σ))
  let S : Finset (Set M) := Finset.univ.image comp
  have hS : ∀ s : S, ∃ i, comp i = s := fun s => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 s.2
    exact ⟨i, hi⟩
  choose k hk using hS
  choose g n hn htype using fun s : S =>
    hP.exists_isOfType_component hb (hP.mem_edge (k s) 1)
  let C : S → Set P := fun s => Subtype.val ⁻¹' (s : Set M)
  have hCk : ∀ s, C s = connectedComponent (⟨_, hP.mem_edge (k s) 1⟩ : P) := fun s => by
    show Subtype.val ⁻¹' (s : Set M) = _
    rw [← hk s]
    simp only [comp, connectedComponentIn_eq_image (hP.mem_edge (k s) 1)]
    exact preimage_image_eq _ Subtype.val_injective
  have hopen : ∀ s, IsOpen (C s) := fun s => hCk s ▸ isOpen_connectedComponent
  have hdisj : Pairwise fun s t => Disjoint (C s) (C t) := fun s t hst => disjoint_left.2
    fun y hys hyt => hst (Subtype.ext (by
      have hs : (y : M) ∈ comp (k s) := (hk s).symm ▸ hys
      have ht : (y : M) ∈ comp (k t) := (hk t).symm ▸ hyt
      rw [← hk s, ← hk t]
      exact (connectedComponentIn_eq hs).trans (connectedComponentIn_eq ht).symm))
  have hcover : ⋃ s, C s = univ := eq_univ_of_forall fun y => by
    obtain ⟨i, z, hiz⟩ := hP.exists_collar_mem_connectedComponentIn hb y.2
    refine mem_iUnion.2 ⟨⟨comp i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, ?_⟩
    show (y : M) ∈ comp i
    simp only [comp]
    rw [connectedComponentIn_eq (hP.edge_mem_component i z), ← connectedComponentIn_eq hiz]
    exact mem_connectedComponentIn y.2
  have hty : ∀ s, Surface.IsOfType ↥(C s) (g s) (n s) 0 := fun s => by
    refine (htype s).of_homeomorph ((Homeomorph.setCongr (hk s)).trans
      ((IsEmbedding.subtypeVal.homeomorphImage (C s)).trans (Homeomorph.setCongr ?_)).symm)
    refine image_preimage_eq_of_subset ?_
    rw [← hk s, Subtype.range_coe]
    exact connectedComponentIn_subset _ _
  have hdisc : ∀ s : S,
      Nonempty ((s : Set M) ≃ₜ closedBall (0 : ℂ) 1) ↔ g s = 0 ∧ n s = 1 := fun s => by
    constructor
    · rintro ⟨e⟩
      obtain ⟨h1, h2, -⟩ := (htype s).type_unique (Surface.isOfType_closedBall_complex.of_homeomorph
        ((Homeomorph.setCongr (hk s)).trans e).symm)
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have ht : Surface.IsOfType ↥(comp (k s)) 0 1 0 := by
        have := htype s
        rwa [h1, h2] at this
      obtain ⟨e⟩ := ht.nonempty_homeomorph_closedBall
      exact ⟨((Homeomorph.setCongr (hk s)).symm.trans e).trans
        Complex.closedBallHomeomorphEuclidean.symm⟩
  refine ⟨_, Surface.hasChiMinus_of_fintype C g n hopen hdisj hcover hty, ?_⟩
  have hχ := Canon.HasEulerChar.biUnion_finset Finset.univ (fun s _ => hopen s)
    (fun s _ t _ hst => hdisj hst) fun s _ => (hty s).hasEulerChar
  have hU : (⋃ s ∈ (Finset.univ : Finset S), C s) = univ := by simpa using hcover
  have hP' := hχ.of_homeomorph ((Homeomorph.setCongr hU).trans (Homeomorph.Set.univ P))
  -- the discs
  let D : Finset S := Finset.univ.filter fun s => g s = 0 ∧ n s = 1
  have hDJ : D.card = J.card := by
    refine (Finset.card_bij (fun i _ => (⟨comp i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : S))
      (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hdisc _).1 ((hJ i).1 hi)⟩)
      (fun i hi j _ hij => ?_) fun s hs => ⟨k s, ?_, Subtype.ext (hk s)⟩).symm
    · have e : comp i = comp j := congrArg Subtype.val hij
      refine (hP.eq_of_mem_disc ((hJ i).1 hi) ?_).symm
      show γ.collar j (1, σ) ∈ comp i
      rw [e]
      exact mem_connectedComponentIn (hP.mem_edge j 1)
    · refine (hJ _).2 ?_
      obtain ⟨e⟩ := (hdisc s).2 (Finset.mem_filter.1 hs).2
      exact ⟨(Homeomorph.setCongr (hk s)).trans e⟩
  convert hP' using 1
  rw [← hDJ, Nat.cast_sum, Finset.natCast_card_filter, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := hn s
  simp only [Surface.chiMinusOfType]
  split_ifs <;> omega

end IsSide

end Sutured.SuturedManifold

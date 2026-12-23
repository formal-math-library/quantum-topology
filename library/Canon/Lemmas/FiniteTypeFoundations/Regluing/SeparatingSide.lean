/-
The side of a separating band away from the boundary circle.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Basic
import Canon.Lemmas.FiniteTypeFoundations.Regluing.TwoSided
import Canon.Lemmas.FiniteTypeFoundations.Torelli.SeparatingTwist
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact

/-!
# The side of a separating band

Let a surface with one boundary circle be embedded in the surface of a Heegaard splitting and let
the core of a band separate it.  The side of the core which misses the boundary circle is open and
path connected in the Heegaard surface, has the core as frontier and is not dense.

## Main results

* `isPreconnected_boundary`: a surface of type `(g, 1, 0)` has a connected boundary;
* `exists_side_of_separating`: the side.
-/

open Set Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

/-- A continuous function on a connected space has connected sublevel set below zero when a
preconnected strip in it contains the sublevel set near the zero set. -/
theorem isPreconnected_sublevel {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {u : X → ℝ} (hu : Continuous u) {W L : Set X} (hW : IsOpen W) (hCW : u ⁻¹' {0} ⊆ W)
    (hL : _root_.IsPreconnected L) (hLu : L ⊆ u ⁻¹' Iio 0) (hWL : W ∩ u ⁻¹' Iio 0 ⊆ L)
    (hne : (u ⁻¹' {0}).Nonempty) : _root_.IsPreconnected (u ⁻¹' Iio 0) := by
  have hU : IsOpen (u ⁻¹' Iio 0) := isOpen_Iio.preimage hu
  intro P Q hP hQ hPQ hUP hUQ
  by_contra hem
  rw [not_nonempty_iff_eq_empty] at hem
  -- the strip lies on one of the two sides, the other side is open and closed
  have key : ∀ P Q : Set X, IsOpen P → IsOpen Q → u ⁻¹' Iio 0 ⊆ P ∪ Q →
      (u ⁻¹' Iio 0 ∩ Q).Nonempty → u ⁻¹' Iio 0 ∩ (P ∩ Q) = ∅ → ¬ L ⊆ P := by
    intro P Q hP hQ hPQ hQn hd hLP
    have hclosed : IsClosed (u ⁻¹' Iio 0 ∩ Q) := by
      refine isClosed_of_closure_subset fun x hx => ?_
      have hx0 : u x ≤ 0 := by
        have h1 : closure (u ⁻¹' Iio (0 : ℝ)) ⊆ u ⁻¹' Iic 0 :=
          closure_minimal (preimage_mono Iio_subset_Iic_self) (isClosed_Iic.preimage hu)
        exact h1 (closure_mono inter_subset_left hx)
      rcases hx0.lt_or_eq with h0 | h0
      · refine ⟨h0, ?_⟩
        by_contra hxQ
        obtain ⟨y, hyP, hyU, hyQ⟩ :=
          mem_closure_iff.1 hx P hP ((hPQ h0).resolve_right hxQ)
        exact eq_empty_iff_forall_notMem.1 hd y ⟨hyU, hyP, hyQ⟩
      · obtain ⟨y, hyW, hyU, hyQ⟩ := mem_closure_iff.1 hx W hW (hCW h0)
        exact (eq_empty_iff_forall_notMem.1 hd y ⟨hyU, hLP (hWL ⟨hyW, hyU⟩), hyQ⟩).elim
    rcases isClopen_iff.1 ⟨hclosed, hU.inter hQ⟩ with h | h
    · exact hQn.ne_empty h
    · obtain ⟨x, hx⟩ := hne
      have := (h ▸ mem_univ x : x ∈ u ⁻¹' Iio 0 ∩ Q).1
      rw [mem_preimage, show u x = 0 from hx] at this
      exact lt_irrefl 0 (mem_Iio.1 this)
  by_cases hLP : L ⊆ P
  · exact key P Q hP hQ hPQ hUQ hem hLP
  · refine key Q P hQ hP (by rwa [union_comm]) hUP (by rwa [inter_comm Q P]) fun x hx => ?_
    by_contra hxQ
    obtain ⟨y, hy, hyP⟩ := not_subset.1 hLP
    obtain ⟨z, hz, hzP, hzQ⟩ := hL P Q hP hQ (hLu.trans hPQ)
      ⟨x, hx, (hPQ (hLu hx)).resolve_right hxQ⟩ ⟨y, hy, (hPQ (hLu hy)).resolve_left hyP⟩
    exact eq_empty_iff_forall_notMem.1 hem z ⟨hLu hz, hzP, hzQ⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A surface of genus `g` with one boundary circle has a preconnected boundary. -/
theorem isPreconnected_boundary (hS : Surface.IsOfType S g 1 0) :
    _root_.IsPreconnected ((𝓡∂ 2).boundary S) := by
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := hS
  have hP0 : P = ∅ := Finset.card_eq_zero.1 hP
  let A := ((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (Surface.standard g)))ᶜ
  have hM : ∀ x : Surface.standard g, Surface.IsPlanarAt x := Surface.StandardModel.exists_chart g
  have hb : (Subtype.val ∘ e) '' ((𝓡∂ 2).boundary S) = D 0 '' Metric.sphere 0 1 := by
    have hiff : ∀ s : S, s ∈ (𝓡∂ 2).boundary S ↔
        (e s : Surface.standard g) ∈ D 0 '' Metric.sphere 0 1 := fun s => by
      have h1 := Surface.not_isPlanarAt_compl_discs_iff D (P : Set (Surface.standard g)) hM
        (fun j => (hD j).continuous) P.finite_toSet (e s)
      rw [Surface.isPlanarAt_homeomorph_iff e, Surface.isPlanarAt_iff_isInteriorPoint (𝓡∂ 2)
        finrank_euclideanSpace_fin, ← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
        mem_iUnion] at h1
      exact h1.trans ⟨fun ⟨j, hj⟩ => Subsingleton.elim j 0 ▸ hj, fun h => ⟨0, h⟩⟩
    refine Subset.antisymm (image_subset_iff.2 fun s hs => (hiff s).1 hs) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hA : D 0 v ∈ A := by
      simp only [A, hP0, Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion, not_exists]
      rintro j ⟨w, hw, hwv⟩
      obtain rfl : j = 0 := Subsingleton.elim _ _
      obtain rfl := (hD 0).injective hwv
      simp only [Metric.mem_sphere, Metric.mem_ball] at hv hw
      linarith
    exact ⟨e.symm ⟨D 0 v, hA⟩, (hiff _).2 ⟨v, hv, by simp⟩, by simp⟩
  have hemb : IsInducing (Subtype.val ∘ e) := IsInducing.subtypeVal.comp e.isInducing
  refine hemb.isPreconnected_image.1 ?_
  rw [hb]
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  exact ((isConnected_sphere hr 0 zero_le_one).isPreconnected).image _
    (hD 0).continuous.continuousOn

variable [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S} {gH : ℕ}
  {M : Type} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M} {e : S → M}
  {bS : Circle × Icc (0 : ℝ) 1 → S} {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)}

/-- The side of a separating band away from the boundary circle: open and path connected in the
Heegaard surface, bounded by the core, not dense, inside the surface off its boundary. -/
theorem exists_side_of_separating (hS : Surface.IsOfType S g 1 0)
    (hH : Manifold3.IsHeegaardSplitting gH H₁ H₂) (he : IsEmbedding e)
    (he' : range e ⊆ H₁ ∩ H₂) (hbS : IsEmbedding bS)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ bS)
    (hor : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o bS)
    (hb : ∀ p, (b p : M) = e (bS p))
    (hsep : ∃ x ∈ bS '' {p | (p.2 : ℝ) = 1 / 2},
      ¬ _root_.IsPreconnected (connectedComponent x \ bS '' {p | (p.2 : ℝ) = 1 / 2})) :
    ∃ B : Set ↥(H₁ ∩ H₂), IsOpen B ∧ IsPathConnected B ∧ closure B ≠ univ ∧
      frontier B = bandCore b ∧ (∀ y ∈ closure B, (y : M) ∈ e '' (𝓡∂ 2).interior S) ∧
      ((∀ p, b p ∈ B ↔ (p.2 : ℝ) < 1 / 2) ∨ (∀ p, b p ∈ B ↔ 1 / 2 < (p.2 : ℝ))) := by
  have : PathConnectedSpace S := hS.pathConnectedSpace
  have : CompactSpace S := hS.compactSpace
  have : MetrizableSpace S := Manifold.metrizableSpace (𝓡∂ 2) S
  obtain ⟨x₀, -, hc⟩ := hsep
  rw [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_sdiff] at hc
  have hbij := Surface.AnnulusExtension.bijective_mfderiv_of_preserves hor
  obtain ⟨h, hcont, hhb, hrange⟩ := exists_height_of_separating hbS hsm hbij hc
  have hband : ∀ p : Circle × Icc (0 : ℝ) 1, 0 < (p.2 : ℝ) → (p.2 : ℝ) < 1 →
      bS p ∈ (𝓡∂ 2).interior S := fun p h0 h1 => by
    obtain ⟨Φ, hΦ, hEq⟩ := Surface.AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint hsm
      (Surface.AnnulusExtension.isInteriorPoint_annulus h0 h1) (hbij p)
    exact (IsLocalDiffeomorphAt.isInteriorPoint_iff (n := ∞) (by simp)
      (⟨Φ, hΦ, hEq⟩ : IsLocalDiffeomorphAt _ _ ∞ bS p)).1
      (Surface.AnnulusExtension.isInteriorPoint_annulus h0 h1)
  have hzero : h ⁻¹' {1 / 2} = bS '' {p | (p.2 : ℝ) = 1 / 2} := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · rw [mem_preimage, mem_singleton_iff] at hx
      obtain ⟨p, rfl⟩ := hrange x (by rw [hx]; norm_num)
      exact ⟨p, (hhb p).symm.trans hx, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hhb p).trans hp
  -- the boundary circle is on one side
  obtain ⟨s, hs, hsB⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ x ∈ (𝓡∂ 2).boundary S, 0 < s * (h x - 1 / 2) := by
    have hne : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≠ 1 / 2 := fun x hx e0 => by
      obtain ⟨p, hp, rfl⟩ := hzero.subset (show x ∈ h ⁻¹' {1 / 2} from e0)
      exact ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx)
        (hband p (by rw [show (p.2 : ℝ) = 1 / 2 from hp]; norm_num)
          (by rw [show (p.2 : ℝ) = 1 / 2 from hp]; norm_num))
    by_cases hall : ∀ x ∈ (𝓡∂ 2).boundary S, 1 / 2 < h x
    · exact ⟨1, Or.inl rfl, fun x hx => by linarith [hall x hx]⟩
    · obtain ⟨x₁, hx₁, hx₁'⟩ : ∃ x₁ ∈ (𝓡∂ 2).boundary S, h x₁ < 1 / 2 := by
        push Not at hall
        obtain ⟨x₁, hx₁, hle⟩ := hall
        exact ⟨x₁, hx₁, hle.lt_of_ne (hne x₁ hx₁)⟩
      refine ⟨-1, Or.inr rfl, fun x hx => ?_⟩
      by_contra hlt
      have hx' : 1 / 2 < h x := lt_of_le_of_ne (by linarith [not_lt.1 hlt]) (hne x hx).symm
      obtain ⟨y, hy, hyh⟩ := ((isPreconnected_boundary hS).image h hcont.continuousOn).Icc_subset
        (mem_image_of_mem h hx₁) (mem_image_of_mem h hx) ⟨hx₁'.le, hx'.le⟩
      exact hne y hy hyh
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let u : S → ℝ := fun x => s * (h x - 1 / 2)
  have hu : Continuous u := continuous_const.mul (hcont.sub continuous_const)
  let U := u ⁻¹' Iio 0
  let L := bS '' {p | s * ((p.2 : ℝ) - 1 / 2) < 0}
  let W := bS '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}
  have hu0 : u ⁻¹' {0} = bS '' {p | (p.2 : ℝ) = 1 / 2} := by
    rw [← hzero]
    ext x
    simp [u, hs0, sub_eq_zero]
  have hW : IsOpen W := Surface.isOpen_image_annulus_band hsm hbij
    ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)) fun p hp => hp
  have hstrip : ∀ T : Set ℝ, _root_.IsPreconnected T → T ⊆ Icc (0 : ℝ) 1 →
      _root_.IsPreconnected (bS '' {p | (p.2 : ℝ) ∈ T}) := fun T hT hT' => by
    refine _root_.IsPreconnected.image ?_ _ hbS.continuous.continuousOn
    have hu' : _root_.IsPreconnected {r : Icc (0 : ℝ) 1 | (r : ℝ) ∈ T} := by
      refine (IsInducing.subtypeVal (t := Icc (0 : ℝ) 1)).isPreconnected_image.1 ?_
      convert hT using 1
      ext r
      exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hr => ⟨⟨r, hT' hr⟩, hr, rfl⟩⟩
    simpa [Set.univ_prod] using (isPreconnected_univ (α := Circle)).prod hu'
  have hL : _root_.IsPreconnected L := by
    rcases hs with rfl | rfl
    · convert hstrip (Ico (0 : ℝ) (1 / 2)) isPreconnected_Ico
        (fun r hr => ⟨hr.1, by linarith [hr.2]⟩) using 2
      ext p
      exact ⟨fun hp => ⟨p.2.2.1, by simp only [mem_ofPred_eq] at hp; linarith⟩,
        fun hp => by show (1 : ℝ) * _ < 0; linarith [hp.2]⟩
    · convert hstrip (Ioc (1 / 2 : ℝ) 1) isPreconnected_Ioc
        (fun r hr => ⟨by linarith [hr.1], hr.2⟩) using 2
      ext p
      exact ⟨fun hp => ⟨by simp only [mem_ofPred_eq] at hp; linarith, p.2.2.2⟩,
        fun hp => by show (-1 : ℝ) * _ < 0; linarith [hp.1]⟩
  have hcore : (u ⁻¹' {0}).Nonempty := by
    rw [hu0]
    exact ⟨_, mem_image_of_mem bS (show ((1 : Circle), (⟨1 / 2, by norm_num, by norm_num⟩ :
      Icc (0 : ℝ) 1)) ∈ {p : Circle × Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} from rfl)⟩
  have hUc : IsConnected U := by
    refine ⟨?_, isPreconnected_sublevel hu hW ?_ hL ?_ ?_ hcore⟩
    · rcases hs with rfl | rfl
      · exact ⟨bS (1, ⟨0, left_mem_Icc.2 zero_le_one⟩), by simp [U, u, hhb]⟩
      · exact ⟨bS (1, ⟨1, right_mem_Icc.2 zero_le_one⟩), by simp [U, u, hhb]; norm_num⟩
    · rw [hu0]
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, by rw [mem_ofPred_eq, show (p.2 : ℝ) = 1 / 2 from hp]; norm_num, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      show s * (h (bS p) - 1 / 2) < 0
      rw [hhb]
      exact hp
    · rintro _ ⟨⟨p, -, rfl⟩, hp⟩
      exact ⟨p, by simpa [u, hhb] using hp, rfl⟩
  have hUo : IsOpen U := isOpen_Iio.preimage hu
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
  have hUint : U ⊆ (𝓡∂ 2).interior S := fun x hx => by
    by_contra hi
    exact lt_asymm (mem_Iio.1 hx) (hsB x
      ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 hi))
  -- the image in the Heegaard surface
  let e' : S → ↥(H₁ ∩ H₂) := fun x => ⟨e x, he' (mem_range_self x)⟩
  have hee : IsClosedEmbedding e' :=
    (he.continuous.subtype_mk _).isClosedEmbedding fun x y hxy =>
      he.injective (congrArg Subtype.val hxy)
  have hb' : ∀ p, b p = e' (bS p) := fun p => Subtype.ext (hb p)
  have hopen : IsOpen (e' '' U) := by
    have hop : IsOpenMap (U.domRestrict e') := Brouwer.isOpenMap_of_continuous_of_injective
      (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin 2)) (ι := id) rfl continuous_id
      injective_id
      (fun x => (Surface.isPlanarAt_subtype_iff hUo).1 ((Surface.isPlanarAt_iff_isInteriorPoint
        (𝓡∂ 2) finrank_euclideanSpace_fin).2 (hUint x.2)))
      (exists_surface_chart hH) (hee.continuous.comp continuous_subtype_val)
      (hee.injective.comp Subtype.val_injective)
    have := hop.isOpen_range
    rwa [Set.range_domRestrict] at this
  have hclU : closure U = U ∪ bS '' {p | (p.2 : ℝ) = 1 / 2} := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset subset_closure ?_)
    · have hle : u x ≤ 0 := closure_minimal (preimage_mono Iio_subset_Iic_self)
        (isClosed_Iic.preimage hu) hx
      rcases hle.lt_or_eq with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (hu0.subset h0)
    · rintro _ ⟨⟨z, r⟩, hr, rfl⟩
      have hr' : (r : ℝ) = 1 / 2 := hr
      let γ : ℝ → S := fun δ => bS (z, projIcc 0 1 zero_le_one (1 / 2 - s * δ))
      have hγ : Continuous γ := hbS.continuous.comp (continuous_const.prodMk
        (continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_id))))
      have hγ0 : γ 0 = bS (z, r) := by
        simp [γ, ← hr']
      rw [← hγ0]
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        (hγ.continuousAt.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with δ hδ
      show s * (h (γ δ) - 1 / 2) < 0
      have hmem : 1 / 2 - s * δ ∈ Icc (0 : ℝ) 1 := by
        rcases hs with rfl | rfl <;> constructor <;> linarith [hδ.1, hδ.2]
      simp only [γ, hhb, projIcc_of_mem _ hmem]
      rcases hs with rfl | rfl <;> linarith [hδ.1]
  have hside : ∀ p, b p ∈ e' '' U ↔ s * ((p.2 : ℝ) - 1 / 2) < 0 := fun p => by
    rw [hb', hee.injective.mem_set_image]
    show s * (h (bS p) - 1 / 2) < 0 ↔ _
    rw [hhb]
  refine ⟨e' '' U, hopen, (hUo.isConnected_iff_isPathConnected.1 hUc).image hee.continuous,
    ?_, ?_, fun y hy => ?_, ?_⟩
  · rw [hee.closure_image_eq, hclU, image_union]
    intro hall
    let far : Circle × Icc (0 : ℝ) 1 := (1, projIcc 0 1 zero_le_one (1 / 2 + s / 4))
    have hfar : (far.2 : ℝ) = 1 / 2 + s / 4 := by
      show ((projIcc 0 1 zero_le_one (1 / 2 + s / 4) : Icc (0 : ℝ) 1) : ℝ) = _
      rw [projIcc_of_mem]
      rcases hs with rfl | rfl <;> constructor <;> norm_num
    rcases hall.symm.subset (mem_univ (b far)) with hm | ⟨x, ⟨q, hq, rfl⟩, hx⟩
    · have := (hside far).1 hm
      rw [hfar] at this
      rcases hs with rfl | rfl <;> norm_num at this
    · rw [hb'] at hx
      obtain rfl := hbS.injective (hee.injective hx)
      rw [mem_ofPred_eq, hfar] at hq
      rcases hs with rfl | rfl <;> norm_num at hq
  · rw [hopen.frontier_eq, hee.closure_image_eq, hclU, image_union, union_sdiff_left,
      sdiff_eq_left.2]
    · rw [bandCore, ← image_comp]
      exact image_congr fun p _ => (hb' p).symm
    · rw [disjoint_image_iff hee.injective, Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hm
      have hm' : s * (h (bS p) - 1 / 2) < 0 := hm
      rw [hhb, show (p.2 : ℝ) = 1 / 2 from hp] at hm'
      linarith
  · rw [hee.closure_image_eq, hclU] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x, ?_, rfl⟩
    rcases hx with hx | ⟨p, hp, rfl⟩
    · exact hUint hx
    · exact hband p (by rw [show (p.2 : ℝ) = 1 / 2 from hp]; norm_num)
        (by rw [show (p.2 : ℝ) = 1 / 2 from hp]; norm_num)
  · rcases hs with rfl | rfl
    · exact Or.inl fun p => (hside p).trans ⟨fun hp => by linarith, fun hp => by linarith⟩
    · exact Or.inr fun p => (hside p).trans ⟨fun hp => by linarith, fun hp => by linarith⟩

end FiniteTypeFoundations.Regluing

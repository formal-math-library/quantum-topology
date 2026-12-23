/-
Strips between partner gaps in the triangles of a mesh.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.Partners
import Canon.Bridge.Proofs.KneserMilnor.Count.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.TriangleCoords
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscExtension

/-!
# Strips

In a triangle the arc at one end of two partner gaps, the gaps and the arc at their other ends form
a closed curve, and by the Jordan–Schoenflies theorem it bounds a strip, which is a cell over the
first arc.

* `KneserMilnor.closure_subset_of_frontier_subset`,
  `KneserMilnor.exists_isOpen_inter_image`.
* `KneserMilnor.exists_cellOver_triangle`.
-/

open Set Metric Filter Topology Geometry Bornology Canon Canon.Chartwise
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace KneserMilnor

/-- A bounded set with frontier in a closed convex set lies in it, in dimension at least one. -/
theorem closure_subset_of_frontier_subset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {U Δ : Set V} (hU : IsBounded U) (hΔ : Convex ℝ Δ) (hΔc : IsClosed Δ)
    (hfr : frontier U ⊆ Δ) : closure U ⊆ Δ := by
  intro w hw
  by_contra hwΔ
  obtain ⟨l, r, hl, hr⟩ := geometric_hahn_banach_closed_point hΔ hΔc hwΔ
  obtain ⟨v, hv, hlv⟩ : ∃ v : V, v ≠ 0 ∧ 0 ≤ l v := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    rcases le_total 0 (l v) with h | h
    · exact ⟨v, hv, h⟩
    · exact ⟨-v, neg_ne_zero.2 hv, by rw [map_neg]; linarith⟩
  have hray : ∀ t : ℝ, 0 ≤ t → w + t • v ∉ frontier U := fun t ht h => by
    have h1 := hl _ (hfr h)
    rw [map_add, map_smul, smul_eq_mul] at h1
    nlinarith [mul_nonneg ht hlv]
  have hin : (fun t : ℝ => w + t • v) '' Ici 0 ⊆ interior U := by
    refine (isPreconnected_Ici.image _ (by fun_prop)).subset_left_of_subset_union isOpen_interior
      isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left (interior_subset.trans subset_closure)) ?_
      ⟨w, ⟨0, self_mem_Ici, by simp⟩, by_contra fun hn => hray 0 le_rfl (by
        rw [zero_smul, add_zero]; exact ⟨hw, hn⟩)⟩
    rintro _ ⟨t, ht, rfl⟩
    by_cases hy : w + t • v ∈ closure U
    · exact .inl (by_contra fun hn => hray t ht ⟨hy, hn⟩)
    · exact .inr hy
  obtain ⟨M, hM⟩ := hU.exists_norm_le
  have hv0 := norm_pos_iff.2 hv
  set t := (|M| + ‖w‖ + 1) / ‖v‖
  have ht : 0 ≤ t := by positivity
  have h1 := hM _ (interior_subset (hin ⟨t, ht, rfl⟩))
  have h2 := norm_le_add_norm_add (t • v) w
  rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hv0.ne', add_comm (t • v)] at h2
  linarith [le_abs_self M]

/-- The image of an open part of a compact set under an injective map is open in the image. -/
theorem exists_isOpen_inter_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {R : X → Y} {Δ U : Set X} (hΔ : IsCompact Δ) (hR : ContinuousOn R Δ)
    (hRi : InjOn R Δ) (hU : IsOpen U) (hUΔ : U ⊆ Δ) :
    ∃ O, IsOpen O ∧ O ∩ R '' Δ = R '' U := by
  refine ⟨(R '' (Δ \ U))ᶜ, ((hΔ.diff hU).image_of_continuousOn
    (hR.mono sdiff_subset)).isClosed.isOpen_compl, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact mem_image_of_mem R (by_contra fun hxU => hy ⟨x, ⟨hx, hxU⟩, rfl⟩)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun ⟨x', ⟨h1, h2⟩, he⟩ => h2 (hRi h1 (hUΔ hx) he ▸ hx), mem_image_of_mem R (hUΔ hx)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

omit [FiniteDimensional ℝ E] in
/-- Coordinates on a triangle in the plane of complex numbers. -/
theorem exists_triangle_coords {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces)
    (h3 : s.card = 3) :
    ∃ (R : ℂ → E) (Δ : Set ℂ), Continuous R ∧ Function.Injective R ∧ Convex ℝ Δ ∧ IsCompact Δ ∧
      R '' Δ = convexHull ℝ (s : Set E) ∧ ∀ z ∈ interior Δ, R z ∉ faceRim s := by
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.1 h3
  have hinj := triangleMap_injective hpq hpr hqr (K.indep hs)
  let L : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  set Δ : Set ℂ := L ⁻¹' stdCorner
  have hint : ∀ z ∈ interior Δ, 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1 := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    have hmove : ∀ d : ℂ, ‖d‖ < ε → 0 ≤ (z + d).re ∧ 0 ≤ (z + d).im ∧
        (z + d).re + (z + d).im ≤ 1 := fun d hd =>
      hball (a := z + d) (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left])
    have hε2 : ‖(((ε / 2 : ℝ)) : ℂ)‖ < ε := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
    have hεI : ‖(((ε / 2 : ℝ)) : ℂ) * Complex.I‖ < ε := by
      rwa [norm_mul, Complex.norm_I, mul_one]
    have h1 := hmove (-((ε / 2 : ℝ) : ℂ)) (by rwa [norm_neg])
    have h2 := hmove (-(((ε / 2 : ℝ) : ℂ) * Complex.I)) (by rwa [norm_neg])
    have h3 := hmove _ hε2
    simp at h1 h2 h3
    exact ⟨by linarith [h1.1], by linarith [h2.2.1], by linarith [h3.2.2]⟩
  refine ⟨triangleMap p q r ∘ L, Δ, continuous_triangleMap.comp L.continuous,
    hinj.comp L.injective, convex_stdCorner.linear_preimage L.toLinearEquiv.toLinearMap,
    L.toHomeomorph.isCompact_preimage.2 isCompact_stdCorner, ?_, fun z hz h => ?_⟩
  · rw [image_comp, image_preimage_eq _ L.surjective, image_triangleMap]
    simp
  obtain ⟨u, hu, v, hv, huv, hm⟩ := (exists_side_iff h3 _).1 h
  have hzΔ : L z ∈ stdCorner := interior_subset (s := Δ) hz
  obtain ⟨hre, him, hsum⟩ := hint z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> subst hu hv <;>
    first
      | exact huv rfl
      | exact him.ne' ((triangleMap_mem_side_snd hinj hzΔ).1 hm)
      | exact him.ne' ((triangleMap_mem_side_snd hinj hzΔ).1 (by rwa [segment_symm]))
      | exact hre.ne' ((triangleMap_mem_side_fst hinj hzΔ).1 hm)
      | exact hre.ne' ((triangleMap_mem_side_fst hinj hzΔ).1 (by rwa [segment_symm]))
      | exact hsum.ne ((triangleMap_mem_side_sum hinj hzΔ).1 hm)
      | exact hsum.ne ((triangleMap_mem_side_sum hinj hzΔ).1 (by rwa [segment_symm]))

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : N → ℝ} {S : Set E}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Over an arc of a crossed sphere in a triangle, whose ends start partner gaps, there is a
strip. -/
theorem exists_cellOver_triangle (hp : IsPosition K φ h) (hS : ∀ x ∈ S, h (φ x) = 0)
    (hcomp : ∀ t ∈ K.faces, ∀ x ∈ S ∩ convexHull ℝ (t : Set E),
      connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (t : Set E)) x ⊆ S)
    (hside : ∀ t ∈ K.faces, t.card = 3 → ∀ x ∈ S ∩ convexHull ℝ (t : Set E),
      ∃ a ∈ connectedComponentIn ({z | h (φ z) = 0} ∩ convexHull ℝ (t : Set E)) x,
        ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ a ∈ segment ℝ p q)
    (hgap : ∀ c ∈ S, IsCrossing K (h ∘ φ) c → ∃ b, IsGap K (h ∘ φ) c b)
    (hstrip : ∀ t ∈ K.faces, t.card = 3 → ∀ a b a' b', a ∈ S → IsGap K (h ∘ φ) a b →
      ArePartners (fun _ => h ∘ φ) 1 t a a' → ArePartners (fun _ => h ∘ φ) 1 t b b' →
      IsGap K (h ∘ φ) a' b')
    (hret : ∀ c ∈ S, ∀ b, IsGap K (h ∘ φ) c b → b ∉ S)
    {F : E × ℝ → E} (hF : IsProductOn K (h ∘ φ) S 2 F)
    (hFline : ∀ c b, c ∈ S → IsGap K (h ∘ φ) c b → ∀ τ, F (c, τ) = AffineMap.lineMap c b τ)
    {s : Finset E} (hs : s ∈ K.faces) (h3 : s.card = 3) {x : E}
    (hx : x ∈ S ∩ convexHull ℝ (s : Set E)) :
    ∃ G, IsCellOver (h ∘ φ) S s
      (connectedComponentIn ({z | (h ∘ φ) z = 0} ∩ convexHull ℝ (s : Set E)) x) F G := by
  classical
  have hf := hp.isTransverseTo
  have hd := hp.isSmoothNear
  set Z : Set E := {z | (h ∘ φ) z = 0} ∩ convexHull ℝ (s : Set E)
  set A := connectedComponentIn Z x
  obtain ⟨c, hcA, pc, hpc, qc, hqc, hpqc, hcseg⟩ := hside s hs h3 x hx
  have hcS : c ∈ S := hcomp s hs x hx hcA
  have hc0 : h (φ c) = 0 := hS c hcS
  have hedge : ∀ {p q z : E}, p ∈ s → q ∈ s → p ≠ q → h (φ z) = 0 → z ∈ segment ℝ p q →
      IsCrossing K (h ∘ φ) z := fun {p q z} hp' hq' hpq h0 hz => ⟨h0, {p, q}, K.down_closed hs
    (Finset.insert_subset hp' (Finset.singleton_subset_iff.2 hq')) (Finset.insert_nonempty _ _),
    Finset.card_pair hpq, by rwa [Finset.coe_pair, convexHull_pair]⟩
  obtain ⟨c', hcc', -⟩ := existsUnique_partner hf hd hs h3 hpc hqc hpqc ⟨hc0, hcseg⟩
  obtain ⟨γ, hγi, hγ0, hγ1, hγr, hγside⟩ := exists_arc hf hd hs h3 hcc'
  have hγA : range γ = A := hγr.trans (connectedComponentIn_eq hcA).symm
  have hAS : A ⊆ S := hcomp s hs x hx
  have hc'S : c' ∈ S := hAS (hγA.subset ⟨1, hγ1⟩)
  obtain ⟨b, hcb⟩ := hgap c hcS (hedge hpc hqc hpqc hc0 hcseg)
  obtain ⟨b', hcb'⟩ := hgap c' hc'S (IsPosition.isCrossing_of_partners hs hcc')
  have hbside : ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ b ∈ segment ℝ p q := by
    obtain ⟨p, q, hpq, hpqK, hcp, hbp⟩ := hcb.1
    have hsub := edge_subset hf hpqK (Finset.card_pair hpq) hs hc0
      (by rwa [Finset.coe_pair, convexHull_pair])
      (segment_subset_convexHull (Finset.mem_coe.2 hpc) (Finset.mem_coe.2 hqc) hcseg)
    exact ⟨p, hsub (by simp), q, hsub (by simp), hpq, hbp⟩
  obtain ⟨pb, hpb, qb, hqb, hpqb, hbseg⟩ := hbside
  have hb0 : h (φ b) = 0 := hcb.2.2.2.1
  obtain ⟨b₁, hbb₁, -⟩ := existsUnique_partner hf hd hs h3 hpb hqb hpqb ⟨hb0, hbseg⟩
  obtain rfl : b₁ = b' := hp.gap_unique (hstrip s hs h3 c b c' b₁ hcS hcb hcc' hbb₁) hcb'
  obtain ⟨δ, hδi, hδ0, hδ1, hδr, hδside⟩ := exists_arc hf hd hs h3 hbb₁
  set A' := connectedComponentIn Z b
  have hbS : b ∉ S := hret c hcS b hcb
  have hA'S : Disjoint A' S := disjoint_left.2 fun z hz hzS => hbS (by
    have hzs := (connectedComponentIn_subset _ _ hz).2
    refine hcomp s hs z ⟨hzS, hzs⟩ ((connectedComponentIn_eq hz).le
      (mem_connectedComponentIn ⟨hb0, segment_subset_convexHull (Finset.mem_coe.2 hpb)
        (Finset.mem_coe.2 hqb) hbseg⟩)))
  -- coordinates and the curve
  obtain ⟨R, Δ, hR, hRi, hΔc, hΔk, hRΔ, hRint⟩ := exists_triangle_coords hs h3
  have hΔne : Δ.Nonempty := by
    rw [← image_nonempty (f := R), hRΔ]; exact ⟨x, hx.2⟩
  have : Nonempty ℂ := ⟨0⟩
  set P := Function.invFunOn R Δ
  have hP : ContinuousOn P (convexHull ℝ (s : Set E)) :=
    hRΔ ▸ continuousOn_invFunOn hΔk hR.continuousOn hRi.injOn
  have hRP : ∀ z ∈ convexHull ℝ (s : Set E), R (P z) = z ∧ P z ∈ Δ := fun z hz => by
    rw [← hRΔ] at hz
    exact ⟨Function.invFunOn_eq hz, Function.invFunOn_mem hz⟩
  have hc'side : ∀ τ ∈ Icc (0 : ℝ) 1, F (c, τ) ∈ convexHull ℝ (s : Set E) ∧
      F (c', τ) ∈ convexHull ℝ (s : Set E) := by
    have key : ∀ a ∈ S, ∀ p ∈ s, ∀ q ∈ s, p ≠ q → a ∈ segment ℝ p q → ∀ τ ∈ Icc (0 : ℝ) 1,
        F (a, τ) ∈ convexHull ℝ (s : Set E) := fun a ha p hp' q hq' hpq haseg τ hτ => by
      have hsub : ({p, q} : Finset E) ⊆ s := Finset.insert_subset hp'
        (Finset.singleton_subset_iff.2 hq')
      refine convexHull_mono (Finset.coe_subset.2 hsub) (hF.mem_face {p, q}
        (K.down_closed hs hsub (Finset.insert_nonempty _ _)) (Finset.card_pair hpq).le a ⟨ha, ?_⟩ τ
        hτ)
      rwa [Finset.coe_pair, convexHull_pair]
    obtain ⟨p', hp', q', hq', hpq', hseg'⟩ := hcc'.2.2.2
    exact fun τ hτ => ⟨key c hcS pc hpc qc hqc hpqc hcseg τ hτ,
      key c' hc'S p' hp' q' hq' hpq' hseg' τ hτ⟩
  let γ₁ : ℝ → E := IccExtend zero_le_one γ
  let δ₁ : ℝ → E := IccExtend zero_le_one δ
  have hγ₁ : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), γ₁ u = γ ⟨u, hu⟩ := fun u hu => IccExtend_of_mem _ _ hu
  have hδ₁ : ∀ u (hu : u ∈ Icc (0 : ℝ) 1), δ₁ u = δ ⟨u, hu⟩ := fun u hu => IccExtend_of_mem _ _ hu
  let μ : ℂ → E := fun z =>
    if z.im = 0 then γ₁ z.re else if z.im = 1 then δ₁ z.re else
      if z.re = 0 then F (c, z.im) else F (c', z.im)
  set Q : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1
  have hfrQ : ∀ z, z ∈ frontier Q ↔
      z ∈ Q ∧ (z.im = 0 ∨ z.im = 1 ∨ z.re = 0 ∨ z.re = 1) := by
    intro z
    simp only [Q, Complex.frontier_reProdIm, frontier_Icc zero_le_one, closure_Icc, mem_union,
      Complex.mem_reProdIm, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩) <;> simp [h1, h2]
    · rintro ⟨⟨h1, h2⟩, e | e | e | e⟩
      exacts [.inl ⟨h1, .inl e⟩, .inl ⟨h1, .inr e⟩, .inr ⟨.inl e, h2⟩, .inr ⟨.inr e, h2⟩]
  have hFc0 : F (c, 0) = c ∧ F (c', 0) = c' ∧ F (c, 1) = b ∧ F (c', 1) = b₁ := by
    simp [hFline c b hcS hcb, hFline c' b₁ hc'S hcb']
  have hμeq : ∀ z ∈ Q, (z.im = 0 → μ z = γ₁ z.re) ∧ (z.im = 1 → μ z = δ₁ z.re) ∧
      (z.re = 0 → μ z = F (c, z.im)) ∧ (z.re = 1 → μ z = F (c', z.im)) := by
    intro z hz
    refine ⟨fun e => if_pos e, fun e => by simp [μ, e], fun e => ?_, fun e => ?_⟩ <;>
      rcases em (z.im = 0) with e0 | e0 <;> rcases em (z.im = 1) with e1 | e1 <;>
      simp only [μ, e0, e1, e, if_true, if_false, zero_ne_one, one_ne_zero]
    all_goals first
      | rw [hγ₁ 0 (by simp)]; exact hγ0.trans hFc0.1.symm
      | rw [hγ₁ 1 (by simp)]; exact hγ1.trans hFc0.2.1.symm
      | rw [hδ₁ 0 (by simp)]; exact hδ0.trans hFc0.2.2.1.symm
      | rw [hδ₁ 1 (by simp)]; exact hδ1.trans hFc0.2.2.2.symm
  have hγA' : ∀ u, γ₁ u ∈ A := fun u => hγA.subset ⟨projIcc 0 1 zero_le_one u, rfl⟩
  have hδA' : ∀ u, δ₁ u ∈ A' := fun u => hδr.subset ⟨projIcc 0 1 zero_le_one u, rfl⟩
  have hAZ : A ⊆ Z := connectedComponentIn_subset _ _
  have hA'Z : A' ⊆ Z := connectedComponentIn_subset _ _
  have hμmem : ∀ z ∈ frontier Q, μ z ∈ convexHull ℝ (s : Set E) := fun z hz => by
    obtain ⟨hzQ, e | e | e | e⟩ := (hfrQ z).1 hz
    · rw [(hμeq z hzQ).1 e]; exact (hAZ (hγA' _)).2
    · rw [(hμeq z hzQ).2.1 e]; exact (hA'Z (hδA' _)).2
    · rw [(hμeq z hzQ).2.2.1 e]; exact (hc'side _ hzQ.2).1
    · rw [(hμeq z hzQ).2.2.2 e]; exact (hc'side _ hzQ.2).2
  have hc2 : c ∈ S ∩ skeleton K 2 ∧ c' ∈ S ∩ skeleton K 2 := by
    refine ⟨⟨hcS, ?_⟩, hc'S, ?_⟩
    · obtain ⟨-, t, ht, h2, hct⟩ := hcb.isCrossing; exact ⟨t, ht, h2.le, hct⟩
    · obtain ⟨-, t, ht, h2, hct⟩ := hcb'.isCrossing; exact ⟨t, ht, h2.le, hct⟩
  have hFcont : ∀ a ∈ S ∩ skeleton K 2,
      ContinuousOn (fun z : ℂ => F (a, z.im)) (Q ∩ Complex.im ⁻¹' Icc 0 1) := fun a ha =>
    hF.continuousOn.comp (by fun_prop) fun z hz => mk_mem_prod ha hz.2
  have hμc : ContinuousOn μ (frontier Q) := by
    have hQc : IsClosed Q := isClosed_Icc.reProdIm isClosed_Icc
    have hcl : ∀ (g : ℂ → ℝ), Continuous g → ∀ v, IsClosed (Q ∩ g ⁻¹' {v}) := fun g hg v =>
      hQc.inter (isClosed_singleton.preimage hg)
    refine ContinuousOn.mono (s := ((Q ∩ Complex.im ⁻¹' {0}) ∪ (Q ∩ Complex.im ⁻¹' {1})) ∪
      ((Q ∩ Complex.re ⁻¹' {0}) ∪ (Q ∩ Complex.re ⁻¹' {1}))) ?_ fun z hz => by
        obtain ⟨hzQ, e | e | e | e⟩ := (hfrQ z).1 hz
        exacts [.inl (.inl ⟨hzQ, e⟩), .inl (.inr ⟨hzQ, e⟩), .inr (.inl ⟨hzQ, e⟩),
          .inr (.inr ⟨hzQ, e⟩)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ ((hcl _ Complex.continuous_im _).union
      (hcl _ Complex.continuous_im _)) ((hcl _ Complex.continuous_re _).union
      (hcl _ Complex.continuous_re _))
    · refine ContinuousOn.union_of_isClosed ?_ ?_ (hcl _ Complex.continuous_im _)
        (hcl _ Complex.continuous_im _)
      · exact (γ.continuous.Icc_extend'.comp Complex.continuous_re).continuousOn.congr
          fun z hz => (hμeq z hz.1).1 hz.2
      · exact (δ.continuous.Icc_extend'.comp Complex.continuous_re).continuousOn.congr
          fun z hz => (hμeq z hz.1).2.1 hz.2
    · refine ContinuousOn.union_of_isClosed ?_ ?_ (hcl _ Complex.continuous_re _)
        (hcl _ Complex.continuous_re _)
      · exact ((hFcont c hc2.1).mono fun z hz => ⟨hz.1, hz.1.2⟩).congr
          fun z hz => (hμeq z hz.1).2.2.1 hz.2
      · exact ((hFcont c' hc2.2).mono fun z hz => ⟨hz.1, hz.1.2⟩).congr
          fun z hz => (hμeq z hz.1).2.2.2 hz.2
  have hμi : InjOn μ (frontier Q) := by
    -- each point of the curve is on an arc, or inside one of the two gaps
    have hcase : ∀ z ∈ frontier Q, (z.im = 0 ∧ μ z = γ₁ z.re ∧ μ z ∈ A) ∨
        (z.im = 1 ∧ μ z = δ₁ z.re ∧ μ z ∈ A') ∨
        (z.im ∈ Ioo (0 : ℝ) 1 ∧ h (φ (μ z)) ≠ 0 ∧
          (z.re = 0 ∧ μ z = F (c, z.im) ∨ z.re = 1 ∧ μ z = F (c', z.im))) := by
      intro z hz
      obtain ⟨hzQ, hcs⟩ := (hfrQ z).1 hz
      by_cases e0 : z.im = 0
      · exact .inl ⟨e0, (hμeq z hzQ).1 e0, (hμeq z hzQ).1 e0 ▸ hγA' _⟩
      by_cases e1 : z.im = 1
      · exact .inr (.inl ⟨e1, (hμeq z hzQ).2.1 e1, (hμeq z hzQ).2.1 e1 ▸ hδA' _⟩)
      have him : z.im ∈ Ioo (0 : ℝ) 1 := ⟨hzQ.2.1.lt_of_ne' e0, hzQ.2.2.lt_of_ne e1⟩
      rcases hcs with e | e | e | e
      · exact absurd e e0
      · exact absurd e e1
      · exact .inr (.inr ⟨him, (hμeq z hzQ).2.2.1 e ▸ (hF.pos c hc2.1 _ him).ne', .inl
          ⟨e, (hμeq z hzQ).2.2.1 e⟩⟩)
      · exact .inr (.inr ⟨him, (hμeq z hzQ).2.2.2 e ▸ (hF.pos c' hc2.2 _ him).ne', .inr
          ⟨e, (hμeq z hzQ).2.2.2 e⟩⟩)
    have hAA' : ∀ z ∈ A, z ∉ A' := fun z hz hz' => disjoint_left.1 hA'S hz' (hAS hz)
    intro z hz w hw he
    have hzQ := ((hfrQ z).1 hz).1
    have hwQ := ((hfrQ w).1 hw).1
    rcases hcase z hz with ⟨ez, vz, mz⟩ | ⟨ez, vz, mz⟩ | ⟨iz, nz, cz⟩ <;>
      rcases hcase w hw with ⟨ew, vw, mw⟩ | ⟨ew, vw, mw⟩ | ⟨iw, nw, cw⟩
    · rw [vz, vw, hγ₁ _ hzQ.1, hγ₁ _ hwQ.1] at he
      exact Complex.ext (congrArg Subtype.val (hγi he)) (ez.trans ew.symm)
    · exact absurd mw (he ▸ hAA' _ mz)
    · exact absurd (he ▸ (hAZ mz).1) nw
    · exact absurd (he ▸ mz) (hAA' _ mw)
    · rw [vz, vw, hδ₁ _ hzQ.1, hδ₁ _ hwQ.1] at he
      exact Complex.ext (congrArg Subtype.val (hδi he)) (ez.trans ew.symm)
    · exact absurd (he ▸ (hA'Z mz).1) nw
    · exact absurd (he.symm ▸ (hAZ mw).1) nz
    · exact absurd (he.symm ▸ (hA'Z mw).1) nz
    · have hI : ∀ {a}, a ∈ S ∩ skeleton K 2 →
          ∀ {v : ℂ}, v.im ∈ Ioo (0 : ℝ) 1 → (a, v.im) ∈ (S ∩ skeleton K 2) ×ˢ Icc (0 : ℝ) 1 :=
        fun {a} ha {v} hv => ⟨ha, Ioo_subset_Icc_self hv⟩
      rcases cz with ⟨rz, vz⟩ | ⟨rz, vz⟩ <;> rcases cw with ⟨rw', vw⟩ | ⟨rw', vw⟩ <;>
        rw [vz, vw] at he
      · exact Complex.ext (rz.trans rw'.symm)
          (congrArg Prod.snd (hF.injOn (hI hc2.1 iz) (hI hc2.1 iw) he) :)
      · exact absurd (congrArg Prod.fst (hF.injOn (hI hc2.1 iz) (hI hc2.2 iw) he) :) hcc'.1
      · exact absurd (congrArg Prod.fst (hF.injOn (hI hc2.2 iz) (hI hc2.1 iw) he) :) hcc'.1.symm
      · exact Complex.ext (rz.trans rw'.symm)
          (congrArg Prod.snd (hF.injOn (hI hc2.2 iz) (hI hc2.2 iw) he) :)
  -- the disc
  have hPfr : ∀ z ∈ frontier Q, R (P (μ z)) = μ z ∧ P (μ z) ∈ Δ := fun z hz => hRP _ (hμmem z hz)
  have hQint : interior Q = Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1 := by
    rw [Complex.interior_reProdIm, interior_Icc]
  obtain ⟨G₀, hG₀c, hG₀i, hG₀fr, hG₀o, -, hG₀b, -, hG₀f⟩ :=
    exists_extension_of_frontier (C := Q) (b := P ∘ μ)
      (((convex_Icc 0 1).linear_preimage Complex.reLm).inter
        ((convex_Icc 0 1).linear_preimage Complex.imLm))
      (isCompact_Icc.reProdIm isCompact_Icc)
      (hQint ▸ ⟨⟨1/2, 1/2⟩, by constructor <;> norm_num⟩)
      (hP.comp hμc hμmem) (fun z hz w hw he => hμi hz hw (by
        rw [← (hPfr z hz).1, ← (hPfr w hw).1]; exact congrArg R he))
  have hUΔ : G₀ '' interior Q ⊆ interior Δ := by
    refine interior_maximal ?_ hG₀o
    refine subset_closure.trans (closure_subset_of_frontier_subset hG₀b hΔc hΔk.isClosed ?_)
    rw [hG₀f]
    rintro _ ⟨z, hz, rfl⟩
    exact (hPfr z hz).2
  have hG₀Δ : MapsTo G₀ Q Δ := fun z hz => by
    by_cases hzi : z ∈ interior Q
    · exact interior_subset (hUΔ (mem_image_of_mem G₀ hzi))
    · have hfz : z ∈ frontier Q := ⟨subset_closure hz, hzi⟩
      rw [hG₀fr hfz]
      exact (hPfr z hfz).2
  have hRG : ∀ z ∈ frontier Q, R (G₀ z) = μ z := fun z hz => by
    rw [hG₀fr hz]; exact (hPfr z hz).1
  -- the parameter of the arc
  set u := Function.invFunOn γ₁ (Icc (0 : ℝ) 1)
  have hγimg : γ₁ '' Icc 0 1 = A := by
    rw [← hγA]
    exact subset_antisymm (fun _ ⟨v, hv, e⟩ => ⟨⟨v, hv⟩, (hγ₁ v hv).symm.trans e⟩)
      fun _ ⟨v, e⟩ => ⟨v, v.2, (hγ₁ v v.2).trans e⟩
  have hγ₁i : InjOn γ₁ (Icc 0 1) := fun v hv w hw e => by
    rw [hγ₁ v hv, hγ₁ w hw] at e; exact congrArg Subtype.val (hγi e)
  have : Nonempty ℝ := ⟨0⟩
  have hu : ContinuousOn u A :=
    hγimg ▸ continuousOn_invFunOn isCompact_Icc γ.continuous.Icc_extend'.continuousOn hγ₁i
  have hγu : ∀ y ∈ A, γ₁ (u y) = y ∧ u y ∈ Icc (0 : ℝ) 1 := fun y hy => by
    rw [← hγimg] at hy
    exact ⟨Function.invFunOn_eq hy, Function.invFunOn_mem hy⟩
  have hrim : ∀ y ∈ A, y ∈ faceRim s ↔ u y = 0 ∨ u y = 1 := fun y hy => by
    obtain ⟨hy1, hyI⟩ := hγu y hy
    rw [faceRim, mem_ofPred_eq, exists_side_iff h3]
    conv_lhs => rw [← hy1, hγ₁ _ hyI, hγside]
    simp [Subtype.ext_iff]
  let Φ : E × ℝ → ℂ := fun p => ⟨u p.1, p.2⟩
  have hΦ : ∀ {y τ}, y ∈ A → τ ∈ Icc (0 : ℝ) 1 → Φ (y, τ) ∈ Q :=
    fun {y τ} hy hτ => ⟨(hγu y hy).2, hτ⟩
  refine ⟨fun p => R (G₀ (Φ p)), ⟨?_, ?_, fun p hp' => hRΔ ▸ mem_image_of_mem R
    (hG₀Δ (hΦ hp'.1 hp'.2)), ?_, ?_, ?_, ?_, ?_, ?_, ⟨c, hcA, ?_⟩, ?_⟩⟩
  · refine hR.comp_continuousOn (hG₀c.comp ?_ fun p hp' => hΦ hp'.1 hp'.2)
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      ((hu.comp continuousOn_fst fun p hp' => hp'.1).prodMk continuousOn_snd)
  · intro p hp' p' hp'' he
    have h1 := hG₀i (hΦ hp'.1 hp'.2) (hΦ hp''.1 hp''.2) (hRi he)
    refine Prod.ext ?_ (congrArg Complex.im h1 :)
    rw [← (hγu _ hp'.1).1, ← (hγu _ hp''.1).1]
    exact congrArg γ₁ (congrArg Complex.re h1 :)
  · rintro y ⟨hy, hyr⟩ τ hτ
    obtain ⟨hy1, -⟩ := hγu y hy
    have hQy := hΦ hy hτ
    rcases (hrim y hy).1 hyr with e | e
    · show R (G₀ (Φ (y, τ))) = _
      rw [hRG _ ((hfrQ _).2 ⟨hQy, .inr (.inr (.inl e))⟩), (hμeq _ hQy).2.2.1 e]
      rw [show y = c by rw [← hy1, e, hγ₁ 0 (by simp)]; exact hγ0]
    · show R (G₀ (Φ (y, τ))) = _
      rw [hRG _ ((hfrQ _).2 ⟨hQy, .inr (.inr (.inr e))⟩), (hμeq _ hQy).2.2.2 e]
      rw [show y = c' by rw [← hy1, e, hγ₁ 1 (by simp)]; exact hγ1]
  · rintro y ⟨hy, hyr⟩ τ hτ
    obtain ⟨hy1, hyI⟩ := hγu y hy
    have hQy := hΦ hy hτ
    have huI : u y ∈ Ioo (0 : ℝ) 1 := ⟨hyI.1.lt_of_ne' fun e => hyr ((hrim y hy).2 (.inl e)),
      hyI.2.lt_of_ne fun e => hyr ((hrim y hy).2 (.inr e))⟩
    by_cases hτ' : τ ∈ Ioo (0 : ℝ) 1
    · exact hRint _ (hUΔ (mem_image_of_mem G₀ (hQint.symm ▸ ⟨huI, hτ'⟩)))
    rcases (show τ = 0 ∨ τ = 1 by
      by_contra hne
      push Not at hne
      exact hτ' ⟨hτ.1.lt_of_ne' hne.1, hτ.2.lt_of_ne hne.2⟩) with e | e
    · show R (G₀ (Φ (y, τ))) ∉ _
      rw [hRG _ ((hfrQ _).2 ⟨hQy, .inl e⟩), (hμeq _ hQy).1 e]
      show γ₁ (u y) ∉ _
      rwa [hy1]
    · show R (G₀ (Φ (y, τ))) ∉ _
      rw [hRG _ ((hfrQ _).2 ⟨hQy, .inr (.inl e)⟩), (hμeq _ hQy).2.1 e]
      show δ₁ (u y) ∉ _
      rw [hδ₁ _ hyI, faceRim, mem_ofPred_eq, exists_side_iff h3, hδside]
      rintro (e' | e')
      exacts [huI.1.ne' (congrArg Subtype.val e'), huI.2.ne (congrArg Subtype.val e')]
  · intro y hy
    have hQy := hΦ hy (left_mem_Icc.2 zero_le_one)
    show R (G₀ (Φ (y, 0))) = _
    rw [hRG _ ((hfrQ _).2 ⟨hQy, .inl rfl⟩), (hμeq _ hQy).1 rfl]
    exact (hγu y hy).1
  · intro y hy
    have htop : ∀ y ∈ A, R (G₀ (Φ (y, 1))) = δ₁ (u y) := fun y hy => by
      have hQy := hΦ hy (right_mem_Icc.2 zero_le_one)
      rw [hRG _ ((hfrQ _).2 ⟨hQy, .inr (.inl rfl)⟩), (hμeq _ hQy).2.1 rfl]
    show (h ∘ φ) (R (G₀ (Φ (y, 1)))) = 0 ∧ R (G₀ (Φ (y, 1))) ∉ S ∧ _
    rw [htop y hy]
    refine ⟨(hA'Z (hδA' _)).1, disjoint_left.1 hA'S (hδA' _), ?_⟩
    rw [show connectedComponentIn Z (δ₁ (u y)) = A' from (connectedComponentIn_eq (hδA' _)).symm]
    refine subset_antisymm (fun z ⟨w, hw, e⟩ => by
      rw [← e]; show R (G₀ (Φ (w, 1))) ∈ A'; rw [htop w hw]; exact hδA' _) fun z hz => ?_
    obtain ⟨v, rfl⟩ := hδr.superset hz
    have hvA : γ₁ v ∈ A := hγA' _
    refine ⟨γ₁ v, hvA, ?_⟩
    show R (G₀ (Φ (γ₁ v, 1))) = δ v
    rw [htop _ hvA, hγ₁i (hγu _ hvA).2 v.2 (hγu _ hvA).1, hδ₁ _ v.2]
  · obtain ⟨O, hO, hOU⟩ := exists_isOpen_inter_image hΔk hR.continuousOn hRi.injOn hG₀o
      (hUΔ.trans interior_subset)
    refine ⟨O, hO, ?_⟩
    rw [← hRΔ, hOU]
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hQint] at hw
      have hwA : γ₁ w.re ∈ A := hγA' _
      have huw : u (γ₁ w.re) = w.re :=
        hγ₁i (hγu _ hwA).2 (Ioo_subset_Icc_self hw.1) (hγu _ hwA).1
      refine ⟨(γ₁ w.re, w.im), ⟨⟨hwA, fun hr => ?_⟩, hw.2⟩, ?_⟩
      · rcases (hrim _ hwA).1 hr with e | e <;> rw [huw] at e
        exacts [hw.1.1.ne' e, hw.1.2.ne e]
      · show R (G₀ (Φ (γ₁ w.re, w.im))) = _
        simp only [Φ, huw, Complex.eta]
    · rintro ⟨⟨y, τ⟩, ⟨⟨hy, hyr⟩, hτ⟩, rfl⟩
      refine ⟨_, mem_image_of_mem G₀ (hQint.symm ▸ ⟨?_, hτ⟩ : Φ (y, τ) ∈ interior Q), rfl⟩
      exact ⟨(hγu y hy).2.1.lt_of_ne' fun e => hyr ((hrim y hy).2 (.inl e)),
        (hγu y hy).2.2.lt_of_ne fun e => hyr ((hrim y hy).2 (.inr e))⟩
  · rw [show A \ faceRim s = γ₁ '' Ioo 0 1 from ?_]
    · exact isPreconnected_Ioo.image _ γ.continuous.Icc_extend'.continuousOn
    ext y
    constructor
    · rintro ⟨hy, hyr⟩
      exact ⟨u y, ⟨(hγu y hy).2.1.lt_of_ne' fun e => hyr ((hrim y hy).2 (.inl e)),
        (hγu y hy).2.2.lt_of_ne fun e => hyr ((hrim y hy).2 (.inr e))⟩, (hγu y hy).1⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨hγA' _, fun hr => ?_⟩
      have huv : u (γ₁ v) = v :=
        hγ₁i (hγu _ (hγA' _)).2 (Ioo_subset_Icc_self hv) (hγu _ (hγA' _)).1
      rcases (hrim _ (hγA' _)).1 hr with e | e <;> rw [huv] at e
      exacts [hv.1.ne' e, hv.2.ne e]
  · exact (exists_side_iff h3 c).2 ⟨pc, hpc, qc, hqc, hpqc, hcseg⟩
  · rw [← hγimg]
    rintro _ ⟨v, hv, rfl⟩
    have hsub : γ₁ '' Ioo 0 1 ⊆ γ₁ '' Icc 0 1 \ faceRim s := by
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨mem_image_of_mem _ (Ioo_subset_Icc_self hw), fun hr => ?_⟩
      have huw : u (γ₁ w) = w :=
        hγ₁i (hγu _ (hγA' _)).2 (Ioo_subset_Icc_self hw) (hγu _ (hγA' _)).1
      rcases (hrim _ (hγA' _)).1 hr with e | e <;> rw [huw] at e
      exacts [hw.1.ne' e, hw.2.ne e]
    refine closure_mono hsub (image_closure_subset_closure_image γ.continuous.Icc_extend'
      (mem_image_of_mem γ₁ ?_))
    rwa [closure_Ioo zero_ne_one]

end KneserMilnor

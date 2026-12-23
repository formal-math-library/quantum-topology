/-
The gaps of the discs of a plane system.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.NoMonogonGaps
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.TubeLifts

/-!
# The gaps of a plane system

A level is in its body or clear of the link, so a gap of a middle disc runs in a tube along a leaf
`t = ±2`.  Such a line crosses the tube from one copy of the seam with the band to the other, and
these are on different circles: the two ends of a gap are not joined in the seams, so a disc with
two edges or more has no monogon.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.levelSet_mem_underBody_or`
* `SkeinStructure.StateSurface.BoxSystem.IsPlaneSystem.gapArc_notMem_connectedComponentIn`
-/

open Set Metric Filter Topology Manifold3 TopManifold
open scoped unitInterval Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {S : X.StateDiscs} {r R : ℝ}

/-- A level is in the body under it, or clear of the link. -/
theorem levelSet_mem_underBody_or {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hR : 3 ≤ R) {K : Set (EuclideanSpace ℝ (Fin 2))} {P : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ X.levelSet K r R s) : P ∈ X.underBody r R s ∨ P ∈ X.clearSet := by
  have hlift : ∀ {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ}, lift q z 2 = z := fun {q z} => by
    simp [lift]
  have hlow : ∀ {q : EuclideanSpace ℝ (Fin 2)} {z : ℝ},
      z ≤ SkeinStructure.Guts.BoxLeaf.floor (2 + s) → lift q z ∈ X.clearSet := fun {q z} hz =>
    Or.inl (by rw [mem_ofPred, hlift]; exact hz.trans (floor_lt hs).le)
  rcases hP with ⟨q, -, rfl⟩ | ⟨-, q, z, rfl, ⟨-, hz⟩ | ⟨-, hz⟩⟩
  · by_cases h : ∃ P, X.IsCollar K q P
    swap
    · push Not at h
      rw [X.levelMap_of_forall_not h]
      exact Or.inr (hlow le_rfl)
    obtain ⟨⟨x, p, t⟩, hP⟩ := h
    obtain ⟨-, hp, ht, -⟩ := id hP
    simp only at hp ht
    rw [X.levelMap_of_isCollar hP]
    rcases le_or_gt |t| 2 with h2 | h2
    · refine Or.inl (Or.inr (mem_iUnion.2 ⟨x, _, ⟨p, hp, leafOf s t, ?_, leafParam t, ?_,
        levelPoint_of_le h2⟩, rfl⟩))
      · exact abs_le.1 (leafOf_mem hs t).1.le
      · exact ⟨by rw [leafParam_of_le h2]; linarith [ht.1], min_le_left _ _⟩
    · rw [levelPoint_of_lt h2]
      exact Or.inr (hlow le_rfl)
  · exact Or.inr (hlow hz.2)
  · refine Or.inr (Or.inl ?_)
    rw [mem_ofPred, hlift, hz]
    linarith [hs.1]

/-- A connected set in finitely many disjoint closed sets is in one of them. -/
theorem exists_subset_of_preconnected {ι Z : Type*} [TopologicalSpace Z] [Finite ι]
    {C : ι → Set Z} (hC : ∀ i, IsClosed (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j))
    {A : Set Z} (hA : IsPreconnected A) (hne : A.Nonempty) (h : A ⊆ ⋃ i, C i) :
    ∃ i, A ⊆ C i := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h ha)
  refine ⟨i, fun b hb => by_contra fun hbi => ?_⟩
  obtain ⟨c, -, hci, hc⟩ := isPreconnected_closed_iff.1 hA (C i) (⋃ j ∈ {j | j ≠ i}, C j) (hC i)
    ((toFinite _).isClosed_biUnion fun j _ => hC j)
    (fun c hc => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h hc)
      rcases eq_or_ne j i with rfl | hji
      exacts [Or.inl hj, Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)])
    ⟨a, ha, hi⟩ ⟨b, hb, by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h hb)
      exact mem_iUnion₂.2 ⟨j, fun e : j = i => hbi (e ▸ hj), hj⟩⟩
  obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hc
  exact disjoint_left.1 (hd hji) hj hci

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {Y : Type} [TopologicalSpace Y] {π : Y → E} {m : ℕ}
  {Ds : Guts.DiscSystem
    (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))) m}
  {face : Fin m → Set (EuclideanSpace ℝ (Fin 2))}

/-- **The two ends of a gap of a plane system are not joined in the seams.** -/
theorem IsPlaneSystem.gapArc_notMem_connectedComponentIn
    (hPS : X.IsPlaneSystem (fun y => (π y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) r R Ds face)
    (hF : D.IsAllAStateSurface L (S.canSurface (1 / 4) one_pos))
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' S.canSurface (1 / 4) one_pos) E)
    (hπ : IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) π)
    (hX : Guts.IsPared
      (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))))
    (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)
    (hclear : Disjoint (frontier E) (Knot.stereoInv '' X.clearSet))
    (hround : ∀ (x : D.crossings) (p : ℝ) (ζ : ℂ), |p| ≤ 1 / 2 → ‖ζ + 1‖ ≤ 1 / 2 →
      (Knot.stereoInv (X.sectionPoint (1 / 4) x p ζ) ∈ E ↔ r ≤ ‖ζ + 1‖))
    (i : Fin m) (j : Fin (Ds.sides i)) :
    Ds.slab i (Ds.gapArc i j 1, 0) ∉ connectedComponentIn
      (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) ∩
        Guts.parabolic (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos))))
      (Ds.slab i (Ds.gapArc i j 0, 0)) := by
  have := hX.t2Space
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have := compactSpace_exterior hE
  have hB := StateSurface.boundary_eq_of_isCutAlongSurface hM
    (isClosed_exterior_allAStateSurface hF) (exists_sideChart_allAStateSurface hF hE) hπ
  obtain ⟨-, -, -, -, hinj, -, -, -⟩ := id hπ
  choose Γ hΓ hΓb hΓP hΓj using fun x => X.exists_tubeLift S hF hE hπ hr hround x
  -- the lines in the tubes along the outer leaves
  let leaf : Bool → ℝ := fun σ' => if σ' then 2 else -2
  have hleaf : ∀ σ', leaf σ' ∈ Icc (-width) width := fun σ' => by
    cases σ' <;> simp only [leaf, width] <;> constructor <;> norm_num
  have hτ : ∀ v : I, 2 * Real.pi * (v : ℝ) ∈ Icc 0 (2 * Real.pi) := fun v =>
    ⟨by have := v.2.1; positivity, by nlinarith [v.2.2, Real.pi_pos]⟩
  let pl : Bool → I → Icc (-(crossingWidth / 2)) (crossingWidth / 2) := fun σ' v =>
    ⟨tubePlane (2 * Real.pi * v) (leaf σ'), abs_le.1 (abs_tubePlane_le (hτ v) (hleaf σ'))⟩
  let line : D.crossings × Bool → I → Y := fun k v => Γ k.1 (pl k.2 v, v)
  have hline : ∀ k, Continuous (line k) := fun k => by
    refine (Γ k.1).continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_id)
    simp only [tubePlane]
    fun_prop
  have hlineπ : ∀ k v, (π (line k v) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (X.tubePoint r k.1 (2 * Real.pi * v) (leaf k.2)) := fun k v =>
    hΓ k.1 (pl k.2 v, v)
  have hkey : ∀ {k l v w}, line k v = line l w → k = l ∧ v = w := by
    intro k l v w e
    have e' := Knot.stereoInv_injective ((hlineπ k v).symm.trans ((congrArg (fun y =>
      (π y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) e).trans (hlineπ l w)))
    have := X.injOn_tubePoint hr
      (show ((k.1, 2 * Real.pi * (v : ℝ), leaf k.2) : D.crossings × ℝ × ℝ) ∈
        univ ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (-width) width from ⟨trivial, hτ _, hleaf _⟩)
      (show ((l.1, 2 * Real.pi * (w : ℝ), leaf l.2) : D.crossings × ℝ × ℝ) ∈
        univ ×ˢ Icc 0 (2 * Real.pi) ×ˢ Icc (-width) width from ⟨trivial, hτ _, hleaf _⟩) e'
    simp only [Prod.mk.injEq] at this
    refine ⟨Prod.ext this.1 ?_, Subtype.ext (mul_left_cancel₀ (by positivity) this.2.1)⟩
    have h3 := this.2.2
    revert h3
    cases k.2 <;> cases l.2 <;> simp [leaf] <;> norm_num
  intro hgap
  set γ : I → Y := fun t => Ds.slab i (Ds.gapArc i j t, 0) with hγdef
  have hγ : Continuous γ := by
    have := (Ds.isOpenEmbedding_slab i).continuous
    simp only [hγdef, Guts.DiscSystem.gapArc]
    fun_prop
  have hk : (Ds.sides i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt j.pos)
  have hPiff : ∀ t : I,
      γ t ∈ π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) ↔
        t = 0 ∨ t = 1 := by
    intro t
    rw [Ds.slab_mem_iff i]
    simp only [Guts.DiscSystem.gapArc, Circle.norm_coe, true_and]
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hk, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im,
      show Real.pi * (2 * ((j : ℕ) : ℝ) + 1 + (t : ℝ)) =
        Real.pi * (1 + (t : ℝ)) + (j : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi,
      show Real.pi * (1 + (t : ℝ)) = Real.pi * t + Real.pi by ring, Real.sin_add_pi, neg_nonneg]
    constructor
    · intro h
      by_contra hne
      push Not at hne
      have h0 : 0 < (t : ℝ) := t.2.1.lt_of_ne fun e => hne.1 (Subtype.ext e.symm)
      have h1 : (t : ℝ) < 1 := t.2.2.lt_of_ne fun e => hne.2 (Subtype.ext e)
      exact h.not_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (mul_lt_of_lt_one_right Real.pi_pos h1))
    · rintro (rfl | rfl) <;> simp
  -- a gap off the surface is on such a line
  have hopen : ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ k v, γ t = line k v := by
    intro t h0 h1
    have hoff : γ t ∉ π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) :=
      fun h => ((hPiff t).1 h).elim h0 h1
    have hb : π (γ t) ∈ TopManifold.boundary 3 E :=
      (hB.subset ((Ds.slab_mem_boundary_iff i _).2 (Circle.norm_coe _))).resolve_left hoff
    rw [mem_boundary_exterior_iff hE] at hb
    have hlev : (π (γ t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        Knot.stereoInv '' X.levelSet (face i) r R (slabLevel 0) := by
      rw [← hPS.image_level i 0]
      exact mem_image_of_mem _ ⟨(Ds.gapArc i j t, 0), rfl, rfl⟩
    rw [show slabLevel 0 = 0 by simp [slabLevel]] at hlev
    obtain ⟨P, hP, hPeq⟩ := hlev
    have h0I : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    have hPfr : Knot.stereoInv P ∈ frontier E := by
      rw [hPeq]
      exact ⟨subset_closure (π (γ t)).2, hb⟩
    rcases levelSet_mem_underBody_or h0I hR.1 hP with hPB | hPc
    swap
    · exact absurd (mem_image_of_mem _ hPc) (disjoint_left.1 hclear hPfr)
    obtain ⟨x, τ, hτ', u, hu, rfl⟩ :=
      X.exists_tubePoint_of_mem_frontier hr h0I hclear hround hPB hPfr
    have huw : u ∈ Icc (-width) width := by
      simp only [width]
      constructor <;> linarith [hu.1, hu.2]
    have habs := X.abs_eq_of_tubePoint_mem_levelSet hr h0I (by linarith [hR.1]) hτ' huw hP
    rw [add_zero] at habs
    obtain ⟨σ', hσ'⟩ : ∃ σ', leaf σ' = u := by
      rcases eq_or_eq_neg_of_abs_eq habs with h | h
      exacts [⟨true, h.symm⟩, ⟨false, h.symm⟩]
    let v : I := ⟨τ / (2 * Real.pi), div_nonneg hτ'.1 (by positivity),
      (div_le_one (by positivity)).2 hτ'.2⟩
    have hv : 2 * Real.pi * (v : ℝ) = τ := by
      simp only [v]
      field_simp
    refine ⟨(x, σ'), v, ?_⟩
    have heq : π (γ t) = π (line (x, σ') v) := Subtype.ext (by
      rw [hlineπ, hv, hσ']
      exact hPeq.symm)
    exact hinj hoff (fun h => hoff (by rwa [mem_preimage, ← heq] at h)) heq
  have hall : ∀ t, γ t ∈ ⋃ k, range (line k) := by
    intro t
    have hd : t ∈ closure {v : I | v ≠ 0 ∧ v ≠ 1} := by
      rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
      have hsub : Ioo (0 : ℝ) 1 ⊆ Subtype.val '' {v : I | v ≠ 0 ∧ v ≠ 1} := fun w hw =>
        ⟨⟨w, Ioo_subset_Icc_self hw⟩,
          ⟨fun e => hw.1.ne' (congrArg Subtype.val e), fun e => hw.2.ne (congrArg Subtype.val e)⟩,
          rfl⟩
      refine closure_mono hsub ?_
      rw [closure_Ioo zero_ne_one]
      exact t.2
    have hcl : IsClosed (⋃ k, range (line k)) :=
      isClosed_iUnion_of_finite fun k => (isCompact_range (hline k)).isClosed
    refine hcl.closure_eq.subset (map_mem_closure hγ hd fun w hw => ?_)
    obtain ⟨k, v, hv⟩ := hopen w hw.1 hw.2
    exact mem_iUnion.2 ⟨k, v, hv.symm⟩
  obtain ⟨k, hk'⟩ := exists_subset_of_preconnected (fun k => (isCompact_range (hline k)).isClosed)
    (fun k l hkl => disjoint_left.2 fun _ ⟨v, hv⟩ ⟨w, hw⟩ => hkl (hkey (hv.trans hw.symm)).1)
    (isPreconnected_range hγ) ⟨γ 0, mem_range_self _⟩ (range_subset_iff.2 hall)
  obtain ⟨v, hv⟩ := hk' (mem_range_self 0)
  obtain ⟨w, hw⟩ := hk' (mem_range_self 1)
  have hend : ∀ {a : I},
      line k a ∈ π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) →
        a = 0 ∨ a = 1 := fun h => (hΓP k.1 _).1 h
  have hv01 := hend (hv ▸ (hPiff 0).2 (Or.inl rfl))
  have hw01 := hend (hw ▸ (hPiff 1).2 (Or.inr rfl))
  have hvw : v ≠ w := by
    rintro rfl
    have e := congrArg Prod.fst ((Ds.isOpenEmbedding_slab i).injective (hv.symm.trans hw))
    simp only [Guts.DiscSystem.gapArc, Subtype.mk.injEq] at e
    obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective e)
    have hq' : (-1 : ℝ) = q * (2 * (Ds.sides i : ℝ)) := by
      field_simp at hq
      norm_num at hq
      nlinarith [Real.pi_pos]
    have h3 : (-1 : ℤ) = q * (2 * (Ds.sides i : ℤ)) := by exact_mod_cast hq'
    have : (2 : ℤ) ∣ -1 := ⟨q * Ds.sides i, by linarith⟩
    omega
  -- the two ends are not joined in the seams
  obtain ⟨N, A, hA, hAd, hpar, hAP, -, -⟩ := hX.exists_annuli
  set Q := π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)) ∩
    Guts.parabolic (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' S.canSurface (1 / 4) one_pos)))
  let C : Fin N × Bool → Set Y := fun a => A a.1 '' (univ ×ˢ {if a.2 then (1 : I) else 0})
  have hC : ∀ a, IsCompact (C a) := fun a =>
    (isCompact_univ.prod isCompact_singleton).image (A a.1).continuous
  have hCd : Pairwise fun a b => Disjoint (C a) (C b) := by
    rintro ⟨a, e⟩ ⟨b, e'⟩ hab
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    obtain rfl : b = a := by
      by_contra hba
      exact disjoint_left.1 (hAd hba) ⟨q, he⟩ (mem_range_self p)
    rw [(hA b).injective he] at hq
    have : (if e then (1 : I) else 0) = if e' then 1 else 0 := hp.2.symm.trans hq.2
    cases e <;> cases e' <;> simp at this hab
  have hQ : Q ⊆ ⋃ a, C a := by
    rintro y ⟨hyP, hy⟩
    obtain ⟨a, p, rfl⟩ := mem_iUnion.1 (hpar.subset hy)
    rcases (hAP a p).1 hyP with h | h
    exacts [mem_iUnion.2 ⟨(a, false), p, ⟨trivial, h⟩, rfl⟩,
      mem_iUnion.2 ⟨(a, true), p, ⟨trivial, h⟩, rfl⟩]
  have hx : γ 0 ∈ Q := ⟨(hPiff 0).2 (Or.inl rfl), Ds.slab_gapArc_mem_parabolic i j 0 0⟩
  obtain ⟨a, ha⟩ := exists_subset_of_preconnected (fun a => (hC a).isClosed) hCd
    isPreconnected_connectedComponentIn (connectedComponentIn_nonempty_iff.2 hx)
    ((connectedComponentIn_subset Q _).trans hQ)
  obtain ⟨⟨z, e⟩, ⟨-, he⟩, hz⟩ := ha (mem_connectedComponentIn hx)
  obtain ⟨⟨z', e'⟩, ⟨-, he'⟩, hz'⟩ := ha hgap
  obtain rfl : e = if a.2 then 1 else 0 := he
  obtain rfl : e' = if a.2 then 1 else 0 := he'
  have hj : JoinedIn Q (γ 0) (γ 1) := by
    have hp : PathConnectedSpace Circle := by infer_instance
    refine ⟨(((PathConnectedSpace.somePath z z').map
      (f := fun u => A a.1 (u, if a.2 then 1 else 0)) (by fun_prop))).cast hz.symm hz'.symm,
      fun t => ?_⟩
    exact ⟨(hAP _ _).2 (by cases a.2 <;> simp),
      hpar.symm.subset (mem_iUnion.2 ⟨a.1, mem_range_self _⟩)⟩
  rw [← hv, ← hw] at hj
  rcases hv01 with rfl | rfl <;> rcases hw01 with rfl | rfl
  · exact hvw rfl
  · exact hΓj k.1 _ _ hj
  · exact hΓj k.1 _ _ hj.symm
  · exact hvw rfl

end SkeinStructure.StateSurface.BoxSystem

end

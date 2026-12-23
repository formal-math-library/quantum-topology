/-
Components of a link in an open three-space of the sphere.
-/
import Canon.Bridge.Proofs.Knot.Menasco.LinkComplement

/-!
# Links with components in a three-space

If an open three-space in the three-sphere holds some of the components of a link and misses the
others, a large sphere in it bounds no ball in the complement, since each of its two sides meets
the link; so the complement is reducible.

## Main result

* `Knot.Link.not_isIrreducible_complement_of_isOpenEmbedding`.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff Real

namespace Knot

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {L : Link (𝓡 3) S3 n}

/-- A link with irreducible complement has no component outside an open three-space of the
sphere that holds another component and cuts none. -/
theorem Link.not_isIrreducible_complement_of_isOpenEmbedding {ψ : E3 → S3}
    (hψ : IsOpenEmbedding ψ) {i j : Fin n} (hi : L i 0 ∉ range ψ)
    (hj : range (L j) ⊆ range ψ)
    (hk : ∀ k, range (L k) ⊆ range ψ ∨ Disjoint (range (L k)) (range ψ)) :
    ¬ Canon.IsIrreducible ↥L.complement := by
  intro hirr
  have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- the part of the link in three-space is bounded
  have hK : IsCompact (ψ ⁻¹' L.carrier) := by
    have h : ∀ k, IsCompact (ψ ⁻¹' range (L k)) := fun k => by
      rcases hk k with h | h
      · rw [hψ.isInducing.isCompact_iff, image_preimage_eq_of_subset h]
        exact Function.Periodic.compact_of_continuous (L.periodic k) Real.two_pi_pos.ne'
          (L.contMDiff k).continuous
      · rw [preimage_eq_empty h]
        exact isCompact_empty
    have : ψ ⁻¹' L.carrier = ⋃ k, ψ ⁻¹' range (L k) := by
      rw [← preimage_iUnion]
      rfl
    exact this ▸ isCompact_iUnion h
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.exists_pos_norm_le
  let C : ℝ := 2 * R
  have hC : 0 < C := mul_pos two_pos hR0
  let e : E3 ≃ₜ E3 := Homeomorph.smulOfNeZero C hC.ne'
  let χ : E3 → S3 := ψ ∘ e
  have hχ : IsOpenEmbedding χ := hψ.comp e.isOpenEmbedding
  have hχr : range χ = range ψ := e.surjective.range_comp ψ
  have hsmall : ∀ x, χ x ∈ L.carrier → ‖x‖ < 3 / 4 := fun x hx => by
    have h : ‖C • x‖ ≤ R := hR _ hx
    rw [norm_smul, Real.norm_of_nonneg hC.le] at h
    have : C = 2 * R := rfl
    nlinarith [norm_nonneg x]
  -- the separating sphere, with its collar
  let Sph : Set ↥L.complement := Subtype.val ⁻¹' (χ '' sphere 0 1)
  have hmem : ∀ x : E3, 3 / 4 ≤ ‖x‖ → χ x ∈ L.complement := fun x hx =>
    fun h => not_lt.2 hx (hsmall x h)
  let σ : sphere (0 : E3) 1 → Sph := fun u =>
    ⟨⟨χ u, hmem _ (by rw [mem_sphere_zero_iff_norm.1 u.2]; norm_num)⟩, mem_image_of_mem χ u.2⟩
  have hσ : IsEmbedding σ := by
    refine IsEmbedding.of_comp (by fun_prop) continuous_subtype_val ?_
    exact IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      (hχ.isEmbedding.comp IsEmbedding.subtypeVal)
  have hσs : Surjective σ := by
    rintro ⟨⟨y, hy⟩, u, hu, hux⟩
    exact ⟨⟨u, hu⟩, Subtype.ext (Subtype.ext hux)⟩
  let g : Sph ≃ₜ sphere (0 : E3) 1 := (hσ.toHomeomorphOfSurjective hσs).symm
  let sh : Ioo (-1 : ℝ) 1 → Ioi (0 : ℝ) := fun t => ⟨1 + t.1 / 4, by
    show 0 < 1 + t.1 / 4
    linarith [t.2.1]⟩
  have hsh : IsOpenEmbedding sh := by
    refine IsOpenEmbedding.of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal ?_
    exact ((Homeomorph.mulRight₀ (4⁻¹ : ℝ) (by norm_num)).trans
      (Homeomorph.addLeft (1 : ℝ))).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  let pol : sphere (0 : E3) 1 × Ioo (-1 : ℝ) 1 → E3 := fun q =>
    ((homeomorphUnitSphereProd E3).symm (q.1, sh q.2)).1
  have hpol : IsOpenEmbedding pol := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd E3).symm.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hsh))
  have hpoln : ∀ q, 3 / 4 ≤ ‖pol q‖ := fun q => by
    have h : ‖pol q‖ = 1 + q.2.1 / 4 := by
      show ‖((sh q.2 : ℝ) • (q.1 : E3))‖ = _
      rw [norm_smul, mem_sphere_zero_iff_norm.1 q.1.2, mul_one,
        Real.norm_of_nonneg (show (0 : ℝ) ≤ sh q.2 from (sh q.2).2.le)]
    linarith [q.2.2.1]
  let c : Sph × Ioo (-1 : ℝ) 1 → ↥L.complement := fun q =>
    ⟨χ (pol (g q.1, q.2)), hmem _ (hpoln _)⟩
  have hc : IsOpenEmbedding c := .of_comp c L.complement.2.isOpenEmbedding_subtypeVal
    (hχ.comp (hpol.comp (g.prodCongr (Homeomorph.refl _)).isOpenEmbedding))
  obtain ⟨f, hf, hfS⟩ := hirr.2 Sph ⟨g⟩ ⟨c, hc, fun u => Subtype.ext (by
    show χ (pol (g u, _)) = (u : ↥L.complement)
    have : pol (g u, ⟨0, by simp⟩) = g u := by
      show ((sh _ : ℝ) • ((g u : sphere (0 : E3) 1) : E3)) = _
      simp [sh]
    rw [this]
    exact congrArg (fun z : Sph => ((z : ↥L.complement) : S3)) (g.symm_apply_apply u))⟩
  let B : closedBall (0 : E3) 1 → S3 := fun p => f p
  have hB : IsEmbedding B := IsEmbedding.subtypeVal.comp hf
  have hBS : B '' {p | ‖(p : E3)‖ = 1} = χ '' sphere 0 1 := by
    show (fun p => (f p : S3)) '' _ = _
    rw [← image_image (Subtype.val : ↥L.complement → S3), hfS]
    show Subtype.val '' (Subtype.val ⁻¹' (χ '' sphere 0 1)) = _
    refine (Subtype.image_preimage_coe (L.complement : Set S3) _).trans (inter_eq_right.2 ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact hmem u (by rw [mem_sphere_zero_iff_norm.1 hu]; norm_num)
  have hBL : ∀ p, B p ∉ L.carrier := fun p => (f p).2
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hBcl : IsClosed (range B) := (isCompact_range hB.continuous).isClosed
  set O := B '' {p | ‖(p : E3)‖ < 1}
  have hO : IsOpen O := isOpen_image_openBall hB
  have hrange : range B = O ∪ χ '' sphere 0 1 := by
    rw [← hBS, ← image_union, ← image_univ]
    congr 1
    ext p
    simpa using (le_iff_lt_or_eq.1 (mem_closedBall_zero_iff.1 p.2))
  have hOS : ∀ y ∈ O, y ∉ χ '' sphere 0 1 := by
    rintro _ ⟨p, hp, rfl⟩ h
    rw [← hBS] at h
    obtain ⟨q, hq, hqp⟩ := h
    rw [hB.injective hqp] at hq
    exact (ne_of_lt (show ‖(p : E3)‖ < 1 from hp)) hq
  -- a connected set off the sphere is inside or outside the new ball
  have hdich : ∀ A : Set E3, IsPreconnected A → (∀ x ∈ A, ‖x‖ ≠ 1) →
      χ '' A ⊆ O ∨ χ '' A ⊆ (range B)ᶜ := fun A hA hAn => by
    refine (hA.image _ hχ.continuous.continuousOn).subset_or_subset hO hBcl.isOpen_compl
      (disjoint_compl_right.mono_left (hrange ▸ subset_union_left)) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine or_iff_not_imp_right.2 fun h => (hrange.subset (not_not.1 h)).resolve_right ?_
    rintro ⟨u, hu, hux⟩
    exact hAn x hx (hχ.injective hux ▸ mem_sphere_zero_iff_norm.1 hu)
  have hin : χ '' ball 0 1 ⊆ (range B)ᶜ := by
    refine (hdich _ (convex_ball _ _).isPreconnected fun x hx =>
      (mem_ball_zero_iff.1 hx).ne).resolve_left fun h => ?_
    obtain ⟨x, hx⟩ := hχr.symm.subset (hj (mem_range_self 0))
    have hxL : χ x ∈ L.carrier := hx ▸ mem_iUnion.2 ⟨j, mem_range_self 0⟩
    obtain ⟨p, -, hp⟩ := h (mem_image_of_mem χ
      (mem_ball_zero_iff.2 ((hsmall x hxL).trans (by norm_num))))
    exact hBL p (hp ▸ hxL)
  -- so the new ball fills the outer shell
  let shell : Set E3 := pol '' (univ ×ˢ {t : Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)})
  have hshell : IsPreconnected shell := by
    have hconn : IsPreconnected (univ : Set (sphere (0 : E3) 1)) :=
      have := isConnected_iff_connectedSpace.1 (isConnected_sphere (E := E3) (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
      isPreconnected_univ
    refine (hconn.prod ?_).image _ hpol.continuous.continuousOn
    rw [← IsEmbedding.subtypeVal.isPreconnected_image]
    convert isPreconnected_Ioo (a := (0 : ℝ)) (b := 1) using 1
    ext t
    exact ⟨fun ⟨s, hs, hst⟩ => hst ▸ ⟨hs, s.2.2⟩,
      fun ht => ⟨⟨t, by linarith [ht.1], ht.2⟩, ht.1, rfl⟩⟩
  have hpol1 : ∀ q, ‖pol q‖ = 1 + q.2.1 / 4 := fun q => by
    show ‖((sh q.2 : ℝ) • (q.1 : E3))‖ = _
    rw [norm_smul, mem_sphere_zero_iff_norm.1 q.1.2, mul_one,
      Real.norm_of_nonneg (show (0 : ℝ) ≤ sh q.2 from (sh q.2).2.le)]
  have hnb : ∀ u ∈ sphere (0 : E3) 1, u ∈ range pol := fun u hu => ⟨(⟨u, hu⟩, ⟨0, by simp⟩), by
    show ((sh _ : ℝ) • u) = u
    simp [sh]⟩
  have hout : χ '' shell ⊆ O := by
    refine (hdich _ hshell ?_).resolve_right fun h => ?_
    · rintro _ ⟨q, hq, rfl⟩ h1
      rw [hpol1] at h1
      linarith [show (0 : ℝ) < q.2 from hq.2]
    -- a point of the sphere is a limit of the open part
    obtain ⟨u, hu⟩ : (sphere (0 : E3) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
    obtain ⟨p, hp, hpu⟩ := hBS.superset (mem_image_of_mem χ hu)
    have hcl : χ u ∈ closure O := by
      rw [← hpu]
      refine map_mem_closure hB.continuous ?_ (fun q hq => mem_image_of_mem B hq)
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
      refine closure_mono ?_ (show (p : E3) ∈ closure (ball 0 1) by
        rw [closure_ball _ one_ne_zero]; exact p.2)
      exact fun v hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩
    obtain ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, hyO⟩ := mem_closure_iff.1 hcl (χ '' range pol)
      (hχ.isOpenMap _ hpol.isOpen_range) (mem_image_of_mem χ (hnb u hu))
    rcases lt_trichotomy (q.2 : ℝ) 0 with ht | ht | ht
    · exact hin (mem_image_of_mem χ (mem_ball_zero_iff.2 (by rw [hpol1]; linarith)))
        (hrange.symm.subset (Or.inl hyO))
    · exact hOS _ hyO
        (mem_image_of_mem χ (mem_sphere_zero_iff_norm.2 (by rw [hpol1, ht]; norm_num)))
    · exact h (mem_image_of_mem χ (mem_image_of_mem pol ⟨trivial, ht⟩))
        (hrange.symm.subset (Or.inl hyO))
  -- the two balls cover the sphere
  set P := range B ∪ χ '' closedBall 0 1
  have hPeq : P = O ∪ χ '' ball 0 1 ∪ χ '' range pol := by
    refine Subset.antisymm ?_ ?_
    · rintro y (hy | ⟨x, hx, rfl⟩)
      · rcases hrange.subset hy with hy | ⟨u, hu, rfl⟩
        · exact Or.inl (Or.inl hy)
        · exact Or.inr (mem_image_of_mem χ (hnb u hu))
      · rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
        · exact Or.inl (Or.inr (mem_image_of_mem χ (mem_ball_zero_iff.2 h)))
        · exact Or.inr (mem_image_of_mem χ (hnb x (mem_sphere_zero_iff_norm.2 h)))
    · rintro y ((hy | ⟨x, hx, rfl⟩) | ⟨_, ⟨q, rfl⟩, rfl⟩)
      · exact Or.inl (hrange ▸ Or.inl hy)
      · exact Or.inr (mem_image_of_mem χ (ball_subset_closedBall hx))
      · rcases le_or_gt (q.2 : ℝ) 0 with ht | ht
        · exact Or.inr (mem_image_of_mem χ (mem_closedBall_zero_iff.2 (by rw [hpol1]; linarith)))
        · exact Or.inl (hrange ▸ Or.inl (hout (mem_image_of_mem χ
            (mem_image_of_mem pol ⟨trivial, ht⟩))))
  have hPo : IsOpen P := hPeq ▸
    ((hO.union (hχ.isOpenMap _ isOpen_ball)).union (hχ.isOpenMap _ hpol.isOpen_range))
  have hPc : IsClosed P :=
    hBcl.union ((isCompact_closedBall (0 : E3) 1).image hχ.continuous).isClosed
  have : ConnectedSpace S3 := isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have hPu : P = univ := IsClopen.eq_univ ⟨hPc, hPo⟩
    ⟨_, Or.inr (mem_image_of_mem χ (mem_closedBall_self zero_le_one))⟩
  rcases hPu.superset (mem_univ (L i 0)) with ⟨p, hp⟩ | ⟨x, -, hx⟩
  · exact hBL p (hp ▸ mem_iUnion.2 ⟨i, mem_range_self 0⟩)
  · exact hi (hχr.subset ⟨x, hx⟩)

end Knot

end

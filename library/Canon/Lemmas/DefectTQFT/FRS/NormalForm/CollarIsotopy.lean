/-
Isotopies between collars of a surface.
-/
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LineMap
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.CollarExtension
import Canon.Lemmas.DefectTQFT.Manifold.CollarGermSlide
import Canon.Lemmas.Manifold.CollarConj
import Canon.Lemmas.Manifold.CollarSqueeze

/-!
# Isotopies between collars

Two collars whose projections have one germ at some boundary points are carried to each other, as
far as the depth `1` and the lines over these points are concerned, by an isotopy supported in
the interior; an isotopy along the lines of one collar lifts a compact set of interior points
beyond the depth `1 / 2`.

Route: the collar map of the first is corrected near the boundary to that of the second, and
both are squeezed along their lines to small depths.

## Main results

* `DefectTQFT.FRS.IsCollar.exists_isotopy`: the isotopy between collars.
* `DefectTQFT.FRS.IsCollar.exists_lift_isotopy`: the lift.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

section Slide

variable [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M] [CompactSpace M]
  {C : EuclideanHalfSpace 1 × M → X}

/-- **A slide along the lines of a collar map**, by an isotopy of the depths fixed off `(a, b)`. -/
theorem exists_lineSlide (hC : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C)
    (hinj : Injective C) (χ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ) ℝ) {a b : ℝ} (ha : 0 < a)
    (hχ : χ.support ⊆ Ioo a b) :
    ∃ ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X,
      ψ.support ⊆ C '' {p | halfLineCoord p.1 ∈ Ioo a b} ∧
      ∀ p, ψ.toFun 1 (C p) = C (halfLineMap (χ.toFun 1) p.1, p.2) := by
  have hfix : ∀ t ∉ Ioo a b, χ.toFun 1 t = t := fun t ht => χ.fixed 1 t fun h => ht (hχ h)
  -- the product with the bottom
  let χM : Clasper.SupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × M) :=
    { toFun := fun t p => (χ.toFun t p.1, p.2)
      invFun := fun t p => (χ.invFun t p.1, p.2)
      support := χ.support ×ˢ univ
      left_inv := fun t p => Prod.ext (χ.left_inv t p.1) rfl
      right_inv := fun t p => Prod.ext (χ.right_inv t p.1) rfl
      contMDiff_toFun := (χ.contMDiff_toFun.comp
        (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
          (contMDiff_snd.comp contMDiff_snd)
      contMDiff_invFun := (χ.contMDiff_invFun.comp
        (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
          (contMDiff_snd.comp contMDiff_snd)
      map_zero := fun p => Prod.ext (χ.map_zero p.1) rfl
      isCompact_support := χ.isCompact_support.prod isCompact_univ
      support_subset_interior := fun p _ => BoundarylessManifold.isInteriorPoint
      fixed := fun t p hp => Prod.ext (χ.fixed t p.1 fun h => hp ⟨h, mem_univ _⟩) rfl }
  set j : ℝ × M → X := fun q => C (halfLineMk q.1, q.2) with hj
  have hline : ∀ q : ℝ × M, 0 < q.1 →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ j q := fun q hq => by
    have h1 := isLocalDiffeomorphAt_prod_halfLineMk_add (J := 𝓡 1) (N := M) (a := (0 : ℝ))
      (p := q) (by simpa using hq)
    simp only [zero_add] at h1
    exact IsLocalDiffeomorphAt.comp _ _ h1 (hC _)
  set O : Set (ℝ × M) := Ioi 0 ×ˢ univ with hO
  have hjinj : InjOn j O := fun p hp q hq hpq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hinj hpq)
    refine Prod.ext ?_ h2
    have := congrArg halfLineCoord h1
    rwa [halfLineCoord_mk_of_nonneg (le_of_lt hp.1),
      halfLineCoord_mk_of_nonneg (le_of_lt hq.1)] at this
  obtain ⟨ψ, hψ, hψj, -⟩ := χM.exists_push (I := 𝓡∂ 2) (j := j) (O := O)
    (isOpen_Ioi.prod isOpen_univ) (fun p _ => BoundarylessManifold.isInteriorPoint)
    (fun q hq => (hline q hq.1).contMDiffAt.contMDiffWithinAt) hjinj
    (fun q hq => ((hline q hq.1).mfderivToContinuousLinearEquiv (by simp)).bijective)
    fun q hq => ⟨ha.trans (hχ hq.1).1, mem_univ _⟩
  refine ⟨ψ, ?_, fun p => ?_⟩
  · rw [hψ]
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨(halfLineMk q.1, q.2), ?_, rfl⟩
    show halfLineCoord (halfLineMk q.1) ∈ Ioo a b
    rw [halfLineCoord_mk_of_nonneg (ha.trans (hχ hq.1).1).le]
    exact hχ hq.1
  · by_cases hp : 0 < halfLineCoord p.1
    · have hpe : C p = j (halfLineCoord p.1, p.2) :=
        congrArg C (Prod.ext (halfLineMk_coord _).symm rfl)
      rw [hpe, hψj 1 _ ⟨mem_Ioi.2 hp, mem_univ _⟩]
      rfl
    have hp0 : halfLineCoord p.1 ∉ Ioo a b := fun h => hp (ha.trans h.1)
    rw [halfLineMap_eq_self (hfix _ hp0)]
    refine ψ.fixed 1 _ fun h => ?_
    rw [hψ] at h
    obtain ⟨q, hq, he⟩ := h
    have h1 := congrArg (fun r => halfLineCoord r.1) (hinj he)
    simp only [halfLineCoord_mk_of_nonneg (ha.trans (hχ hq.1).1).le] at h1
    exact hp0 (h1 ▸ hχ hq.1)

end Slide

/-- An increasing isotopy of the line which moves a point to another inside an interval. -/
theorem exists_depthSlide {a b x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hx₁ : x₁ ∈ Ioo a b) :
    ∃ χ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ) ℝ, χ.support ⊆ Ioo a b ∧
      StrictMono (χ.toFun 1) ∧ χ.toFun 1 x₀ = x₁ ∧ ∀ t ∉ Ioo a b, χ.toFun 1 t = t := by
  obtain ⟨χ, hχ, -, -, hmove⟩ := Clasper.SupportedIsotopy.exists_carry
    (κ := fun v x : ℝ => x + v * (x₁ - x₀)) (κ' := fun v x : ℝ => x - v * (x₁ - x₀))
    (by fun_prop) (by fun_prop) (fun v x => by ring) (fun v x => by ring) zero_le_one
    (isCompact_singleton (x := x₀)) isClosed_empty (isOpen_Ioo (a := a) (b := b))
    (fun _ _ _ _ => notMem_empty _) fun v hv x hx => by
      rw [mem_singleton_iff.1 hx]
      have := (convex_Ioo a b).add_smul_sub_mem hx₀ hx₁ hv
      simpa [smul_eq_mul] using this
  obtain ⟨g, -, -, -, hgm, hge⟩ := exists_displacement_of_isotopy χ
  exact ⟨χ, hχ, fun s t hst => by simpa only [hge] using hgm hst,
    by simpa using hmove x₀ rfl, fun t ht => χ.fixed 1 t fun h => ht (hχ h)⟩

variable [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X]
  (o : Manifold.Orientation (𝓡∂ 2) X) {d₁ d₀ : X → ℝ} {π₁ π₀ : X → X} {K : Set X}

omit [IsManifold (𝓡∂ 2) ∞ X] [CompactSpace X] in
/-- Near the bottom the collar map of the second collar is the collar map of the first one moved
by a diffeomorphism of the cylinder which is the identity from the depth `1` on and keeps the
lines over the points at which the projections have one germ. -/
theorem exists_corrected {c : BoundaryCollar X} [Nonempty c.base.carrier]
    (h₁ : IsCollar d₁ π₁) (h₀ : IsCollar d₀ π₀)
    {C₁ C₀ : EuclideanHalfSpace 1 × c.base.carrier → X}
    (hC₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C₁) (hi₁ : Injective C₁)
    (he₁ : ∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 ≤ 1 →
      d₁ (C₁ p) = halfLineCoord p.1 ∧ π₁ (C₁ p) = c.point 0 p.2)
    (hC₀ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C₀) (hi₀ : Injective C₀)
    (he₀ : ∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 ≤ 1 →
      d₀ (C₀ p) = halfLineCoord p.1 ∧ π₀ (C₀ p) = c.point 0 p.2)
    {P : Set X} (hP : P.Finite) (hgerm : ∀ p ∈ P, π₁ =ᶠ[𝓝 p] π₀) :
    ∃ (Γ : (EuclideanHalfSpace 1 × c.base.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), (𝓡∂ 1).prod (𝓡 1)⟯
        (EuclideanHalfSpace 1 × c.base.carrier)) (ε : ℝ), 0 < ε ∧
      (∀ p, 1 ≤ halfLineCoord p.1 → Γ p = p) ∧
      (∀ p, halfLineCoord (Γ p).1 ≤ 1 ↔ halfLineCoord p.1 ≤ 1) ∧
      (∀ p, halfLineCoord (Γ p).1 = 1 ↔ halfLineCoord p.1 = 1) ∧
      (∀ p, halfLineCoord p.1 < ε → C₁ (Γ p) = C₀ p) ∧
      (∀ p, c.point 0 p.2 ∈ P → (Γ p).2 = p.2) ∧
      ∀ p, halfLineCoord p.1 ≤ 1 → c.point 0 (Γ p).2 ∈ P → (Γ p).2 = p.2 := by
  classical
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hcoord : Continuous fun p : EuclideanHalfSpace 1 × c.base.carrier => halfLineCoord p.1 :=
    continuous_halfLineCoord.comp continuous_fst
  have hbot : ∀ {d : X → ℝ} {π : X → X} {C : EuclideanHalfSpace 1 × c.base.carrier → X},
      IsCollar d π → (∀ p : EuclideanHalfSpace 1 × c.base.carrier, halfLineCoord p.1 ≤ 1 →
        d (C p) = halfLineCoord p.1 ∧ π (C p) = c.point 0 p.2) →
      ∀ m, C (halfLineMk 0, m) = c.point 0 m := by
    intro d π C h he m
    obtain ⟨e1, e2⟩ := he (halfLineMk 0, m) (by rw [hzero]; exact zero_le_one)
    rw [← e2, h.2.2.1 _ ((h.1.eq_zero_iff _).1 (e1.trans hzero))]
  -- the germ of the change of collar map
  set g := fun p => invFun C₁ (C₀ p) with hg
  set h := fun q => invFun C₀ (C₁ q) with hh
  have hl₁ : ∀ p, invFun C₁ (C₁ p) = p := leftInverse_invFun hi₁
  have hgC : ∀ {p}, C₀ p ∈ range C₁ → C₁ (g p) = C₀ p := fun hp => invFun_eq hp
  have hg0 : ∀ m, g (halfLineMk 0, m) = (halfLineMk 0, m) := fun m => by
    show invFun C₁ (C₀ _) = _
    rw [hbot h₀ he₀ m, ← hbot h₁ he₁ m, hl₁]
  set U₀ := C₀ ⁻¹' range C₁ with hU₀
  have hU₀o : IsOpen U₀ := hC₁.isOpen_range.preimage hC₀.contMDiff.continuous
  have hgloc : ∀ p ∈ U₀, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ g p :=
    fun p hp => isLocalDiffeomorphAt_of_comp_left hi₁ (hC₁ _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hC₀ p)
        (eventuallyEq_of_mem (hU₀o.mem_nhds hp) fun q hq => (hgC hq).symm))
  have hgcont : ContinuousOn g U₀ := fun p hp =>
    (hgloc p hp).contMDiffAt.continuousAt.continuousWithinAt
  set Q := interior {x | π₁ x = π₀ x} with hQ
  set U := U₀ ∩ g ⁻¹' {q | halfLineCoord q.1 < 1} ∩
    ({p | halfLineCoord p.1 < 1} ∩ (C₀ ⁻¹' Q ∪ (fun p => c.point 0 p.2) ⁻¹' Pᶜ)) with hU
  have hp0 : Continuous fun p : EuclideanHalfSpace 1 × c.base.carrier => c.point 0 p.2 :=
    c.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_const.prodMk continuous_snd)
  have hUo : IsOpen U := (hgcont.isOpen_inter_preimage hU₀o
    (isOpen_lt hcoord continuous_const)).inter ((isOpen_lt hcoord continuous_const).inter
      ((isOpen_interior.preimage hC₀.contMDiff.continuous).union
        (hP.isClosed.isOpen_compl.preimage hp0)))
  have hU0 : ∀ m, (halfLineMk 0, m) ∈ U := fun m => by
    refine ⟨⟨⟨(halfLineMk 0, m), (hbot h₁ he₁ m).trans (hbot h₀ he₀ m).symm⟩, ?_⟩, ?_, ?_⟩
    · show halfLineCoord (g (halfLineMk 0, m)).1 < 1
      rw [hg0, hzero]
      exact one_pos
    · show halfLineCoord (halfLineMk 0) < 1
      rw [hzero]
      exact one_pos
    · by_cases hm : c.point 0 m ∈ P
      · refine Or.inl ?_
        show C₀ (halfLineMk 0, m) ∈ Q
        rw [hbot h₀ he₀ m]
        exact mem_interior_iff_mem_nhds.2 (hgerm _ hm)
      · exact Or.inr hm
  have hUkeep : ∀ p ∈ U, c.point 0 p.2 ∈ P → (g p).2 = p.2 := fun p hp hm => by
    obtain ⟨⟨hpU, hgp⟩, hp1, hpQ⟩ := hp
    have hQp : π₁ (C₀ p) = π₀ (C₀ p) :=
      interior_subset (s := {x | π₁ x = π₀ x}) (hpQ.resolve_right (not_not_intro hm))
    rw [(he₀ p (le_of_lt hp1)).2, ← hgC hpU, (he₁ (g p) (le_of_lt hgp)).2] at hQp
    exact (c.point_injective le_rfl le_rfl hQp).2
  set V := C₁ ⁻¹' (C₀ '' U) with hV
  have hVo : IsOpen V := (hC₀.isLocalHomeomorph.isOpenMap U hUo).preimage hC₁.contMDiff.continuous
  have hhg : ∀ p ∈ U, h (g p) = p := fun p hp => by
    show invFun C₀ (C₁ (g p)) = p
    rw [hgC hp.1.1, leftInverse_invFun hi₀ p]
  have hgh : ∀ q ∈ V, g (h q) = q := fun q hq => by
    show invFun C₁ (C₀ (invFun C₀ (C₁ q))) = q
    obtain ⟨p, -, hp⟩ := hq
    rw [invFun_eq ⟨p, hp⟩, hl₁]
  have hhloc : ∀ q ∈ V,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ h q := fun q hq => by
    refine isLocalDiffeomorphAt_of_comp_left hi₀ (hC₀ _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (hC₁ q)
        (eventuallyEq_of_mem (hVo.mem_nhds hq) fun r hr => ?_))
    obtain ⟨p, -, hp⟩ := hr
    exact (invFun_eq ⟨p, hp⟩).symm
  obtain ⟨Γ₀, τ, ε, R, hε, hnear, hfar, -, hτU, hsnd⟩ :=
    DefectTQFT.exists_diffeomorph_eq_germ_slide hUo hVo hU0
      (fun m => ⟨(halfLineMk 0, m), hU0 m, (hbot h₀ he₀ m).trans (hbot h₁ he₁ m).symm⟩)
      hhg hgh (fun p hp => hgloc p hp.1.1) hhloc hg0
  -- moved into the depths below `1`
  set s := shrunkCollar (Diffeomorph.refl ((𝓡∂ 1).prod (𝓡 1))
    (EuclideanHalfSpace 1 × c.base.carrier) ∞) 1 with hs
  have hsloc := isLocalDiffeomorph_shrunkCollar
    (Diffeomorph.refl ((𝓡∂ 1).prod (𝓡 1))
      (EuclideanHalfSpace 1 × c.base.carrier) ∞).isLocalDiffeomorph one_pos
  have hsinj : Injective s := injective_shrunkCollar injective_id one_pos
  have hs1 : ∀ p, halfLineCoord (s p).1 < 1 := fun p =>
    halfLineCoord_halfLineMap_shrink_lt one_pos p.1
  have hfar' : ∀ q, R ≤ halfLineCoord q.1 → Γ₀.symm q = q := fun q hq => by
    conv_lhs => rw [← hfar q hq]
    exact Γ₀.symm_apply_apply q
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space { x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0 })
  set Γ := collarConjDiffeomorph hsloc hsinj Γ₀.contMDiff Γ₀.symm.contMDiff hfar hfar'
    Γ₀.apply_symm_apply Γ₀.symm_apply_apply with hΓ
  have hout : ∀ p, 1 ≤ halfLineCoord p.1 → Γ p = p := fun p hp =>
    collarConj_of_notMem_range (fun ⟨q, hq⟩ => by
      have := hs1 q
      rw [show s q = p from hq] at this
      linarith) _
  have hlt : ∀ p, halfLineCoord p.1 < 1 → halfLineCoord (Γ p).1 < 1 := fun p hp => by
    by_contra! hge
    have h1 : Γ p = p := Γ.injective (hout _ hge)
    rw [h1] at hge
    linarith
  have heq1 : ∀ p, halfLineCoord (Γ p).1 = 1 ↔ halfLineCoord p.1 = 1 := fun p => by
    rcases lt_or_ge (halfLineCoord p.1) 1 with hp | hp
    · exact iff_of_false (hlt p hp).ne hp.ne
    · rw [hout p hp]
  have hle1 : ∀ p, halfLineCoord (Γ p).1 ≤ 1 ↔ halfLineCoord p.1 ≤ 1 := fun p => by
    rcases lt_or_ge (halfLineCoord p.1) 1 with hp | hp
    · exact iff_of_true (hlt p hp).le hp.le
    · rw [hout p hp]
  have hkeep : ∀ p, c.point 0 p.2 ∈ P → (Γ p).2 = p.2 := fun p hp => by
    by_cases hps : p ∈ range s
    · obtain ⟨q, rfl⟩ := hps
      have he : (Γ (s q)).2 = (Γ₀ q).2 := by
        show (collarConj s Γ₀ (s q)).2 = _
        rw [collarConj_apply hsinj]
        rfl
      rw [he, hsnd q]
      exact hUkeep _ (hτU _ _ (halfLineCoord_nonneg _)) hp
    · exact congrArg Prod.snd (collarConj_of_notMem_range hps _)
  -- equality with the second map near the bottom
  obtain ⟨δ, hδ, hδO⟩ := exists_forall_halfLineCoord_lt_mem
    (O := U₀ ∩ g ⁻¹' {q | halfLineCoord q.1 < 1 / 4})
    (hgcont.isOpen_inter_preimage hU₀o (isOpen_lt hcoord continuous_const)) fun m =>
      ⟨(hU0 m).1.1, by
        show halfLineCoord (g (halfLineMk 0, m)).1 < 1 / 4
        rw [hg0, hzero]
        norm_num⟩
  have hnear' : ∀ p, halfLineCoord p.1 < min δ (min ε (1 / 4)) → C₁ (Γ p) = C₀ p := fun p hp => by
    obtain ⟨hpU, hgp⟩ := hδO p (hp.trans_le (min_le_left _ _))
    have hsp : s p = p :=
      shrunkCollar_of_lt one_pos (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have h1 : Γ p = s (Γ₀ p) := by
      conv_lhs => rw [← hsp]
      exact collarConj_apply hsinj _ p
    rw [h1, hnear p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      show s (g p) = g p from shrunkCollar_of_lt one_pos hgp, hgC hpU]
  refine ⟨Γ, min δ (min ε (1 / 4)), lt_min hδ (lt_min hε (by norm_num)), hout, hle1, heq1,
    hnear', hkeep, fun p hp hm => ?_⟩
  -- a line which is kept is filled by itself
  set m := (Γ p).2 with hmdef
  have hedge : ∀ t, t = 0 ∨ t = 1 → halfLineCoord (Γ (halfLineMk t, m)).1 = t := by
    rintro t (rfl | rfl)
    · rw [show Γ (halfLineMk 0, m) = (halfLineMk 0, m) from hi₁ ?_, hzero]
      rw [hnear' _ (by rw [hzero]; exact lt_min hδ (lt_min hε (by norm_num))),
        hbot h₀ he₀, hbot h₁ he₁]
    · rw [hout _ (by simp)]
      simp
  have hc : Continuous fun t : ℝ => halfLineCoord (Γ (halfLineMk t, m)).1 :=
    hcoord.comp (Γ.continuous.comp (continuous_halfLineMk.prodMk continuous_const))
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show halfLineCoord (Γ p).1 ∈ Icc _ _ from ⟨(hedge 0 (.inl rfl)).le.trans
      (halfLineCoord_nonneg _), ((hle1 p).2 hp).trans (hedge 1 (.inr rfl)).ge⟩)
  have h1 : Γ (halfLineMk t, m) = Γ p := Prod.ext (halfLine_ext ht) (hkeep (_, m) hm)
  have h2 : (halfLineMk t, m) = p := Γ.injective h1
  exact (congrArg Prod.snd h2 :)

include o in
/-- **An isotopy from one collar to another**, fixed on a closed set deep in both. -/
theorem IsCollar.exists_isotopy (h₁ : IsCollar d₁ π₁) (h₀ : IsCollar d₀ π₀) (hK : IsClosed K)
    (hK₁ : ∀ x ∈ K, 1 < d₁ x) (hK₀ : ∀ x ∈ K, 1 < d₀ x) {P : Set X} (hP : P.Finite)
    (hgerm : ∀ p ∈ P, π₁ =ᶠ[𝓝 p] π₀) :
    ∃ ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X, Disjoint ψ.support K ∧
      (∀ x, d₀ (ψ.toFun 1 x) ≤ 1 ↔ d₁ x ≤ 1) ∧ (∀ x, d₀ (ψ.toFun 1 x) = 1 ↔ d₁ x = 1) ∧
      (∀ x, d₁ x = 1 → π₀ (ψ.toFun 1 x) = π₁ x) ∧
      ∀ p ∈ P, ∀ x, d₁ x ≤ 1 → (π₀ (ψ.toFun 1 x) = p ↔ π₁ x = p) := by
  obtain ⟨c, -⟩ := BoundaryCollar.exists_avoiding o (isClosed_empty (X := X)) (empty_subset _)
  obtain ⟨C₁, hC₁, hi₁, hKC₁, he₁, hon₁⟩ := h₁.exists_collarMap c hK hK₁
  obtain ⟨C₀, hC₀, hi₀, hKC₀, he₀, hon₀⟩ := h₀.exists_collarMap c hK hK₀
  rcases isEmpty_or_nonempty c.base.carrier with hM | hM
  · have hno : ∀ x, ¬ d₁ x ≤ 1 := fun x hx => isEmptyElim (hon₁ x hx).choose.2
    exact ⟨.refl, disjoint_bot_left,
      fun x => iff_of_false (fun hx => isEmptyElim (hon₀ x hx).choose.2) (hno x),
      fun x => iff_of_false (fun hx => isEmptyElim (hon₀ x hx.le).choose.2) fun hx => hno x hx.le,
      fun x hx => (hno x hx.le).elim, fun p _ x hx => (hno x hx).elim⟩
  obtain ⟨Γ, ε, hε, hout, hle1, heq1, hnear, hkeep, hkeep'⟩ :=
    exists_corrected h₁ h₀ hC₁ hi₁ he₁ hC₀ hi₀ he₀ hP hgerm
  set e := min ε 1 / 2 with he
  have he0 : 0 < e := half_pos (lt_min hε one_pos)
  have he1 : e < ε ∧ e < 1 :=
    ⟨by linarith [min_le_left ε 1], by linarith [min_le_right ε 1]⟩
  have hC'' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (C₁ ∘ Γ) := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (Γ.isLocalDiffeomorph p) (hC₁ _)
  obtain ⟨χ, hχ, hφ, hφ1, hφfix⟩ := exists_depthSlide (a := e / 2) (b := 2) (x₀ := 1) (x₁ := e)
    ⟨by linarith, one_lt_two⟩ ⟨by linarith, by linarith⟩
  obtain ⟨ψ₁, hsupp₁, hψ₁⟩ :=
    exists_lineSlide hC'' (hi₁.comp Γ.injective) χ (by linarith) hχ
  obtain ⟨ψ₀, hsupp₀, hψ₀⟩ := exists_lineSlide hC₀ hi₀ χ (by linarith) hχ
  set ψ := ψ₁.trans ψ₀.symm with hψ
  have hφ0 : χ.toFun 1 0 = 0 := hφfix 0 fun h => by linarith [h.1]
  -- the slides end where the maps agree
  have key : ∀ p, halfLineCoord p.1 ≤ 1 → ψ.toFun 1 (C₁ (Γ p)) = C₀ p := fun p hp => by
    rw [hψ, Clasper.SupportedIsotopy.trans_toFun, Clasper.SupportedIsotopy.symm_toFun]
    have h1 := hψ₁ p
    rw [Function.comp_apply, Function.comp_apply] at h1
    rw [h1, hnear _ (by
      rw [halfLineCoord_map (hφ0.ge.trans (hφ.monotone (halfLineCoord_nonneg p.1)))]
      linarith [(hφ.monotone hp).trans hφ1.le]), ← hψ₀ p]
    exact ψ₀.left_inv 1 _
  have hin : ∀ x, d₁ x ≤ 1 → ∃ p : EuclideanHalfSpace 1 × c.base.carrier,
      halfLineCoord p.1 ≤ 1 ∧ C₁ (Γ p) = x ∧ ψ.toFun 1 x = C₀ p := fun x hx => by
    obtain ⟨q, hqd, hq⟩ := hon₁ x hx
    have hp : halfLineCoord (Γ.symm q).1 ≤ 1 := by
      rw [← hle1, Γ.apply_symm_apply, hqd]
      exact hx
    have hpx : C₁ (Γ (Γ.symm q)) = x := by rw [Γ.apply_symm_apply, hq]
    exact ⟨Γ.symm q, hp, hpx, hpx ▸ key _ hp⟩
  have hback : ∀ x, d₀ (ψ.toFun 1 x) ≤ 1 → d₁ x ≤ 1 := fun x hx => by
    obtain ⟨p, hpd, hp⟩ := hon₀ _ hx
    have hp1 : halfLineCoord p.1 ≤ 1 := hpd.le.trans hx
    rw [← key p hp1] at hp
    rw [← LeftInverse.injective (ψ.left_inv 1) hp, (he₁ _ ((hle1 p).2 hp1)).1]
    exact (hle1 p).2 hp1
  refine ⟨ψ, ?_, fun x => ⟨hback x, fun hx => ?_⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
    fun x hx => ?_, fun q hq x hx => ?_⟩
  · rw [hψ, Clasper.SupportedIsotopy.trans_support, Clasper.SupportedIsotopy.symm_support,
      disjoint_union_left]
    exact ⟨disjoint_left.2 fun x hx hxK => by
        obtain ⟨p, -, rfl⟩ := hsupp₁ hx
        exact hKC₁ _ hxK,
      disjoint_left.2 fun x hx hxK => by
        obtain ⟨p, -, rfl⟩ := hsupp₀ hx
        exact hKC₀ _ hxK⟩
  · obtain ⟨p, hp, -, h⟩ := hin x hx
    rw [h, (he₀ p hp).1]
    exact hp
  · obtain ⟨p, hp, hpx, h⟩ := hin x (hback x hx.le)
    rw [h, (he₀ p hp).1] at hx
    rw [← hpx, (he₁ _ ((hle1 p).2 hp)).1]
    exact (heq1 p).2 hx
  · obtain ⟨p, hp, hpx, h⟩ := hin x hx.le
    rw [← hpx, (he₁ _ ((hle1 p).2 hp)).1] at hx
    rw [h, (he₀ p hp).1]
    exact (heq1 p).1 hx
  · obtain ⟨p, hp, hpx, h⟩ := hin x hx.le
    rw [← hpx, (he₁ _ ((hle1 p).2 hp)).1, heq1] at hx
    rw [h, ← hpx, (he₀ p hp).2, (he₁ _ ((hle1 p).2 hp)).2, hout p hx.ge]
  · obtain ⟨p, hp, hpx, h⟩ := hin x hx
    rw [h, ← hpx, (he₀ p hp).2, (he₁ _ ((hle1 p).2 hp)).2]
    constructor
    · intro h2
      rw [hkeep p (h2 ▸ hq), h2]
    · intro h2
      rw [← hkeep' p hp (h2 ▸ hq), h2]

include o in
/-- **An isotopy along the lines of a collar** which lifts a compact set of interior points
beyond the depth `1 / 2`. -/
theorem IsCollar.exists_lift_isotopy (h₀ : IsCollar d₀ π₀) (hK : IsClosed K)
    (hK₀ : ∀ x ∈ K, 1 < d₀ x) {Q : Set X} (hQ : IsCompact Q)
    (hQi : Q ⊆ (𝓡∂ 2).interior X) :
    ∃ ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X, Disjoint ψ.support K ∧
      (∀ x, d₀ (ψ.toFun 1 x) ≤ 1 ↔ d₀ x ≤ 1) ∧ (∀ x, d₀ (ψ.toFun 1 x) = 1 ↔ d₀ x = 1) ∧
      (∀ x, d₀ x ≤ 1 → π₀ (ψ.toFun 1 x) = π₀ x) ∧
      ∀ x ∈ Q, 1 / 2 < d₀ (ψ.toFun 1 x) := by
  obtain ⟨c, -⟩ := BoundaryCollar.exists_avoiding o (isClosed_empty (X := X)) (empty_subset _)
  obtain ⟨C, hC, hi, hKC, he, hon⟩ := h₀.exists_collarMap c hK hK₀
  obtain ⟨a, ha, haQ⟩ := hQ.exists_forall_le' h₀.1.contMDiff.continuous.continuousOn
    (a := (0 : ℝ)) fun x hx => (h₀.1.nonneg x).lt_of_ne fun h0 =>
      (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2) (M := X)).le_bot
        ⟨hQi hx, (h₀.1.eq_zero_iff x).1 h0.symm⟩
  set a' := min a (1 / 4) with ha'
  have ha'0 : 0 < a' := lt_min ha (by norm_num)
  have ha'1 : a' ≤ 1 / 4 := min_le_right _ _
  obtain ⟨χ, hχ, hφ, hφa, hfix⟩ := exists_depthSlide (a := a' / 2) (b := 1) (x₀ := a')
    (x₁ := 3 / 4) ⟨by linarith, by linarith⟩ ⟨by linarith, by norm_num⟩
  obtain ⟨ψ, hsupp, hψ⟩ := exists_lineSlide hC hi χ (by linarith) hχ
  set φ := χ.toFun 1
  have hφ0 : φ 0 = 0 := hfix 0 fun h => by linarith [h.1]
  have hφ1 : φ 1 = 1 := hfix 1 fun h => lt_irrefl _ h.2
  -- on and off the collar of depth `1`
  have hin : ∀ x, d₀ x ≤ 1 →
      d₀ (ψ.toFun 1 x) = φ (d₀ x) ∧ π₀ (ψ.toFun 1 x) = π₀ x := fun x hx => by
    obtain ⟨p, hpd, rfl⟩ := hon x hx
    rw [← hpd] at hx ⊢
    rw [hψ p, (he p hx).2]
    have h1 : halfLineCoord (halfLineMap φ p.1) = φ (halfLineCoord p.1) :=
      halfLineCoord_map (hφ0.ge.trans (hφ.monotone (halfLineCoord_nonneg p.1)))
    have h2 := he (halfLineMap φ p.1, p.2)
      (h1.trans_le ((hφ.monotone hx).trans hφ1.le))
    exact ⟨h2.1.trans h1, h2.2⟩
  have hout : ∀ x, 1 < d₀ x → ψ.toFun 1 x = x := fun x hx => ψ.fixed 1 x fun h => by
    obtain ⟨p, hp, rfl⟩ := hsupp h
    rw [(he p (le_of_lt hp.2)).1] at hx
    linarith [hp.2]
  refine ⟨ψ, disjoint_left.2 fun x hx hxK => ?_, fun x => ?_, fun x => ?_,
    fun x hx => (hin x hx).2, fun x hx => ?_⟩
  · obtain ⟨p, -, rfl⟩ := hsupp hx
    exact hKC p hxK
  · rcases le_or_gt (d₀ x) 1 with hx | hx
    · rw [(hin x hx).1, ← hφ.le_iff_le (a := d₀ x), hφ1]
    · rw [hout x hx]
  · rcases le_or_gt (d₀ x) 1 with hx | hx
    · rw [(hin x hx).1, ← hφ.injective.eq_iff (a := d₀ x), hφ1]
    · rw [hout x hx]
  · rcases le_or_gt (d₀ x) 1 with hx1 | hx1
    · rw [(hin x hx1).1]
      calc (1 : ℝ) / 2 < 3 / 4 := by norm_num
        _ = φ a' := hφa.symm
        _ ≤ φ (d₀ x) := hφ.monotone ((min_le_left _ _).trans (haQ x hx))
    · rw [hout x hx1]
      linarith

end DefectTQFT.FRS

end

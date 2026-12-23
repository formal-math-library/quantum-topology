/-
A diffeomorphism supported in the neighbourhood covered by an atlas of star charts carries every
link to an equivalent link.
-/
import Canon.Lemmas.Manifold.ConjugateIsotopy
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.Clasper.SpineSqueeze
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Diffeomorphisms supported near a clasper

A diffeomorphism of a Hausdorff 3-manifold, with or without boundary, which is the identity
outside a compact subset of the neighbourhood `N` covered by an atlas of star charts, acts
trivially on links up to ambient isotopy: the spine family squeezes the compact set into every
neighbourhood of the spine of `N`, and the spine, a finite union of arcs, is pushed off the link
by general position, so that the diffeomorphism is conjugated to one fixing the link by a family
of embeddings of `N`.

## Main results

* `Clasper.IsAtlas.equivalent_of_diffeomorph`: a diffeomorphism supported in the neighbourhood
  covered by an atlas carries every link to an equivalent link.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

section Atlas

variable [T2Space M] {γ : Set M} {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M} {a m : ℕ} {P : Fin a × Bool → M}

omit [T2Space M] in
/-- A compact subset of the neighbourhood covered by an atlas is covered by the images of compact
subsets of the chart domains. -/
theorem IsAtlas.exists_compact_pieces (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {C : Set M} (hC : IsCompact C) (hCN : C ⊆ ⋃ c, χ c '' chartDomain c) :
    ∃ L : Fin nl ⊕ Fin nd ⊕ Fin nn → Set (ℝ × ℂ),
      (∀ c, IsCompact (L c)) ∧ (∀ c, L c ⊆ chartDomain c) ∧ C ⊆ ⋃ c, χ c '' L c := by
  classical
  choose cc pp hpp hpe using fun z : C => mem_iUnion.1 (hCN z.2)
  choose B hBc hBn hBd using fun z : C => exists_compact_between (K := {pp z}) isCompact_singleton
    (isOpen_chartDomain (cc z)) (singleton_subset_iff.2 (hpp z))
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun z : C => χ (cc z) '' interior (B z))
    (fun z => h.isOpen_image (cc z) isOpen_interior ((interior_subset).trans (hBd z)))
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, pp ⟨x, hx⟩, hBn _ rfl, hpe _⟩
  refine ⟨fun c => ⋃ z ∈ t.filter fun z => cc z = c, B z, fun c => ?_, fun c => ?_, fun x hx => ?_⟩
  · exact (t.filter _).isCompact_biUnion fun z _ => hBc z
  · refine iUnion₂_subset fun z hz => ?_
    obtain rfl := (Finset.mem_filter.1 hz).2
    exact hBd z
  · obtain ⟨z, hz, q, hq, rfl⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨cc z, q, mem_iUnion₂.2
      ⟨z, Finset.mem_filter.2 ⟨hz, rfl⟩, interior_subset hq⟩, rfl⟩

/-- The curve along a piece of the spine: a ray along a slot, or the unit circle. -/
def spineCurve (i : Option (Fin 3)) (s : ℝ) : ℝ × ℂ :=
  (0, i.elim (Complex.exp ((s : ℂ) * Complex.I)) fun k => s • slotDir k)

/-- The curves of the spine are smooth. -/
theorem contDiff_spineCurve (i : Option (Fin 3)) : ContDiff ℝ ∞ (spineCurve i) := by
  refine contDiff_const.prodMk ?_
  rcases i with _ | k
  · exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  · exact contDiff_id.smul contDiff_const

/-- The piece of the spine of a chart domain along a curve: the unit circle, or a ray from the
centre. -/
def spinePiece : Option (Fin 3) → Set (ℝ × ℂ)
  | none => {q | q.1 = 0 ∧ ‖q.2‖ = 1}
  | some k => {q | q.1 = 0 ∧ slotY k q.2 = 0 ∧ 0 ≤ slotX k q.2}

/-- A piece of the spine is closed. -/
theorem isClosed_spinePiece (i : Option (Fin 3)) : IsClosed (spinePiece i) := by
  rcases i with _ | k
  · exact (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const)
  · exact (isClosed_eq continuous_fst continuous_const).inter
      ((isClosed_eq ((slotY k).continuous.comp continuous_snd) continuous_const).inter
        (isClosed_le continuous_const ((slotX k).continuous.comp continuous_snd)))

/-- A piece of the spine lies on its curve. -/
theorem spinePiece_subset_range (i : Option (Fin 3)) : spinePiece i ⊆ range (spineCurve i) := by
  rintro q hq
  rcases i with _ | k
  · refine ⟨q.2.arg, Prod.ext hq.1.symm ?_⟩
    show Complex.exp ((q.2.arg : ℂ) * Complex.I) = q.2
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I q.2, hq.2, Complex.ofReal_one, one_mul]
  · refine ⟨slotX k q.2, Prod.ext hq.1.symm ?_⟩
    show slotX k q.2 • slotDir k = q.2
    conv_rhs => rw [← slotDir_mul_coord k q.2, hq.2.1]
    simp [Complex.real_smul, mul_comm]

/-- A piece of the spine misses the regions of all slots but its own. -/
theorem spinePiece_notMem_bandZone {i : Option (Fin 3)} {q : ℝ × ℂ} (hq : q ∈ spinePiece i)
    {k : Fin 3} (hk : k ≠ i.getD 0) : q ∉ bandZone k := by
  intro hz
  have hx : 17 / 10 ≤ slotX k q.2 := hz.1
  rcases i with _ | l
  · have := slotX_le_norm k q.2
    rw [hq.2] at this
    linarith
  · rcases slotX_of_ne (Ne.symm hk : l ≠ k) q.2 with e | e <;>
    · rw [e, hq.2.1] at hx
      linarith [hq.2.2]

/-- **A diffeomorphism supported near a graph clasper acts trivially on links up to isotopy.**
Let the diffeomorphism `g` of a Hausdorff manifold, possibly with boundary, be the identity
outside a compact subset of the neighbourhood covered by an atlas of star charts.  If the link
`γ₂` is `g ∘ γ₁`, the links `γ₁` and `γ₂` are equivalent. -/
theorem IsAtlas.equivalent_of_diffeomorph (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (g : M ≃ₘ⟮I, I⟯ M) {C : Set M} (hC : IsCompact C) (hCN : C ⊆ ⋃ c, χ c '' chartDomain c)
    (hg : ∀ p, p ∉ C → g p = p) {γ₁ γ₂ : Link I M P m}
    (ha : ∀ i t, γ₂.arc i t = g (γ₁.arc i t)) (hc : ∀ j s, γ₂.toFun j s = g (γ₁.toFun j s)) :
    γ₁.Equivalent γ₂ := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, rfl, fun _ _ => rfl,
      fun i => (hM.false (γ₁.arc i 0)).elim, fun j => (hM.false (γ₁.toFun j 0)).elim⟩
  have := γ₁.isManifold
  set N := ⋃ c, χ c '' chartDomain c with hN
  set Γ := γ₁.carrier with hΓ
  have hNint : N ⊆ I.interior M := fun x hx => by
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact (h.2.1 c p hp).1
  have hΓc : IsCompact Γ :=
    (isCompact_iUnion fun i => isCompact_range (γ₁.continuous_arc i)).union
      γ₁.toLink.isCompact_carrier
  -- the link is covered in the interior by the open arcs and the circles
  set cv : Fin a ⊕ Fin m → ℝ → M :=
    Sum.elim (fun i => γ₁.arc i ∘ projIcc 0 1 zero_le_one) γ₁.toFun with hcv
  set D : Fin a ⊕ Fin m → Set ℝ := Sum.elim (fun _ => Ioo 0 1) (fun _ => univ) with hD
  have hDo : ∀ i, IsOpen (D i) := by rintro (_ | _) <;> simp [hD, isOpen_Ioo]
  have hcvs : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (cv i) (D i) := by
    rintro (i | j)
    · exact (γ₁.arc_contMDiff i).comp_contMDiffOn
        ((contMDiffOn_projIcc (h := ⟨zero_lt_one⟩)).mono Ioo_subset_Icc_self)
    · exact (γ₁.toLink.contMDiff j).contMDiffOn
  have hcover : Γ ∩ N ⊆ ⋃ i, cv i '' D i := by
    rintro x ⟨hx, hxN⟩
    rcases Link.mem_carrier.1 hx with ⟨i, t, rfl⟩ | ⟨j, s, rfl⟩
    · have hb : γ₁.arc i t ∉ I.boundary M := by
        rw [← mem_compl_iff, ModelWithCorners.compl_boundary]
        exact hNint hxN
      rw [γ₁.arc_mem_boundary_iff, not_or] at hb
      refine mem_iUnion.2 ⟨Sum.inl i, (t : ℝ),
        ⟨lt_of_le_of_ne t.2.1 (Ne.symm hb.1), lt_of_le_of_ne t.2.2 hb.2⟩, ?_⟩
      show γ₁.arc i (projIcc 0 1 zero_le_one (t : ℝ)) = γ₁.arc i t
      rw [projIcc_val]
    · exact mem_iUnion.2 ⟨Sum.inr j, s, mem_univ _, rfl⟩
  obtain ⟨S, hS⟩ := h.exists_spineFamily
  obtain ⟨L, hLc, hLd, hCL⟩ := h.exists_compact_pieces hC hCN
  -- the pieces of the spine that meet the squeezed compact set
  let J := (Fin nl ⊕ Fin nd ⊕ Fin nn) × Option (Fin 3)
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let X : J → Set (ℝ × ℂ) := fun j => constituentSpineMap j.1 0 '' L j.1 ∩ spinePiece j.2
  let W : J → Set (ℝ × ℂ) := fun j => slotPart (chartDomain j.1) (j.2.getD 0)
  have hWd : ∀ j, W j ⊆ chartDomain j.1 := fun j p hp => hp.1
  have hX0 : ∀ c, IsCompact (constituentSpineMap c 0 '' L c) := fun c =>
    (hLc c).image_of_continuousOn fun p hp => by
      refine (ContinuousAt.comp (g := fun q : ℝ × (ℝ × ℂ) => constituentSpineMap c q.1 q.2)
        (f := fun p => ((0 : ℝ), p)) ?_
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
      exact (contDiffAt_spineMap (coreRadius_mem c) ⟨le_rfl, zero_le_one⟩
        (mem_chartDomain_iff.1 (hLd c hp)).2).continuousAt
  have hXc : ∀ j, IsCompact (X j) := fun j => (hX0 j.1).inter_right (isClosed_spinePiece j.2)
  have hXW : ∀ j, X j ⊆ W j := by
    rintro ⟨c, i⟩ q ⟨⟨p, hp, rfl⟩, hq⟩
    exact ⟨constituentSpineMap_mem c ⟨le_rfl, zero_le_one⟩ (hLd c hp),
      fun k hk => spinePiece_notMem_bandZone hq hk⟩
  obtain ⟨T, hT, hT0, hTN, hTL⟩ := Manifold.exists_isotopy_avoid (I := I) (N := N)
    (by rw [finrank_real_prod_complex]; norm_num) (n := Fintype.card J)
    (q := fun j => χ (e j).1) (W := fun j => W (e j)) (L := fun j => X (e j))
    (σ := fun j => spineCurve (e j).2)
    (fun j => isOpen_slotPart (isOpen_chartDomain _) _)
    (fun j z hz => h.isLocalDiffeomorphAt (hWd _ hz)) (fun j => h.injOn_slotPart _ _)
    (fun j => by
      rintro _ ⟨z, hz, rfl⟩
      exact mem_iUnion.2 ⟨(e j).1, z, hWd _ hz, rfl⟩)
    (fun j => hXc _) (fun j => hXW _) (fun j => contDiff_spineCurve _)
    (fun j => inter_subset_right.trans (spinePiece_subset_range _)) hΓc.isClosed hDo hcvs hcover
  -- the spine itself is moved off the link
  have h0 : ∀ z ∈ C, T 1 (S 0 z) ∉ Γ := by
    intro z hz
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 (hCL hz)
    rw [hS 0 ⟨le_rfl, zero_le_one⟩ c p (hLd c hp)]
    obtain ⟨h1, h2⟩ := spineMap_zero_mem (coreRadius_mem c) (constituentSlots_nonempty c)
      (mem_chartDomain_iff.1 (hLd c hp)).2
    obtain ⟨i, hi⟩ : ∃ i, constituentSpineMap c 0 p ∈ spinePiece i := by
      rcases h2 with ⟨k, -, s, hs, he⟩ | ⟨-, hn⟩
      · refine ⟨some k, h1, ?_, ?_⟩ <;>
          rw [show (constituentSpineMap c 0 p).2 = s • slotDir k from he, map_smul, smul_eq_mul]
        · rw [show slotY k (slotDir k) = 0 by simpa using slotY_slotDir_mul k 1, mul_zero]
        · rw [show slotX k (slotDir k) = 1 by simpa using slotX_slotDir_mul k 1, mul_one]
          exact hs
      · exact ⟨none, h1, hn⟩
    have hm : constituentSpineMap c 0 p ∈ X (e (e.symm (c, i))) := by
      rw [e.apply_symm_apply]
      exact ⟨mem_image_of_mem _ hp, hi⟩
    have hq := hTL (e.symm (c, i)) _ hm
    simpa only [e.apply_symm_apply] using hq
  -- so are its squeezes for small parameters
  have hcont : ContinuousOn (fun q : ℝ × M => T 1 (S q.1 q.2)) (Icc (0 : ℝ) 1 ×ˢ C) :=
    (T 1).continuous.comp_continuousOn
      ((h.continuousOn_spineFamily hS).mono (prod_mono_right hCN))
  have hbad : IsCompact {lam ∈ Icc (0 : ℝ) 1 | ∃ z ∈ C, T 1 (S lam z) ∈ Γ} := by
    have e1 : {lam ∈ Icc (0 : ℝ) 1 | ∃ z ∈ C, T 1 (S lam z) ∈ Γ} = Prod.fst ''
        ((Icc (0 : ℝ) 1 ×ˢ C) ∩ (fun q : ℝ × M => T 1 (S q.1 q.2)) ⁻¹' Γ) := by
      ext lam
      constructor
      · rintro ⟨hl, z, hz, hzΓ⟩
        exact ⟨(lam, z), ⟨⟨hl, hz⟩, hzΓ⟩, rfl⟩
      · rintro ⟨⟨l, z⟩, ⟨⟨hl, hz⟩, hzΓ⟩, rfl⟩
        exact ⟨hl, z, hz, hzΓ⟩
    rw [e1]
    refine IsCompact.image ?_ continuous_fst
    obtain ⟨u, hu, hue⟩ := continuousOn_iff_isClosed.1 hcont Γ hΓc.isClosed
    rw [inter_comm, hue, inter_comm]
    exact (isCompact_Icc.prod hC).inter_right hu
  obtain ⟨l₁, hl₁, hl₁Γ⟩ : ∃ l₁ ∈ Ioc (0 : ℝ) 1, ∀ z ∈ C, T 1 (S l₁ z) ∉ Γ := by
    have h0' : (0 : ℝ) ∈ {lam ∈ Icc (0 : ℝ) 1 | ∃ z ∈ C, T 1 (S lam z) ∈ Γ}ᶜ := by
      rintro ⟨-, z, hz, hzΓ⟩
      exact h0 z hz hzΓ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hbad.isClosed.isOpen_compl 0 h0'
    have hl : min 1 (ε / 2) ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (half_pos hε), min_le_left _ _⟩
    refine ⟨_, hl, fun z hz hzΓ => hball ?_ ⟨Ioc_subset_Icc_self hl, z, hz, hzΓ⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hl.1]
    linarith [min_le_right (1 : ℝ) (ε / 2)]
  set lam : ℝ → ℝ := fun t => 1 - (1 - l₁) * Real.smoothTransition t with hlamdef
  have hlam : ContDiff ℝ ∞ lam :=
    contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  have hlm : ∀ t, lam t ∈ Ioc (0 : ℝ) 1 := fun t => by
    have h3 := Real.smoothTransition.nonneg t
    have h4 := Real.smoothTransition.le_one t
    constructor <;> nlinarith [hl₁.1, hl₁.2]
  have hTint : ∀ t, ∀ x ∈ N, T t x ∈ I.interior M := fun t x hx => by
    by_contra hb
    have hn : T t x ∉ N := fun hm => hb (hNint hm)
    have h3 : T t (T t x) = T t x := hTN _ hn t
    exact hn (by rw [(T t).injective h3]; exact hx)
  have hTl : ∀ t, ∀ x ∈ N,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × M => (q.1, T q.1 q.2)) (t, x) := by
    intro t x hx
    have hNo : IsOpen N := h.isOpen_iUnion_image
    have hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × M => (q.1, T q.1 q.2)) := contMDiff_fst.prodMk hT
    have : FiniteDimensional ℝ E := by
      obtain ⟨c, -⟩ := mem_iUnion.1 hx
      exact Module.finite_of_finrank_pos (by rw [h.finrank_eq c]; norm_num)
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_
      (Eventually.of_forall fun q => hsm q) (Manifold.bijective_mfderiv_of_injective ?_)
    · show (t, x) ∈ (𝓘(ℝ, ℝ).prod I).interior (ℝ × M)
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, hNint hx⟩
    · rw [Manifold.injective_mfderiv_iff_of_fst_eq ((hsm (t, x)).mdifferentiableAt (by simp))
        fun _ => rfl]
      exact ((T t).mfderivToContinuousLinearEquiv (by simp) x).injective
  have hSN : ∀ l ∈ Icc (0 : ℝ) 1, ∀ z ∈ N, S l z ∈ N := fun l hl z hz => by
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hz
    rw [hS l hl c p hp]
    exact mem_iUnion.2 ⟨c, _, constituentSpineMap_mem c hl hp, rfl⟩
  set F : ℝ → M → M := fun t z => T t (S (lam t) z) with hF
  obtain ⟨ψ, hψ, hψ0, hψout, hψΓ⟩ := Manifold.exists_isotopy_eqOn_of_conjugate g hC
    h.isOpen_iUnion_image hCN hg (Γ := Γ) (S := F)
    (fun t z hz => IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod I) (ℝ × M)
      (h.isLocalDiffeomorphAt_spineTrack hS hlam hlm t hz).1
      (g := fun q : ℝ × M => (q.1, T q.1 q.2))
      (hTl t _ (hSN _ (Ioc_subset_Icc_self (hlm t)) z hz)))
    (fun t z hz => IsLocalDiffeomorphAt.comp I M
      (h.isLocalDiffeomorphAt_spineTrack hS hlam hlm t hz).2 ((T t).isLocalDiffeomorph _))
    (fun t z hz z' hz' he => h.injOn_spineFamily hS (hlm t) hz hz' ((T t).injective he))
    (fun z hz => by
      obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hz
      show T 0 (S (lam 0) (χ c p)) = χ c p
      have h1 : lam 0 = 1 := by simp [hlamdef, Real.smoothTransition.zero]
      rw [h1, hS 1 ⟨zero_le_one, le_rfl⟩ c p hp, hT0]
      show χ c (constituentSpineMap c 1 p) = χ c p
      rw [constituentSpineMap, spineMap_one])
    (fun z hz => by
      show T 1 (S (lam 1) z) ∉ Γ
      have h1 : lam 1 = l₁ := by simp [hlamdef, Real.smoothTransition.one]
      rw [h1]
      exact hl₁Γ z hz)
  refine ⟨ψ, hψ, hψ0, fun t e' => hψout _ (fun t' => ?_) t,
    fun i => ⟨Diffeomorph.refl _ _ _, rfl, fun t => ?_⟩,
    fun j => ⟨Diffeomorph.refl _ _ _, fun s => rfl, fun s => ?_⟩⟩
  · rintro ⟨z, hz, he⟩
    have h3 : F t' z ∈ I.interior M :=
      hTint t' _ (hSN _ (Ioc_subset_Icc_self (hlm t')) z (hCN hz))
    rw [he, ← ModelWithCorners.compl_boundary] at h3
    exact h3 (γ₁.pattern_mem_boundary e')
  · show γ₂.arc i t = ψ 1 (γ₁.arc i t)
    rw [hψΓ _ (γ₁.arc_mem_carrier i t), ha]
  · show γ₂.toFun j s = ψ 1 (γ₁.toFun j s)
    rw [hψΓ _ (γ₁.circle_mem_carrier j s), hc]

end Atlas

end Clasper

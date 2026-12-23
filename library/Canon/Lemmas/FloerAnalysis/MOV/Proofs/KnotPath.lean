/-
Generic paths of functions adapted to a closed curve.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotHeight
import Canon.Lemmas.Manifold.CubicPerturbation
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Generic paths of functions adapted to a curve

The linear path between two adapted Morse functions has no degenerate critical point near the
curve, so a small perturbation supported away from the curve, followed by a shift of time with
the same support, gives a family of adapted functions which are Morse but for finitely many
times of one birth or death each, none of them on the curve.

## Main results

* `FloerAnalysis.exists_generic_knotHeight_path`: that family.
-/

noncomputable section

open Set Filter Function Module Canon Canon.BirthJet
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

/-- In a non-empty open set of parameters of affine families containing the moving cubic
polynomials some parameter has no bad point on finitely many pieces. -/
theorem exists_mem_forall_not_isBadJet_of_span {E P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {ι : Type*} [Finite ι] [Nonempty ι] {b : ℝ → ℝ}
    {V : ι → Set (ℝ × E)} {B : ι → ℝ × E → ℝ} {Λ : ι → P →ₗ[ℝ] ℝ × E → ℝ}
    (hV : ∀ i, IsOpen (V i)) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) (V i))
    (hΛ : ∀ i p, ContDiffOn ℝ ∞ (Λ i p) (V i)) (hb : ContDiff ℝ ∞ b)
    (hb0 : ∀ i, ∀ z ∈ V i, b z.1 ≠ 0)
    (hspan : ∀ i, ∀ z ∈ V i, ∀ q q' : Cubic E, ∃ p : P,
      Λ i p =ᶠ[𝓝 z] fun y => b y.1 * (q.eval y.2 + y.1 * q'.eval y.2))
    (hP : 0 < finrank ℝ P) {O : Set P} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ p ∈ O, ∀ i, ∀ z ∈ V i, ¬IsBadJet (B i + Λ i p) z := by
  by_contra! h
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite
    (f := fun i => dimH {p | ∃ z ∈ V i, IsBadJet (B i + Λ i p) z})
  have h1 : dimH O ≤ dimH (⋃ i, {p | ∃ z ∈ V i, IsBadJet (B i + Λ i p) z}) :=
    dimH_mono fun p hp => mem_iUnion.2 (h p hp)
  rw [dimH_iUnion, ← hi, Real.dimH_of_nonempty_interior (hO.interior_eq.symm ▸ hne)] at h1
  exact (dimH_setOf_exists_isBadJet_lt (hV i) (hB i) (hΛ i) hb (hb0 i) (hspan i) hP).not_ge h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] {K : Circle → M} {f₀ f₁ : M → ℝ}

/-- Two adapted Morse functions are joined by a family of adapted functions whose degenerate
critical points are births and deaths off the curve at interior times. -/
theorem exists_knotHeight_path_isBirthPoint (hK : ContMDiff (𝓡 1) (𝓡 3) ∞ K)
    (h₀ : IsMorseFunction (𝓡 3) f₀) (h₁ : IsMorseFunction (𝓡 3) f₁)
    (hk₀ : IsKnotHeight K f₀) (hk₁ : IsKnotHeight K f₁) :
    ∃ F : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) ∧
      F 0 = f₀ ∧ F 1 = f₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, IsKnotHeight K (F t)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 3) (F t) x →
        ¬IsNondegenerateCriticalPoint (𝓡 3) (F t) x →
          t ∈ Ioo (0 : ℝ) 1 ∧ x ∉ range K ∧ IsBirthPoint 3 F t x := by
  classical
  set B : ℝ → M → ℝ := fun t x => (1 - t) * f₀ x + t * f₁ x
  have hBs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => B q.1 q.2 :=
    ((contMDiff_const.sub contMDiff_fst).mul (h₀.1.comp contMDiff_snd)).add
      (contMDiff_fst.mul (h₁.1.comp contMDiff_snd))
  have hBk : ∀ t ∈ Icc (0 : ℝ) 1, IsKnotHeight K (B t) := fun t ht => hk₀.convexComb hK hk₁ ht
  -- no degenerate point of the linear path lies near the curve
  obtain ⟨U, N, -, hN, hIU, hKN, hUN⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) (isCompact_range hK.continuous) (isOpen_setOf_critical_imp_nondegenerate hBs)
    (by rintro ⟨t, x⟩ ⟨ht, z, rfl⟩ hc; exact (hBk t ht).nondegenerate hK hc)
  obtain ⟨N', hN', hKN', hN'N⟩ :=
    normal_exists_closure_subset (isCompact_range hK.continuous).isClosed hN hKN
  obtain ⟨ι, fs, hfs⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 3) hN'.isClosed_compl
    (U := fun _ => (range K)ᶜ) fun x hx =>
      (isCompact_range hK.continuous).isClosed.isOpen_compl.mem_nhds fun h => hx (hKN' h)
  have := fs.fintype
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨B, hBs, funext fun x => by simp [B], funext fun x => by simp [B], hBk,
      fun t ht x hc hnd => (hnd (hUN (show (t, x) ∈ U ×ˢ N from
        ⟨hIU ht, hN'N (subset_closure ?_)⟩) hc)).elim⟩
    by_contra hx
    exact isEmptyElim (fs.ind x hx)
  set e : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    fun i => chartAt (EuclideanSpace ℝ (Fin 3)) (fs.c i)
  set ψ : ι → M → EuclideanSpace ℝ (Fin 3) := fun i x => fs i x • e i x
  have hψ : ∀ i, ContMDiff (𝓡 3) (𝓡 3) ∞ (ψ i) := fun i =>
    (fs i).contMDiff_smul contMDiffOn_chart
  obtain ⟨κ, _, L, hκ, hL, hL0, hL1, hLψ, hspan⟩ := exists_cubicPerturbation hψ
  have hLs : ContMDiff (𝓘(ℝ, (κ → ℝ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun q : ((κ → ℝ) × ℝ) × M => B q.1.2 q.2 + L q.1.1 q.1.2 q.2 :=
    (hBs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).add hL
  have hLK : ∀ p t z, (fun x => B t x + L p t x) =ᶠ[𝓝 (K z)] B t := fun p t z => by
    have : ∀ᶠ x in 𝓝 (K z), ∀ i, fs i x = 0 := eventually_all.2 fun i => by
      filter_upwards [(isClosed_tsupport (fs i)).isOpen_compl.mem_nhds
        fun h => hfs i h ⟨z, rfl⟩] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    exact this.mono fun x hx => by simp [hLψ p t x fun i => by simp [ψ, hx]]
  -- small parameters keep the region near the curve free of degenerate points
  have hsmall : ∀ᶠ p in 𝓝 (0 : κ → ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closure N',
      IsCriticalPoint (𝓡 3) (fun x => B q.1 x + L p q.1 x) q.2 →
        IsNondegenerateCriticalPoint (𝓡 3) (fun x => B q.1 x + L p q.1 x) q.2 := by
    refine (isCompact_Icc.prod isClosed_closure.isCompact).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have e0 : (fun x => B q.1 x + L 0 q.1 x) = B q.1 :=
      funext fun x => by simp
    have := (isOpen_setOf_critical_imp_nondegenerate (K := fun a : (κ → ℝ) × ℝ => fun x =>
      B a.2 x + L a.1 a.2 x) hLs).mem_nhds (x := (((0 : κ → ℝ), q.1), q.2)) (by
        show IsCriticalPoint (𝓡 3) (fun x => B q.1 x + L 0 q.1 x) q.2 → _
        rw [e0]
        exact hUN ⟨hIU hq.1, hN'N hq.2⟩)
    exact (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)).tendsto ((0 : κ → ℝ), q)).eventually this
  obtain ⟨O, hON, hO, hO0⟩ := eventually_nhds_iff.1 hsmall
  set W : ι → Set M := fun i => interior {x | fs i x = 1}
  have hWs : ∀ i, W i ⊆ (e i).source := fun i x hx =>
    fs.mem_chartAt_source_of_eq_one (interior_subset hx : x ∈ {x | fs i x = 1})
  set V : ι → Set (ℝ × EuclideanSpace ℝ (Fin 3)) := fun i => Ioo (0 : ℝ) 1 ×ˢ (e i '' W i)
  have hsub : ∀ i, V i ⊆ univ ×ˢ (e i).target := by
    rintro i ⟨t, y⟩ ⟨-, x, hx, rfl⟩
    exact ⟨trivial, (e i).map_source (hWs i hx)⟩
  have hat : ∀ i, e i ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := fun i =>
    IsManifold.chart_mem_maximalAtlas _
  let Λ : ι → (κ → ℝ) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun i =>
    LinearMap.pi fun y => (LinearMap.proj ((e i).symm y.2)).comp ((LinearMap.proj y.1).comp L)
  have hVo : ∀ i, IsOpen (V i) := fun i =>
    isOpen_Ioo.prod ((e i).isOpen_image_of_subset_source isOpen_interior (hWs i))
  obtain ⟨p, hpO, hp⟩ := exists_mem_forall_not_isBadJet_of_span (Λ := Λ)
    (b := fun t => t * (1 - t)) (B := fun i q => B q.1 ((e i).symm q.2)) hVo
    (fun i => (contDiffOn_familyInChart hBs (hat i)).mono (hsub i))
    (fun i p => (contDiffOn_familyInChart (K := L p) (hL.comp
      (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
        (hat i)).mono (hsub i)) (by fun_prop)
    (fun i q hq => mul_ne_zero hq.1.1.ne' (sub_pos.2 hq.1.2).ne')
    (fun i z hz q q' => by
      obtain ⟨p, hp⟩ := hspan i q q'
      refine ⟨p, ((hVo i).eventually_mem hz).mono ?_⟩
      rintro ⟨t, y⟩ ⟨-, x, hx, rfl⟩
      have h1 : fs i x = 1 := (interior_subset hx : x ∈ {x | fs i x = 1})
      have hx' : ψ i x = e i x := by simp [ψ, h1]
      show L p t ((e i).symm (e i x)) = _
      rw [(e i).left_inv (hWs i hx), hp, hx']
      rfl) (have := hκ hι; finrank_pos) hO ⟨0, hO0⟩
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × M => B q.1 q.2 + L p q.1 q.2 :=
    hLs.comp (((contDiff_const.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  have hGk : ∀ t ∈ Icc (0 : ℝ) 1, IsKnotHeight K fun x => B t x + L p t x := fun t ht =>
    (hBk t ht).congr_germ hK.continuous
      (contMDiff_familyMember (K := fun t x => B t x + L p t x) hG t) (hLK p t)
  refine ⟨fun t x => B t x + L p t x, hG, funext fun x => by simp [B, hL0],
    funext fun x => by simp [B, hL1], hGk, fun t ht x hc hnd => ?_⟩
  have hxK : x ∉ range K := by
    rintro ⟨z, rfl⟩
    exact hnd ((hGk t ht).nondegenerate hK hc)
  have htI : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨ht.1.lt_of_ne fun h => hnd ?_, ht.2.lt_of_ne fun h => hnd ?_⟩ <;> subst h
    · have e0 : (fun x => B 0 x + L p 0 x) = f₀ := funext fun x => by simp [B, hL0]
      simp only [e0] at hc ⊢
      exact h₀.2 x hc
    · have e1 : (fun x => B 1 x + L p 1 x) = f₁ := funext fun x => by simp [B, hL1]
      simp only [e1] at hc ⊢
      exact h₁.2 x hc
  refine ⟨htI, hxK, ?_⟩
  have hxN : x ∈ N'ᶜ := fun h => hnd (hON p hpO (t, x) ⟨ht, subset_closure h⟩ hc)
  have hx : x ∈ W (fs.ind x hxN) := mem_interior_iff_mem_nhds.2 (fs.eventuallyEq_one x hxN)
  generalize fs.ind x hxN = i at hx
  exact ⟨e i, hat i, hWs i hx, (exists_isDegenerateJet_iff (F := fun t x => B t x + L p t x) hG
    (hat i) (hWs i hx)).2 ⟨hc, hnd⟩, hp i _ ⟨htI, mem_image_of_mem _ hx⟩⟩

/-- The degenerate points of a family, all of them births at interior times off a closed set, can
be brought to distinct times by a shift of time which keeps the family near that set and at the
two ends. -/
theorem exists_separated_births {F : ℝ → M → ℝ} {R : Set M} (hR : IsClosed R)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2)
    (hdeg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 3) (F t) x →
      ¬IsNondegenerateCriticalPoint (𝓡 3) (F t) x →
        t ∈ Ioo (0 : ℝ) 1 ∧ x ∉ R ∧ IsBirthPoint 3 F t x) :
    ∃ G : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => G q.1 q.2) ∧
      G 0 = F 0 ∧ G 1 = F 1 ∧ (∀ t, ∀ x ∈ R, G t =ᶠ[𝓝 x] F t) ∧
      ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Ioo 0 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → IsMorseFunction (𝓡 3) (G t)) ∧
        ∀ t ∈ T, ∃ z, z ∉ R ∧ IsBirthPoint 3 G t z ∧ ∀ x, x ≠ z →
          IsCriticalPoint (𝓡 3) (G t) x → IsNondegenerateCriticalPoint (𝓡 3) (G t) x := by
  classical
  set D : Set (ℝ × M) := {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ IsCriticalPoint (𝓡 3) (F q.1) q.2 ∧
    ¬IsNondegenerateCriticalPoint (𝓡 3) (F q.1) q.2}
  have hD : ∀ q ∈ D, q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∉ R ∧ IsBirthPoint 3 F q.1 q.2 := fun q hq =>
    hdeg q.1 hq.1 q.2 hq.2.1 hq.2.2
  have hfin : D.Finite := by
    have hDeq : D = Icc (0 : ℝ) 1 ×ˢ univ ∩ {q : ℝ × M | IsCriticalPoint (𝓡 3) (F q.1) q.2 →
        IsNondegenerateCriticalPoint (𝓡 3) (F q.1) q.2}ᶜ := by
      ext q
      simp [D]
    refine (hDeq ▸ (isCompact_Icc.prod isCompact_univ).inter_right
      (isOpen_setOf_critical_imp_nondegenerate hF).isClosed_compl : IsCompact D).finite
      (isDiscrete_iff_forall_mem_exists_isOpen.2 fun q hq => ?_)
    obtain ⟨e, he, hqe, hb⟩ := (hD q hq).2.2
    have hev := hb.eventually_eq (isOpen_univ.prod e.open_target)
      (contDiffOn_familyInChart hF he) ⟨trivial, e.map_source hqe⟩
    have hmap : Tendsto (fun r : ℝ × M => (r.1, e r.2)) (𝓝 q) (𝓝 (q.1, e q.2)) :=
      continuousAt_fst.prodMk ((e.continuousAt hqe).comp continuousAt_snd)
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 ((hmap.eventually hev).and
      (continuousAt_snd.eventually (e.open_source.mem_nhds hqe)))
    refine ⟨O, hOo, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hqO, hq⟩)⟩
    rintro r ⟨hrO, hrD⟩
    obtain ⟨v, hv⟩ := (exists_isDegenerateJet_iff hF he (hO r hrO).2).2 hrD.2
    have h := (hO r hrO).1 v hv
    exact Prod.ext (congrArg Prod.fst h :) (e.injOn (hO r hrO).2 hqe (congrArg Prod.snd h :))
  set Z : Finset M := hfin.toFinset.image Prod.snd
  have hZ : ∀ q ∈ D, q.2 ∈ Z := fun q hq =>
    Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hq)
  have hZR : ∀ z : Z, (z : M) ∉ R := fun z => by
    obtain ⟨q, hq, he⟩ := Finset.mem_image.1 z.2
    exact he ▸ (hD q (hfin.mem_toFinset.1 hq)).2.1
  obtain ⟨V, hV, hVd⟩ := Z.finite_toSet.t2_separation
  choose b hb using fun z : Z => (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3)
    (c := (z : M))).mem_iff.1 (((hV z).2.inter hR.isOpen_compl).mem_nhds ⟨(hV z).1, hZR z⟩)
  -- a height which separates the places of the births and vanishes near the closed set
  set c : Z → ℝ := fun z => ((Fintype.equivFin Z z : ℕ) : ℝ)
  set η : M → ℝ := fun x => ∑ z : Z, c z * b z x
  have hη : ∀ z : Z, η =ᶠ[𝓝 (z : M)] fun _ => c z := fun z => by
    filter_upwards [(hV z.1).2.mem_nhds (hV z.1).1, (b z).eventuallyEq_one] with x hx hx1
    refine (Finset.sum_eq_single z (fun w _ hw => ?_) (by simp)).trans (by simp [hx1])
    rw [image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1
      (hVd w.2 z.2 fun e => hw (Subtype.ext e)) ((hb w).2 h).1 hx, mul_zero]
  have hη0 : ∀ x ∈ R, η =ᶠ[𝓝 x] 0 := fun x hx => by
    have : ∀ᶠ y in 𝓝 x, ∀ z : Z, b z y = 0 := eventually_all.2 fun z => by
      filter_upwards [(isClosed_tsupport (b z)).isOpen_compl.mem_nhds fun h => ((hb z).2 h).2 hx]
        with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact this.mono fun y hy => by simp [η, hy]
  obtain ⟨r, hr, hrD⟩ : ∃ r > (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 := by
    have : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ D, 2 * r < q.1 ∧ q.1 + 2 * r < 1 :=
      hfin.eventually_all.2 fun q hq => by
        refine (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_).and
          (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
        · simpa using (hD q hq).1.1
        · simpa using (hD q hq).1.2
    obtain ⟨r, hr, hr0⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, hr0, hr⟩
  set γ : ℝ → ℝ := fun t => Real.smoothTransition (t / r) * Real.smoothTransition ((1 - t) / r)
  have hγ1 : ∀ t ∈ Icc r (1 - r), γ t = 1 := fun t ht => by
    simp only [γ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hr).2 ht.1),
      Real.smoothTransition.one_of_one_le ((one_le_div hr).2 (by linarith [ht.2])), one_mul]
  set H : ℝ × ℝ → M → ℝ := fun q x => F (q.2 + q.1 * γ q.2 * η x) x
  have hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun q : (ℝ × ℝ) × M => H q.1 q.2 := by
    have hγ : ContDiff ℝ ∞ γ := by
      have := Real.smoothTransition.contDiff (n := ⊤)
      fun_prop
    have hηs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η :=
      ContMDiff.sum fun z _ => contMDiff_const.mul (b z).contMDiff
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 * γ p.2 := contDiff_fst.mul (hγ.comp contDiff_snd)
    exact hF.comp ((((contDiff_snd (E := ℝ) (F := ℝ)).contMDiff.comp contMDiff_fst).add
      ((h1.contMDiff.comp contMDiff_fst).mul (hηs.comp contMDiff_snd))).prodMk contMDiff_snd)
  set O : Set (ℝ × M) := Ioo r (1 - r) ×ˢ ⋃ z : Z, interior (V z.1 ∩ {x | η x = c z})
  have hDO : D ⊆ O := fun q hq => ⟨⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩,
    mem_iUnion.2 ⟨⟨q.2, hZ q hq⟩, mem_interior_iff_mem_nhds.2 (Filter.inter_mem
      ((hV q.2).2.mem_nhds (hV q.2).1) (hη ⟨q.2, hZ q hq⟩))⟩⟩
  have hout : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) \ O,
      IsCriticalPoint (𝓡 3) (H (ε, q.1)) q.2 →
        IsNondegenerateCriticalPoint (𝓡 3) (H (ε, q.1)) q.2 := by
    refine ((isCompact_Icc.prod isCompact_univ).diff (isOpen_Ioo.prod (isOpen_iUnion fun _ =>
      isOpen_interior))).eventually_forall_of_forall_eventually fun q hq => ?_
    have h0 : H (0, q.1) = F q.1 := funext fun x => by simp [H]
    have := (isOpen_setOf_critical_imp_nondegenerate hH).mem_nhds (x := ((0, q.1), q.2)) (by
      show IsCriticalPoint (𝓡 3) (H (0, q.1)) q.2 → _
      rw [h0]
      exact fun hc => by_contra fun hn => hq.2 (hDO ⟨hq.1.1, hc, hn⟩))
    exact (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)).tendsto ((0 : ℝ), q)).eventually this
  -- a small amount of the height gives the births distinct times
  obtain ⟨ε, hε, hεr, hεsep⟩ : ∃ ε : ℝ, (∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) \ O,
      IsCriticalPoint (𝓡 3) (H (ε, q.1)) q.2 →
        IsNondegenerateCriticalPoint (𝓡 3) (H (ε, q.1)) q.2) ∧ (∀ z : Z, |ε * c z| < r) ∧
      ∀ q (hq : q ∈ D) q' (hq' : q' ∈ D),
        q.1 - ε * c ⟨q.2, hZ q hq⟩ = q'.1 - ε * c ⟨q'.2, hZ q' hq'⟩ → q = q' := by
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ D, ∀ q' ∈ D, ∀ (h : q ∈ D) (h' : q' ∈ D),
        q.1 - ε * c ⟨q.2, hZ q h⟩ = q'.1 - ε * c ⟨q'.2, hZ q' h'⟩ → q = q' := by
      refine hfin.eventually_all.2 fun q hq => hfin.eventually_all.2 fun q' hq' => ?_
      by_cases hsame : q.2 = q'.2
      · refine Eventually.of_forall fun ε _ _ h => ?_
        rw [show (⟨q.2, hZ q hq⟩ : Z) = ⟨q'.2, hZ q' hq'⟩ from Subtype.ext hsame] at h
        exact Prod.ext (by linarith) hsame
      · set d := c ⟨q.2, hZ q hq⟩ - c ⟨q'.2, hZ q' hq'⟩
        have hd : d ≠ 0 := sub_ne_zero.2 fun h => hsame <| congrArg Subtype.val <|
          (Fintype.equivFin Z).injective (Fin.ext (Nat.cast_inj.1 h))
        have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≠ (q.1 - q'.1) / d := by
          rcases eq_or_ne ((q.1 - q'.1) / d) 0 with h | h
          · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            rw [h]; exact hε.ne'
          · exact (eventually_ne_nhds h.symm).filter_mono nhdsWithin_le_nhds
        filter_upwards [hne] with ε hεd _ _ h
        exact (hεd (by rw [eq_div_iff hd]; simp only [d]; linarith)).elim
    obtain ⟨ε, h1, h3, h4⟩ := ((hout.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      (((eventually_all.2 fun z : Z => (continuous_abs.comp (continuous_id.mul
        (continuous_const (y := c z)))).continuousAt.eventually
          (eventually_lt_nhds (by simpa using hr))).filter_mono nhdsWithin_le_nhds).and h2)).exists
    exact ⟨ε, h1, h3, fun q hq q' hq' => h4 q hq q' hq' hq hq'⟩
  set G : ℝ → M → ℝ := fun t => H (ε, t)
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => G q.1 q.2 :=
    hH.comp (((contDiff_const (c := ε)).prodMk contDiff_id).contMDiff.comp contMDiff_fst
      |>.prodMk contMDiff_snd)
  set time : (q : ℝ × M) → q ∈ D → ℝ := fun q hq => q.1 - ε * c ⟨q.2, hZ q hq⟩
  set T : Finset ℝ := hfin.toFinset.attach.image fun q => time q.1 (hfin.mem_toFinset.1 q.2)
  have hT : ∀ {t}, t ∈ T ↔ ∃ q, ∃ hq : q ∈ D, time q hq = t := by simp [T]
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡 3) (G t) x →
      ¬IsNondegenerateCriticalPoint (𝓡 3) (G t) x →
        ∃ q, ∃ hq : q ∈ D, x = q.2 ∧ time q hq = t := by
    intro t ht x hc hn
    obtain ⟨htr, hxU⟩ : (t, x) ∈ O := by_contra fun h => hn (hε (t, x) ⟨⟨ht, trivial⟩, h⟩ hc)
    obtain ⟨z, hxz⟩ := mem_iUnion.1 hxU
    have hex : G t =ᶠ[𝓝 x] F (t + ε * c z) := by
      filter_upwards [isOpen_interior.mem_nhds hxz] with y hy
      simp only [G, H, hγ1 t ⟨htr.1.le, htr.2.le⟩, show η y = c z from (interior_subset hy).2,
        mul_one]
    have hmem : (t + ε * c z, x) ∈ D := by
      have := abs_lt.1 (hεr z)
      exact ⟨⟨by linarith [htr.1], by linarith [htr.2]⟩,
        (isCriticalPoint_iff_of_eventuallyEq hex).1 hc,
        fun h => hn (h.congr_of_eventuallyEq hex)⟩
    have hxz' : x = z := by_contra fun hne => disjoint_left.1 (hVd (hZ _ hmem) z.2 hne) (hV x).1
      (interior_subset hxz).1
    refine ⟨_, hmem, rfl, ?_⟩
    show t + ε * c z - ε * c ⟨x, hZ _ hmem⟩ = t
    rw [show (⟨x, hZ _ hmem⟩ : Z) = z from Subtype.ext hxz', add_sub_cancel_right]
  refine ⟨G, hGs, funext fun x => by simp [G, H, γ], funext fun x => by simp [G, H, γ],
    fun t x hx => (hη0 x hx).mono fun y hy => by simp [G, H, hy], T, fun t ht => ?_,
    fun t ht hTt => ⟨contMDiff_familyMember hGs t, fun x hc => by_contra fun hn => hTt ?_⟩,
    fun t ht => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := hT.1 ht
    have := abs_lt.1 (hεr ⟨q.2, hZ q hq⟩)
    exact ⟨by simp only [time]; linarith [hrD q hq], by simp only [time]; linarith [hrD q hq]⟩
  · obtain ⟨q, hq, -, h⟩ := key t ht x hc hn
    exact hT.2 ⟨q, hq, h⟩
  obtain ⟨q, hq, rfl⟩ := hT.1 ht
  set z : Z := ⟨q.2, hZ q hq⟩
  have hb' := abs_lt.1 (hεr z)
  have hI : q.1 - ε * c z ∈ Ioo r (1 - r) :=
    ⟨by linarith [hrD q hq], by linarith [hrD q hq]⟩
  refine ⟨q.2, (hD q hq).2.1, ?_, fun x hx hc => by_contra fun hn => hx ?_⟩
  · obtain ⟨e, he, hqe, hbj⟩ := (hD q hq).2.2
    refine ⟨e, he, hqe, isBirthJet_congr ?_ (IsBirthJet.comp_add (ε * c z)
      (show IsBirthJet _ (q.1 - ε * c z + ε * c z, e q.2) by rwa [sub_add_cancel]))⟩
    have hsym : Tendsto (fun w : ℝ × EuclideanSpace ℝ (Fin 3) => (w.1, e.symm w.2))
        (𝓝 (q.1 - ε * c z, e q.2)) (𝓝 (q.1 - ε * c z, q.2)) := by
      have := continuousAt_fst.prodMk ((e.continuousAt_symm (e.map_source hqe)).comp
        (x := (q.1 - ε * c z, e q.2)) (f := Prod.snd) continuousAt_snd)
      simpa [ContinuousAt, e.left_inv hqe] using this
    filter_upwards [hsym.eventually (prod_mem_nhds (isOpen_Ioo.mem_nhds hI) (hη z))] with w hw
    simp only [G, H, hγ1 w.1 ⟨hw.1.1.le, hw.1.2.le⟩, show η (e.symm w.2) = c z from hw.2, mul_one]
  · obtain ⟨q', hq', rfl, h⟩ := key _ ⟨by linarith [hI.1], by linarith [hI.2]⟩ x hc hn
    rw [hεsep q' hq' q hq h]

/-- Two adapted Morse functions are joined by a family of adapted functions which are Morse
outside finitely many times, at each of which there is a single birth or death, off the curve. -/
theorem exists_generic_knotHeight_path (hK : ContMDiff (𝓡 1) (𝓡 3) ∞ K)
    (h₀ : IsMorseFunction (𝓡 3) f₀) (h₁ : IsMorseFunction (𝓡 3) f₁)
    (hk₀ : IsKnotHeight K f₀) (hk₁ : IsKnotHeight K f₁) :
    ∃ F : ℝ → M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) ∧
      F 0 = f₀ ∧ F 1 = f₁ ∧ (∀ t ∈ Icc (0 : ℝ) 1, IsKnotHeight K (F t)) ∧
      ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Ioo 0 1 ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ∉ T → IsMorseFunction (𝓡 3) (F t)) ∧
        ∀ t ∈ T, ∃ z, z ∉ range K ∧ IsBirthPoint 3 F t z ∧ ∀ x, x ≠ z →
          IsCriticalPoint (𝓡 3) (F t) x → IsNondegenerateCriticalPoint (𝓡 3) (F t) x := by
  obtain ⟨F, hF, hF0, hF1, hFk, hdeg⟩ := exists_knotHeight_path_isBirthPoint hK h₀ h₁ hk₀ hk₁
  obtain ⟨G, hG, hG0, hG1, hGR, hT⟩ :=
    exists_separated_births (isCompact_range hK.continuous).isClosed hF hdeg
  exact ⟨G, hG, hG0.trans hF0, hG1.trans hF1, fun t ht => (hFk t ht).congr_germ hK.continuous
    (contMDiff_familyMember hG t) fun z => hGR t _ ⟨z, rfl⟩, hT⟩

end FloerAnalysis

end

import Canon.Lemmas.CobordismSingularities.Structured.FibreSheets
import Canon.Lemmas.CobordismSingularities.Structured.RestingPoint

/-!
# Smoothings of a datum of length one are motions of the sheets

Along a family of frames the fibres of a datum of length one are finitely many sheets.  A smoothing
moves them apart, off the slots of bordisms, and its image is a smooth family of bordisms; so the
places of the sheets are smooth bounded functions of the parameter, and all such functions occur.

## Main results

* `StructuredSingularityDatum.isSmoothing_sheetsMove`: motions of the sheets are smoothings.
* `StructuredSingularityDatum.exists_eq_sheetsMove`: smoothings are motions of the sheets.
-/

open Bundle HigherBord

open scoped ContDiff Topology

namespace CobordismSingularities

/-- A smooth map with continuously varying coefficients is a smooth family. -/
theorem isSmoothFamily_of_contDiff {A C : Type} [TopologicalSpace A] [NormedAddCommGroup C]
    [NormedSpace ℝ C] {r r' : ℕ} {U : Set A} {c : A → C} (hc : ContinuousOn c U)
    {G : C × (Fin r → ℝ) → Fin r' → ℝ} (hG : ContDiff ℝ ∞ G) :
    IsSmoothFamily U fun a x => G (c a, x) := by
  refine ⟨fun a _ => hG.comp (contDiff_const.prodMk contDiff_id), fun q => ?_⟩
  let ι : (Fin r → ℝ) →L[ℝ] C × (Fin r → ℝ) := ContinuousLinearMap.inr ℝ _ _
  have h : ∀ p : A × (Fin r → ℝ), iteratedFDeriv ℝ q (fun x => G (c p.1, x)) p.2 =
      (iteratedFDeriv ℝ q G (c p.1, p.2)).compContinuousLinearMap fun _ => ι := fun p => by
    have h1 : (fun x => G (c p.1, x)) = (fun z => G ((c p.1, 0) + z)) ∘ ι := by
      funext x
      simp [ι]
    have h2 : ContDiff ℝ ∞ fun z => G ((c p.1, 0) + z) :=
      hG.comp (contDiff_const.add contDiff_id)
    rw [h1, ι.iteratedFDeriv_comp_right h2 p.2 (mod_cast le_top), iteratedFDeriv_comp_add_left]
    simp [ι]
  simp only [h]
  refine (ContinuousMultilinearMap.compContinuousLinearMapL
    fun _ : Fin q => ι).continuous.comp_continuousOn ?_
  exact (hG.continuous_iteratedFDeriv (mod_cast le_top)).comp_continuousOn
    ((hc.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)

/-- A smooth family is continuous in the parameter and the point. -/
theorem IsSmoothFamily.continuousOn {A : Type} [TopologicalSpace A] {r r' : ℕ} {U : Set A}
    {Ψ : A → (Fin r → ℝ) → Fin r' → ℝ} (h : IsSmoothFamily U Ψ) :
    ContinuousOn (fun p : A × (Fin r → ℝ) => Ψ p.1 p.2) (U ×ˢ Set.univ) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Fin r → ℝ) (Fin r' → ℝ)
    0).continuous.comp_continuousOn (h.2 0)

/-- Points that vary continuously and apart go to points that vary continuously by a continuous
family of smooth maps. -/
theorem exists_isSmoothFamily_apply_eq {A : Type} [TopologicalSpace A] {m r N : ℕ} {U : Set A}
    {P : Fin m → A → Fin r → ℝ} (hP : ∀ a, ContinuousOn (P a) U)
    (hinj : ∀ s ∈ U, Function.Injective fun a => P a s) {γ : Fin m → A → Fin N → ℝ}
    (hγ : ∀ a, ContinuousOn (γ a) U) :
    ∃ Ψ : A → (Fin r → ℝ) → Fin N → ℝ, IsSmoothFamily U Ψ ∧ ∀ s ∈ U, ∀ a, Ψ s (P a s) = γ a s := by
  classical
  let D : (Fin r → ℝ) → (Fin r → ℝ) → ℝ := fun u v => ∑ i, (u i - v i) ^ 2
  have hD : ∀ u v, D u v = 0 ↔ u = v := fun u v => by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).trans ⟨fun h => funext
      fun i => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h i (Finset.mem_univ i))), ?_⟩
    rintro rfl i -
    simp
  let w : Fin m → A → ℝ := fun a s => ∏ b ∈ Finset.univ.erase a, D (P a s) (P b s)
  have hw : ∀ a, ∀ s ∈ U, w a s ≠ 0 := fun a s hs => Finset.prod_ne_zero_iff.2 fun b hb h0 =>
    (Finset.ne_of_mem_erase hb) (hinj s hs ((hD _ _).1 h0)).symm
  let G : ((Fin m → Fin r → ℝ) × (Fin m → Fin N → ℝ)) × (Fin r → ℝ) → Fin N → ℝ := fun p =>
    ∑ a, (∏ b ∈ Finset.univ.erase a, D p.2 (p.1.1 b)) • p.1.2 a
  have hG : ContDiff ℝ ∞ G := by
    refine ContDiff.sum fun a _ => ContDiff.fun_smul (contDiff_prod fun b _ =>
      ContDiff.sum fun i _ => ?_) ?_ <;> fun_prop
  refine ⟨_, isSmoothFamily_of_contDiff (c := fun s =>
    ((fun a => P a s), fun a => (w a s)⁻¹ • γ a s)) ?_ hG, fun s hs a => ?_⟩
  · refine (continuousOn_pi.2 hP).prodMk (continuousOn_pi.2 fun a =>
      (ContinuousOn.inv₀ ?_ (hw a)).smul (hγ a))
    exact continuousOn_finsetProd _ fun b _ => continuousOn_finsetSum _ fun i _ =>
      (((continuous_apply i).comp_continuousOn (hP a)).sub
        ((continuous_apply i).comp_continuousOn (hP b))).pow 2
  · refine (Finset.sum_eq_single a (fun b _ hb => ?_)
      fun h => absurd (Finset.mem_univ a) h).trans ?_
    · rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hb.symm, Finset.mem_univ a⟩)
        ((hD _ _).2 rfl), zero_smul]
    · exact smul_inv_smul₀ (hw a s hs) _

namespace StructuredSingularityDatum

variable {l n m N : ℕ} (X : StructuredSingularityDatum n 1)

/-- The graph of a motion of the sheets `e` to the points `γ`; for sheets at rest it is
`pointsMove`. -/
def sheetsMove (e : Fin m → ExtSimplex l → ℕ → ℝ) (γ : Fin m → (Fin (l + 1) → ℝ) → Fin N → ℝ) :
    SmoothingGraph 0 l := fun _ =>
  {w | ∃ a, w.1.2 = (e a w.1.1, 0) ∧ w.2 = (extendZero N (γ a w.1.1.1), 0)}

variable {β : C(ExtSimplex l, X.TopFrame)} {e : Fin m → C(ExtSimplex l, ℕ → ℝ)}
  {γ : Fin m → (Fin (l + 1) → ℝ) → Fin N → ℝ}

/-- A motion of the sheets apart is a fibrewise injective immersion of the fibres. -/
theorem isSmoothingMap_sheetsMove (hinj : ∀ s, Function.Injective fun a => e a s)
    (he : ∀ s (v : PointVector), ((β s).proj, v) ∈ X.toStructuredShape.linkVectors 0 0 ↔
      ∃ a, v = (e a s, 0))
    (hγ : ∀ a, Continuous (γ a)) (hne : ∀ s : ExtSimplex l, Function.Injective fun a => γ a s.1)
    (hfree : ∀ a (s : ExtSimplex l) q, extendZero N (γ a s.1) (bodySlot 0 q) = 0) :
    IsSmoothingMap 0 (X.smoothingDomain β 0) (sheetsMove (fun a => e a) γ 0) := by
  classical
  have hD : ∀ p, p ∈ X.smoothingDomain β 0 ↔ ∃ a, p.2 = (e a p.1, 0) := fun p => he p.1 p.2
  let σ : ExtSimplex l × PointVector → PointVector := fun p =>
    if h : ∃ a, p.2 = (e a p.1, 0) then (extendZero N (γ h.choose p.1.1), 0) else 0
  have hσ : ∀ s a, σ (s, (e a s, 0)) = (extendZero N (γ a s.1), 0) := fun s a => by
    have h : ∃ b, ((e a s, 0) : PointVector) = (e b s, 0) := ⟨a, rfl⟩
    refine (dif_pos h).trans ?_
    rw [← show a = h.choose from hinj s (congrArg Prod.fst h.choose_spec)]
  have hloc : ∀ s₀ : ExtSimplex l, ∃ (U : Set (ExtSimplex l)) (r : ℕ)
      (Ψ : ExtSimplex l → (Fin r → ℝ) → Fin N → ℝ), IsOpen U ∧ s₀ ∈ U ∧ IsSmoothFamily U Ψ ∧
        ∀ s ∈ U, ∀ a, e a s = extendZero r (fun i => e a s i) ∧
          Ψ s (fun i => e a s i) = γ a s.1 := by
    intro s₀
    obtain ⟨U, r, hU, hs₀, hr⟩ := X.exists_isOpen_linkVectors (β s₀).proj
    have hP : ∀ s, (β s).proj ∈ U → ∀ a, e a s = extendZero r fun i => e a s i := by
      intro s hs a
      obtain ⟨x, hx⟩ := hr _ hs _ ((he s (e a s, 0)).2 ⟨a, rfl⟩)
      replace hx : e a s = extendZero r x := hx
      refine hx.trans (congrArg _ (funext fun i => ?_))
      rw [hx]
      simp [extendZero]
    obtain ⟨Ψ, hΨ, hΨγ⟩ := exists_isSmoothFamily_apply_eq (U := {s | (β s).proj ∈ U})
      (P := fun a s (i : Fin r) => e a s i) (γ := fun a s => γ a s.1)
      (fun a => (continuous_pi fun i : Fin r =>
        (continuous_apply (i : ℕ)).comp (e a).continuous).continuousOn)
      (fun s hs a b hab => hinj s ((hP s hs a).trans ((congrArg _ hab).trans (hP s hs b).symm)))
      fun a => ((hγ a).comp continuous_subtype_val).continuousOn
    exact ⟨_, r, Ψ, hU.preimage (OrthonormalFrameB.continuous_proj.comp β.continuous), hs₀, hΨ,
      fun s hs a => ⟨hP s hs a, hΨγ s hs a⟩⟩
  have hz : ∀ K, extendZero K (0 : Fin K → ℝ) = 0 := fun K => funext fun i => by simp [extendZero]
  refine ⟨σ, ?_, ?_, ?_, ?_, fun s₀ => ?_⟩
  · ext ⟨⟨s, v⟩, o⟩
    constructor
    · rintro ⟨a, h1, h2⟩
      dsimp only at h1 h2
      subst h1
      exact ⟨(s, (e a s, 0)), (hD _).2 ⟨a, rfl⟩, Prod.ext rfl ((hσ s a).trans h2.symm)⟩
    · rintro ⟨⟨s', v'⟩, hp, h⟩
      obtain ⟨a, ha⟩ := (hD _).1 hp
      dsimp only at ha
      subst ha
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (congrArg Prod.fst h :)
      exact ⟨a, rfl, (congrArg Prod.snd h :).symm.trans (hσ _ a)⟩
  · intro p hp
    obtain ⟨U, r, Ψ, hU, hpU, hΨ, hΨγ⟩ := hloc p.1
    have hU' : IsOpen {q : ExtSimplex l × PointVector | q.1 ∈ U} := hU.preimage continuous_fst
    refine (continuousWithinAt_inter (hU'.mem_nhds hpU)).1 ?_
    have hext : Continuous (extendZero N) := continuous_pi fun c => by
      unfold extendZero
      split
      · exact continuous_apply _
      · exact continuous_const
    have hc : ContinuousOn (fun q : ExtSimplex l × PointVector =>
        ((extendZero N (Ψ q.1 fun i => q.2.1 i), 0) : PointVector)) {q | q.1 ∈ U} := by
      have h1 : Continuous fun q : ExtSimplex l × PointVector =>
          ((q.1, fun i : Fin r => q.2.1 i) : ExtSimplex l × (Fin r → ℝ)) := by fun_prop
      exact (hext.comp_continuousOn (hΨ.continuousOn.comp h1.continuousOn
        fun q hq => ⟨hq, trivial⟩)).prodMk continuousOn_const
    have heq : ∀ q ∈ X.smoothingDomain β 0 ∩ {q | q.1 ∈ U},
        σ q = (extendZero N (Ψ q.1 fun i => q.2.1 i), 0) := by
      rintro ⟨s, v⟩ ⟨hq, hqU⟩
      obtain ⟨a, ha⟩ := (hD _).1 hq
      dsimp only at ha
      subst ha
      rw [hσ, ← (hΨγ s hqU a).2]
    exact ((hc p hpU).mono Set.inter_subset_right).congr heq (heq p ⟨hp, hpU⟩)
  · rintro ⟨s, v⟩ hp ⟨s', v'⟩ hp' h
    obtain ⟨a, ha⟩ := (hD _).1 hp
    obtain ⟨b, hb⟩ := (hD _).1 hp'
    dsimp only at ha hb
    subst ha hb
    obtain rfl : s = s' := (congrArg Prod.fst h :)
    have h2 : σ (s, (e a s, 0)) = σ (s, (e b s, 0)) := (congrArg Prod.snd h :)
    rw [hσ, hσ] at h2
    rw [hne s (extendZero_injective N (congrArg Prod.fst h2 :))]
  · rintro ⟨s, v⟩ hp q
    obtain ⟨a, ha⟩ := (hD _).1 hp
    dsimp only at ha
    subst ha
    rw [hσ]
    exact ⟨hfree a s q, rfl⟩
  · obtain ⟨U, r, Ψ, hU, hpU, hΨ, hΨγ⟩ := hloc s₀
    refine ⟨U, hU, hpU, r, N, Ψ, hΨ, ?_⟩
    rintro ⟨s, v⟩ hp hs
    obtain ⟨a, ha⟩ := (hD _).1 hp
    dsimp only at ha
    subst ha
    refine ⟨fun i => e a s i, 0, Prod.ext (hΨγ s hs a).1 (hz r).symm, ?_⟩
    rw [hσ, (hΨγ s hs a).2, map_zero, hz]

/-- **Motions of the sheets apart are smoothings**: finitely many smooth bounded families of points
off the slots of bordisms, apart over every parameter, are places for the sheets. -/
theorem isSmoothing_sheetsMove (hinj : ∀ s, Function.Injective fun a => e a s)
    (he : ∀ s (v : PointVector), ((β s).proj, v) ∈ X.toStructuredShape.linkVectors 0 0 ↔
      ∃ a, v = (e a s, 0))
    (hγ : ∀ a, ContDiff ℝ ∞ (γ a)) (hb : ∀ a, ∃ C, ∀ s : ExtSimplex l, ‖γ a s.1‖ ≤ C)
    (hne : ∀ s : ExtSimplex l, Function.Injective fun a => γ a s.1)
    (hfree : ∀ a (s : ExtSimplex l) q, extendZero N (γ a s.1) (bodySlot 0 q) = 0) :
    X.IsSmoothing β (sheetsMove (fun a => e a) γ) := by
  refine ⟨fun j => ?_, (StructuredShape.isTuple_zero_iff _ _ _ _).2 ?_⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact X.isSmoothingMap_sheetsMove hinj he (fun a => (hγ a).continuous) hne hfree
  obtain ⟨Φ, hΦ, hlink⟩ := X.exists_sheetValues β fun a s => (he s (e a s, 0)).2 ⟨a, rfl⟩
  have h := isStratum_movingPoints (linkIntervalsOver n 0 l) γ hγ hb hne (fun a => a)
    (fun _ => (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)
  have h' := ((isBundleStratum_iff.2 h).post (j := 0) hΦ).gamma (m' := 1) fun _ => 1
  refine (congrArg (IsBundleStratum 0 _) (funext fun b => ?_)).mpr h'
  obtain rfl : b = 0 := Fin.eq_zero b
  ext z
  constructor
  · rintro ⟨hbox, -, v, ⟨a, hv, hp⟩, b, w, hw, hl⟩
    dsimp only at hv
    subst hv
    refine Set.mem_iUnion₂.2 ⟨a, rfl, (z.1, ⟨WithTopology.toTopology ⊥ a,
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm z.1.2.2⟩),
      ⟨(congrArg Prod.fst hp :), hbox, (congrArg Prod.snd hp :), rfl⟩, Prod.ext rfl ?_⟩
    rw [(hlink _ _ _ _ _).1 hl, ← hw]
    rfl
  · intro hm
    obtain ⟨a, -, z', ⟨h1, hbox, h3, h4⟩, rfl⟩ := Set.mem_iUnion₂.1 hm
    obtain ⟨b, w, hw⟩ := exists_linkDirection_zero z'.1.2.2
    refine ⟨hbox, fun q hq => absurd hq (Nat.not_lt_zero _), (e a z'.1.1.2.2, 0),
      ⟨a, rfl, Prod.ext h1 h3⟩, b, w, hw.symm, (hlink _ _ _ _ _).2 ?_⟩
    show Φ (z'.1.1.2.2, z'.2) = _
    rw [h4, hw]

/-- **Smoothings are motions of the sheets**, smooth and bounded, by the implicit function
theorem. -/
theorem exists_eq_sheetsMove (p : X.SmoothFrame l) {e : Fin m → C(ExtSimplex l, ℕ → ℝ)}
    (he : ∀ s (v : PointVector), ((p.1.1 s).proj, v) ∈ X.toStructuredShape.linkVectors 0 0 ↔
      ∃ a, v = (e a s, 0)) :
    ∃ (N : ℕ) (γ : Fin m → (Fin (l + 1) → ℝ) → Fin N → ℝ), (∀ a, ContDiff ℝ ∞ (γ a)) ∧
      (∀ a, ∃ C, ∀ s : ExtSimplex l, ‖γ a s.1‖ ≤ C) ∧
      p.1.2 = sheetsMove (fun a => e a) γ := by
  have hD : ∀ w : ExtSimplex l × PointVector,
      w ∈ X.smoothingDomain p.1.1 0 ↔ ∃ a, w.2 = (e a w.1, 0) := fun w => he w.1 w.2
  obtain ⟨σ, hS, hcont, -, -, hsm⟩ := p.2.1 0
  -- the vectors of the moved points are zero
  have hz : ∀ s a, (σ (s, (e a s, 0))).2 = 0 := fun s a => by
    obtain ⟨U, -, hU, r₀, r', Ψ, -, hr⟩ := hsm s
    obtain ⟨x, u, hx, hσ⟩ := hr (s, (e a s, 0)) ((hD _).2 ⟨a, rfl⟩) hU
    have hu : u = 0 := funext fun i => by
      have h := congrFun (congrArg Prod.snd hx :) i.val
      simpa [extendZero] using h.symm
    rw [hσ, hu, map_zero]
    exact funext fun i => by simp [extendZero]
  let g : Fin m → ExtSimplex l → ℕ → ℝ := fun a s => (σ (s, (e a s, 0))).1
  have hσg : ∀ s a, σ (s, (e a s, 0)) = (g a s, 0) := fun s a => Prod.ext rfl (hz s a)
  have hg : ∀ a, Continuous (g a) := fun a => continuous_fst.comp (hcont.comp_continuous
    (continuous_id.prodMk ((e a).continuous.prodMk continuous_const)) fun s => (hD _).2 ⟨a, rfl⟩)
  have hS' : ∀ w, w ∈ p.1.2 0 ↔ ∃ a, w.1.2 = (e a w.1.1, 0) ∧ w.2 = (g a w.1.1, 0) := fun w => by
    rw [hS]
    constructor
    · rintro ⟨⟨s, v⟩, hq, rfl⟩
      obtain ⟨a, ha⟩ := (hD _).1 hq
      dsimp only at ha
      subst ha
      exact ⟨a, rfl, hσg s a⟩
    · rintro ⟨a, h1, h2⟩
      refine ⟨w.1, (hD _).2 ⟨a, h1⟩, Prod.ext rfl ?_⟩
      rw [h2, ← hσg, ← h1]
  -- the moved points, as a simplex of embedded bordisms
  obtain ⟨⟨r, hr⟩, -⟩ := (isBundleStratum_zero_iff (j := 0) _ _).1
    ((StructuredShape.isTuple_zero_iff _ _ _ _).1 p.2.2)
  obtain ⟨τ, hI, hτ⟩ := hr 0
  obtain ⟨Φ, -, hlink⟩ := X.exists_sheetValues p.1.1 fun a s => (he s (e a s, 0)).2 ⟨a, rfl⟩
  have hmem : ∀ a, ∀ q ∈ boxFamily (linkIntervalsOver n 0 l),
      extendZero r (fun i => g a q.2 i) = g a q.2 ∧
        (((fun i => g a q.2 i), q) : Total r n l) ∈ τ.M := by
    intro a q hq
    obtain ⟨b, v, hbv⟩ := exists_linkDirection_zero (0 : Fin n → ℝ)
    have h : (((g a q.2, q), ((0 : ℕ → ℝ), (0 : Fin n → ℝ))), Φ (q.2, ⟨WithTopology.toTopology ⊥ a,
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm (linkDirection n 0 b v)⟩)) ∈
          X.smoothedCylinder p.1.1 p.1.2 0 :=
      ⟨hq, fun d hd => absurd hd (Nat.not_lt_zero _), (e a q.2, 0), (hS' _).2 ⟨a, rfl, rfl⟩, b, v,
        hbv.symm, (hlink _ _ _ _ _).2 rfl⟩
    rw [← hτ] at h
    obtain ⟨x, hx⟩ := h
    have h2 : x.1.1.toInf = (g a q.2, q) := congrArg (fun z => z.1.1) hx
    have h3 : extendZero r x.1.1.1 = g a q.2 := congrArg Prod.fst h2
    have h4 : (fun i : Fin r => g a q.2 i) = x.1.1.1 := funext fun i => by
      rw [← h3]
      simp [extendZero]
    refine ⟨(congrArg _ h4).trans h3, ?_⟩
    have h5 : x.1.1 = (((fun i : Fin r => g a q.2 i), q) : Total r n l) :=
      Prod.ext h4.symm (congrArg Prod.snd h2 :)
    exact h5 ▸ x.2.1
  obtain ⟨t, -, ht⟩ := exists_time_linkIntervalsOver n 0 l
  have hsmooth : ∀ a, ExtSimplex.IsSmooth fun s (i : Fin r) => g a s i := fun a =>
    τ.toPBordSimplex.isSmooth_of_resting
      (continuous_pi fun i : Fin r => (continuous_apply (i : ℕ)).comp (hg a))
      (fun s => ⟨t, hI ▸ ht s⟩) fun q hq => (hmem a q (hI ▸ hq)).2
  choose γ hγ hγg using hsmooth
  refine ⟨r, γ, hγ, fun a => ?_, funext fun j => ?_⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 τ.isBounded
    refine ⟨C, fun s => hC _ ⟨_, (hmem a (t, s) (ht s)).2, (hγg a s).symm⟩⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    ext w
    refine (hS' w).trans (exists_congr fun a => and_congr Iff.rfl ?_)
    rw [hγg, (hmem a (t, w.1.1) (ht w.1.1)).1]

end StructuredSingularityDatum

end CobordismSingularities

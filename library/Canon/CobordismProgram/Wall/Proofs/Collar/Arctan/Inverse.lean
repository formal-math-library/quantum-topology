import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Canon.CobordismProgram.Wall.Proofs.Collar.Arctan.Band

/-!
# Every labelled bordism is a pullback along the arctangent

Positions of a family of bordisms are bounded, so the arctangent of the first one stays away from
`±π/2`: pushing a family forward gives one in the band, whose pullback is the family.  Distinct
families in the band have distinct pullbacks.

## Main results

* `CobordismProgram.Collar.isBordismFamily_image_arctanPoint`: families pushed forward.
* `CobordismProgram.Collar.exists_arctanStructured_eq`, `arctanStructured_injective`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismGeneral (labelType)
open CobordismLow (Opens.value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Collar

variable {n m l : ℕ} {k : Fin (n + 1) → ℕ}

/-- The first position put at the tangent of the last one, and that one first. -/
def tanPoint (p : Point (n + 1) l) : Point (n + 1) l :=
  ((Function.update (swapSpace n p.1).1 0 (Real.tan ((swapSpace n p.1).1 0)), p.1.2), p.2)

/-- Over the band it is a section of the change. -/
theorem arctanPoint_tanPoint {p : Point (n + 1) l} (h : |p.1.1 (n + 1)| < Real.pi / 2) :
    arctanPoint n (tanPoint p) = p := by
  obtain ⟨hl, hr⟩ := abs_lt.1 h
  refine Prod.ext ?_ rfl
  show swapSpace n _ = _
  have h0 : Real.arctan (Real.tan ((swapSpace n p.1).1 0)) = (swapSpace n p.1).1 0 := by
    rw [swapSpace_fst, Equiv.swap_apply_left]
    exact Real.arctan_tan hl hr
  simp only [tanPoint, Function.update_self, Function.update_idem, h0, Function.update_eq_self]
  exact swapSpace_swapSpace n p.1

/-- It undoes the change. -/
theorem tanPoint_arctanPoint (p : Point (n + 1) l) : tanPoint (arctanPoint n p) = p := by
  refine Prod.ext ?_ rfl
  simp only [tanPoint, arctanPoint, arctanPlace, swapSpace_swapSpace, Function.update_self,
    Function.update_idem, Real.tan_arctan, Function.update_eq_self]
  rfl

/-- A changed point is in the band. -/
theorem abs_arctanPoint_lt (p : Point (n + 1) l) :
    |(arctanPoint n p).1.1 (n + 1)| < Real.pi / 2 := by
  rw [arctanPoint, arctanPlace_last]
  exact abs_lt.2 ⟨(Real.arctan_mem_Ioo _).1, (Real.arctan_mem_Ioo _).2⟩

/-- The image by the change is the preimage by its inverse in the band. -/
theorem mem_image_arctanPoint {M : Set (Point (n + 1) l)} {p : Point (n + 1) l} :
    p ∈ arctanPoint n '' M ↔ |p.1.1 (n + 1)| < Real.pi / 2 ∧ tanPoint p ∈ M := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨abs_arctanPoint_lt q, by rwa [tanPoint_arctanPoint]⟩
  · rintro ⟨hb, hq⟩
    exact ⟨_, hq, arctanPoint_tanPoint hb⟩

/-- The inverse is continuous over the band. -/
theorem continuousAt_tanPoint {p : Point (n + 1) l} (h : |p.1.1 (n + 1)| < Real.pi / 2) :
    ContinuousAt tanPoint p := by
  obtain ⟨hl, hr⟩ := abs_lt.1 h
  have hc : ContinuousAt (fun p : Point (n + 1) l ↦ Real.tan ((swapSpace n p.1).1 0)) p := by
    refine ContinuousAt.comp (g := Real.tan) ?_ (by fun_prop)
    refine Real.continuousAt_tan.2 ?_
    rw [swapSpace_fst, Equiv.swap_apply_left]
    exact (Real.cos_pos_of_mem_Ioo ⟨hl, hr⟩).ne'
  have h₁ : Continuous fun p : Point (n + 1) l ↦ (swapSpace n p.1).1 := by fun_prop
  exact ((h₁.continuousAt.update 0 hc).prodMk
    (continuous_snd.comp continuous_fst).continuousAt).prodMk continuous_snd.continuousAt

/-- The image of a family is a family of bordisms. -/
theorem isBordismFamily_image_arctanPoint {I : IntervalGrid k l} {M : Set (Point (n + 1) l)}
    (hM : IsBordismFamily I M) : IsBordismFamily I (arctanPoint n '' M) := by
  obtain ⟨N₀, hN₀⟩ := hM.exists_chart_le
  obtain ⟨hN, hfam⟩ := hN₀ (N₀ + (n + 2)) (Nat.le_add_right _ _)
  set N := N₀ + (n + 2) with hNdef
  obtain ⟨Ψ, hΨ, hpt, hdΨ⟩ := exists_chartMap (n := n) (l := l) (N := N) (by omega)
  have hN' : ∀ p ∈ arctanPoint n '' M, ∀ j, N ≤ j → p.1.1 j = 0 := by
    rintro _ ⟨p, hp, rfl⟩ j hj
    simpa [arctanPoint, arctanPlace_of_ne n _ (show j ≠ 0 by omega) (show j ≠ n + 1 by omega)]
      using hN _ hp j hj
  -- the homeomorphism onto the band of finitely many coordinates
  let V : Set (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l) :=
    {q | |(inclPoint N q).1.1 (n + 1)| < Real.pi / 2}
  let F : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l →
      (Fin N → ℝ) × (Fin (n + 1) → ℝ) := fun q ↦
    projLinear (n + 1) N (tanPoint (inclPoint N q)).1
  have hinj : Function.Injective fun q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) ×
      Canon.TopologicalSimplex l ↦ (Ψ q.1, q.2) := fun q q' h ↦ by
    apply inclPoint_injective (N := N)
    rw [← tanPoint_arctanPoint (inclPoint N q), hpt, show (Ψ q.1, q.2) = (Ψ q'.1, q'.2) from h,
      ← hpt, tanPoint_arctanPoint]
  have hback : ∀ q ∈ V, (Ψ (F q), q.2) = q := fun q hq ↦ by
    apply inclPoint_injective (N := N)
    rw [← hpt (F q, q.2), ← arctanPoint_tanPoint hq]
    congr 1
    refine inclPoint_projLinear (p := tanPoint (inclPoint N q)) fun j hj ↦ ?_
    simp [tanPoint, inclPoint, Equiv.swap_apply_of_ne_of_ne (show j ≠ 0 by omega)
      (show j ≠ n + 1 by omega), not_lt.2 hj, show j ≠ 0 by omega]
  have hVopen : IsOpen V := isOpen_lt (continuous_abs.comp ((continuous_apply (n + 1)).comp
    (continuous_fst.comp (continuous_fst.comp (continuous_inclPoint N))))) continuous_const
  have hFs : IsSmoothAlongFibres F V := by
    have hfst : (fun q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l ↦
        (swapSpace n (inclPoint N q).1).1 0) = fun q ↦ q.1.1 ⟨n + 1, by omega⟩ := funext fun q ↦ by
      simp [inclPoint, show n + 1 < N by omega]
    let L : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) →L[ℝ] (Fin N → ℝ) × (Fin (n + 1) → ℝ) :=
      (projLinear (n + 1) N).comp ((swapSpace n).comp (inclLinear (n + 1) N))
    let g : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) → (Fin N → ℝ) × (Fin (n + 1) → ℝ) := fun e ↦
      (Function.update (L e).1 ⟨0, by omega⟩ (Real.tan (e.1 ⟨n + 1, by omega⟩)), (L e).2)
    have hg : ∀ q, F q = g q.1 := fun q ↦ by
      refine Prod.ext (funext fun j ↦ ?_) ?_
      · rcases eq_or_ne j (⟨0, by omega⟩ : Fin N) with rfl | hj
        · simpa [F, g, tanPoint, projLinear] using congrArg Real.tan (congrFun hfst q)
        · have hj' : (j : ℕ) ≠ 0 := fun e ↦ hj (Fin.ext e)
          simp [F, g, L, tanPoint, projLinear, hj', inclPoint_eq]
          rw [Function.update_apply, if_neg]
          exact fun e ↦ hj' (by simp [e])
      · simp [F, g, L, tanPoint, projLinear, inclPoint_eq]
    let U : Set ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) := {e | |e.1 ⟨n + 1, by omega⟩| < Real.pi / 2}
    have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hVU : ∀ q ∈ V, q.1 ∈ U := fun q hq ↦ by
      simpa [V, U, inclPoint, show n + 1 < N by omega] using hq
    have hgU : ContDiffOn ℝ ∞ g U := fun e he ↦ by
      obtain ⟨hl, hr⟩ := abs_lt.1 (show |e.1 ⟨n + 1, _⟩| < Real.pi / 2 from he)
      refine ContDiffAt.contDiffWithinAt (ContDiffAt.prodMk (contDiffAt_pi.2 fun j ↦ ?_)
        (L.contDiff.snd.contDiffAt))
      rcases eq_or_ne j (⟨0, by omega⟩ : Fin N) with rfl | hj
      · simp only [Function.update_self]
        exact ContDiffAt.comp (g := Real.tan) (f := fun e : (Fin N → ℝ) × (Fin (n + 1) → ℝ) ↦
          e.1 ⟨n + 1, by omega⟩) e (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨hl, hr⟩).ne')
          ((contDiff_apply ℝ ℝ _).comp contDiff_fst).contDiffAt
      · simp only [ne_eq, hj, not_false_eq_true, Function.update_of_ne]
        exact ((contDiff_apply ℝ ℝ j).comp L.contDiff.fst).contDiffAt
    refine IsSmoothAlongFibres.congr (f := fun q ↦ g q.1)
      ⟨fun q hq ↦ hgU.contDiffAt (hU.mem_nhds (hVU q hq)), fun i ↦ ?_⟩ hVopen fun q _ ↦ hg q
    exact (((hgU.continuousOn_iteratedFDerivWithin (mod_cast le_top) hU.uniqueDiffOn).congr
      fun e he ↦ (iteratedFDerivWithin_of_isOpen i hU he).symm).comp continuous_fst.continuousOn
        hVU)
  let G : OpenPartialHomeomorph (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l)
      (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × Canon.TopologicalSimplex l) :=
    { toFun := fun q ↦ (Ψ q.1, q.2)
      invFun := fun q ↦ (F q, q.2)
      source := univ
      target := V
      map_source' := fun q _ ↦ by
        simp only [V, mem_ofPred_eq, ← hpt]
        exact abs_arctanPoint_lt _
      map_target' := fun _ _ ↦ trivial
      left_inv' := fun q _ ↦ hinj (hback _ (by
        simp only [V, mem_ofPred_eq, ← hpt]
        exact abs_arctanPoint_lt _))
      right_inv' := hback
      open_source := isOpen_univ
      open_target := hVopen
      continuousOn_toFun := ((hΨ.continuous.comp continuous_fst).prodMk
        continuous_snd).continuousOn
      continuousOn_invFun := hFs.continuousOn.prodMk continuous_snd.continuousOn }
  have himage : inclPoint N ⁻¹' (arctanPoint n '' M) = G '' (inclPoint N ⁻¹' M) := by
    ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      obtain ⟨q', rfl⟩ := exists_inclPoint (hN p hp)
      rw [hpt] at hpq
      exact ⟨q', hp, inclPoint_injective hpq⟩
    · rintro ⟨q', hq', rfl⟩
      exact ⟨_, hq', hpt q'⟩
  have hfam' : IsFibrewiseSubmanifold (n + 1) (inclPoint N ⁻¹' (arctanPoint n '' M)) := by
    rw [himage]
    exact hfam.image_openPartialHomeomorph G (subset_univ _) (fun _ _ ↦ rfl)
      (IsSmoothAlongFibres.of_contDiff (g := Ψ) hΨ |>.mono (subset_univ _)) hFs
  have hbd : ∀ j, ∃ R, ∀ p ∈ M, |p.1.1 j| ≤ R := fun j ↦
    (isBounded_iff_forall_norm_le.1 (Bornology.forall_isBounded_image_eval_iff.2 hM.bounded j)).imp
      fun R hR p hp ↦ hR _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hbdd : Bornology.IsBounded
      ((fun p : Point (n + 1) l ↦ p.1.1) '' (arctanPoint n '' M)) := by
    rw [← Bornology.forall_isBounded_image_eval_iff]
    intro j
    obtain ⟨R, hR⟩ := hbd (Equiv.swap 0 (n + 1) j)
    refine isBounded_iff_forall_norm_le.2 ⟨max R (Real.pi / 2), ?_⟩
    rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    rcases eq_or_ne j (n + 1) with rfl | hj
    · exact (abs_arctanPoint_lt p).le.trans (le_max_right _ _)
    · refine le_trans ?_ (le_max_left _ _)
      have : Equiv.swap 0 (n + 1) j ≠ 0 := fun e ↦ hj (by
        simpa using congrArg (Equiv.swap 0 (n + 1)) e)
      simpa [arctanPoint, arctanPlace, this] using hR p hp
  obtain ⟨R, hR⟩ := hbd 0
  have hclosed : ∀ p ∈ closure (arctanPoint n '' M), timeParam p ∈ I.box →
      p ∈ arctanPoint n '' M := fun p hp hb ↦ by
    have hband : |p.1.1 (n + 1)| ≤ Real.arctan R := by
      refine (isClosed_le (f := fun p : Point (n + 1) l ↦ |p.1.1 (n + 1)|) (by fun_prop)
        continuous_const).closure_subset (closure_mono ?_ hp)
      rintro _ ⟨q, hq, rfl⟩
      show |(arctanPoint n q).1.1 (n + 1)| ≤ _
      obtain ⟨hl, hr⟩ := abs_le.1 (hR q hq)
      rw [arctanPoint, arctanPlace_last]
      exact abs_le.2 ⟨Real.arctan_neg R ▸ Real.arctan_mono hl, Real.arctan_mono hr⟩
    have hlt : |p.1.1 (n + 1)| < Real.pi / 2 := hband.trans_lt (Real.arctan_lt_pi_div_two R)
    refine mem_image_arctanPoint.2 ⟨hlt, hM.isClosed _ ?_ hb⟩
    refine closure_mono ?_ ((continuousAt_tanPoint hlt).continuousWithinAt.mem_closure_image hp)
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rwa [tanPoint_arctanPoint]
  exact
    { mem_box := by
        rintro _ ⟨p, hp, rfl⟩
        exact hM.mem_box p hp
      exists_chart := ⟨N, hN', hfam'⟩
      isClosed := hclosed
      proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb
      bounded := hbdd
      submersive := by
        rintro _ ⟨p, hp, rfl⟩ i j hij w
        obtain ⟨v, hv, hvw⟩ := hM.submersive _ hp i j hij w
        refine ⟨arctanRate n (p.1.1 0) v, ?_, hvw⟩
        obtain ⟨q, rfl⟩ := exists_inclPoint (hN p hp)
        rw [verticalTangent_inclPoint hN] at hv
        rw [hpt, verticalTangent_inclPoint hN']
        obtain ⟨v', hv', rfl⟩ := hv
        refine ⟨fibreDeriv (fun q ↦ Ψ q.1) q v', ?_, ?_⟩
        · refine (Submodule.span_le (p := (Submodule.span ℝ _).comap
            (fibreDeriv (fun q ↦ Ψ q.1) q).toLinearMap)).2 (fun x hx ↦ ?_) hv'
          refine Submodule.subset_span (tangentConeAt_mono ?_
            (((hΨ.differentiable (by simp)).differentiableAt.hasFDerivAt
              (x := q.1)).hasFDerivWithinAt.mapsTo_tangent_cone hx))
          rintro _ ⟨e, he, rfl⟩
          exact ⟨_, he, hpt (e, q.2)⟩
        · rw [inclPoint_eq]
          exact hdΨ q v' }

/-- The tangent spaces of an image are the images of the tangent spaces. -/
theorem verticalTangent_image_arctanPoint {I : IntervalGrid k l} {M : Set (Point (n + 1) l)}
    (hM : IsBordismFamily I M) {p : Point (n + 1) l} (hp : p ∈ M) :
    verticalTangent (arctanPoint n '' M) (arctanPoint n p) =
      (verticalTangent M p).map (arctanRate n (p.1.1 0)) := by
  have hpre : arctanPoint n ⁻¹' (arctanPoint n '' M) = M :=
    preimage_image_eq M fun _ _ h ↦ by simpa [tanPoint_arctanPoint] using congrArg tanPoint h
  have h := verticalTangent_arctanPoint (isBordismFamily_image_arctanPoint hM)
    (mem_image_of_mem _ hp : p ∈ arctanPoint n ⁻¹' (arctanPoint n '' M))
  rw [hpre] at h
  rw [h, Submodule.map_comap_eq_of_surjective]
  exact fun e ↦ ⟨_, arctanRate_tanRate n _ e⟩

/-- A family of bordisms pushed forward. -/
def pushFamily (σ : BordismFamily (n + 1) m k l) : BordismFamily (n + 1) m k l where
  intervals := σ.intervals
  part β := arctanPoint n '' σ.part β
  isBordismFamily β := isBordismFamily_image_arctanPoint (σ.isBordismFamily β)
  disjoint _ _ hne := disjoint_image_of_injective
    (fun _ _ h ↦ by simpa [tanPoint_arctanPoint] using congrArg tanPoint h) (σ.disjoint hne)

/-- Its points are the images. -/
theorem total_pushFamily (σ : BordismFamily (n + 1) m k l) :
    (pushFamily σ).total = arctanPoint n '' σ.total :=
  (image_iUnion ..).symm

/-- The derivative of the change is continuous in the rate and the vector. -/
theorem continuous_arctanRate :
    Continuous fun q : ℝ × Bordism.Ambient (n + 1) ↦ arctanRate n q.1 q.2 := by
  simp only [arctanRate, LinearMap.comp_apply, Fold.positionLinear_apply,
    ContinuousLinearMap.coe_coe]
  refine (swapSpace n).continuous.comp (Continuous.prodMk
    ((continuous_fst.comp continuous_snd).update 0 ?_) (continuous_snd.comp continuous_snd))
  exact ((continuous_const.add (continuous_fst.pow 2)).inv₀ fun x ↦
    (by positivity : (1 : ℝ) + x.1 ^ 2 ≠ 0)).mul
      ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))

variable {L : Type} [TopologicalSpace L] {a : SimplexCategory}

/-- **Every labelled family is the pullback of one in the band.** -/
theorem exists_arctanStructured_eq
    (σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a) :
    ∃ (τ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)
      (h : IsInBand τ.family), arctanStructured τ h = σ := by
  have hσ := σ.family.isBordismFamily_total
  have hmem : ∀ p ∈ (pushFamily σ.family).total, |p.1.1 (n + 1)| < Real.pi / 2 ∧
      tanPoint p ∈ σ.family.total := fun p hp ↦
    mem_image_arctanPoint.1 ((total_pushFamily σ.family) ▸ hp)
  let ψ : TangentField (labelType (n + 1) L) (pushFamily σ.family).total :=
    { value := fun p ↦ (labelType (n + 1) L).map (arctanRate n ((tanPoint p.1).1.1 0))
        (Opens.value σ ⟨tanPoint p.1, (hmem p.1 p.2).2⟩)
      continuous_value := by
        have hc : Continuous fun p : (pushFamily σ.family).total ↦ tanPoint p.1 :=
          continuous_iff_continuousAt.2 fun p ↦
            (continuousAt_tanPoint (hmem p.1 p.2).1).comp continuous_subtype_val.continuousAt
        have hy : Continuous fun p : (pushFamily σ.family).total ↦ (tanPoint p.1).1.1 0 :=
          (continuous_apply 0).comp (continuous_fst.comp (continuous_fst.comp hc))
        have hL : Continuous fun q : (pushFamily σ.family).total × Bordism.Ambient (n + 1) ↦
            arctanRate n ((tanPoint q.1.1).1.1 0) q.2 :=
          continuous_arctanRate.comp (f := fun q : (pushFamily σ.family).total ×
              Bordism.Ambient (n + 1) ↦ ((tanPoint q.1.1).1.1 0, q.2))
            ((hy.comp continuous_fst).prodMk continuous_snd)
        exact (labelType (n + 1) L).continuous_map hL
          ((σ.str : TangentField (labelType (n + 1) L) σ.family.total).continuous_value.comp
            (hc.subtype_mk _))
      isAdmissible := fun p ↦ by
        obtain ⟨hband, hp⟩ := hmem p.1 p.2
        have e : verticalTangent (pushFamily σ.family).total p.1 =
            (verticalTangent σ.family.total (tanPoint p.1)).map
              (arctanRate n ((tanPoint p.1).1.1 0)) := by
          rw [← verticalTangent_image_arctanPoint hσ hp, arctanPoint_tanPoint hband]
          exact congrArg (verticalTangent · p.1) (total_pushFamily σ.family)
        rw [e]
        exact (labelType (n + 1) L).isAdmissible_map
          ((σ.str : TangentField (labelType (n + 1) L) σ.family.total).isAdmissible ⟨_, hp⟩)
            (Function.LeftInverse.injective (tanRate_arctanRate n _)).injOn }
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
    (Bornology.forall_isBounded_image_eval_iff.2 hσ.bounded 0)
  have hband : IsInBand (pushFamily σ.family) := by
    refine ⟨Real.arctan R, Real.arctan_lt_pi_div_two R, fun p hp ↦ ?_⟩
    obtain ⟨q, hq, rfl⟩ := (total_pushFamily σ.family) ▸ hp
    obtain ⟨hl, hr⟩ := abs_le.1 (hR _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ : ‖q.1.1 0‖ ≤ R)
    rw [arctanPoint, arctanPlace_last]
    exact abs_le.2 ⟨Real.arctan_neg R ▸ Real.arctan_mono hl, Real.arctan_mono hr⟩
  refine ⟨⟨pushFamily σ.family, ψ⟩, hband, StructuredFamily.eq_of_value_eq
    (BordismFamily.ext rfl (funext fun β ↦ preimage_image_eq (f := arctanPoint n) _
      fun _ _ h ↦ by simpa [tanPoint_arctanPoint] using congrArg tanPoint h)) fun p hp hp' ↦ ?_⟩
  have hv : ∀ (q : Point (n + 1) a.len) (hq : q ∈ σ.family.total), q = p → (labelType (n + 1) L).map
      (tanRate n (p.1.1 0)) ((labelType (n + 1) L).map (arctanRate n (q.1.1 0))
        (Opens.value σ ⟨q, hq⟩)) = Opens.value σ ⟨p, hp'⟩ := by
    rintro q hq rfl
    exact Prod.ext (funext fun _ ↦ tanRate_arctanRate n _ _) rfl
  exact hv _ _ (tanPoint_arctanPoint p)

/-- **Families in the band with one pullback are equal.** -/
theorem arctanStructured_injective
    {σ τ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}
    {hσ : IsInBand σ.family} {hτ : IsInBand τ.family}
    (h : arctanStructured σ hσ = arctanStructured τ hτ) : σ = τ := by
  have hfam : arctanFamily σ.family hσ = arctanFamily τ.family hτ :=
    congrArg StructuredFamily.family h
  have hlt : ∀ {ρ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a},
      IsInBand ρ.family → ∀ p ∈ ρ.family.total, arctanPoint n (tanPoint p) = p :=
    fun ⟨R, hR, hb⟩ p hp ↦ arctanPoint_tanPoint ((hb p hp).trans_lt hR)
  have hpart : ∀ β, σ.family.part β = τ.family.part β := fun β ↦ by
    have hβ : arctanPoint n ⁻¹' σ.family.part β = arctanPoint n ⁻¹' τ.family.part β :=
      congrFun (congrArg BordismFamily.part hfam) β
    ext p
    constructor <;> intro hp
    · have e := hlt hσ p (mem_iUnion.2 ⟨β, hp⟩)
      rw [← e]
      exact (Set.ext_iff.1 hβ (tanPoint p)).1 (by rw [mem_preimage, e]; exact hp)
    · have e := hlt hτ p (mem_iUnion.2 ⟨β, hp⟩)
      rw [← e]
      exact (Set.ext_iff.1 hβ (tanPoint p)).2 (by rw [mem_preimage, e]; exact hp)
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext
    (congrArg BordismFamily.intervals hfam :) (funext hpart)) fun p hp hp' ↦ ?_
  have hq : tanPoint p ∈ (arctanFamily σ.family hσ).total := by
    rw [total_arctanFamily, mem_preimage, hlt hσ p hp]
    exact hp
  have hv : ∀ (x y : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)
      (hx : tanPoint p ∈ x.family.total) (hy : tanPoint p ∈ y.family.total),
      x = y → Opens.value x ⟨_, hx⟩ = Opens.value y ⟨_, hy⟩ := by
    rintro x _ hx hy rfl
    rfl
  have hq' : tanPoint p ∈ (arctanFamily τ.family hτ).total :=
    Set.ext_iff.1 (congrArg BordismFamily.total hfam) _ |>.1 hq
  have e := hv (arctanStructured σ hσ) (arctanStructured τ hτ) hq hq' h
  have e₁ := congrArg Prod.fst e
  have key : ∀ (ρ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)
      (q : Point (n + 1) a.len) (hq : q ∈ ρ.family.total) (hp : p ∈ ρ.family.total), q = p →
      Opens.value ρ ⟨q, hq⟩ = Opens.value ρ ⟨p, hp⟩ := by
    rintro ρ q _ _ rfl
    rfl
  show Opens.value σ ⟨p, hp⟩ = Opens.value τ ⟨p, hp'⟩
  rw [← key σ _ (by rw [hlt hσ p hp]; exact hp) hp (hlt hσ p hp),
    ← key τ _ (by rw [hlt hσ p hp]; exact hp') hp' (hlt hσ p hp)]
  refine Prod.ext (funext fun i ↦ ?_) (congrArg Prod.snd e :)
  exact Function.LeftInverse.injective (arctanRate_tanRate n _) (congrFun e₁ i)

end CobordismProgram.Collar

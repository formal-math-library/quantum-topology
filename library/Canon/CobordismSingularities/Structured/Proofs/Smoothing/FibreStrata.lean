import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreCharts
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FoldedSubmanifold
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveImage
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveValue
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The doubles of the fibres form banded families

The fibres of a datum are trivial families with collars of a common width near every label, so the
doubles of their strata, pulled back along a continuous map to the labels, are banded in every
`ℝ^M` that contains them, and over a compact set of labels such an `ℝ^M` exists.

## Main definitions

* `CobordismSingularities.StrataSmoothing.IsBandAt`: a width of the bands of the doubles over a
  label.

## Main results

* `exists_isBanded_doubles`, `hasBandedDoubles`: the doubles along a continuous map are banded.
* `exists_nat_forall_doublePoints`: over compact sets of labels they lie in finitely many
  coordinates.
-/

open Set Filter Bundle Module HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- Within the width `c` of a band a point of a double over `x` lies over the deeper double, stays
in the double when its radial coordinate moves, and the vectors below it lift. -/
def IsBandAt (x : X.topBundle.Base) (c : ℝ) : Prop :=
  ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ e ∈ doublePoints X j x,
    |e (radialCoord k i)| < c →
      (stratumCoords k ((i : ℕ) + 1)).indicator e ∈ doublePoints X i.succ x ∧
      (∀ a, |a| < c → Function.update e (radialCoord k i) a ∈ doublePoints X j x) ∧
      ∀ v', (x, (foldSeq (k - (i.succ : ℕ)) ((stratumCoords k ((i : ℕ) + 1)).indicator e), v')) ∈
          X.toStructuredShape.linkVectors (Fin.last k) i.succ →
        ∃ v, (x, (foldSeq (k - (j : ℕ)) e, v)) ∈
            X.toStructuredShape.linkVectors (Fin.last k) j ∧
          (stratumCoords k ((i : ℕ) + 1)).indicator v = v'

variable {X} {j : Fin (k + 1)} {x : X.topBundle.Base}

/-- A sequence is in a double when its folding is a point of the stratum. -/
theorem mem_doublePoints_iff {e : ℕ → ℝ} :
    e ∈ doublePoints X j x ↔ (x, (foldSeq (k - (j : ℕ)) e, (0 : ℕ → ℝ))) ∈
      X.toStructuredShape.linkVectors (Fin.last k) j :=
  Iff.rfl

/-- The vectors of a stratum of a fibre lie in the coordinates of the stratum. -/
theorem eq_zero_of_notMem_stratumCoords {q : PointVector}
    (hq : (x, q) ∈ X.toStructuredShape.linkVectors (Fin.last k) j) {p : ℕ}
    (hp : p ∉ stratumCoords k (j : ℕ)) : q.1 p = 0 ∧ q.2 p = 0 := by
  obtain ⟨α, rfl⟩ := Extend.exists_frame (i := Fin.last k) (X.bundle (Fin.last k).succ) x
  have h := X.isLink (Fin.last k) α
  obtain ⟨z, hz, hzq⟩ :=
    (Extend.mem_linkVectors_iff_slice h (ExtSimplex.vertex 0) q).1 hq
  have h0 := h.2.1 j (0 : Fin 1) z hz p hp
  rw [hzq] at h0
  exact h0

/-- The doubles lie in the coordinates of their strata. -/
theorem doublePoints_eq_zero {e : ℕ → ℝ} (he : e ∈ doublePoints X j x) {p : ℕ}
    (hp : p ∉ stratumCoords k (j : ℕ)) : e p = 0 := by
  have h : foldSeq (k - (j : ℕ)) e p = 0 := (eq_zero_of_notMem_stratumCoords he hp).1
  have hpc : ¬ p < k - (j : ℕ) := fun hlt ↦ hp (Or.inl hlt)
  simpa [foldSeq, hpc] using h

/-- Projecting to a deeper stratum commutes with folding. -/
theorem foldSeq_indicator {i : Fin k} (hij : j ≤ i.castSucc) (e : ℕ → ℝ) :
    foldSeq (k - (i.succ : ℕ)) ((stratumCoords k ((i : ℕ) + 1)).indicator e) =
      (stratumCoords k ((i : ℕ) + 1)).indicator (foldSeq (k - (j : ℕ)) e) := by
  have hji : (j : ℕ) ≤ i := hij
  funext p
  by_cases hp : p ∈ stratumCoords k ((i : ℕ) + 1)
  · simp only [foldSeq, indicator_of_mem hp, Fin.val_succ]
    rcases hp with hp | ⟨hp, -⟩
    · rw [if_pos hp, if_pos (show p < k - (j : ℕ) by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  · simp [foldSeq, indicator_of_notMem hp]

/-- Folding after a move of one of the first coordinates. -/
theorem foldSeq_update {c p : ℕ} (hp : p < c) (e : ℕ → ℝ) (a : ℝ) :
    foldSeq c (Function.update e p a) = Function.update (foldSeq c e) p |a| := by
  funext q
  rcases eq_or_ne q p with rfl | hq
  · simp [foldSeq, hp]
  · simp [foldSeq, hq]

/-- Collars of width `ε` of a fibre give bands of that width. -/
theorem isBandAt_of_collared {ε : ℝ}
    (hcol : ∀ (α : OrthonormalFrameB (n - ((Fin.last k : ℕ) + 1))
        (X.bundle (Fin.last k).succ).Fiber), α.proj = x →
      ∀ (i' : Fin (Fin.last k : ℕ)) (j : Fin ((i' : ℕ) + 1)),
        (X.toStructuredShape.truncate (Fin.last k) (Fin.last k).isLt.le).IsCollared i' j
          (fun _ ↦ ε) (X.toStructuredShape.frameCylinder (Fin.last k) α i'.succ)
          (X.toStructuredShape.frameCylinder (Fin.last k) α
            (j.castLE (Nat.succ_le_succ i'.isLt.le)))
          (X.toStructuredShape.frameWalls (Fin.last k) α i' j)) :
    IsBandAt X x ε := by
  intro i j hij e he hr
  obtain ⟨α, hα⟩ := Extend.exists_frame (i := Fin.last k) (X.bundle (Fin.last k).succ) x
  let i' : Fin (Fin.last k : ℕ) := ⟨(i : ℕ), i.isLt⟩
  let j' : Fin ((i' : ℕ) + 1) := ⟨(j : ℕ), Nat.lt_succ_of_le hij⟩
  have hj' : j'.castLE (Nat.succ_le_succ i'.isLt.le) = j := Fin.ext rfl
  have hc : radialCoord k (i : ℕ) < k - (j : ℕ) := radialCoord_lt hij
  obtain ⟨hproj, hslide, hlift⟩ := linkVectors_band X.toStructuredShape X.isLink X.length_le
    (hcol α hα i' j') (e := foldSeq (k - (j : ℕ)) e) (by rw [hj', hα]; exact he)
    (show foldSeq (k - (j : ℕ)) e (radialCoord k (i : ℕ)) < ε by simpa [foldSeq, hc] using hr)
  rw [hα] at hproj hslide hlift
  rw [hj'] at hslide hlift
  refine ⟨?_, fun a ha ↦ ?_, fun v' hv' ↦ ?_⟩
  · rw [mem_doublePoints_iff, foldSeq_indicator hij]
    exact hproj
  · rw [mem_doublePoints_iff, foldSeq_update hc]
    exact hslide |a| (abs_nonneg a) ha
  · rw [foldSeq_indicator hij] at hv'
    exact hlift v' hv'

/-- **Bands are submersive.** In a band the projection carries the tangent space of a double onto
that of the deeper one. -/
theorem map_doubleTangent {c : ℝ} (hband : IsBandAt X x c) {M : ℕ} (hM : k ≤ M)
    (hsupp : ∀ j, ∀ e ∈ doublePoints X j x, ∃ e', e = extendZero M e') {i : Fin k}
    (hij : j ≤ i.castSucc) {e : Fin M → ℝ} (he : extendZero M e ∈ doublePoints X j x)
    (hr : |extendZero M e (radialCoord k i)| < c) :
    (doubleTangent X j x e).map
        ((standardCoords hM ∅ fun _ h ↦ h.elim).proj i.succ).toLinearMap =
      doubleTangent X i.succ x ((standardCoords hM ∅ fun _ h ↦ h.elim).proj i.succ e) := by
  classical
  set pr := (standardCoords hM ∅ fun _ h ↦ h.elim).proj i.succ
  have hpr : ∀ v, extendZero M (pr v) =
      (stratumCoords k ((i : ℕ) + 1)).indicator (extendZero M v) := fun v ↦
    extendZero_proj hM (T := ∅) (fun _ h ↦ h.elim) i.succ (v := v) fun _ h ↦ h.elim
  refine le_antisymm ?_ fun v' hv' ↦ ?_
  · rintro _ ⟨v, hv, rfl⟩
    refine apply_mem_tangent_of_mapsTo pr.hasFDerivAt ?_ hv
    filter_upwards [(((continuous_apply (radialCoord k i)).comp
      (continuous_extendZero M)).abs.continuousAt (x := e)).eventually_lt continuousAt_const hr]
      with y hy hyA
    show extendZero M (pr y) ∈ doublePoints X i.succ x
    rw [hpr]
    exact (hband i j hij _ hyA hy).1
  have hji : (j : ℕ) ≤ i := hij
  -- the reflections that fold `e`
  let σ : Fin M → ℝ := fun p ↦ if (p : ℕ) < k - (j : ℕ) ∧ e p < 0 then -1 else 1
  let L : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ) :=
    ContinuousLinearMap.pi fun p ↦ σ p • ContinuousLinearMap.proj (R := ℝ) p
  have hLapp : ∀ y p, L y p = σ p * y p := fun y p ↦ rfl
  have hLL : ∀ y, L (L y) = y := fun y ↦ funext fun p ↦ by
    rw [hLapp, hLapp, ← mul_assoc]
    simp only [σ]
    split_ifs <;> simp
  have hLpr : ∀ y, L (pr y) = pr (L y) := fun y ↦ funext fun p ↦ by
    show σ p * coordinateProjections M k ∅ i.succ y p = coordinateProjections M k ∅ i.succ (L y) p
    simp only [coordinateProjections_apply, hLapp]
    split_ifs <;> simp
  have hLe : extendZero M (L e) = foldSeq (k - (j : ℕ)) (extendZero M e) := funext fun p ↦ by
    by_cases hpM : p < M
    · simp only [foldSeq, extendZero, dif_pos hpM, hLapp, σ]
      by_cases hpc : p < k - (j : ℕ)
      · rcases lt_or_ge (e ⟨p, hpM⟩) 0 with h | h
        · simp [hpc, h, abs_of_neg h]
        · simp [hpc, h.not_gt, abs_of_nonneg h]
      · simp [hpc]
    · simp [foldSeq, extendZero, hpM]
  have hmapsj : ∀ y, extendZero M y ∈ doublePoints X j x →
      extendZero M (L y) ∈ doublePoints X j x := by
    intro y hy
    rw [mem_doublePoints_iff] at hy ⊢
    convert hy using 3
    funext p
    by_cases hpM : p < M
    · simp only [foldSeq, extendZero, dif_pos hpM, hLapp, σ]
      by_cases hpc : p < k - (j : ℕ)
      · simp only [hpc, true_and, if_true]
        split_ifs <;> simp
      · simp [hpc]
    · simp [foldSeq, extendZero, hpM]
  have hmapsi : ∀ y, extendZero M y ∈ doublePoints X i.succ x →
      extendZero M (L y) ∈ doublePoints X i.succ x := by
    intro y hy
    have hy' := hy
    rw [mem_doublePoints_iff] at hy ⊢
    convert hy using 3
    funext p
    by_cases hpM : p < M
    · simp only [foldSeq, extendZero, dif_pos hpM, hLapp, σ]
      by_cases hpc : p < k - (i.succ : ℕ)
      · simp only [hpc, if_true]
        split_ifs <;> simp
      · simp only [hpc, if_false]
        split_ifs with h
        · have h0 : extendZero M y p = 0 := by
            refine doublePoints_eq_zero hy' ?_
            simp only [Fin.val_succ] at hpc ⊢
            rintro (hp | ⟨hp, -⟩) <;> omega
          simp only [extendZero, dif_pos hpM] at h0
          simp [h0]
        · simp
    · simp [foldSeq, extendZero, hpM]
  have hLv' : L v' ∈ doubleTangent X i.succ x (L (pr e)) :=
    apply_mem_tangent_of_mapsTo L.hasFDerivAt (Eventually.of_forall hmapsi) hv'
  have hfold : extendZero M (L (pr e)) =
      foldSeq (k - (i.succ : ℕ)) ((stratumCoords k ((i : ℕ) + 1)).indicator (extendZero M e)) := by
    rw [hLpr, hpr, hLe, foldSeq_indicator hij]
  obtain ⟨hmem, -, hlift⟩ := hband i j hij _ he hr
  obtain ⟨v, hv, hvind⟩ := hlift (extendZero M (L v')) (by
    rw [← hfold]
    refine (mem_linkVectors_iff (hsupp i.succ)).2 ⟨_, _, rfl, ?_, fun p hp ↦ ?_, hLv'⟩
    · refine hmapsi _ ?_
      rw [hpr]
      exact hmem
    · rw [hfold]
      simp only [foldSeq]
      rw [if_pos (show p < k - (i.succ : ℕ) from hp)]
      exact abs_nonneg _)
  obtain ⟨f, w, hfw, -, -, hw⟩ := (mem_linkVectors_iff (hsupp j)).1 hv
  obtain ⟨hf, hwv⟩ := Prod.mk.inj hfw
  obtain rfl : f = L e := extendZero_injective M (hf.symm.trans hLe.symm)
  subst hwv
  have hLw : L w ∈ doubleTangent X j x e := by
    have := apply_mem_tangent_of_mapsTo L.hasFDerivAt
      (B := {e' | extendZero M e' ∈ doublePoints X j x}) (Eventually.of_forall hmapsj) hw
    rwa [hLL] at this
  refine ⟨L w, hLw, ?_⟩
  have hwv' : pr w = L v' := extendZero_injective M (by rw [hpr]; exact hvind)
  show pr (L w) = v'
  rw [← hLpr, hwv', hLL]

/-- Over a compact set of labels the doubles lie in finitely many coordinates. -/
theorem exists_nat_forall_doublePoints {L : Set X.topBundle.Base} (hL : IsCompact L) :
    ∃ M, k ≤ M ∧ ∀ x ∈ L, ∀ (j : Fin (k + 1)), ∀ e ∈ doublePoints X j x,
      ∃ e', e = extendZero M e' := by
  choose U r ε hU hmem hε htriv hcol using fun x ↦ (X.isLinkBundle (Fin.last k)).2.2.2 x
  obtain ⟨t, -, ht⟩ := hL.elim_nhds_subcover U fun x _ ↦ (hU x).mem_nhds (hmem x)
  refine ⟨max k (t.sup r), le_max_left _ _, fun x hx j e he ↦ ⟨_, eq_extendZero_restrict
    fun p hp ↦ ?_⟩⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  obtain ⟨h, g, -, -, hgh, ψ, -, hψ⟩ := htriv y j
  obtain ⟨hg, hhg⟩ := (hgh x hxy).2 _ he
  obtain ⟨a, b, -, hab⟩ := hψ x hxy _ hg
  rw [hhg] at hab
  have h0 := congrFun (congrArg Prod.fst hab) p
  have hr : r y ≤ t.sup r := Finset.le_sup hy
  have hpr : ¬ p < r y := by omega
  have hpc : ¬ p < k - (j : ℕ) := by omega
  simpa [extendZero, foldSeq, hpr, hpc] using h0

section Banded

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {D : Set P} {u : P → X.topBundle.Base} {M : ℕ}

/-- The doubles along a continuous map are compact over the compact sets of parameters. -/
theorem isCompact_inter_doubles (hD : IsOpen D) (hu : ContinuousOn u D)
    (hsupp : ∀ t ∈ D, ∀ j, ∀ e ∈ doublePoints X j (u t), ∃ e', e = extendZero M e')
    (j : Fin (k + 1)) {K : Set P} (hKD : K ⊆ D) (hK : IsCompact K) :
    IsCompact ({q : (Fin M → ℝ) × P | q.2 ∈ D ∧ extendZero M q.1 ∈ doublePoints X j (u q.2)} ∩
      Prod.snd ⁻¹' K) := by
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  set LV := X.toStructuredShape.linkVectors (Fin.last k) j
  have hreg := isRegularLink_last X j
  let A : Set ((Fin M → ℝ) × P) := {q | q.2 ∈ K ∧ (u q.2, (extendZero M q.1, (0 : ℕ → ℝ))) ∈ LV}
  -- the part in the orthant
  have hA : IsCompact A := by
    have hloc : ∀ t : P, t ∈ K → ∃ K' ∈ 𝓝 t, IsCompact (A ∩ Prod.snd ⁻¹' K') := by
      intro t ht
      obtain ⟨U, r, -, hU, hxU, -, htriv, -⟩ := (X.isLinkBundle (Fin.last k)).2.2.2 (u t)
      obtain ⟨h, g, -, -, hgh, ψ, hψs, hψ⟩ := htriv j
      obtain ⟨K', hK', hK'sub, hK'c⟩ := local_compact_nhds
        (inter_mem (hD.mem_nhds (hKD ht))
          ((hu.continuousAt (hD.mem_nhds (hKD ht))).preimage_mem_nhds (hU.mem_nhds hxU)))
      let C₀ : Set (Fin r → ℝ) := {a | (u t, (extendZero r a, (0 : ℕ → ℝ))) ∈ LV}
      have hrange : ∀ q, (u t, q) ∈ LV → ∃ a b : Fin r → ℝ,
          q = (extendZero r a, extendZero r b) := fun q hq ↦ by
        obtain ⟨a, b, hab, -⟩ := hψ (u t) hxU q hq
        exact ⟨a, b, hab⟩
      have hC₀ : IsCompact C₀ := by
        convert (hreg.isCompact_points (u t)).image (firstCoords r).continuous using 1
        ext a
        constructor
        · exact fun ha ↦ ⟨_, ⟨(extendZero r a, 0), ha, rfl⟩, firstCoords_extendZero a⟩
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          obtain ⟨a, b, rfl⟩ := hrange q hq
          show (u t, (extendZero r (firstCoords r (extendZero r a)), (0 : ℕ → ℝ))) ∈ LV
          rw [firstCoords_extendZero]
          exact hreg.zero_mem hq
      let G : P × (Fin r → ℝ) → (Fin M → ℝ) × P := fun q ↦ (padTo r M (ψ (u q.1) q.2), q.1)
      have hψc : ContinuousOn (fun q : P × (Fin r → ℝ) ↦ ψ (u q.1) q.2) (K' ×ˢ univ) :=
        (isSmoothAlongFibres_of_isSmoothFamily hψs).continuousOn.comp
          (f := fun q : P × (Fin r → ℝ) ↦ (q.2, u q.1))
          (continuousOn_snd.prodMk ((hu.mono fun s hs ↦ (hK'sub hs).1).comp continuousOn_fst
            fun q hq ↦ hq.1)) fun q hq ↦ ⟨mem_univ _, (hK'sub hq.1).2⟩
      have hG : ContinuousOn G ((K ∩ K') ×ˢ C₀) :=
        ((padTo r M).continuous.comp_continuousOn
          (hψc.mono fun q hq ↦ ⟨hq.1.2, mem_univ _⟩)).prodMk continuousOn_fst
      refine ⟨K', hK', ?_⟩
      convert ((hK.inter hK'c).prod hC₀).image_of_continuousOn hG using 1
      refine Set.ext fun ⟨e, s⟩ ↦ ⟨fun ⟨⟨hs, he⟩, hs'⟩ ↦ ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := (hgh (u s) (hK'sub hs').2).2 _ he
        obtain ⟨a, b, hab, hhab⟩ := hψ (u s) (hK'sub hs').2 _ h1
        rw [h2] at hhab
        rw [hab] at h1
        refine ⟨(s, a), ⟨⟨hs, hs'⟩, hreg.zero_mem h1⟩,
          Prod.ext (extendZero_injective M ?_) rfl⟩
        show extendZero M (padTo r M (ψ (u s) a)) = extendZero M e
        have h3 : extendZero M e = extendZero r (ψ (u s) a) := congrArg Prod.fst hhab
        rw [extendZero_padTo fun p hp ↦ (congrFun h3 p).symm.trans (dif_neg hp.not_gt)]
        exact h3.symm
      · rintro ⟨⟨s', a⟩, ⟨⟨hs, hs'⟩, ha⟩, hGe⟩
        obtain ⟨he, rfl : s' = s⟩ := Prod.mk.inj hGe
        subst he
        obtain ⟨h1, -⟩ := (hgh (u s') (hK'sub hs').2).1 _ ha
        obtain ⟨a', b, hab, hhab⟩ := hψ (u s') (hK'sub hs').2 _ ha
        obtain rfl : a = a' := extendZero_injective r (congrArg Prod.fst hab)
        obtain rfl : b = 0 := extendZero_injective r
          ((congrArg Prod.snd hab).symm.trans (extendZero_zero_vector r).symm)
        rw [hhab, map_zero, extendZero_zero_vector] at h1
        refine ⟨⟨hs, ?_⟩, hs'⟩
        show (u s', (extendZero M (padTo r M (ψ (u s') a)), (0 : ℕ → ℝ))) ∈ LV
        rwa [extendZero_padTo fun p hp ↦
          (eq_zero_of_mem_linkVectors (hsupp s' (hKD hs) j) h1 hp).1]
    choose K' hK' hK'c using hloc
    obtain ⟨τ, hτ⟩ := hK.elim_nhds_subcover' K' hK'
    convert τ.finite_toSet.isCompact_biUnion fun t _ ↦ hK'c t t.2 using 1
    refine Set.ext fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
    · obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.1 (hτ hq.1)
      exact mem_iUnion₂.2 ⟨t, ht, hq, hqt⟩
    · obtain ⟨-, -, hq, -⟩ := mem_iUnion₂.1 hq
      exact hq
  -- folding is proper
  let F : (Fin M → ℝ) × P → (Fin M → ℝ) × P := fun q ↦
    (fun p ↦ if (p : ℕ) < k - (j : ℕ) then |q.1 p| else q.1 p, q.2)
  have hF : Continuous F := by
    refine (continuous_pi fun p ↦ ?_).prodMk continuous_snd
    split_ifs <;> fun_prop
  have hfold : ∀ q : (Fin M → ℝ) × P,
      extendZero M (F q).1 = foldSeq (k - (j : ℕ)) (extendZero M q.1) := fun q ↦ funext fun p ↦ by
    by_cases hp : p < M
    · simp [F, foldSeq, extendZero, hp]
    · simp [foldSeq, extendZero, hp]
  have hnorm : ∀ q, ‖F q‖ = ‖q‖ := fun q ↦ by
    rw [Prod.norm_def, Prod.norm_def]
    congr 1
    simp only [F, Pi.norm_def]
    congr 1
    refine Finset.sup_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  have hS : {q : (Fin M → ℝ) × P | q.2 ∈ D ∧ extendZero M q.1 ∈ doublePoints X j (u q.2)} ∩
      Prod.snd ⁻¹' K = F ⁻¹' A := Set.ext fun q ↦
    ⟨fun h ↦ ⟨h.2, by rw [hfold]; exact h.1.2⟩, fun h ↦ ⟨⟨hKD h.1, by
      have h2 : (u q.2, (extendZero M (F q).1, (0 : ℕ → ℝ))) ∈ LV := h.2
      rw [hfold] at h2
      exact h2⟩, h.1⟩⟩
  rw [hS]
  obtain ⟨R, hR⟩ := hA.isBounded.exists_norm_le
  exact Metric.isCompact_of_isClosed_isBounded (hA.isClosed.preimage hF)
    ((Metric.isBounded_closedBall (x := (0 : (Fin M → ℝ) × P)) (r := R)).subset fun q hq ↦ by
      rw [mem_closedBall_zero_iff, ← hnorm]
      exact hR _ hq)

/-- **The doubles along a continuous map are banded**, wherever they lie in `ℝ^M`. -/
theorem exists_isBanded_doubles (hD : IsOpen D) (hu : ContinuousOn u D) (hM : k ≤ M)
    (hsupp : ∀ t ∈ D, ∀ j, ∀ e ∈ doublePoints X j (u t), ∃ e', e = extendZero M e') :
    ∃ ε, (standardCoords hM ∅ fun _ h ↦ h.elim).IsBanded (fun j : Fin (k + 1) ↦ k - (j : ℕ))
      (fun j ↦ {q : (Fin M → ℝ) × P | q.2 ∈ D ∧ extendZero M q.1 ∈ doublePoints X j (u q.2)})
      D ε := by
  classical
  choose U r ε₀ hU hmem hε₀ htriv hcol using fun x ↦ (X.isLinkBundle (Fin.last k)).2.2.2 x
  let Good : D → Set ℝ := fun t ↦ {c | 0 < c ∧ IsBandAt X (u t) c}
  obtain ⟨w, hw⟩ := exists_continuous_forall_mem_convex_of_local_const (t := Good)
    (fun t ↦ by
      refine OrdConnected.convex (ordConnected_iff.2 fun a ha b hb _ c hc ↦ ?_)
      refine ⟨ha.1.trans_le hc.1, fun i j hij e he hr ↦ ?_⟩
      obtain ⟨h1, h2, h3⟩ := hb.2 i j hij e he (hr.trans_le hc.2)
      exact ⟨h1, fun a' ha' ↦ h2 a' (ha'.trans_le hc.2), h3⟩)
    fun t ↦ ⟨ε₀ (u t), by
      filter_upwards [(continuousOn_iff_continuous_domRestrict.1 hu).continuousAt.preimage_mem_nhds
        ((hU (u t)).mem_nhds (hmem (u t)))] with s hs
      exact ⟨hε₀ _, isBandAt_of_collared fun α hα ↦ (hcol (u t) α (hα ▸ hs)).1⟩⟩
  let ε : P → ℝ := fun t ↦ if h : t ∈ D then w ⟨t, h⟩ else 1
  have hεD : ∀ t (h : t ∈ D), 0 < ε t ∧ IsBandAt X (u t) (ε t) := fun t h ↦ by
    simp only [ε, dif_pos h]
    exact hw ⟨t, h⟩
  have hεc : ContinuousOn ε D := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert w.continuous using 1
    exact funext fun t ↦ dif_pos t.2
  set B := standardCoords hM ∅ fun _ h ↦ h.elim
  have hrad : ∀ (i : Fin k) (v : Fin M → ℝ), extendZero M v (radialCoord k i) = B.radial i v :=
    fun i v ↦ (extendZero_radialCoord hM i v).trans (standardCoords_radial hM _ i v).symm
  set S : Fin (k + 1) → Set ((Fin M → ℝ) × P) := fun j ↦
    {q | q.2 ∈ D ∧ extendZero M q.1 ∈ doublePoints X j (u q.2)}
  have hproj : ∀ (j : Fin (k + 1)) (v : Fin M → ℝ),
      extendZero M (B.proj j v) = (stratumCoords k (j : ℕ)).indicator (extendZero M v) :=
    fun j v ↦ extendZero_proj hM _ j fun _ h ↦ h.elim
  have hband : ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ q ∈ S j,
      |B.radial i q.1| < ε q.2 → (B.proj i.succ q.1, q.2) ∈ S i.succ ∧
        ∀ a : ℝ, |a| < ε q.2 → (B.slide i a q.1, q.2) ∈ S j := by
    intro i j hij q hq hr
    rw [← hrad] at hr
    obtain ⟨h1, h2, -⟩ := (hεD _ hq.1).2 i j hij _ hq.2 hr
    refine ⟨⟨hq.1, ?_⟩, fun a ha ↦ ⟨hq.1, ?_⟩⟩
    · show extendZero M (B.proj i.succ q.1) ∈ _
      rw [hproj]
      exact h1
    · show extendZero M (B.slide i a q.1) ∈ _
      rw [extendZero_slide]
      exact h2 a ha
  refine ⟨ε, ⟨fun j q hq ↦ hq.1, fun j ↦ ?_, fun j q hq ↦ ?_,
    fun i j hij q hq ↦ ⟨hq.1, ?_⟩, fun i j hij q hq hr ↦ (hband i j hij q hq hr).1,
    fun i j hij q hq hr ↦ (hband i j hij q hq hr).2, fun i j hij q hq hr ↦ ?_⟩,
    hD, hεc, fun t ht ↦ (hεD t ht).1, fun j K hKD hK ↦ isCompact_inter_doubles hD hu hsupp j hKD hK⟩
  · -- submanifold
    refine isFibrewiseSubmanifold_of_symmetric (c := k - (j : ℕ)) hD (fun q hq ↦ hq.1) hεc
      (fun t ht ↦ (hεD t ht).1) (fun p hp q hq ↦ ⟨hq.1, ?_⟩)
      (fun p hp q hq hr a ha ↦ ?_) fun q hq hpos ↦ ?_
    · show extendZero M (Function.update q.1 p (-(q.1 p))) ∈ _
      rw [extendZero_update p.isLt, show q.1 p = extendZero M q.1 p by simp [extendZero]]
      exact update_neg_mem_doublePoints X hp hq.2
    · obtain ⟨i, hij, hip⟩ := exists_radialCoord_eq (j := j) hp
      have hqp : extendZero M q.1 (radialCoord k i) = q.1 p := by
        rw [hip]
        exact dif_pos p.isLt
      obtain ⟨-, h2, -⟩ := (hεD _ hq.1).2 i j hij _ hq.2 (by rwa [hqp])
      refine ⟨hq.1, ?_⟩
      show extendZero M (Function.update q.1 p a) ∈ _
      rw [extendZero_update p.isLt, ← hip]
      exact h2 a ha
    · have hN : ∀ t ∈ D, ∀ v, (u t, v) ∈ X.toStructuredShape.linkVectors (Fin.last k) j →
          ∀ p, M ≤ p → v.1 p = 0 ∧ v.2 p = 0 := fun t ht v hv p hp ↦
        eq_zero_of_mem_linkVectors (hsupp t ht j) hv hp
      exact exists_chart_fibreDouble X.isLink X.length_le (hU (u q.2)) (hmem (u q.2))
        (hε₀ (u q.2)) (fun α hα ↦ (hcol (u q.2) α (hα ▸ hmem (u q.2))).1) (htriv (u q.2) j) hD
        hu hN (show k - (j : ℕ) ≤ M by omega) hq.1 (hmem (u q.2)) hq.2 hpos
  · refine extendZero_injective M ?_
    rw [hproj, Set.indicator_eq_self]
    exact fun p hp ↦ by_contra fun h ↦ hp (doublePoints_eq_zero hq.2 h)
  · show extendZero M (B.flip i q.1) ∈ _
    rw [extendZero_flip]
    exact update_neg_mem_doublePoints X (radialCoord_lt hij) hq.2
  · rw [← hrad] at hr
    have hslice : ∀ j (e : Fin M → ℝ), StrataCoords.tangent (S j) (e, q.2) =
        doubleTangent X j (u q.2) e := fun j e ↦ by
      show Submodule.span ℝ _ = Submodule.span ℝ _
      rw [show {e' | (e', q.2) ∈ S j} = {e' | extendZero M e' ∈ doublePoints X j (u q.2)} from
        Set.ext fun e' ↦ and_iff_right hq.1]
    rw [show q = (q.1, q.2) from rfl, hslice, hslice]
    exact map_doubleTangent (hεD _ hq.1).2 hM (hsupp _ hq.1) hij hq.2 hr

end Banded

/-- **The doubles of the fibres along a continuous family of labels are banded.** -/
theorem hasBandedDoubles {l : ℕ} {u : ExtSimplex l → X.topBundle.Base} (hu : Continuous u) :
    HasBandedDoubles X u := fun _ hM _ hD hsupp ↦
  exists_isBanded_doubles (u := fun s ↦ u ((ExtSimplex.chart l).symm s)) hD
    (hu.comp (ExtSimplex.chart l).symm.continuous).continuousOn hM hsupp

end CobordismSingularities.StrataSmoothing

import Canon.CobordismSingularities.Structured.Proofs.Excision.BundleFrames
import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.BandExtend
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.BandSources
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Doubles
import Canon.CobordismSingularities.Structured.Proofs.Extend.SmoothFamilies

/-!
# Symmetric extensions of the moved free coordinates

Over one label of the stratum of codimension `i + 1` the moved free coordinates at the points of
the band extend, in `ℝ^r` for large `r`, to maps smooth on open sets that are products in narrower
bands and commute with the reflections in the radial coordinates of the link.

## Main definitions

* `CobordismSingularities.Extend.IsStageRoom X i R p N`: the strata and retractions use the first
  `N` coordinates.
* `CobordismSingularities.Extend.labelPoints p i j β x a₀`: the points of a band over one label.
* `CobordismSingularities.Extend.movedArg r k i W y`: free part and rest of a point.

## Main results

* `CobordismSingularities.Extend.IsStage.exists_bandFamily`: the extensions.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l r : ℕ} {K : Fin n → ℕ}

section Defs

variable (X : SingularityShape n k) (i : Fin k)
  (R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x)
  (p : X.toStructured.Tuple m K l)

/-- The strata and the retractions at the labels of the stratum `i + 1` use the first `N`
coordinates alone. -/
structure IsStageRoom (N : ℕ) : Prop where
  le : k ≤ N
  zero : ∀ (j : Fin (k + 1)) (β : Fin m), ∀ z ∈ p.strata j β, ∀ c, N ≤ c →
    z.1.1.1 c = 0 ∧ z.1.2.1 c = 0
  width : ∀ (β : Fin m), ∀ zS ∈ p.strata i.succ β, (R zS.2.proj).N ≤ N

variable {X}

/-- The points of the band of width `a₀` over the label `x`. -/
def labelPoints (j : Fin ((i : ℕ) + 1)) (β : Fin m) (x : (X.toStructured.bundle i.succ).Base)
    (a₀ : ℝ) : Set (TotalInf n l) :=
  {y | ∃ q ∈ wallSource p i j β, (∃ zS ∈ p.strata i.succ β, zS.1 = q.1 ∧ zS.2.proj = x) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ a < a₀ ∧ y = (bandVector p i j β q a b).1}

/-- The free part of a point in `ℝ^r` with the rest. -/
def movedArg (r k i : ℕ) (W : ℝ) (u : Ambient r n l) : (Fin r → ℝ) × Ambient r n l :=
  (freeFin r k i u.1, restPoint k i W u)

end Defs

variable {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {N : ℕ}

/-- There is room in every large `ℝ^N`. -/
theorem exists_isStageRoom :
    ∃ N, IsStageRoom X i R p N := by
  have := discreteTopology_label (X := X) i
  choose r hr using fun j => exists_bound (p.2.1 j)
  have hfin : ((fun z : X.toStructured.Graph i.succ l => z.2.proj) ''
      ⋃ β, p.strata i.succ β).Finite := by
    rw [image_iUnion]
    exact finite_iUnion fun β => finite_labels (p.2.1 i.succ) β
  refine ⟨max k (max (Finset.univ.sup r) (hfin.toFinset.sup fun x => (R x).N)),
    le_max_left _ _, fun j β z hz c hc => hr j β z hz c ?_, fun β zS hS => ?_⟩
  · exact ((Finset.le_sup (Finset.mem_univ j)).trans
      ((le_max_left _ _).trans (le_max_right _ _))).trans hc
  · exact (Finset.le_sup (f := fun x => (R x).N) (hfin.mem_toFinset.2
      ⟨zS, mem_iUnion.2 ⟨β, hS⟩, rfl⟩)).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The unit vectors of the radial coordinates reflect as negating them does. -/
theorem linkBandCoords_reflect {i' : ℕ} (hi : i' < k) (hr : k ≤ r) (m' : Fin i') (e : Fin r → ℝ) :
    (linkBandCoords r hi).reflect
        (fun m => Pi.single (⟨radialCoord k m, by unfold radialCoord; omega⟩ : Fin r) (1 : ℝ))
        m' e =
      flipFst ⟨radialCoord k m', by unfold radialCoord; omega⟩ e := by
  have hlt : radialCoord k m' < r := by unfold radialCoord; omega
  rw [flipFst_eq_update]
  funext c
  show e c - ((2 * radialFunctional r k m' e) • Pi.single (⟨radialCoord k m', hlt⟩ : Fin r)
    (1 : ℝ) : Fin r → ℝ) c = _
  rw [radialFunctional_apply, extendZero, dif_pos hlt]
  rcases eq_or_ne c ⟨radialCoord k m', hlt⟩ with rfl | hc
  · simp only [Pi.smul_apply, Pi.single_eq_same, Function.update_self, smul_eq_mul]
    ring
  · simp [Function.update_of_ne hc, Pi.single_eq_of_ne hc]

section

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
  (hroom : IsStageRoom X i R p N) (hr : N ≤ r)
  {j : Fin ((i : ℕ) + 1)} {β : Fin m} {x : (X.toStructured.bundle i.succ).Base}
  {y : TotalInf n l}

include h hX hk hroom hr in
/-- A point over a label, in `ℝ^r`, with its source. -/
theorem IsStage.exists_labelPoint {a₀ : ℝ} (ha₀ : a₀ ≤ W)
    (hy : y ∈ labelPoints i p j β x a₀) :
    (∀ c, r ≤ c → y.1 c = 0) ∧
      (∀ m' : Fin (i : ℕ), j ≤ m'.castSucc →
        0 ≤ (linkBandCoords r i.isLt).radial m' (movedArg r k i W (restrictPoint r y)).1) ∧
      ∃ q ∈ wallSource p i j β, (∃ zS ∈ p.strata i.succ β, zS.1 = q.1 ∧ zS.2.proj = x) ∧
        stratumPoint k i y = q.1.1 ∧
        extendZero r (movedArg r k i W (restrictPoint r y)).1 =
          freePart k i (wallFun p i j β q).1 := by
  obtain ⟨q, hq, hlab, a, b, ha, ha', rfl⟩ := hy
  obtain ⟨z, hz, hzy⟩ := bandVector_mem h.flat (isRegularLink_toStructured hk hX i j) hq ha
    (lt_of_lt_of_le ha' ha₀) b
  have h0 : ∀ c, r ≤ c → (bandVector p i j β q a b).1.1 c = 0 := fun c hc => by
    rw [← hzy]
    exact (hroom.zero _ β z hz c (hr.trans hc)).1
  have he : extendZero r (movedArg r k i W (restrictPoint r (bandVector p i j β q a b).1)).1 =
      freePart k i (wallFun p i j β q).1 := by
    simp only [movedArg, restrictPoint]
    rw [extendZero_freeFin i.isLt.le, extendZero_restrictSeq h0, (freePart_bandVector q a b).1]
  refine ⟨h0, fun m' hm => ?_, q, hq, hlab, stratumPoint_bandVector hq a b, he⟩
  show 0 ≤ radialFunctional r k m' _
  rw [radialFunctional_apply, he, ← (freePart_bandVector q a b).1, freePart_radialCoord, ← hzy]
  obtain ⟨r', σ, -, hσ⟩ := p.2.1 (j.castLE (Nat.succ_le_succ i.isLt.le))
  refine Structured.Excision.nonneg_of_mem_graphPoints (hσ β).2.2 ⟨z, hz, rfl⟩ _ ?_
  have := m'.isLt
  have : (j : ℕ) ≤ m' := hm
  have := i.isLt
  show radialCoord k m' < k - (j : ℕ)
  unfold radialCoord
  omega

include h hX hk hroom hr in
/-- **The moved free coordinates extend symmetrically.** -/
theorem IsStage.exists_bandFamily (β : Fin m) (x : (X.toStructured.bundle i.succ).Base) :
    ∃ (O D : Fin ((i : ℕ) + 1) → Set ((Fin r → ℝ) × Ambient r n l))
      (g : Fin ((i : ℕ) + 1) → (Fin r → ℝ) × Ambient r n l → Fin r → ℝ),
      (∀ j, IsOpen (O j) ∧ ContDiffOn ℝ ∞ (g j) (O j) ∧ IsOpen (D j) ∧
        ContDiffOn ℝ ∞ (fun q => bandValue i R W τ A C G x j β q.1 (ambientPoint q.2)) (D j)) ∧
      (∀ (j : Fin ((i : ℕ) + 1)), ∀ y ∈ labelPoints i p j β x (W / 2),
        movedArg r k i W (restrictPoint r y) ∈ O j ∧ movedArg r k i W (restrictPoint r y) ∈ D j ∧
          g j (movedArg r k i W (restrictPoint r y)) =
            bandValue i R W τ A C G x j β (movedArg r k i W (restrictPoint r y)).1 y) ∧
      ∀ (m' : Fin (i : ℕ)) (hlt : radialCoord k m' < r) (j : Fin ((i : ℕ) + 1)),
        j ≤ m'.castSucc → ∀ q : (Fin r → ℝ) × Ambient r n l,
          ((flipFst ⟨radialCoord k m', hlt⟩ q.1, q.2) ∈ O j ↔ q ∈ O j) ∧
            (q ∈ O j → g j (flipFst ⟨radialCoord k m', hlt⟩ q.1, q.2) =
              flipFst ⟨radialCoord k m', hlt⟩ (g j q)) := by
  classical
  have hW := h.pos
  obtain ⟨hτ, hA, hC⟩ := h.contDiff
  have hkr : k ≤ r := hroom.le.trans hr
  obtain ⟨N', Oa, F, hF⟩ := h.approx β
  let B := linkBandCoords r i.isLt
  let D : Fin ((i : ℕ) + 1) → Set ((Fin r → ℝ) × Ambient r n l) := fun j =>
    bandDomain i R W x j Oa F
  let P : Fin ((i : ℕ) + 1) → (Fin r → ℝ) × Ambient r n l → Fin r → ℝ := fun j q =>
    bandValue i R W τ A C G x j β q.1 (ambientPoint q.2)
  let S : Fin ((i : ℕ) + 1) → Set ((Fin r → ℝ) × Ambient r n l) := fun j =>
    (fun y => movedArg r k i W (restrictPoint r y)) '' labelPoints i p j β x (W / 2)
  have hval : ∀ (j : Fin ((i : ℕ) + 1)), ∀ y ∈ labelPoints i p j β x (W / 2),
      P j (movedArg r k i W (restrictPoint r y)) =
        bandValue i R W τ A C G x j β (movedArg r k i W (restrictPoint r y)).1 y := fun j y hy => by
    show bandValue i R W τ A C G x j β _ (ambientPoint (restPoint k i W (restrictPoint r y))) = _
    rw [bandValue_restPoint hW,
      ambientPoint_restrictPoint (h.exists_labelPoint hX hk hroom hr (by linarith) hy).1]
  have hSD : ∀ j, S j ⊆ D j := by
    rintro j _ ⟨y, hy, rfl⟩
    obtain ⟨h0, -, q, hq, ⟨zS, hS, hzS, rfl⟩, hst, he⟩ :=
      h.exists_labelPoint hX hk hroom hr (by linarith) hy
    obtain ⟨u₀, -, x₀, -, hu₀, -, -, hx₀, hO, -⟩ := hF.source j q hq
    have hsq : squashPoint k i W (stratumPoint k i
        (ambientPoint (restPoint k i W (restrictPoint r y)))) = x₀.toInf := by
      rw [(squashPoint_restPoint hW _).1, ambientPoint_restrictPoint h0, hst, hx₀]
    have harg : approxArg i W N' (movedArg r k i W (restrictPoint r y)) =
        (u₀, x₀.toAmbient) := by
      refine Prod.ext ?_ ?_
      · show restrictSeq N' (extendZero r _) = u₀
        rw [he, ← hu₀, restrictSeq_extendZero]
      · show restrictPoint N' (squashPoint k i W (stratumPoint k i
          (ambientPoint (restPoint k i W (restrictPoint r y))))) = _
        rw [hsq]
        exact congrArg (fun v => (v, _)) (restrictSeq_extendZero N' x₀.1)
    refine ⟨harg.symm ▸ hO, ?_⟩
    rw [← hF.eq j _ _ (show approxArg i W N' (movedArg r k i W (restrictPoint r y)) ∈ Oa j from
      harg.symm ▸ hO)]
    have hG : G j β (extendZero r (movedArg r k i W (restrictPoint r y)).1)
        (squashPoint k i W (stratumPoint k i
          (ambientPoint (restPoint k i W (restrictPoint r y))))) =
          sourceApprox i W G p j β q := by
      rw [(squashPoint_restPoint hW _).1, ambientPoint_restrictPoint h0, hst, he]
      rfl
    exact hG.symm ▸ h.sourceApprox_mem hq hS hzS
  obtain ⟨O', P', hfam, hP'⟩ := B.exists_isBandFamily_correct (w := fun _ _ => (1 : ℝ))
    (a := W / 32) (b := W / 16) ⟨fun _ => contDiff_const, fun _ _ => one_pos, fun _ _ => rfl⟩
    (by linarith) (by linarith) (S := S) (T := fun _ _ => ∅) (P := P)
    (fun j => isOpen_bandDomain hW (hF.isOpen j) (hF.contDiffOn j))
    (fun j => contDiffOn_bandValue hW hτ hA hC (hF.contDiffOn j) (hF.eq j)) hSD
    (fun m' q hq hfix => keepCoords_bandValue hfix (by
      have h2 := hq.2
      rw [← hF.eq m'.succ _ _ hq.1] at h2
      exact h2))
    fun m' j hj q hq hb => by
      obtain ⟨y, hy, rfl⟩ := hq
      obtain ⟨h0, hpos, -⟩ := h.exists_labelPoint hX hk hroom hr (by linarith) hy
      have hy' := hy
      obtain ⟨q, hq, ⟨zS, hS, hzS, rfl⟩, a, b, ha, ha', rfl⟩ := hy
      have he : extendZero r (movedArg r k i W
          (restrictPoint r (bandVector p i j β q a b).1)).1 =
            freePart k i (wallFun p i j β q).1 := by
        simp only [movedArg, restrictPoint]
        rw [extendZero_freeFin i.isLt.le, extendZero_restrictSeq h0, (freePart_bandVector q a b).1]
      have hb' : |extendZero r (movedArg r k i W
          (restrictPoint r (bandVector p i j β q a b).1)).1 (radialCoord k m')| ≤ W / 16 := by
        rw [← radialFunctional_apply]
        exact (hb.trans_eq (mul_one _)).le
      have hlt : (wallFun p i j β q).1 (radialCoord k m') < W / 2 := by
        rw [← freePart_radialCoord m' (wallFun p i j β q).1, ← he]
        linarith [le_abs_self (extendZero r (movedArg r k i W
          (restrictPoint r (bandVector p i j β q a b).1)).1 (radialCoord k m'))]
      obtain ⟨eS, hqS, hfS, -, -⟩ := h.retract_sourceApprox_band hX hk hq hS hzS hj hlt
      have hyS : (bandVector p i m'.succ β (q.1, eS) a b).1 ∈
          labelPoints i p m'.succ β zS.2.proj (W / 2) :=
        ⟨_, hqS, ⟨zS, hS, hzS, rfl⟩, a, b, ha, ha', rfl⟩
      obtain ⟨hS0, -⟩ := h.exists_labelPoint hX hk hroom hr (by linarith) hyS
      have hrest : restPoint k i W (restrictPoint r (bandVector p i m'.succ β (q.1, eS) a b).1) =
          restPoint k i W (restrictPoint r (bandVector p i j β q a b).1) := by
        refine Prod.ext (funext fun c => ?_) rfl
        simp only [restPoint]
        by_cases hc : (c : ℕ) ∈ range (linkCoord k i)
        · simp [hc]
        have hcc : (bandVector p i m'.succ β (q.1, eS) a b).1.1 c =
            (bandVector p i j β q a b).1.1 c := by
          rcases eq_or_ne (c : ℕ) (radialCoord k i) with hci | hci
          · rw [hci, (bandVector_radial q a b).1, (bandVector_radial (q.1, eS) a b).1]
          · have hst : (c : ℕ) ∈ stratumCoords k ((i : ℕ) + 1) := by
              by_contra hn
              exact hc ((mem_range_linkCoord i.isLt).2 ⟨hn, hci⟩)
            rw [(bandVector_apply_of_mem hq a b hst hci).1,
              (bandVector_apply_of_mem hqS a b hst hci).1]
        simp only [hc, if_false, restrictPoint, restrictSeq, hcc]
      have hproj : (B.proj m' (movedArg r k i W (restrictPoint r
          (bandVector p i j β q a b).1)).1,
            (movedArg r k i W (restrictPoint r (bandVector p i j β q a b).1)).2) =
          movedArg r k i W (restrictPoint r (bandVector p i m'.succ β (q.1, eS) a b).1) := by
        refine Prod.ext (extendZero_injective r ?_) hrest.symm
        show extendZero r (keepCoords r (linkSlots k i m') _) = _
        simp only [movedArg, restrictPoint] at he ⊢
        rw [extendZero_keepCoords, he, extendZero_freeFin i.isLt.le, extendZero_restrictSeq hS0,
          (freePart_bandVector (q.1, eS) a b).1, hfS]
      refine ⟨hproj ▸ ⟨_, hyS, rfl⟩, ?_, fun v hv => absurd hv (notMem_empty v)⟩
      rw [hval j _ hy']
      refine (h.bandValue_band hX hk hq hS hzS (stratumPoint_bandVector hq a b) he hj hb').trans ?_
      show _ = B.replace m' _ (bandValue i R W τ A C G _ m'.succ β _
        (ambientPoint (restPoint k i W (restrictPoint r (bandVector p i j β q a b).1))))
      rw [bandValue_restPoint hW, ambientPoint_restrictPoint h0]
  obtain ⟨g, hg, hgeq, hgflip⟩ := BandCoords.exists_reflectionExtension
    (isRadialFrame_linkBandCoords i.isLt hkr) (show 0 < W / 32 by linarith) hfam
  refine ⟨_, D, g, fun j => ⟨hg.isOpen j, hg.contDiffOn j,
    isOpen_bandDomain hW (hF.isOpen j) (hF.contDiffOn j),
    contDiffOn_bandValue hW hτ hA hC (hF.contDiffOn j) (hF.eq j)⟩, fun j y hy => ?_, ?_⟩
  · obtain ⟨-, hpos, -⟩ := h.exists_labelPoint hX hk hroom hr (by linarith) hy
    obtain ⟨hfold, hgP⟩ := hgeq j (movedArg r k i W (restrictPoint r y)) hpos
    refine ⟨?_, hSD j ⟨y, hy, rfl⟩, ?_⟩
    · show (_, _) ∈ O' j
      rw [hfold]
      exact (hP' j).1 ⟨y, hy, rfl⟩
    · rw [hgP, ((hP' j).2 _ ⟨y, hy, rfl⟩).1]
      exact hval j y hy
  · intro m' hlt j hj q
    obtain ⟨h1, h2⟩ := hgflip m' j hj q
    simp only [linkBandCoords_reflect i.isLt hkr] at h1 h2
    refine ⟨?_, h2⟩
    show (_, _) ∈ O' j ↔ (_, _) ∈ O' j
    rw [h1]

end

end CobordismSingularities.Extend

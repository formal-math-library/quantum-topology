import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Moved
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.MoveMap
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.MoveOrthant

/-!
# The moved map at the points of a stratum

Over a witness of a stratum in a large `ℝ^r` the moved map of positions takes every point of the
orthant to its moved point, and its derivative takes every vertical vector to the moved vector.

## Main definitions

* `CobordismSingularities.Extend.IsMoveData`: the open sets and extensions that are used.

## Main results

* `CobordismSingularities.Extend.IsStage.exists_isMoveData`: there are such.
* `CobordismSingularities.Extend.IsMoveData.exists_band`: the points of the band.
* `CobordismSingularities.Extend.IsMoveData.moveVector_eq`: the vectors.
-/

open Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l r N : ℕ} {K : Fin n → ℕ}

/-- Open sets around the parts of the stratum `i + 1` with one label and, over each, the symmetric
extension of the moved free coordinates in `ℝ^r`. -/
structure IsMoveData (X : SingularityShape n k) (i : Fin k)
    (R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x)
    (W : ℝ) (τ A C : (Fin (l + 1) → ℝ) → ℝ)
    (G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ)
    (p : X.toStructured.Tuple m K l) (j : Fin ((i : ℕ) + 1)) (N r : ℕ)
    (U : Fin m × (X.toStructured.bundle i.succ).Base → Set (Ambient N n l))
    (O D : Fin m × (X.toStructured.bundle i.succ).Base → Set ((Fin r → ℝ) × Ambient r n l))
    (g : Fin m × (X.toStructured.bundle i.succ).Base →
      (Fin r → ℝ) × Ambient r n l → Fin r → ℝ) : Prop where
  room : IsStageRoom X i R p N
  le : N ≤ r
  block : blockCoord k i (3 * N + 3) ≤ r
  isOpen_nhds : ∀ v, IsOpen (U v)
  disjoint : Pairwise (Function.onFun Disjoint U)
  mem_nhds : ∀ β, ∀ z ∈ p.strata i.succ β, restrictPoint N z.1.1 ∈ U (β, z.2.proj)
  family : ∀ v, IsOpen (O v) ∧ ContDiffOn ℝ ∞ (g v) (O v) ∧ IsOpen (D v) ∧
    ContDiffOn ℝ ∞ (fun q => bandValue i R W τ A C G v.2 j v.1 q.1 (ambientPoint q.2)) (D v)
  label : ∀ v, ∀ y ∈ labelPoints i p j v.1 v.2 (W / 2),
    movedArg r k i W (restrictPoint r y) ∈ O v ∧ movedArg r k i W (restrictPoint r y) ∈ D v ∧
      g v (movedArg r k i W (restrictPoint r y)) =
        bandValue i R W τ A C G v.2 j v.1 (movedArg r k i W (restrictPoint r y)).1 y
  flip : ∀ v, ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → ∀ u : Ambient r n l,
    ((flipFst c (movedArg r k i W u).1, (movedArg r k i W u).2) ∈ O v ↔
        movedArg r k i W u ∈ O v) ∧
      (movedArg r k i W u ∈ O v →
        freeFin r k i (g v (flipFst c (movedArg r k i W u).1, (movedArg r k i W u).2)) =
          flipFst c (freeFin r k i (g v (movedArg r k i W u))))

variable {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)}

/-- **There are such open sets and extensions.** -/
theorem IsStage.exists_isMoveData (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x)
    (hk : k ≤ n) (hroom : IsStageRoom X i R p N) (hr : N ≤ r)
    (hblock : blockCoord k i (3 * N + 3) ≤ r) (j : Fin ((i : ℕ) + 1)) :
    ∃ U O D g, IsMoveData X i R W τ A C G p j N r U O D g := by
  obtain ⟨U, hU, hdisj, hmem⟩ :=
    exists_labelNhds (p := p) (i := i) N fun β z hz c hc => (hroom.zero _ β z hz c hc).1
  choose O D g hfam hlab hflip using fun v : Fin m × (X.toStructured.bundle i.succ).Base =>
    h.exists_bandFamily hX hk hroom hr v.1 v.2
  refine ⟨U, fun v => O v j, fun v => D v j, fun v => g v j, hroom, hr, hblock, hU, hdisj, hmem,
    fun v => hfam v j, fun v => hlab v j, fun v c hc u => ?_⟩
  rcases lt_or_ge (c : ℕ) (k - (i : ℕ)) with hci | hci
  · have hout : (c : ℕ) ∉ range (linkCoord k i) := fun h => by
      obtain ⟨h1, h2⟩ := (mem_range_linkCoord i.isLt).1 h
      unfold radialCoord at h2
      exact h1 (Or.inl (by omega))
    have hfix : ∀ e, flipFst c (freeFin r k i e) = freeFin r k i e := fun e => by
      rw [flipFst_eq_update, Function.update_eq_self_iff]
      simp [freeFin, keepCoords_apply, hout]
    simp only [movedArg, hfix]
    exact ⟨trivial, fun _ => trivial⟩
  · let m' : Fin (i : ℕ) := ⟨k - 1 - c, by omega⟩
    have hm' : radialCoord k m' = c := by
      show k - (k - 1 - c + 1) = c
      omega
    obtain ⟨h1, h2⟩ := hflip v m' (hm' ▸ c.isLt) j
      (show (j : ℕ) ≤ k - 1 - c by omega) (movedArg r k i W u)
    have hc' : (⟨radialCoord k m', hm' ▸ c.isLt⟩ : Fin r) = c := Fin.ext hm'
    rw [hc'] at h1 h2
    exact ⟨h1, fun hu => by rw [h2 hu, freeFin_flipFst]⟩

/-- The coordinates below `k - j` of a vector of the stratum `j` are not negative. -/
theorem nonneg_of_mem_fst {β : Fin m} {z : FamilyVector n l} {J : Fin (k + 1)}
    (hz : z ∈ Prod.fst '' p.strata J β) {c : ℕ} (hc : c < k - (J : ℕ)) : 0 ≤ z.1.1 c := by
  obtain ⟨z, hz, rfl⟩ := hz
  obtain ⟨r', σ, -, hσ⟩ := p.2.1 J
  exact Structured.Excision.nonneg_of_mem_graphPoints (hσ β).2.2 ⟨z, hz, rfl⟩ _ hc

variable {U : Fin m × (X.toStructured.bundle i.succ).Base → Set (Ambient N n l)}
  {O D : Fin m × (X.toStructured.bundle i.succ).Base → Set ((Fin r → ℝ) × Ambient r n l)}
  {g : Fin m × (X.toStructured.bundle i.succ).Base →
    (Fin r → ℝ) × Ambient r n l → Fin r → ℝ}
  (hd : IsMoveData X i R W τ A C G p j N r U O D g)
  (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
  {β : Fin m} {x : Total r n l} {v : (Fin r → ℝ) × (Fin n → ℝ)}
  (hmem : vecToInf r (x, v) ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)

include hd h hX hmem in
/-- **A point of the band goes to its moved point.** -/
theorem IsMoveData.exists_band (hlt : extendZero r x.1 (radialCoord k i) < W / 2) :
    ∃ q ∈ wallSource p i j β, ∃ zS ∈ p.strata i.succ β, zS.1 = q.1 ∧ ∃ a b : ℝ, 0 ≤ a ∧
      a < W / 2 ∧ vecToInf r (x, v) = bandVector p i j β q a b ∧
      x.toAmbient ∈ bandSet k i W U O (β, zS.2.proj) ∧
      movedArg r k i W x.toAmbient ∈ D (β, zS.2.proj) ∧
      bandMove k i W U O g x.toAmbient =
        restrictSeq r (movedPoint X i R W τ A C G zS.2.proj j β x.toInf) := by
  have hW := h.pos
  have hi := i.isLt
  obtain ⟨q, hq, ha, he⟩ := exists_eq_bandVector h.flat hmem (show _ < W by
    show extendZero r x.1 (radialCoord k i) < W
    linarith)
  obtain ⟨zS, hS, hzS, -⟩ := mem_wallSource_iff.1 hq
  refine ⟨q, hq, zS, hS, hzS, _, _, ha, hlt, he, ?_⟩
  have hy : (vecToInf r (x, v)).1 = x.toInf := rfl
  have hlabel : x.toInf ∈ labelPoints i p j β zS.2.proj (W / 2) :=
    ⟨q, hq, ⟨zS, hS, hzS, rfl⟩, _, _, ha, hlt, hy.symm.trans (congrArg Prod.fst he)⟩
  have hx : restrictPoint r x.toInf = x.toAmbient :=
    Prod.ext (restrictSeq_extendZero r x.1) rfl
  obtain ⟨hO, hD, hg⟩ := hd.label (β, zS.2.proj) _ hlabel
  rw [hx] at hO hD hg
  have hlab : labelArg N k i x.toAmbient = restrictPoint N zS.1.1 := by
    have hst : stratumPoint k i x.toInf = zS.1.1 := by
      rw [← hy, he, stratumPoint_bandVector hq, hzS]
    rw [← hst]
    refine Prod.ext (funext fun c => ?_) rfl
    show (stratumCoords k ((i : ℕ) + 1)).indicator
        (fun q => if q < k then |extendZero r x.1 q| else extendZero r x.1 q) (c : ℕ) =
      (stratumCoords k ((i : ℕ) + 1)).indicator (extendZero r x.1) (c : ℕ)
    refine congrFun (indicator_congr fun d hd' => ?_) (c : ℕ)
    split_ifs with hdk
    · refine abs_of_nonneg (nonneg_of_mem_fst hmem ?_)
      rcases hd' with h' | ⟨h', -⟩
      · have := j.isLt
        show d < k - (j : ℕ)
        omega
      · omega
    · rfl
  have hin : x.toAmbient ∈ bandSet k i W U O (β, zS.2.proj) := by
    refine ⟨?_, hlab ▸ hd.mem_nhds β zS hS, hO⟩
    show |extendZero r x.1 (radialCoord k i)| < W / 2
    rw [abs_of_nonneg (show 0 ≤ extendZero r x.1 (radialCoord k i) from ha)]
    exact hlt
  refine ⟨hin, hD, ?_⟩
  rw [bandMove_of_mem hd.disjoint hin, hg,
    restrictSeq_movedPoint (fun c hc => dif_neg (not_lt.2 hc))]
  have hres : restrictSeq r x.toInf.1 = x.1 := restrictSeq_extendZero r x.1
  rw [hres, show (movedArg r k i W x.toAmbient).1 = freeFin r k i x.1 from rfl]
  set e := freeFin r k i x.1 with hedef
  set B := bandValue i R W τ A C G zS.2.proj j β e x.toInf with hB
  have hfree : freeFin r k i B = B := by
    funext c
    rw [freeFin, keepCoords_apply]
    split_ifs with hc
    · rfl
    have hb : ∀ b, blockCoord k i b ≠ (c : ℕ) := fun b hb =>
      hc (hb ▸ (blockCoord_mem_coords (i := i) (Nat.le_of_lt_succ j.isLt) b).1)
    have he0 : extendZero r e c = 0 := by
      rw [hedef, extendZero_freeFin hi.le, freePart_eq_indicator hi.le, indicator_of_notMem hc]
    have harg : G j β (extendZero r e) (squashPoint k i W (stratumPoint k i x.toInf)) =
        sourceApprox i W G p j β q := by
      have h1 : extendZero r e = freePart k i (wallFun p i j β q).1 := by
        rw [hedef, extendZero_freeFin hi.le]
        show freePart k i (vecToInf r (x, v)).1.1 = _
        rw [he, (freePart_bandVector q _ _).1]
      rw [sourceApprox, h1, ← hy, he, stratumPoint_bandVector hq]
    have hR : retract X i R zS.2.proj j (G j β (extendZero r e)
        (squashPoint k i W (stratumPoint k i x.toInf))) c = 0 := by
      rw [harg]
      exact retract_eq_zero hX (h.sourceApprox_mem hq hS hzS) (Or.inl hc)
    simp only [hB, bandValue, restrictSeq, isotopy_of_forall_ne _ _ _ _ _ _ hb, he0, hR]
    ring
  rw [map_sub, hfree]
  show x.1 + bandProfile (W / 2) (extendZero r x.1 (radialCoord k i)) • (B - e) = x.1 - e + B
  by_cases hsmall : |extendZero r x.1 (radialCoord k i)| ≤ W / 8
  · rw [bandProfile_eq_one (show 0 < W / 2 by linarith) (by linarith)]
    simp only [one_smul]
    show x.1 + (B - e) = _
    abel
  · have hB0 : B = e := bandValue_eq_self (bandProfile_eq_zero (show 0 < W / 4 by linarith)
      (show W / 4 / 2 ≤ |extendZero r x.1 (radialCoord k i)| by linarith [not_le.1 hsmall])) e
    rw [hB0, sub_self, smul_zero, add_zero, sub_add_cancel]

include hd in
/-- A moved point vanishes beyond `ℝ^r`. -/
theorem IsMoveData.movedPoint_eq_zero {β : Fin m} {x₀ : (X.toStructured.bundle i.succ).Base}
    (hx₀ : (R x₀).N ≤ N) {y : TotalInf n l} (hy : ∀ c, N ≤ c → y.1 c = 0) {c : ℕ} (hc : r ≤ c) :
    movedPoint X i R W τ A C G x₀ j β y c = 0 := by
  have hN : N ≤ c := hd.le.trans hc
  have hq : ∀ c, N ≤ c → freePart k i y.1 c = 0 := fun c hc => by
    rw [freePart_eq_indicator i.isLt.le]
    exact indicator_apply_eq_zero.2 fun _ => hy c hc
  show y.1 c - freePart k i y.1 c + isotopy k i _ _ _ _ _ _ c = 0
  rw [hy c hN, hq c hN, isotopy_eq_zero (N := N) (fun q hqN => ⟨hq q hqN,
    dif_neg (not_lt.2 (hx₀.trans hqN))⟩) (hd.block.trans hc)]
  ring

include hd h in
/-- The moved point is smooth near a point where the extension is. -/
theorem IsMoveData.contDiffOn_movedPoint (β : Fin m)
    (x₀ : (X.toStructured.bundle i.succ).Base) :
    ContDiffOn ℝ ∞ (fun u => restrictSeq r
        (movedPoint X i R W τ A C G x₀ j β (ambientPoint u)))
      (movedArg r k i W ⁻¹' D (β, x₀)) := by
  have hW := h.pos
  have harg : ContDiff ℝ ∞ (movedArg (n := n) (l := l) r k i W) :=
    ((freeFin r k i).contDiff.comp contDiff_fst).prodMk (contDiff_restPoint hW)
  refine ((contDiff_fst.sub ((freeFin r k i).contDiff.comp contDiff_fst)).contDiffOn.add
    ((hd.family (β, x₀)).2.2.2.comp harg.contDiffOn fun u hu => hu)).congr fun u _ => ?_
  rw [restrictSeq_movedPoint fun c hc => dif_neg (not_lt.2 hc)]
  have hres : restrictSeq r (ambientPoint u).1 = u.1 := restrictSeq_extendZero r u.1
  simp only [hres, Function.comp_apply, movedArg]
  rw [bandValue_restPoint hW]

variable {σ : PBordSimplex r (n - (j : ℕ)) n K l}
  (hV : Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β =
    vecToInf r '' cornerBundle σ.M (k - (j : ℕ)))
  (hx : x ∈ σ.M) (hpos : ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ x.1 c)
  (hv : v ∈ verticalSpace σ.M x)

omit hmem
include hd h hX hk hV hx hpos hv in
/-- **The derivative of the moved map on a vertical vector is the moved vector.** -/
theorem IsMoveData.moveVector_eq :
    moveVector X i R W τ A C G p j β (vecToInf r (x, v)) =
      ((extendZero r (bandMove k i W U O g x.toAmbient), x.2),
        (extendZero r (fderiv ℝ (bandMove k i W U O g) x.toAmbient (v.1, v.2, 0)), v.2)) := by
  have hW := h.pos
  have hsm := contDiffOn_bandMove (k := k) (i := (i : ℕ)) hW hd.disjoint hd.isOpen_nhds
    (fun v => (hd.family v).1) (fun v => (hd.family v).2.1)
  have hmem : vecToInf r (x, v) ∈
      Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
    rw [hV]
    exact mem_image_of_mem _ (show (x, v) ∈ cornerBundle σ.M (k - (j : ℕ)) from ⟨⟨hx, hv⟩, hpos⟩)
  rcases lt_or_ge (W / 4) (extendZero r x.1 (radialCoord k i)) with hle | hlt
  · have hev : bandMove k i W U O g =ᶠ[𝓝 x.toAmbient] Prod.fst := by
      filter_upwards [(isOpen_lt continuous_const
        (contDiff_ambientPoint (r := r) (n := n) (l := l) _).continuous.abs).mem_nhds
          (show W / 4 < |extendZero r x.toAmbient.1 (radialCoord k i)| from
            hle.trans_le (le_abs_self _))] with z hz using bandMove_eq_self hW (le_of_lt hz)
    rw [moveVector_eq_self_of_le hW (show 3 * W / 16 ≤ extendZero r x.1 _ by linarith),
      hev.fderiv_eq, hev.self_of_nhds, fderiv_fst]
    rfl
  obtain ⟨q, hq, zS, hS, hzS, a, b, ha, ha', he, hin, hD, hval⟩ :=
    hd.exists_band h hX hmem (by linarith)
  let F₀ : Ambient r n l → Fin r → ℝ := fun u =>
    restrictSeq r (movedPoint X i R W τ A C G zS.2.proj j β (ambientPoint u))
  let V : Set (Ambient r n l) :=
    bandSet k i W U O (β, zS.2.proj) ∩ movedArg r k i W ⁻¹' D (β, zS.2.proj)
  have hVo : IsOpen V := (isOpen_bandSet hW (hd.isOpen_nhds _) (hd.family _).1).inter
    ((hd.family _).2.2.1.preimage (((freeFin r k i).continuous.comp continuous_fst).prodMk
      (contDiff_restPoint hW).continuous))
  have hF₀ : ContDiffOn ℝ ∞ F₀ V := (hd.contDiffOn_movedPoint h β _).mono inter_subset_right
  have hagree : fderiv ℝ (bandMove k i W U O g) x.toAmbient (v.1, v.2, 0) =
      fderiv ℝ F₀ x.toAmbient (v.1, v.2, 0) := by
    refine h.flat.fderiv_apply_eq_of_orthant hW hX hk hV hVo
      (hsm.mono fun u hu => Or.inr (mem_iUnion.2 ⟨_, hu.1⟩)) hF₀
      (fun y hy hyV hyp => ?_) hx hpos ⟨hin, hD⟩ hv
    have hy' : vecToInf r (y, 0) ∈
        Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
      rw [hV]
      exact mem_image_of_mem _
        (show (y, 0) ∈ cornerBundle σ.M (k - (j : ℕ)) from ⟨⟨hy, Submodule.zero_mem _⟩, hyp⟩)
    obtain ⟨q', -, zS', -, -, a', b', -, -, -, hin', -, hval'⟩ :=
      hd.exists_band h hX hy' ((le_abs_self _).trans_lt hyV.1.1)
    have hlab : ((β, zS'.2.proj) : Fin m × _) = (β, zS.2.proj) :=
      hd.disjoint.eq (Set.not_disjoint_iff.2 ⟨_, hin'.2.1, hyV.1.2.1⟩)
    simp only [hval', (Prod.mk.inj hlab).2, F₀, ambientPoint_toAmbient]
  have hst : zS.1 = stratumPart k i (vecToInf r (x, v)) := by
    rw [he, stratumPart_bandVector hq, hzS]
  rw [moveVector_of_label hS hst]
  obtain ⟨z, hz, hze⟩ := hmem
  have hline : ∀ t : ℝ, lineMap (vecToInf r (x, v)) t =
      ambientPoint (x.toAmbient + t • ((v.1, v.2, 0) : Ambient r n l)) := by
    intro t
    refine Prod.ext (funext fun c => ?_) (Prod.ext rfl ?_)
    · show extendZero r x.1 c + t * extendZero r v.1 c = extendZero r (x.1 + t • v.1) c
      unfold extendZero
      split_ifs <;> simp
    · show x.2.2 = (ExtSimplex.chart l).symm fun c => (x.2.2.1 + t • (0 : Fin (l + 1) → ℝ)) c.succ
      rw [smul_zero, add_zero]
      exact ((ExtSimplex.chart l).symm_apply_apply x.2.2).symm
  have hzero : ∀ t c, r ≤ c →
      movedPoint X i R W τ A C G zS.2.proj j β (lineMap (vecToInf r (x, v)) t) c = 0 := by
    intro t c hc
    refine hd.movedPoint_eq_zero (hd.room.width β zS hS) (fun d hd' => ?_) hc
    obtain ⟨h1, h2⟩ := hd.room.zero _ β z hz d hd'
    rw [hze] at h1 h2
    simp [lineMap, h1, h2]
  have hcurve : ∀ t c, movedPoint X i R W τ A C G zS.2.proj j β
      (lineMap (vecToInf r (x, v)) t) c =
        extendZero r (F₀ (x.toAmbient + t • ((v.1, v.2, 0) : Ambient r n l))) c := by
    intro t c
    by_cases hc : c < r
    · simp [F₀, extendZero, restrictSeq, hc, hline]
    · rw [hzero t c (not_lt.1 hc), extendZero, dif_neg hc]
  have hdiff : HasFDerivAt F₀ (fderiv ℝ F₀ x.toAmbient) x.toAmbient :=
    ((hF₀.differentiableOn (by simp)).differentiableAt (hVo.mem_nhds ⟨hin, hD⟩)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x.toAmbient + t • ((v.1, v.2, 0) : Ambient r n l))
      ((v.1, v.2, 0) : Ambient r n l) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((v.1, v.2, 0) : Ambient r n l)).const_add x.toAmbient
  have hd1 := hdiff.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hfst : (curveVector fun t => movedPoint X i R W τ A C G zS.2.proj j β
      (lineMap (vecToInf r (x, v)) t)).1 = extendZero r (bandMove k i W U O g x.toAmbient) :=
    funext fun c => by
      show movedPoint X i R W τ A C G zS.2.proj j β (lineMap (vecToInf r (x, v)) 0) c = _
      rw [hcurve 0 c, zero_smul, add_zero, hval]
      simp only [F₀, ambientPoint_toAmbient]
  have hsnd : (curveVector fun t => movedPoint X i R W τ A C G zS.2.proj j β
      (lineMap (vecToInf r (x, v)) t)).2 =
        extendZero r (fderiv ℝ (bandMove k i W U O g) x.toAmbient (v.1, v.2, 0)) :=
    funext fun c => by
      show deriv (fun t => movedPoint X i R W τ A C G zS.2.proj j β
        (lineMap (vecToInf r (x, v)) t) c) 0 = _
      simp only [fun t => hcurve t c, hagree]
      by_cases hc : c < r
      · simp only [extendZero, dif_pos hc]
        exact ((hasDerivAt_pi.1 hd1) ⟨c, hc⟩).deriv
      · simp [extendZero, hc]
  rw [hfst, hsnd]
  rfl

end CobordismSingularities.Extend

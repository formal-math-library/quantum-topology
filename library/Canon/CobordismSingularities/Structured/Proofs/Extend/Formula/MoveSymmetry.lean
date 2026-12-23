import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.MovePoint

/-!
# The moved map on a double

The moved map of positions commutes with the reflections in the radial coordinates, so on the
whole symmetric double it is what it is on the orthant: there it keeps the signs of these
coordinates and so commutes with folding.

## Main results

* `CobordismSingularities.Extend.IsMoveData.flip_bandMove`: the reflections.
* `CobordismSingularities.Extend.IsMoveData.signs`: the signs on a double.
* `CobordismSingularities.Extend.IsMoveData.foldPoint_bandMove`: folding.
* `CobordismSingularities.Extend.IsMoveData.fderiv_flipFst`: the derivatives.
-/

open Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l r N : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)}
  {U : Fin m × (X.toStructured.bundle i.succ).Base → Set (Ambient N n l)}
  {O D : Fin m × (X.toStructured.bundle i.succ).Base → Set ((Fin r → ℝ) × Ambient r n l)}
  {g : Fin m × (X.toStructured.bundle i.succ).Base →
    (Fin r → ℝ) × Ambient r n l → Fin r → ℝ}
  (hd : IsMoveData X i R W τ A C G p j N r U O D g)

include hd in
/-- **The moved map and its domain commute with the reflections.** -/
theorem IsMoveData.flip_bandMove {c : Fin r} (hc : (c : ℕ) < k - (j : ℕ)) (u : Ambient r n l) :
    (flipPoint c u ∈ moveDomain k i W U O ↔ u ∈ moveDomain k i W U O) ∧
      bandMove k i W U O g (flipPoint c u) = flipFst c (bandMove k i W U O g u) :=
  bandMove_flip i.isLt hd.disjoint (hc.trans_le (Nat.sub_le _ _))
    fun v => hd.flip v c hc u

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
  {β : Fin m} {σ : PBordSimplex r (n - (j : ℕ)) n K l}
  (hV : Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β =
    vecToInf r '' cornerBundle σ.M (k - (j : ℕ)))

include hd h hX hk hV in
/-- **In the orthant a positive radial coordinate stays positive.** -/
theorem IsMoveData.pos_bandMove {x : Total r n l} (hx : x ∈ σ.M)
    (hpos : ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ x.1 c) {c : Fin r}
    (hc : (c : ℕ) < k - (j : ℕ)) (hxc : 0 < x.1 c) :
    0 < bandMove k i W U O g x.toAmbient c := by
  have hW := h.pos
  by_cases hout : (c : ℕ) ∉ range (linkCoord k i)
  · rwa [bandMove_apply_of_notMem x.toAmbient hout]
  obtain ⟨h1, h2⟩ := (mem_range_linkCoord i.isLt).1 (not_not.1 hout)
  unfold radialCoord at h2
  have hge : k - (i : ℕ) ≤ c := by
    by_contra hlt
    exact h1 (Or.inl (by omega))
  let m' : Fin (i : ℕ) := ⟨k - 1 - c, by omega⟩
  have hm' : radialCoord k m' = c := by
    show k - (k - 1 - c + 1) = c
    omega
  have hj : j ≤ m'.castSucc := show (j : ℕ) ≤ k - 1 - c by omega
  rcases le_or_gt (W / 4) (extendZero r x.1 (radialCoord k i)) with hle | hlt
  · rwa [bandMove_eq_self (u := x.toAmbient) hW (hle.trans (le_abs_self _))]
  have hz : vecToInf r (x, 0) ∈
      Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
    rw [hV]
    exact mem_image_of_mem _
      (show (x, 0) ∈ cornerBundle σ.M (k - (j : ℕ)) from ⟨⟨hx, Submodule.zero_mem _⟩, hpos⟩)
  have hxc' : extendZero r x.1 c = x.1 c := dif_pos c.isLt
  rcases le_or_gt (W / 16) (x.1 c) with hle' | hlt'
  · have h0 := h.moveVector_radial_pos hX hk (τ := τ) (A := A) (C := C) hz (i' := m') hj
      (by rw [hm']; exact hle'.trans_eq hxc'.symm)
    rw [hd.moveVector_eq h hX hk hV hx hpos (Submodule.zero_mem _), hm'] at h0
    simpa [extendZero] using h0
  obtain ⟨q, hq, zS, hS, hzS, a, b, -, -, he, -, -, hval⟩ :=
    hd.exists_band h hX hz (by linarith)
  rw [hval]
  show 0 < movedPoint X i R W τ A C G zS.2.proj j β x.toInf c
  have hne : (c : ℕ) ≠ radialCoord k i := by
    unfold radialCoord
    omega
  have hwall : (wallFun p i j β q).1 c = x.1 c := by
    rw [← hxc']
    refine Eq.trans ?_ (congrArg (fun z : FamilyVector n l => z.1.1 c) he).symm
    simp [bandVector, setCoord, wallImage, hne]
  have hfree : ∀ v : ℕ → ℝ, freePart k i v c = v c := fun v => by
    rw [← hm', freePart_radialCoord]
  obtain ⟨eS, -, -, hoff, -⟩ := h.retract_sourceApprox_band hX hk hq hS hzS hj
    (by rw [hm', hwall]; linarith)
  have hslot : (c : ℕ) ∉ linkSlots k i m' := fun hs => by
    rw [← hm', radialCoord_mem_linkSlots_iff m'.isLt i.isLt] at hs
    omega
  have hblock : ∀ b, blockCoord k i b ≠ (c : ℕ) := fun b hb => by
    have := le_blockCoord (k := k) (i := i) b
    omega
  have happ : approxValue i W G j β x.toInf = sourceApprox i W G p j β q := by
    rw [show x.toInf = (vecToInf r (x, 0)).1 from rfl, he, approxValue_bandVector hq]
  simp only [movedPoint, Pi.add_apply, Pi.sub_apply, isotopy_of_forall_ne _ _ _ _ _ _ hblock,
    happ, hoff c hslot, hfree, hwall]
  simp only [show x.toInf.1 c = x.1 c from hxc']
  linarith

variable (hsym : IsWallSymmetric σ.M (k - (j : ℕ)))

include hd h hX hk hV hsym in
/-- **The signs of the radial coordinates on a double.** -/
theorem IsMoveData.signs {x : Total r n l} (hx : x ∈ σ.M) {c : Fin r}
    (hc : (c : ℕ) < k - (j : ℕ)) :
    (0 < x.1 c → 0 < bandMove k i W U O g x.toAmbient c) ∧
      (x.1 c < 0 → bandMove k i W U O g x.toAmbient c < 0) ∧
      (x.1 c = 0 → bandMove k i W U O g x.toAmbient c = 0) := by
  revert c
  refine forall_of_isWallSymmetric hsym (P := fun x => ∀ {c : Fin r}, (c : ℕ) < k - (j : ℕ) →
    (0 < x.1 c → 0 < bandMove k i W U O g x.toAmbient c) ∧
      (x.1 c < 0 → bandMove k i W U O g x.toAmbient c < 0) ∧
      (x.1 c = 0 → bandMove k i W U O g x.toAmbient c = 0))
    (fun x hx hpos c hc => ⟨hd.pos_bandMove h hX hk hV hx hpos hc,
      fun hneg => absurd hneg (hpos c hc).not_gt, fun h0 => ?_⟩)
    (fun x _ c' hc' hP c hc => ?_) hx
  · have hfl := (hd.flip_bandMove hc x.toAmbient).2
    have hfix : flipPoint c x.toAmbient = x.toAmbient := by
      refine Prod.ext ?_ rfl
      show flipFst c x.1 = x.1
      rw [flipFst_eq_update, Function.update_eq_self_iff, h0, neg_zero]
    rw [hfix] at hfl
    have := congrFun hfl c
    simp only [flipFst_eq_update, Function.update_self] at this
    linarith
  · obtain ⟨h1, h2, h3⟩ := hP hc
    show (0 < flipFst c' x.1 c → 0 < bandMove k i W U O g (flipPoint c' x.toAmbient) c) ∧
      (flipFst c' x.1 c < 0 → bandMove k i W U O g (flipPoint c' x.toAmbient) c < 0) ∧
      (flipFst c' x.1 c = 0 → bandMove k i W U O g (flipPoint c' x.toAmbient) c = 0)
    rw [(hd.flip_bandMove hc' x.toAmbient).2, flipFst_eq_update, flipFst_eq_update]
    rcases eq_or_ne c c' with rfl | hne
    · simpa only [Function.update_self, neg_pos, neg_neg_iff_pos, neg_eq_zero, neg_lt_zero]
        using ⟨h2, h1, h3⟩
    · simpa only [Function.update_of_ne hne] using ⟨h1, h2, h3⟩

include hd h hX hk hV hsym in
/-- **The moved map keeps the orthant and its complement in a double.** -/
theorem IsMoveData.nonneg_iff {x : Total r n l} (hx : x ∈ σ.M) :
    (∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ bandMove k i W U O g x.toAmbient c) ↔
      ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ x.1 c := by
  refine ⟨fun hF c hc => not_lt.1 fun hneg => ?_, fun hpos c hc => ?_⟩
  · exact ((hd.signs h hX hk hV hsym hx hc).2.1 hneg).not_ge (hF c hc)
  · rcases (hpos c hc).lt_or_eq with hlt | heq
    · exact ((hd.signs h hX hk hV hsym hx hc).1 hlt).le
    · exact ((hd.signs h hX hk hV hsym hx hc).2.2 heq.symm).ge

include hd h hX hk hV hsym in
/-- **The moved map commutes with folding on a double.** -/
theorem IsMoveData.foldPoint_bandMove {x : Total r n l} (hx : x ∈ σ.M) :
    bandMove k i W U O g (Excision.foldPoint (k - (j : ℕ)) x).toAmbient =
      (Excision.foldPoint (k - (j : ℕ))
        ((bandMove k i W U O g x.toAmbient, x.2) : Total r n l)).1 := by
  refine forall_of_isWallSymmetric hsym (P := fun x =>
    bandMove k i W U O g (Excision.foldPoint (k - (j : ℕ)) x).toAmbient =
      (Excision.foldPoint (k - (j : ℕ))
        ((bandMove k i W U O g x.toAmbient, x.2) : Total r n l)).1)
    (fun x hx hpos => ?_) (fun x _ c hc hP => ?_) hx
  · have h1 : Excision.foldPoint (k - (j : ℕ)) x = x := Prod.ext (funext fun c => by
      show (if _ then _ else _) = _
      split_ifs with hc
      · exact abs_of_nonneg (hpos c hc)
      · rfl) rfl
    rw [h1]
    funext c
    show _ = if _ then _ else _
    split_ifs with hc
    · exact (abs_of_nonneg ((hd.nonneg_iff h hX hk hV hsym hx).2 hpos c hc)).symm
    · rfl
  · have h1 : Excision.foldPoint (k - (j : ℕ)) ((flipFst c x.1, x.2) : Total r n l) =
        Excision.foldPoint (k - (j : ℕ)) x := Prod.ext (funext fun q => by
      simp only [Excision.foldPoint, flipFst_eq_update, Function.update_apply]
      split_ifs <;> simp_all) rfl
    rw [h1, hP]
    funext q
    show (if _ then _ else _) = if _ then _ else _
    have hF := congrFun ((hd.flip_bandMove hc x.toAmbient).2) q
    simp only [flipFst_eq_update, Function.update_apply] at hF
    change bandMove k i W U O g
      (HigherBord.Total.toAmbient (r := r) (flipFst c x.1, x.2)) q = _ at hF
    simp only [hF]
    split_ifs <;> simp_all

include hd h hX hV hsym in
/-- **A double lies in the domain.** -/
theorem IsMoveData.mem_moveDomain {x : Total r n l} (hx : x ∈ σ.M) :
    x.toAmbient ∈ moveDomain k i W U O := by
  have hW := h.pos
  refine forall_of_isWallSymmetric hsym (P := fun x => x.toAmbient ∈ moveDomain k i W U O)
    (fun x hx hpos => ?_) (fun x _ c hc hP => ?_) hx
  · rcases lt_or_ge (extendZero r x.1 (radialCoord k i)) (W / 2) with hlt | hle
    · obtain ⟨q, -, zS, -, -, a, b, -, -, -, hin, -⟩ :=
        hd.exists_band h hX (x := x) (v := 0) (β := β) (by
          rw [hV]
          exact mem_image_of_mem _ (show (x, 0) ∈ cornerBundle σ.M (k - (j : ℕ)) from
            ⟨⟨hx, Submodule.zero_mem _⟩, hpos⟩)) hlt
      exact Or.inr (mem_iUnion.2 ⟨_, hin⟩)
    · refine Or.inl ?_
      show W / 4 < |extendZero r x.1 (radialCoord k i)|
      linarith [le_abs_self (extendZero r x.1 (radialCoord k i))]
  · exact (hd.flip_bandMove hc x.toAmbient).1.2 hP

omit hV in
include hd h in
/-- **The derivatives commute with the reflections.** -/
theorem IsMoveData.fderiv_flipFst {x : Ambient r n l} (hx : x ∈ moveDomain k i W U O)
    {c : Fin r} (hc : (c : ℕ) < k - (j : ℕ)) (v : (Fin r → ℝ) × (Fin n → ℝ)) :
    fderiv ℝ (bandMove k i W U O g) (flipPoint c x) (flipFst c v.1, v.2, 0) =
      flipFst c (fderiv ℝ (bandMove k i W U O g) x (v.1, v.2, 0)) := by
  have hW := h.pos
  have hsm := contDiffOn_bandMove (k := k) (i := (i : ℕ)) hW hd.disjoint hd.isOpen_nhds
    (fun v => (hd.family v).1) (fun v => (hd.family v).2.1)
  have hopen := isOpen_moveDomain (k := k) (i := (i : ℕ)) hW hd.isOpen_nhds
    (fun v => (hd.family v).1)
  let L : Ambient r n l →L[ℝ] Ambient r n l :=
    ((flipFst c).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  have hL : ∀ u, L u = flipPoint c u := fun u => rfl
  have hdat : ∀ u ∈ moveDomain k i W U O, DifferentiableAt ℝ (bandMove k i W U O g) u :=
    fun u hu => (hsm.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hu)
  have heq : bandMove k i W U O g ∘ L = flipFst c ∘ bandMove k i W U O g :=
    funext fun u => (hd.flip_bandMove hc u).2
  have hLx := hdat (flipPoint c x) ((hd.flip_bandMove hc x).1.2 hx)
  have h1 := fderiv_comp (𝕜 := ℝ) x (g := bandMove k i W U O g) (f := L) (by rwa [hL])
    L.differentiableAt
  have h2 := fderiv_comp (𝕜 := ℝ) x (g := flipFst c) (flipFst c).differentiableAt (hdat x hx)
  rw [heq, h2, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at h1
  exact (congrArg (fun T : Ambient r n l →L[ℝ] Fin r → ℝ => T (v.1, v.2, 0)) h1).symm

end CobordismSingularities.Extend

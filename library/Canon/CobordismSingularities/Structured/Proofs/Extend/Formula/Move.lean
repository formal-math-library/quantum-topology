import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.MoveBound
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.MoveInjective
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.MoveSymmetry
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Transport
import Canon.CobordismSingularities.Structured.Proofs.Extend.PushBand.Pull
import Canon.CobordismSingularities.Structured.Proofs.Extend.Transport.Defs

/-!
# The moved strata are given by maps of positions

Over the bordism with the new values and identifications the moved vectors of a stage come, on
every stratum, from one smooth map of positions that is injective, immersive and symmetric on the
doubles.

## Main results

* `CobordismSingularities.Extend.exists_moveMap`: the map of positions.
-/

open Filter Function HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l r N : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p p₁ : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)}
  (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)

include h hX hk in
/-- **The new values are given at every vector of the strata.** -/
theorem IsStage.fst_image_reStrata (hp₁ : p₁.1 = (p.intervals,
    reStrata X i W p (reLink X i R W τ G p), reWalls X i W p (reLink X i R W τ G p)))
    (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    Prod.fst '' p₁.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β =
      Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact fst_mem_of_mem_reStrata hp₁ h.flat hX hk hz
  rintro _ ⟨z, hz, rfl⟩
  rw [show p₁.strata = reStrata X i W p (reLink X i R W τ G p) from
    congrArg (fun x => x.2.1) hp₁, reStrata,
    dif_pos (show ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ) ≤ i from
      Nat.le_of_lt_succ j.isLt)]
  rcases le_or_gt W (z.1.1.1 (radialCoord k i)) with hW | hW
  · exact ⟨z, ⟨fun _ => hz, fun hlt => absurd hW hlt.not_ge⟩, rfl⟩
  obtain ⟨q, hq, ha, he⟩ := exists_eq_bandVector h.flat (⟨z, hz, rfl⟩ :
    z.1 ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β) hW
  obtain ⟨zS, hS, zE, hE, hx, hqE⟩ := h.reLink_mem hX hk hq (z.1.1.1 (radialCoord k i))
    (z.1.2.1 (radialCoord k i))
  obtain ⟨v, hv⟩ :=
    (isRegularLink_toStructured hk hX i j).full zE hE (z.1.2.1 (radialCoord k i)) zS.2 hx.symm
  obtain ⟨hS1, hκ⟩ := Prod.ext_iff.1 hqE
  rw [← he] at hκ
  change q.1 = zS.1 at hS1
  refine ⟨(z.1, v), ⟨fun hle => absurd hle hW.not_ge, fun _ =>
    ⟨ha, zS, hS, ?_, ?_, ⟨q.2, ?_⟩, ?_⟩⟩, rfl⟩
  · rw [← hS1]
    exact (congrArg (fun y : FamilyVector n l => y.1.2) he).symm
  · rw [← hS1]
    exact (congrArg (fun y : FamilyVector n l => y.2.2) he).symm
  · rw [← hS1]
    obtain ⟨-, -, h3, h4⟩ := wallFun_proj hq
    refine mem_walls_iff.2 ⟨hq, Prod.ext ?_ ?_⟩
    · show _ = update z.1.1.1 (radialCoord k i) 0
      rw [congrArg (fun y : FamilyVector n l => y.1.1) he]
      show _ = update (update (wallFun p i j β q).1 _ _) _ (0 : ℝ)
      rw [update_idem, ← h3, update_eq_self]
      rfl
    · show _ = update z.1.2.1 (radialCoord k i) 0
      rw [congrArg (fun y : FamilyVector n l => y.2.1) he]
      show _ = update (update (wallFun p i j β q).2 _ _) _ (0 : ℝ)
      rw [update_idem, ← h4, update_eq_self]
      rfl
  · show ((reLink X i R W τ G p j β z.1, _), v) ∈ _
    rw [show reLink X i R W τ G p j β z.1 = zE.1.1 from hκ]
    exact hv

section Data

variable {U : Fin m × (X.toStructured.bundle i.succ).Base → Set (Ambient N n l)}
  {O D : Fin m × (X.toStructured.bundle i.succ).Base → Set ((Fin r → ℝ) × Ambient r n l)}
  {g : Fin m × (X.toStructured.bundle i.succ).Base →
    (Fin r → ℝ) × Ambient r n l → Fin r → ℝ}
  (hd : IsMoveData X i R W τ A C G p j N r U O D g)
  {σ : Fin m → PBordSimplex r (n - (j : ℕ)) n K l}
  (hV : ∀ β, Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β =
    vecToInf r '' cornerBundle (σ β).M (k - (j : ℕ)))
  (hsym : ∀ β, IsWallSymmetric (σ β).M (k - (j : ℕ)))

include hV in
/-- A point of a double in the orthant with a vertical vector is a vector of the stratum. -/
theorem mem_fst_of_mem_orthant {β : Fin m} {x : Total r n l} (hx : x ∈ (σ β).M)
    (hpos : ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ x.1 c) {v : (Fin r → ℝ) × (Fin n → ℝ)}
    (hv : v ∈ verticalSpace (σ β).M x) :
    vecToInf r (x, v) ∈ Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  rw [hV β]
  exact mem_image_of_mem _
    (show (x, v) ∈ cornerBundle (σ β).M (k - (j : ℕ)) from ⟨⟨hx, hv⟩, hpos⟩)

include hd h hX hk hV in
/-- **In the orthant the moved map is injective**, over all indices. -/
theorem IsMoveData.eq_of_bandMove_eq {β β' : Fin m} {x x' : Total r n l} (hx : x ∈ (σ β).M)
    (hx' : x' ∈ (σ β').M) (hpos : ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ x.1 c)
    (hpos' : ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ x'.1 c)
    (he : bandMove k i W U O g x.toAmbient = bandMove k i W U O g x'.toAmbient)
    (h2 : x.2 = x'.2) : x = x' := by
  have hW := h.pos
  have hi := i.isLt
  have hout : ∀ c : ℕ, c ∉ range (linkCoord k i) → extendZero r x.1 c = extendZero r x'.1 c := by
    intro c hc
    by_cases hcr : c < r
    · have := congrFun he ⟨c, hcr⟩
      rw [bandMove_apply_of_notMem x.toAmbient (c := ⟨c, hcr⟩) hc,
        bandMove_apply_of_notMem x'.toAmbient (c := ⟨c, hcr⟩) hc] at this
      simp [extendZero, hcr, show x.1 ⟨c, hcr⟩ = x'.1 ⟨c, hcr⟩ from this]
    · simp [extendZero, hcr]
  have hrad : extendZero r x.1 (radialCoord k i) = extendZero r x'.1 (radialCoord k i) :=
    hout _ (radialCoord_notMem_range i)
  rcases le_or_gt (W / 4) (extendZero r x.1 (radialCoord k i)) with hle | hlt
  · rw [bandMove_eq_self (u := x.toAmbient) hW (hle.trans (le_abs_self _)),
      bandMove_eq_self (u := x'.toAmbient) hW (hrad ▸ hle.trans (le_abs_self _))] at he
    exact Prod.ext he h2
  have hz := mem_fst_of_mem_orthant hV hx hpos (Submodule.zero_mem _)
  have hz' := mem_fst_of_mem_orthant hV hx' hpos' (Submodule.zero_mem _)
  obtain ⟨q, hq, zS, hS, hzS, a, b, ha, ha', hzb, -, -, hval⟩ :=
    hd.exists_band h hX hz (by linarith)
  obtain ⟨q', hq', zS', hS', hzS', a', b', -, -, hzb', -, -, hval'⟩ :=
    hd.exists_band h hX hz' (by linarith [hrad])
  have hrad1 := congrArg (fun z : FamilyVector n l =>
    (z.1.1 (radialCoord k i), z.2.1 (radialCoord k i))) hzb
  have hrad1' := congrArg (fun z : FamilyVector n l =>
    (z.1.1 (radialCoord k i), z.2.1 (radialCoord k i))) hzb'
  simp only [(bandVector_radial q a b).1, (bandVector_radial q a b).2,
    (bandVector_radial q' a' b').1, (bandVector_radial q' a' b').2, Prod.mk.injEq] at hrad1 hrad1'
  have hb : b = 0 := hrad1.2.symm.trans (by simp [vecToInf, extendZero])
  have hb' : b' = 0 := hrad1'.2.symm.trans (by simp [vecToInf, extendZero])
  have haa : a' = a := hrad1'.1.symm.trans (hrad.symm.trans hrad1.1)
  subst hb hb' haa
  have hq1 : q.1 = stratumPart k i (vecToInf r (x, 0)) := by
    rw [hzb, stratumPart_bandVector hq]
  have hq1' : q'.1 = stratumPart k i (vecToInf r (x', 0)) := by
    rw [hzb', stratumPart_bandVector hq']
  have hqq : q.1 = q'.1 := by
    rw [hq1, hq1']
    refine Prod.ext (Prod.ext (indicator_congr fun c hc => hout c fun hr => ?_) h2) rfl
    exact ((mem_range_linkCoord hi).1 hr).1 hc
  obtain rfl : β = β' := eq_index_of_fst_fst_eq hS hS' (by rw [hzS, hzS', hqq])
  obtain rfl : zS = zS' := eq_of_fst_eq (p.2.1 i.succ) β hS hS' (by rw [hzS, hzS', hqq])
  have hq0 : q.1.2 = 0 := by
    rw [hq1]
    refine Prod.ext (funext fun c => ?_) rfl
    show (stratumCoords k ((i : ℕ) + 1)).indicator _ c = 0
    exact indicator_apply_eq_zero.2 fun _ => by simp [vecToInf, extendZero]
  have hN : ∀ {y : Total r n l} {β₀ : Fin m}, vecToInf r (y, 0) ∈
      Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β₀ →
        ∀ c, N ≤ c → y.toInf.1 c = 0 := by
    intro y β₀ hy c hc
    obtain ⟨z, hz, hze⟩ := hy
    have := (hd.room.zero _ β₀ z hz c hc).1
    rwa [hze] at this
  have hmoved : movedPoint X i R W τ A C G zS.2.proj j β x.toInf =
      movedPoint X i R W τ A C G zS.2.proj j β x'.toInf := by
    funext c
    by_cases hc : c < r
    · exact congrFun (hval.symm.trans (he.trans hval')) ⟨c, hc⟩
    · rw [hd.movedPoint_eq_zero (hd.room.width β zS hS) (hN hz) (not_lt.1 hc),
        hd.movedPoint_eq_zero (hd.room.width β zS hS) (hN hz') (not_lt.1 hc)]
  have hfree := h.freePart_eq_of_movedPoint_eq hX hk hq hS hzS hq' hqq hq0
    (τ := τ) (A := A) (C := C) (a := a') (by rw [← hzb, ← hzb']; exact congrArg _ hmoved)
  rw [← (freePart_bandVector q a' 0).1, ← (freePart_bandVector q' a' 0).1, ← hzb, ← hzb',
    freePart_eq_indicator hi.le, freePart_eq_indicator hi.le] at hfree
  refine Prod.ext (funext fun c => ?_) h2
  have hxc : extendZero r x.1 c = extendZero r x'.1 c := by
    by_cases hc : (c : ℕ) ∈ range (linkCoord k i)
    · have := congrFun hfree c
      rwa [indicator_of_mem hc, indicator_of_mem hc] at this
    · exact hout c hc
  simpa [extendZero] using hxc

include hd h hX hk hV in
/-- **In the orthant no vertical vector collapses.** -/
theorem IsMoveData.eq_zero_of_fderiv_eq_zero {β : Fin m} {x : Total r n l} (hx : x ∈ (σ β).M)
    (hpos : ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ x.1 c) {v : Fin r → ℝ}
    (hv : (v, 0) ∈ verticalSpace (σ β).M x)
    (h0 : fderiv ℝ (bandMove k i W U O g) x.toAmbient (v, 0, 0) = 0) : v = 0 := by
  have hW := h.pos
  have hi := i.isLt
  have hmem := mem_fst_of_mem_orthant hV hx hpos hv
  have hmove := hd.moveVector_eq h hX hk (hV β) hx hpos hv
  simp only [h0] at hmove
  have hzero : ∀ c : ℕ,
      (moveVector X i R W τ A C G p j β (vecToInf r (x, (v, 0)))).2.1 c = 0 := fun c => by
    rw [hmove]
    simp [extendZero]
  have hout : ∀ c : ℕ, c ∉ range (linkCoord k i) → extendZero r v c = 0 := fun c hc => by
    rw [← hzero c, ((h.moveVector_coord hX hk hmem).1 c hc).2]
    rfl
  suffices hvc : ∀ c : ℕ, extendZero r v c = 0 from funext fun c => by
    simpa [extendZero] using hvc c
  intro c
  by_cases hc : c ∈ range (linkCoord k i)
  swap
  · exact hout c hc
  rcases h.le_or_exists_band hmem with hle | ⟨q, hq, zS, hS, a, b, hzS, ha, ha', he, hst⟩
  · rw [← hzero c, moveVector_eq_self_of_le hW hle]
    rfl
  obtain rfl : b = 0 := by
    rw [← (bandVector_radial (p := p) (β := β) q a b).2, ← he]
    exact hout _ (radialCoord_notMem_range i)
  have hq0 : q.1.2 = 0 := by
    rw [← hzS, hst]
    refine Prod.ext (funext fun d => ?_) rfl
    exact indicator_apply_eq_zero.2 fun hd' =>
      hout d fun hr => ((mem_range_linkCoord hi).1 hr).1 hd'
  have hcurve : ∀ d ∈ range (linkCoord k i), (curveVector fun t => movedPoint X i R W τ A C G
      zS.2.proj j β (lineMap (bandVector p i j β q a 0) t)).2 d = 0 := fun d _ => by
    have h1 := hzero d
    rw [moveVector_of_label hS hst, he] at h1
    exact h1
  have hfree := congrFun (h.freePart_eq_zero_of_curveVector hX hk hq hS hzS hq0 hcurve) c
  rw [← (freePart_bandVector q a 0).2, ← he, freePart_eq_indicator hi.le,
    indicator_of_mem hc] at hfree
  exact hfree

include hd h hX hk hV hsym in
/-- **The moved map is injective on the doubles.** -/
theorem IsMoveData.injOn_movePoint :
    InjOn (movePoint (bandMove k i W U O g)) (⋃ β, (σ β).M) := by
  intro x hx x' hx' he
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hx
  obtain ⟨β', hβ'⟩ := mem_iUnion.1 hx'
  obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
  change bandMove k i W U O g x.toAmbient = bandMove k i W U O g x'.toAmbient at he1
  change x.2 = x'.2 at he2
  obtain ⟨hf, hfp⟩ := Excision.foldPoint_mem (hsym β) hβ
  obtain ⟨hf', hfp'⟩ := Excision.foldPoint_mem (hsym β') hβ'
  have hfold := hd.eq_of_bandMove_eq h hX hk hV hf hf' hfp hfp' (by
    rw [hd.foldPoint_bandMove h hX hk (hV β) (hsym β) hβ,
      hd.foldPoint_bandMove h hX hk (hV β') (hsym β') hβ', he1]
    exact congrArg (fun s => (Excision.foldPoint (k - (j : ℕ))
      ((bandMove k i W U O g x'.toAmbient, s) : Total r n l)).1) he2) he2
  refine Prod.ext (funext fun c => ?_) he2
  have hfc := congrFun (congrArg Prod.fst hfold) c
  simp only [Excision.foldPoint] at hfc
  split_ifs at hfc with hc
  · obtain ⟨hp1, hn1, hz1⟩ := hd.signs h hX hk (hV β) (hsym β) hβ hc
    obtain ⟨hp2, hn2, hz2⟩ := hd.signs h hX hk (hV β') (hsym β') hβ' hc
    rw [he1] at hp1 hn1 hz1
    rcases abs_eq_abs.1 hfc with heq | hneg
    · exact heq
    · rcases lt_trichotomy (x.1 c) 0 with h1 | h1 | h1
      · have := hn1 h1
        have := hp2 (by linarith)
        linarith
      · linarith
      · have := hp1 h1
        have := hn2 (by linarith)
        linarith
  · exact hfc

include hd h hX hk hV hsym in
/-- **The moved map is immersive on the doubles.** -/
theorem IsMoveData.injOn_moveVec {β : Fin m} {x : Total r n l} (hx : x ∈ (σ β).M) :
    InjOn (moveVec (bandMove k i W U O g) x) (verticalSpace (σ β).M x) := by
  have hker : ∀ u ∈ verticalSpace (σ β).M x,
      moveVec (bandMove k i W U O g) x u = 0 → u = 0 := by
    refine forall_of_isWallSymmetric (hsym β) (P := fun x => ∀ u ∈ verticalSpace (σ β).M x,
      moveVec (bandMove k i W U O g) x u = 0 → u = 0)
      (fun x hx hpos u hu h0 => ?_) (fun x hx c hc hP u hu h0 => ?_) hx
    · rw [moveVec_apply, Prod.mk_eq_zero] at h0
      obtain ⟨v, t⟩ := u
      obtain ⟨h1, rfl⟩ := h0
      rw [hd.eq_zero_of_fderiv_eq_zero h hX hk hV hx hpos hu h1]
      rfl
    · rw [moveVec_apply, Prod.mk_eq_zero] at h0
      have hmemD := hd.mem_moveDomain h hX (hV β) (hsym β) hx
      have hu' := flipFst_mem_verticalSpace (σ β) (hsym β) (flipFst_mem (hsym β) hx hc) hc hu
      simp only [flipFst_flipFst] at hu'
      have hfl := hd.fderiv_flipFst h hmemD hc (flipFst c u.1, u.2)
      rw [flipFst_flipFst] at hfl
      have hzero : moveVec (bandMove k i W U O g) x (flipFst c u.1, u.2) = 0 := by
        rw [moveVec_apply, Prod.mk_eq_zero]
        refine ⟨?_, h0.2⟩
        rw [← flipFst_flipFst c (fderiv ℝ (bandMove k i W U O g) x.toAmbient _), ← hfl]
        exact (congrArg (flipFst c) h0.1).trans (map_zero _)
      have hz := hP _ hu' hzero
      refine Prod.ext ?_ (congrArg Prod.snd hz :)
      rw [← flipFst_flipFst c u.1, show flipFst c u.1 = 0 from congrArg Prod.fst hz, map_zero]
      rfl
  intro u hu u' hu' he
  exact sub_eq_zero.1 (hker _ (Submodule.sub_mem _ hu hu') (by rw [map_sub, he, sub_self]))

include hd h hX hk hV hsym in
/-- **The moved doubles are bounded.** -/
theorem IsMoveData.isBounded_bandMove (β : Fin m) :
    Bornology.IsBounded (Prod.fst '' (movePoint (bandMove k i W U O g) '' (σ β).M)) := by
  have hW := h.pos
  obtain ⟨B, hB⟩ := h.exists_bound_movedPoint hX hk (τ := τ) (A := A) (C := C) j β
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.1 (σ β).isBounded
  have key : ∀ x ∈ (σ β).M, ∀ c : Fin r,
      |bandMove k i W U O g x.toAmbient c| ≤ max B B₀ := by
    intro x hx
    refine forall_of_isWallSymmetric (hsym β) (P := fun x => ∀ c : Fin r,
      |bandMove k i W U O g x.toAmbient c| ≤ max B B₀)
      (fun x hx hpos c => ?_) (fun x _ c hc hP q => ?_) hx
    · rcases le_or_gt (W / 4) (extendZero r x.1 (radialCoord k i)) with hle | hlt
      · rw [bandMove_eq_self (u := x.toAmbient) hW (hle.trans (le_abs_self _))]
        exact ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x.1 c).trans
          (hB₀ _ ⟨x, hx, rfl⟩))).trans (le_max_right _ _)
      · have hz := mem_fst_of_mem_orthant hV hx hpos (Submodule.zero_mem _)
        obtain ⟨q, hq, zS, hS, hzS, a, b, -, -, hzb, -, -, hval⟩ :=
          hd.exists_band h hX hz (by linarith)
        obtain ⟨z, hzm, hze⟩ := hz
        rw [hval]
        refine le_trans ?_ (le_max_left B B₀)
        have := hB z hzm (by rw [hze]; show extendZero r x.1 _ < W; linarith) zS hS
          (by rw [hzS, hze, hzb, stratumPart_bandVector hq]) c
        rw [hze] at this
        exact this
    · have hfl := congrFun (hd.flip_bandMove hc x.toAmbient).2 q
      simp only [flipFst_eq_update, Function.update_apply] at hfl
      show |bandMove k i W U O g (flipPoint c x.toAmbient) q| ≤ _
      rw [show bandMove k i W U O g (flipPoint c x.toAmbient) q = _ from hfl]
      split_ifs
      · rw [abs_neg]
        exact hP c
      · exact hP q
  refine isBounded_iff_forall_norm_le.2 ⟨max 0 (max B B₀), ?_⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact (pi_norm_le_iff_of_nonneg (le_max_left _ _)).2 fun c =>
    (Real.norm_eq_abs _).trans_le ((key x hx c).trans (le_max_right _ _))

end Data

include h hX hk in
/-- **The moved vectors come from a map of positions.** -/
theorem exists_moveMap (hp₁ : p₁.1 = (p.intervals, reStrata X i W p (reLink X i R W τ G p),
      reWalls X i W p (reLink X i R W τ G p))) (j : Fin ((i : ℕ) + 1)) :
    ∃ (r R' : ℕ) (σ : Fin m → PBordSimplex r (n - (j : ℕ)) n K l) (O : Set (Ambient r n l))
      (F : Ambient r n l → Fin R' → ℝ),
      Pairwise (Function.onFun Disjoint fun β => (σ β).M) ∧
      (∀ β, (σ β).I = p₁.intervals ∧ IsBundleGraph (σ β) (k - (j : ℕ))
        (p₁.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β)) ∧
      IsOpen O ∧ (∀ β, ∀ x ∈ (σ β).M, x.toAmbient ∈ O) ∧ ContDiffOn ℝ (⊤ : ℕ∞) F O ∧
      Set.InjOn (movePoint F) (⋃ β, (σ β).M) ∧
      (∀ β, ∀ x ∈ (σ β).M, Set.InjOn (moveVec F x) (verticalSpace (σ β).M x)) ∧
      (∀ β, Bornology.IsBounded (Prod.fst '' (movePoint F '' (σ β).M))) ∧
      (∀ β, IsWallSymmetric (movePoint F '' (σ β).M) (k - (j : ℕ))) ∧
      (∀ β, ∀ x ∈ (σ β).M, (∀ c : Fin R', (c : ℕ) < k - (j : ℕ) → 0 ≤ F x.toAmbient c) ↔
        ∀ c : Fin r, (c : ℕ) < k - (j : ℕ) → 0 ≤ x.1 c) ∧
      ∀ β, ∀ z ∈ p₁.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β,
        moveVector X i R W τ A C G p j β z.1 = (moveGraph F z).1 := by
  obtain ⟨N, hroom⟩ := exists_isStageRoom (X := X) (i := i) (R := R) (p := p)
  obtain ⟨r, σ, hr, hdisj, hσ⟩ := exists_witness_ge
    (p₁.2.1 (j.castLE (Nat.succ_le_succ i.isLt.le))) (max N (blockCoord k i (3 * N + 3)))
  obtain ⟨U, O, D, g, hd⟩ := h.exists_isMoveData hX hk hroom ((le_max_left _ _).trans hr)
    ((le_max_right _ _).trans hr) j
  have hV : ∀ β, Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i.isLt.le)) β =
      vecToInf r '' cornerBundle (σ β).M (k - (j : ℕ)) := fun β => by
    rw [← h.fst_image_reStrata hX hk hp₁ j β]
    obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
    change Prod.fst '' p₁.1.2.1 _ β = _
    rw [hG, ← range_comp, image_eq_range]
    rfl
  have hsym := fun β => (hσ β).2.1
  have hW := h.pos
  refine ⟨r, r, σ, moveDomain k i W U O, bandMove k i W U O g, hdisj,
    fun β => ⟨(hσ β).1, (hσ β).2.2⟩,
    isOpen_moveDomain hW hd.isOpen_nhds fun v => (hd.family v).1,
    fun β x hx => hd.mem_moveDomain h hX (hV β) (hsym β) hx,
    contDiffOn_bandMove hW hd.disjoint hd.isOpen_nhds (fun v => (hd.family v).1)
      fun v => (hd.family v).2.1,
    hd.injOn_movePoint h hX hk hV hsym, fun β x hx => hd.injOn_moveVec h hX hk hV hsym hx,
    hd.isBounded_bandMove h hX hk hV hsym, fun β => ?_,
    fun β x hx => hd.nonneg_iff h hX hk (hV β) (hsym β) hx, fun β z hz => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ c hc
    refine ⟨_, flipFst_mem (hsym β) hx hc, Prod.ext ?_ rfl⟩
    rw [← flipFst_eq_update]
    exact (hd.flip_bandMove hc x.toAmbient).2
  · obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
    change z ∈ p₁.1.2.1 _ β at hz
    rw [hG] at hz
    obtain ⟨q, rfl⟩ := hz
    rw [moveGraph_apply]
    show moveVector X i R W τ A C G p j β (vecToInf r q.1) = _
    rw [hd.moveVector_eq h hX hk (hV β) q.2.1.1 q.2.2 q.2.1.2]
    rfl

end CobordismSingularities.Extend

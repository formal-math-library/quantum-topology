/-
The loops of a plumbed chain generate the fundamental group of the surface without a point.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainLoops
import Canon.Bridge.Proofs.Surface.GenusTwo.PlumbedBands
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.FundamentalGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange

/-!
# The group of a plumbed chain

On a closed surface of genus `g` the loops along the lines of the middle `2 g` bands of a plumbed
chain, tied to the first corner, generate the fundamental group of the surface without the
centre; as that group is free of rank `2 g`, they are a free basis.

## Main results

* `Surface.GenusTwo.IsPlumbed.closure_loop_eq_top`: the loops generate.
* `Surface.GenusTwo.IsPlumbed.bijective_lift_loop`: they are a free basis.
-/

open scoped Manifold ContDiff unitInterval
open Set Function
open Path.Homotopic.Quotient renaming mk → pathClass
open FundamentalGroup (fromPath)
open Canon (IsTransverseChain SimpleClosedCurve)
open Surface.DehnLickorish (arc arc_apply mk_eq_of_lift trans_apply_of_lift tiedHom tiedHom_apply
  tied)

noncomputable section

namespace Surface.GenusTwo.IsPlumbed

/-- The reverse of a composite. -/
private theorem symm_trans_eq {X : Type*} [TopologicalSpace X] {x y z : X}
    (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y z) :
    (a.trans b).symm = b.symm.trans a.symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction b using Path.Homotopic.Quotient.ind with | mk b => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  rfl

/-- A path followed by its reverse cancels in a composite. -/
private theorem trans_symm_cancel {X : Type*} [TopologicalSpace X] {x y z : X}
    (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient x z) :
    a.trans (a.symm.trans b) = b := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

variable {S : Canon.ClosedOrientedManifold 2} {g n : ℕ}
  {b : ℕ → ℝ × ℝ → S.carrier} {t : ℕ → ℝ} {ε : ℝ} (H : IsPlumbed b t ε n)

/-- The path from the corner down to the core. -/
def down (hn : 3 ≤ n) {i : ℕ} (_hi : i < n) :
    Path ((H.plumbing hn).corner i) (H.bandY hn i (t i - ε / 8, 0)) :=
  arc (H.bandY hn i) (t i - ε / 8, 1) (t i - ε / 8, 0) rfl rfl

include H

/-- The core of a band in the surface without the centre, at a fibre of the next band. -/
theorem bandY_turn (hn : 3 ≤ n) {i : ℕ} (hi : i < n) (s : ℝ) :
    H.bandY hn i (t i - Canon.squeezeLine (ε / 4) s, 0) = H.bandY hn (i + 1) (0, s) := by
  refine Subtype.ext ?_
  rw [H.coe_bandY hn hi.le, H.coe_bandY hn hi]
  simp only [squeezed, Canon.squeezeLine_zero]
  exact (H.turn i hi 0 _ (by simpa using H.eps_pos) (H.abs_squeeze_lt s)).symm

/-- A loop round a core, tied down from the corner, is the loop along the line. -/
theorem down_trans_core (hn : 3 ≤ n) {i : ℕ} (hi : i < n)
    (ℓ : Path (H.bandY hn i (t i - ε / 8, 0)) (H.bandY hn i (t i - ε / 8, 0)))
    (hℓ : ∀ u : I, ℓ u = H.bandY hn i (t i - ε / 8 + u, 0)) :
    fromPath (((pathClass (H.down hn hi)).trans (pathClass ℓ)).trans
      (pathClass (H.down hn hi)).symm) = (H.plumbing hn).leftLoop hi := by
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, Plumbing.leftLoop]
  refine congrArg fromPath (mk_eq_of_lift (H.bandY hn i)
    (((Path.segment ((t i - ε / 8 : ℝ), (1 : ℝ)) (t i - ε / 8, 0)).trans
      (Path.segment ((t i - ε / 8 : ℝ), (0 : ℝ)) (t i - ε / 8 + 1, 0))).trans
      ((Path.segment ((t i - ε / 8 + 1 : ℝ), (1 : ℝ)) (t i - ε / 8 + 1, 0))).symm)
    ((Path.segment (t i - ε / 8) (t i - ε / 8 + 1)).map
      (f := fun u : ℝ => (u, (1 : ℝ))) (by fun_prop))
    (trans_apply_of_lift _ (trans_apply_of_lift _ (fun _ => rfl) fun u => ?_) fun u => ?_)
    fun _ => rfl)
  · rw [hℓ]
    congr 1
    ext <;> simp [AffineMap.lineMap_apply_module]; ring
  · change H.bandY hn i (Path.segment ((t i - ε / 8 : ℝ), (1 : ℝ)) (t i - ε / 8, 0)
      (unitInterval.symm u)) = H.bandY hn i (Path.segment ((t i - ε / 8 + 1 : ℝ), (1 : ℝ))
      (t i - ε / 8 + 1, 0) (unitInterval.symm u))
    rw [← (show ∀ x s, H.bandY hn i (x + 1, s) = H.bandY hn i (x, s) from
      (H.plumbing hn).periodic i hi.le) (Path.segment ((t i - ε / 8 : ℝ), (1 : ℝ))
      (t i - ε / 8, 0) (unitInterval.symm u)).1]
    congr 1
    ext <;> simp [AffineMap.lineMap_apply_module]; ring

/-- At a crossing the ties down to the cores agree. -/
theorem exists_crossing_arcs (hn : 3 ≤ n) {i : ℕ} (hi : i + 1 < n) :
    ∃ (α : Path (H.bandY hn i (t i - ε / 8, 0)) (H.bandY hn (i + 1) (0, 0)))
      (β : Path (H.bandY hn (i + 1) (t (i + 1) - ε / 8, 0)) (H.bandY hn (i + 1) (0, 0))),
      (∀ u, ∃ x, α u = H.bandY hn i (x, 0)) ∧ (∀ u, ∃ x, β u = H.bandY hn (i + 1) (x, 0)) ∧
      (pathClass (H.down hn (show i < n by omega))).trans (pathClass α) =
        ((pathClass ((H.plumbing hn).between hi)).trans (pathClass (H.down hn hi))).trans
          (pathClass β) := by
  have hi₀ : i < n := by omega
  have hd : ε / 4 / 2 = ε / 8 := by ring
  let K : C(ℝ, ℝ × ℝ) := ⟨fun s => (t i - Canon.squeezeLine (ε / 4) s, (0 : ℝ)),
    (continuous_const.sub (Canon.contDiff_squeezeLine _).continuous).prodMk continuous_const⟩
  let α : Path (H.bandY hn i (t i - ε / 8, 0)) (H.bandY hn (i + 1) (0, 0)) :=
    arc ((H.bandY hn i).comp K) (1 : ℝ) 0 (by simp [K, squeezeLine_one, hd])
      (by simpa [K] using H.bandY_turn hn hi₀ 0)
  let β : Path (H.bandY hn (i + 1) (t (i + 1) - ε / 8, 0)) (H.bandY hn (i + 1) (0, 0)) :=
    arc (H.bandY hn (i + 1)) (t (i + 1) - ε / 8, 0) (0, 0) rfl rfl
  refine ⟨α, β, fun u => ⟨_, rfl⟩,
    fun u => ⟨(Path.segment ((t (i + 1) - ε / 8 : ℝ), (0 : ℝ)) (0, 0) u).1, ?_⟩, ?_⟩
  · change H.bandY hn (i + 1) _ = _
    congr 1
    ext <;> simp [AffineMap.lineMap_apply_module]
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans]
  let sq : C(ℝ, ℝ × ℝ) := ⟨fun s => (Canon.squeezeLine (ε / 4) s, (1 : ℝ)),
    (Canon.contDiff_squeezeLine _).continuous.prodMk continuous_const⟩
  refine mk_eq_of_lift (H.bandY hn (i + 1))
    ((((Path.segment (1 : ℝ) 0).map sq.continuous).cast
      (show ((ε / 8 : ℝ), (1 : ℝ)) = sq 1 by simp [sq, squeezeLine_one, hd])
      (show ((0 : ℝ), (1 : ℝ)) = sq 0 by simp [sq, Canon.squeezeLine_zero])).trans
        (Path.segment ((0 : ℝ), (1 : ℝ)) (0, 0)))
    ((((Path.segment (ε / 8) (t (i + 1) - ε / 8)).map
      (f := fun u : ℝ => (u, (1 : ℝ))) (by fun_prop)).trans
      (Path.segment ((t (i + 1) - ε / 8 : ℝ), (1 : ℝ)) (t (i + 1) - ε / 8, 0))).trans
      (Path.segment ((t (i + 1) - ε / 8 : ℝ), (0 : ℝ)) (0, 0)))
    (trans_apply_of_lift _ (fun u => ?_) fun u => ?_)
    (trans_apply_of_lift _ (trans_apply_of_lift _ (fun _ => rfl) fun _ => rfl) fun _ => rfl)
  · change H.bandY hn i (Path.segment ((t i - ε / 8 : ℝ), (1 : ℝ)) (t i - ε / 8, 0) u) =
      H.bandY hn (i + 1) (Canon.squeezeLine (ε / 4) (Path.segment (1 : ℝ) 0 u), 1)
    rw [show Path.segment ((t i - ε / 8 : ℝ), (1 : ℝ)) (t i - ε / 8, 0) u =
      ((H.plumbing hn).t i - (H.plumbing hn).d, Path.segment (1 : ℝ) 0 u) by
        ext <;> simp [AffineMap.lineMap_apply_module, plumbing]; ring]
    exact ((H.plumbing hn).line_right i hi₀ _).symm
  · change H.bandY hn i (t i - Canon.squeezeLine (ε / 4) (Path.segment (1 : ℝ) 0 u), 0) = _
    rw [H.bandY_turn hn hi₀]
    congr 1
    ext <;> simp [AffineMap.lineMap_apply_module]

/-- **The loops of the lines generate.** -/
theorem closure_loop_eq_top (hn : 3 ≤ n) (hgn : 2 * g < n) (hg : 1 ≤ g)
    (hS : Canon.IsSurfaceOfType g 0 S.carrier) {c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier}
    (hc : IsTransverseChain c (2 * g))
    (hb : ∀ i ≤ n, range (fun x => b i (x, 0)) = (c i).range) :
    Subgroup.closure (range fun k : Fin (2 * g) =>
      (H.plumbing hn).loop (show 2 ≤ n by omega) (k + 1)) = ⊤ := by
  have := hS.connectedSpace
  set P := H.plumbing hn
  have hP2 : 2 ≤ n := by omega
  have hcard : Canon.homTwoCard S.carrier = 2 ^ (2 * g) := by
    obtain ⟨φ, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hS
    exact (Canon.homTwoCard_congr φ.toHomeomorph).trans
      (Canon.StandardSurface.homTwoCard_surface g)
  -- the cores, as the curves of a chain
  let γ : ℕ → SimpleClosedCurve (𝓡 2) S.carrier := fun i =>
    if h : i ≤ n then (H.isAnnularBand h).parallel 0 else c i
  have hγval : ∀ i ≤ n, ∀ x, γ i x = H.squeezed i (x, 0) := fun i hi x => by
    simp only [γ, dif_pos hi]
    rfl
  have hγr : ∀ i ≤ n, (γ i).range = (c i).range := fun i hi => by
    rw [← hb i hi]
    exact congrArg range (funext fun x => (hγval i hi x).trans (by
      simp [squeezed, Canon.squeezeLine_zero]))
  have hchain : IsTransverseChain γ (2 * g) :=
    ⟨fun i h1 h2 => (hc.isTransverse i h1 h2).of_range_eq (hγr i (by omega))
        (hγr (i + 1) (by omega)),
      fun i h1 h2 => by rw [hγr i (by omega), hγr (i + 1) (by omega)]; exact hc.ncard_inter i h1 h2,
      fun i j h1 h2 h3 => by
        rw [hγr i (by omega), hγr j (by omega)]; exact hc.disjoint i j h1 h2 h3⟩
  have hq : H.centre ∉ Canon.chainSupport γ (2 * g) := fun hq => by
    obtain ⟨i, -, h2, x, hx⟩ := Canon.mem_chainSupport.1 hq
    exact H.squeezed_ne_centre hn (show i ≤ n by omega) (x, 0)
      ((hγval i (by omega) x).symm.trans hx)
  -- ties: along the lines and down to the cores
  let p : ℕ → ({H.centre}ᶜ : Set S.carrier) := fun i =>
    if i < n then H.bandY hn i (t i - ε / 8, 0) else P.corner 0
  have hp : ∀ i, i < n → p i = H.bandY hn i (t i - ε / 8, 0) := fun i hi => if_pos hi
  let τ : ∀ i, Path (P.corner 0) (p i) := fun i =>
    if h : i < n then ((P.way i h).trans (H.down hn h)).cast rfl (hp i h)
    else (Path.refl _).cast rfl (if_neg h)
  have hτ : ∀ i (h : i < n), pathClass (τ i) =
      ((pathClass (P.way i h)).trans (pathClass (H.down hn h))).cast rfl (hp i h) := fun i h => by
    simp only [τ, dif_pos h, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_trans]
  refine hchain.eq_top_of_ties hg hcard hq _ p τ (fun i => t i - ε / 8)
    (fun i h1 h2 => by rw [hp i (by omega), H.coe_bandY hn (by omega), hγval i (by omega)])
    (fun i h1 h2 ℓ hℓ => ?_) fun i h1 h2 => ?_
  · have hi : i < n := by omega
    let ℓ' : Path (H.bandY hn i (t i - ε / 8, 0)) (H.bandY hn i (t i - ε / 8, 0)) :=
      ℓ.cast (hp i hi).symm (hp i hi).symm
    have hℓ' : ∀ u : I, ℓ' u = H.bandY hn i (t i - ε / 8 + u, 0) := fun u => Subtype.ext (by
      rw [H.coe_bandY hn hi.le]
      exact (hℓ u).trans (hγval i hi.le _))
    have hl : pathClass ℓ = (pathClass ℓ').cast (hp i hi) (hp i hi) := by
      rw [← Path.Homotopic.Quotient.mk_cast]
      exact congrArg pathClass (Path.ext rfl)
    have e : fromPath (((pathClass (τ i)).trans (pathClass ℓ)).trans (pathClass (τ i)).symm) =
        P.loop hP2 i := by
      rw [Plumbing.loop, dif_pos hi, tiedHom_apply, ← H.down_trans_core hn hi ℓ' hℓ', hτ i hi, hl]
      generalize hp i hi = e
      generalize p i = y at e
      subst e
      simp [tied, FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
        Path.Homotopic.Quotient.trans_assoc, symm_trans_eq]
    rw [e]
    exact Subgroup.subset_closure
      ⟨⟨i - 1, by omega⟩, congrArg (P.loop hP2) (show i - 1 + 1 = i by omega)⟩
  · have hi : i < n := by omega
    have hi' : i + 1 < n := by omega
    obtain ⟨α, β, hα, hβ, hnull⟩ := H.exists_crossing_arcs hn hi'
    refine ⟨H.bandY hn (i + 1) (0, 0), α.cast (hp i hi) rfl, β.cast (hp (i + 1) hi') rfl,
      fun u => ?_, fun u => ?_, ?_⟩
    · obtain ⟨x, hx⟩ := hα u
      refine ⟨x, ?_⟩
      rw [Path.cast_coe, hx, H.coe_bandY hn hi.le]
      exact hγval i hi.le x
    · obtain ⟨x, hx⟩ := hβ u
      refine ⟨x, ?_⟩
      rw [Path.cast_coe, hx, H.coe_bandY hn hi]
      exact hγval (i + 1) hi x
    · convert one_mem (Subgroup.closure _) using 1
      rw [hτ i hi, hτ (i + 1) hi', Path.Homotopic.Quotient.mk_cast,
        Path.Homotopic.Quotient.mk_cast,
        show P.way (i + 1) hi' = (P.way i (by omega)).trans (P.between hi') from rfl,
        Path.Homotopic.Quotient.mk_trans]
      generalize hp i hi = e₁
      generalize hp (i + 1) hi' = e₂
      generalize p i = y₁ at e₁
      generalize p (i + 1) = y₂ at e₂
      subst e₁ e₂
      simp only [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (pathClass (H.down hn hi)), hnull]
      simp [FundamentalGroup.fromPath, FundamentalGroup.fromArrow,
        Path.Homotopic.Quotient.trans_assoc, symm_trans_eq, trans_symm_cancel, P]
      rfl

/-- **The loops of the lines are a free basis.** -/
theorem bijective_lift_loop (hn : 3 ≤ n) (hgn : 2 * g < n) (hg : 1 ≤ g)
    (hS : Canon.IsSurfaceOfType g 0 S.carrier) {c : ℕ → SimpleClosedCurve (𝓡 2) S.carrier}
    (hc : IsTransverseChain c (2 * g))
    (hb : ∀ i ≤ n, range (fun x => b i (x, 0)) = (c i).range) :
    Bijective (FreeGroup.lift fun k : Fin (2 * g) =>
      (H.plumbing hn).loop (show 2 ≤ n by omega) (k + 1)) := by
  set Θ := FreeGroup.lift fun k : Fin (2 * g) =>
    (H.plumbing hn).loop (show 2 ≤ n by omega) (k + 1)
  have hsurj : Surjective Θ := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure]
    exact H.closure_loop_eq_top hn hgn hg hS hc hb
  let U : TopologicalSpace.Opens S.carrier := ⟨{H.centre}ᶜ, isOpen_compl_singleton⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ({H.centre}ᶜ : Set S.carrier) :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U)
  have : IsManifold (𝓡 2) ∞ ({H.centre}ᶜ : Set S.carrier) :=
    (inferInstance : IsManifold (𝓡 2) ∞ U)
  have hY : Canon.IsPuncturedClosedSurface g 1 ({H.centre}ᶜ : Set S.carrier) :=
    ⟨S.carrier, inferInstance, hS, {H.centre}, Finset.card_singleton _,
      ⟨Homeomorph.setCongr (by simp)⟩⟩
  obtain ⟨e⟩ := hY.nonempty_mulEquiv_freeGroup le_rfl ((H.plumbing hn).corner 0)
  let e' := e.trans (FreeGroup.freeGroupCongr (finCongr (show 2 * g + 1 - 1 = 2 * g by omega)))
  have := Canon.injective_of_surjective_freeGroup (f := e'.toMonoidHom.comp Θ)
    (e'.surjective.comp hsurj)
  exact ⟨fun x y h => this (congrArg e' h), hsurj⟩

end Surface.GenusTwo.IsPlumbed

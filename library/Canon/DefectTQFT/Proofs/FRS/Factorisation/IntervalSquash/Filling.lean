/-
A glued filling of a sheet cut along an interval, carried onto the connecting manifold of the
sheet.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.FillingHomeomorphism
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalSquash.Map
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapCoord
import Canon.Lemmas.DefectTQFT.FRS.Filling.Component

/-!
# Fillings squashed onto the connecting manifold

Let the bordism `N` be a quotient of the connecting manifold `W'` of a sheet cut along an interval
by a map `Q` with the fibres of the gluing, smooth across the disc in the signed depth and the
coordinates of the caps.  If the collar of `W'` is vertical over the caps near their centres and
corresponds to that of the connecting manifold `W` of the sheet near the marks, then the squash
makes `N` a filling on `W`, whose graph is the image figure.

## Main results

* `DefectTQFT.FRS.IntervalCut.IsSquashData.exists_squashed_filling`: the filling.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set Filter Function DGGPR BordismB Manifold
open DefectTQFT.FlatDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {r : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  {Y : IntervalCut X f r M N U U' ψ ψ'} {D : Double X} {D' : Double Y.sheet} {c : ℝ}
  {S : ℝ → ℝ} {κ : Carrier → ℝ} {κ' : Bool → Carrier → ℝ} {m : X.carrier → ℝ}
  {θ : 𝟭 C ≅ 𝟭 C} {e : U ≅ U'ᘁ} {P : ArcPairs D'.surface}
  {glue : D'.surface.surface.carrier → D.surface.surface.carrier}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {j : W.carrier → X.carrier × ℝ}
  {W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface}
  {j' : W'.carrier → Y.sheet.carrier × ℝ}

namespace IntervalCut

variable (Y) in
/-- Up to the depth `δ` the collar lines of `W'` over the middle parts of the caps are vertical
in ball coordinates, run at the speed `ν`. -/
def IsCapVertical (κ' : Bool → Carrier → ℝ)
    (W' : BordismB (DecoratedSurface.empty (C := C)).surface D'.surface.surface)
    (j' : W'.carrier → Y.sheet.carrier × ℝ) (ν δ : ℝ) : Prop :=
  ∀ σ ∈ Icc 0 δ, ∀ (b : Bool) (x y : ℝ), x ^ 2 + y ^ 2 ≤ 1 / 2 → ∀ s,
    D'.incl s = lensPoint (Y.cap b ∘ flatCoord) (κ' b) (x, y, side b * chordRadius x y) →
      j' (W'.outCollar (halfLineMk σ, s)) =
        lensPoint (Y.cap b ∘ flatCoord) (κ' b) (x, y, side b * (chordRadius x y - ν * σ))

namespace IsSquashData

variable (hd : Y.IsSquashData D.height D'.height c S κ κ' m)

include hd

/-- The cap coordinates in ball coordinates. -/
theorem incl_capCoord (hH : Y.IsFoldedData θ e D D' P glue) (i : Fin P.num) (b : Bool)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u 0 ^ 2 + u 1 ^ 2 < 1) :
    D'.incl (P.capCoord i b u) =
      lensPoint (Y.cap b ∘ flatCoord) (κ' b) (u 0, u 1, side b * chordRadius (u 0) (u 1)) := by
  rw [ArcPairs.capCoord, hd.incl_cap hH i (capPoint_mem (mem_ball_of_sq_add_sq_lt_one hu)).1,
    chordRadius, show (1 : ℝ) - u 0 ^ 2 - u 1 ^ 2 = 1 - (u 0 ^ 2 + u 1 ^ 2) by ring]
  rfl

/-- **A quotient with the fibres of the gluing becomes a filling on the connecting manifold.** -/
theorem exists_squashed_filling (hH : Y.IsFoldedData θ e D D' P glue)
    (hW : D.IsConnectingManifold W j) (hW' : D'.IsConnectingManifold W' j') {ν δ : ℝ}
    (hν : 0 < ν) (hδ : 0 < δ) (hvert : Y.IsCapVertical κ' W' j' ν δ)
    (G₀ : DecoratedCobordism DecoratedSurface.empty D.surface)
    {Q : W'.carrier → G₀.toBordismB.carrier} (hQc : Continuous Q) (hQs : Surjective Q)
    (hQfib : ∀ z z', Q z = Q z' ↔
      z = z' ∨ ∃ s s', z = W'.outEnd s ∧ z' = W'.outEnd s' ∧ P.Identified s s')
    (hQout : ∀ y, ∃ s ∉ P.openCaps,
      glue s = y ∧ Q (W'.outEnd s) = G₀.toBordismB.outEnd y)
    (hQreg : ∀ x ∈ G₀.graph.support, x ∉ (𝓡∂ (2 + 1)).boundary G₀.toBordismB.carrier →
      (∃ z, (𝓡∂ (2 + 1)).IsInteriorPoint z ∧ Q z = x ∧
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ Q z) ∨
      ∃ (i : Fin P.num) (u : EuclideanSpace ℝ (Fin 2))
        (g : ℝ × EuclideanSpace ℝ (Fin 2) → G₀.toBordismB.carrier),
        u 0 ^ 2 + u 1 ^ 2 < 1 / 2 ∧ g (0, u) = x ∧
          IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ g (0, u) ∧
          ∀ᶠ p in 𝓝 ((0 : ℝ), u), ∀ b, 0 ≤ side b * p.1 →
            g p = Q (W'.outCollar (halfLineMk (side b * p.1), P.capCoord i b p.2)))
    (hmarks : ∀ p ∈ D.surface.marks, ∃ ρ > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ σ, 0 ≤ σ → σ < ρ →
      ∃ z, Q z = G₀.toBordismB.outCollar (halfLineMk σ, y) ∧
        Y.squashRegion S κ κ' m (j' z) = j (W.outCollar (halfLineMk σ, y))) :
    ∃ (E : G₀.toBordismB.carrier ≃ₜ W.carrier)
      (G : CobordismGraph (S := DecoratedSurface.empty) (S' := D.surface) W),
      (∀ z, j (E (Q z)) = Y.squashRegion S κ κ' m (j' z)) ∧
      G₀.IsDiffeomorphic ⟨W, G, G₀.weight⟩ ∧ G.figure = G₀.graph.figure.map E := by
  obtain ⟨π, hπc, hπs, hπ, hπfib, hπreg, hπout⟩ := hd.exists_squashMap hH hW hW'
  set E₀ : G₀.toBordismB.carrier → W.carrier := fun x => π (surjInv hQs x) with hE₀
  have hEQ : ∀ z, E₀ (Q z) = π z := fun z =>
    (hπfib _ _).2 ((hQfib _ _).1 (surjInv_eq hQs (Q z)))
  have hEc : Continuous E₀ :=
    (hQc.isClosedMap.isQuotientMap hQc hQs).continuous_iff.2
      (by rw [show E₀ ∘ Q = π from funext hEQ]; exact hπc)
  have hEb : Bijective E₀ := by
    refine ⟨fun x x' hxx => ?_, fun u => ?_⟩
    · have := (hQfib _ _).2 ((hπfib _ _).1 hxx)
      rwa [surjInv_eq hQs, surjInv_eq hQs] at this
    · obtain ⟨z, rfl⟩ := hπs u
      exact ⟨Q z, hEQ z⟩
  let E : G₀.toBordismB.carrier ≃ₜ W.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective E₀ hEb) hEc
  have hE : ∀ x, E x = E₀ x := fun _ => rfl
  have hEj : ∀ z, j (E (Q z)) = Y.squashRegion S κ κ' m (j' z) := fun z => by
    rw [hE, hEQ, hπ]
  have hout : ∀ y, E (G₀.toBordismB.outEnd y) = W.outEnd y := fun y => by
    obtain ⟨s, hs, rfl, hsy⟩ := hQout y
    rw [← hsy, hE, hEQ, hπout s hs]
  obtain ⟨lam, hlam, -, δ₁, hδ₁, hdepth⟩ := hd.exists_depth
  have hreg : ∀ x ∈ G₀.graph.support, x ∉ (𝓡∂ (2 + 1)).boundary G₀.toBordismB.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ E x := by
    intro x hx hxb
    rcases hQreg x hx hxb with ⟨z, hz, rfl, hQz⟩ | ⟨i, u, g, hu, rfl, hg, hgQ⟩
    · exact isLocalDiffeomorphAt_of_eventually_comp_eq hQz (hπreg z hz)
        (Eventually.of_forall fun v => (hE _).trans (hEQ v))
    set K : ℝ := lam * ν
    -- the coordinates of the squashed disc
    set L : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ := fun p => (p.2 0, p.2 1, -(K * p.1))
    have hKpos : 0 < K := mul_pos hlam hν
    have hu1 : u 0 ^ 2 + u 1 ^ 2 < 1 := by linarith
    have hq0 : L (0, u) ∈ openBallPart (stripHeights r) :=
      ⟨show u 0 ^ 2 + u 1 ^ 2 + (-(K * 0)) ^ 2 < 1 by simpa using hu1,
        show |(-(K * 0))| < r by simpa using hd.collar.width.1⟩
    have hL : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ L (0, u) := by
      let inv : ℝ × ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 2) := fun q =>
        (-q.2.2 / K, !₂[q.1, q.2.1])
      refine isLocalDiffeomorphAt_of_inverseOn (g := inv) isOpen_univ isOpen_univ
        (fun p _ => ⟨mem_univ _, Prod.ext ?_ ?_, ?_⟩)
        (fun q _ => ⟨mem_univ _, ?_, ?_⟩) (mem_univ _)
      · show -(-(K * p.1)) / K = p.1
        field_simp
      · ext k'
        fin_cases k' <;> simp [inv, L]
      · have h0 : ∀ k' : Fin 2, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 k') p := fun k' =>
          (EuclideanSpace.proj (𝕜 := ℝ) k').contDiff.contMDiff.contMDiffAt.comp p contMDiffAt_snd
        exact (h0 0).prodMk_space ((h0 1).prodMk_space
          ((contMDiffAt_const.mul contMDiffAt_fst).neg))
      · show L (inv q) = q
        refine Prod.ext (by simp [inv, L]) (Prod.ext (by simp [inv, L]) ?_)
        show -(K * (-q.2.2 / K)) = q.2.2
        field_simp
      · refine (show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => -q.2.2 / K by fun_prop).contMDiff.contMDiffAt
          |>.prodMk ?_
        refine (?_ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => !₂[q.1, q.2.1]).contMDiff.contMDiffAt
        refine contDiff_piLp' 2 fun k' => ?_
        fin_cases k' <;> simp <;> fun_prop
    set T : ℝ × EuclideanSpace ℝ (Fin 2) → X.carrier × ℝ :=
      lensPoint (f ∘ flatCoord) κ ∘ L
    have hT : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ T (0, u) :=
      hL.comp _ _ (hd.strip.isLocalDiffeomorphAt_lensPoint hd.defining.contMDiff.continuous hq0)
    have heq : ∀ᶠ p in 𝓝 ((0 : ℝ), u), j (E (g p)) = T p := by
      have ho : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin 2) |
          p.2 0 ^ 2 + p.2 1 ^ 2 < 1 / 2 ∧ |p.1| < min δ (δ₁ / ν)} :=
        (isOpen_lt (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 ^ 2 + p.2 1 ^ 2)
          (by fun_prop) continuous_const).inter
          (isOpen_lt (continuous_fst.abs) continuous_const)
      filter_upwards [hgQ, ho.mem_nhds ⟨hu, by simpa using lt_min hδ (div_pos hδ₁ hν)⟩]
        with p hp hp'
      obtain ⟨hw, hσ⟩ := hp'
      obtain ⟨b, hb⟩ : ∃ b, 0 ≤ side b * p.1 := by
        rcases le_total 0 p.1 with h | h
        exacts [⟨true, by simpa [side] using h⟩, ⟨false, by simpa [side] using h⟩]
      have habs : side b * p.1 ≤ |p.1| := by
        rcases side_eq b with h | h <;> rw [h] <;>
          linarith [le_abs_self p.1, neg_le_abs p.1]
      have hσδ : side b * p.1 ∈ Icc 0 δ :=
        ⟨hb, (habs.trans hσ.le).trans (min_le_left _ _)⟩
      have hσ₁ : ν * (side b * p.1) ∈ Icc 0 δ₁ := by
        refine ⟨mul_nonneg hν.le hb, ?_⟩
        have := (habs.trans hσ.le).trans (min_le_right _ _)
        rwa [le_div_iff₀' hν] at this
      have hw1 : p.2 0 ^ 2 + p.2 1 ^ 2 < 1 := by linarith
      rw [hp b hb, hEj, hvert _ hσδ b (p.2 0) (p.2 1) hw.le _ (hd.incl_capCoord hH i b hw1),
        (hdepth b _ _ _ hw.le hσ₁).2]
      refine congrArg _ (Prod.ext rfl (Prod.ext rfl ?_))
      show -(side b * (lam * (ν * (side b * p.1)))) = -(lam * ν * p.1)
      rcases side_eq b with h | h <;> rw [h] <;> ring
    have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (E (g (0, u))) :=
      (IsFitted.isInteriorPoint_iff_sq_lt hW).2 (by
        rw [heq.self_of_nhds]
        exact (hd.strip.lensPoint_mem_open hq0).2)
    refine isLocalDiffeomorphAt_of_comp_left hW.injective
      (IsFitted.isLocalDiffeomorphAt_of_interior hW hint) ?_
    exact isLocalDiffeomorphAt_of_eventually_comp_eq hg hT heq
  obtain ⟨G, hG, hfig⟩ := exists_filling_of_homeomorph G₀ W E hout hreg (fun p hp => by
    obtain ⟨ρ, hρ, hev⟩ := hmarks p hp
    refine ⟨ρ, hρ, hev.mono fun y hy σ h0 h1 => ?_⟩
    obtain ⟨z, hz, hzj⟩ := hy σ h0 h1
    rw [← hz]
    exact hW.injective ((hEj z).trans hzj)) fun x => by
      obtain ⟨y, hy⟩ := hW.exists_outEnd_mem_connectedComponent (E x)
      refine ⟨y, ?_⟩
      have h1 := E.symm.continuous.image_connectedComponent_subset (E x)
        (mem_image_of_mem _ hy)
      rwa [← hout, E.symm_apply_apply, E.symm_apply_apply] at h1
  exact ⟨E, G, hEj, hG, hfig⟩

end IsSquashData

end IntervalCut

end DefectTQFT.FRS

end

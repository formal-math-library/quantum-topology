/-
Insides about a critical point of a layered window are rigid.
-/
import Canon.FoamCategories.Ball.Proofs.HeldRigidity
import Canon.FoamCategories.Ball.Proofs.HeldLayered.FinalPair
import Canon.FoamCategories.Ball.Proofs.HeldLayered.HybridArcs
import Canon.FoamCategories.Ball.Proofs.HeldLayered.Straightened
import Canon.FoamCategories.Ball.Proofs.HeldLayered.Twisted
import Canon.FoamCategories.Ball.Proofs.HeldLayered.TwistedSlice

/-!
# Rigidity over layered Morse windows

The slices at the two times have arcs through the ends with common slots, with a circle at one side
of an extremum.  A circle at the last time is freed, the last slice is twisted so that over a larger
disc both insides meet the rim in the common slots, and there both straighten to plain arcs: the
chains of these are nested and differ by one loop or by one exchange of ends, which makes them
rigid in the degree that is passed.

## Main results

* `FloerLinks.LocalMaps.hasLayeredRigidity`: **rigidity over layered Morse windows.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open FloerLinks.HeldLayered

/-- Whether a leg is below another depends on the order and the directions of the arcs alone. -/
theorem legBelow_eq_of_dir {L L' : Canon.Link} {c c' : ℝ × ℝ} {r r' : ℝ} {m n : ℕ}
    (A : L.DescendingArcs c r m) (B : L'.DescendingArcs c' r' m) (h : B.dir = A.dir)
    (σ : Fin n ≃ Fin m × Bool) (i l : Fin n) : B.legBelow σ i l = A.legBelow σ i l := by
  simp only [Canon.Link.DescendingArcs.legBelow, Canon.Link.DescendingArcs.legTable, h]

/-- Arcs whose ends are in unlinked slots have unlinked ends. -/
theorem hasUnlinkedEnds_of_slots {L : Canon.Link} {c : ℝ × ℝ} {r : ℝ} {m n : ℕ}
    (A : L.DescendingArcs c r m) {e : Fin n → Canon.PictureEnd} {σ : Fin n ≃ Fin m × Bool}
    {p : Equiv.Perm (Fin n)} (he : L.IsRimList c r e)
    (hσ : ∀ i, e (p i) = (L.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2))
    (hlink : Canon.Link.DescendingArcs.IsUnlinked fun x => ((p (σ.symm x) : ℕ) : ℝ)) :
    HasUnlinkedEnds A :=
  ⟨n, e, p.symm.trans σ, he, fun i => by simpa using hσ (p.symm i), hlink⟩

/-- At a leg crossing the slots exchange the order of the ends. -/
theorem swapped_of_crossing {n : ℕ} {p : Equiv.Perm (Fin n)} {i l : Fin n} (hne : i ≠ l)
    (h : i < l ↔ p l < p i) : p i < p l ↔ l < i := by
  rcases lt_or_gt_of_ne hne with g | g
  · exact iff_of_false (h.1 g).asymm g.asymm
  · exact iff_of_true ((lt_or_gt_of_ne (p.injective.ne hne)).resolve_right fun f => g.asymm (h.2 f))
      g

section Cases

variable {N : ℕ} {c o : ℝ × ℝ} {r ρ : ℝ} {m₀ m n : ℕ} {U V : Canon.DrawnDiagram}
  {A₀ : Drawn U.link} {A : Drawn V.link} {E : GlFoam.DrawnDiagram}
  {e e' : Fin n → Canon.PictureEnd}

variable (hC : HasComparisons N) (hL : HasLocalComparisons N) (hA : HasAdaptedDrawings)
  (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N) (hM : HasMoveEquivs N) (hN : 0 < N)
  (hO : HasApartPassing N) (K : U.link.RimCarry V.link c r)
  (he' : V.link.IsRimList c r e') (hends : ∀ j, K.space (e j).1 = (e' j).1)
  (hchart : ∀ j, A.chart (A₀.chart.symm (planeProj (e j).1)) = planeProj (e' j).1) (hρ : 0 < ρ)
  (hdisc₀ : A₀.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
  (hdisc : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
  (hfit : FitsDisc A₀.diagram (Canon.roundDisc o ρ) m₀)
  (hplain : ∀ x : Fin A₀.diagram.numCrossings, m₀ ≤ (x : ℕ) →
    FoamCat.corners A₀.diagram x ⊆ interior (Canon.roundDisc o ρ))
  (hrimE : TouchesRimAtEnds E (Canon.roundDisc o ρ))
  (hrim : TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ))
  (hag : AgreeOutside E A.diagram (Canon.roundDisc o ρ) m)
  (hin : SameInside A₀.diagram E (Canon.roundDisc o ρ) m₀ m)

include hC hL hA hT hR hM hN hO K he' hends hchart hρ hdisc₀ hdisc hfit hplain hrimE hrim
  hag hin

/-- **Rigidity about a saddle.** -/
theorem isRigidAt_of_saddleArcs (hflags : ∀ j, (e j).2 = (e' j).2) {k k' : ℕ}
    (AU : U.link.DescendingArcs c r k)
    (σ : Fin n ≃ Fin k × Bool) (AV : V.link.DescendingArcs c r k') (σ' : Fin n ≃ Fin k' × Bool)
    (hσ : ∀ i, e i = (U.link.curve (AU.comp (σ i).1) (AU.endParam (σ i)), (σ i).2))
    (hσ' : ∀ i, e' i = (V.link.curve (AV.comp (σ' i).1) (AV.endParam (σ' i)), (σ' i).2))
    {p : Equiv.Perm (Fin n)} (hp : CommonSlots AU AV σ σ' p) {key : Fin n → ℕ} {lev : ℕ}
    {side : Fin n → Bool}
    (hpair : IsSaddlePairing σ σ' key lev side ∨ IsSaddlePairing σ' σ key lev side)
    (hcrU : Adapted.CrossesRim (Knot.Link.ofPeriodOne U.link (Equiv.refl _)) c r) :
    TangleMaps.IsRigidAt N E A.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * -1) := by
  have hflag : ∀ i, (σ' i).2 = (σ i).2 := fun i => by
    have h := hflags i
    rw [hσ, hσ'] at h
    exact h.symm
  obtain ⟨Y, T, r₁, B, a, b, e'', e₁, hlt, hfine, hreg, hwin, hgen, ⟨AY⟩, hdir, hcore, he'',
    hY'', hmot, he₁, hY₁, hlegs⟩ := exists_twistedSlice AV σ' he' hσ' p
  refine isRigidAt_of_twisted hC hL hA hT hR hM hN hO hfine hreg hwin.toIsWindow hgen K hcrU he'
    hends hchart hρ hdisc₀ hdisc hfit hplain hrimE hrim hag hin he'' hmot
    fun M Ed B' m' J hMgen hMin hMout hJ htw => ?_
  obtain ⟨A₁, -, -, hM₁, hA₁⟩ := exists_hybridArcs AU B J hlt hMin hMout hcore σ σ' hflag
    (fun i => by
      have h := hJ i
      rw [hσ, hY''] at h
      exact h)
    (fun i l hne s hs u hu hsh hb => by
      obtain ⟨hord, hlow⟩ := hlegs i l hne s hs u hu hsh
      refine hlow ?_
      rw [legBelow_eq_of_dir AV B hdir, ← hp.below_eq i l hne (swapped_of_crossing hne hord)]
      exact hb)
    he₁ fun i => by rw [hY₁, hflag]
  obtain ⟨D, hD⟩ := hMgen.exists_isProjectionOf
  obtain ⟨W⟩ := hD.nonempty_drawing
  obtain ⟨M₀, S, KM, AM, hfM, hrM, hcM, ⟨rM, hrM₀, hrMlt, hagM⟩, hKM, -, hendM,
      hplM⟩ :=
    exists_straightColumn (X := ⟨M, D, W⟩) A₁ (hasUnlinkedEnds_of_slots A₁ hM₁ hA₁ hp.unlinked)
  obtain ⟨Y₀, S', KY, AY₀, hfY, hrY, hcY, ⟨rY, hrY₀, hrYlt, hagY⟩, hKY, -, hendY,
      hplY⟩ :=
    exists_straightColumn B (hasUnlinkedEnds_of_slots B he₁ hY₁ hp.unlinked')
  refine isRigidAt_of_straightened hC hL hA hT hR hM hN (M := ⟨M, D, W⟩) htw hlt hMout.symm
    (crossesRim_of_descendingArcs AY) hfM hrM hcM
    (hagM.mono (openRoundDisc_compl_subset hrM₀ hrMlt)) hKM hfY hrY hcY
    (hagY.mono (openRoundDisc_compl_subset hrY₀ hrYlt)) hKY fun E₀ B₀ o₁ ρ₁ n₁ htw₀ => ?_
  refine htw₀.isRigidAt_saddle hN AM hplM AY₀ hplY he₁ (σ := p.symm.trans σ)
    (σ' := p.symm.trans σ') (fun i => ?_) (fun i => ?_) hp.unlinked
    (hpair.imp (fun h => h.comp_perm p.symm) fun h => h.comp_perm p.symm)
  · obtain ⟨i, rfl⟩ := p.surjective i
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hendM]
    exact hA₁ i
  · obtain ⟨i, rfl⟩ := p.surjective i
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hendY]
    exact hY₁ i

/-- **Rigidity after a birth**: the circle at the last time. -/
theorem isRigidAt_of_birthArcs {k : ℕ} (AU : U.link.DescendingArcs c r k)
    (σ : Fin n ≃ Fin k × Bool) (C : V.link.CircledArcs c r k)
    (heC : (V.link.without C.circle).IsRimList c r e')
    (hσ : ∀ i, e i = (U.link.curve (AU.comp (σ i).1) (AU.endParam (σ i)), (σ i).2))
    (hσ' : ∀ i, e' i = ((V.link.without C.circle).curve (C.arcs.comp (σ i).1)
      (C.arcs.endParam (σ i)), (σ i).2))
    {p : Equiv.Perm (Fin n)} (hp : CommonSlots AU C.arcs σ σ p)
    (hcrU : Adapted.CrossesRim (Knot.Link.ofPeriodOne U.link (Equiv.refl _)) c r) :
    TangleMaps.IsRigidAt N E A.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * 1) := by
  have hr := C.radius_pos
  -- free the circle
  obtain ⟨H, S₁, KH, CH, ρ₀, hfH, hrgH, hcH, ⟨rH, hrH₀, hrHlt, hagH⟩, hKH, hdH, heCH, hσH, -, -,
    hcircH, -, -, hfreeH, -⟩ := exists_freedColumn C σ heC hσ' p hp.unlinked'
  refine isRigidAt_of_freed hC hL hA hT hR hM hfH hrgH hcH
    (hagH.mono (openRoundDisc_compl_subset hrH₀ hrHlt)) hKH
    ⟨hρ, hag.symm.trans hag, hrim, hrim, hdisc, hdisc, eqOn_refl _ _⟩ fun A' hA' => ?_
  obtain ⟨K₀, hK₀⟩ := Canon.Link.RimCarry.exists_of_agreesOn_off hrH₀ hrHlt hagH.symm
  obtain ⟨K₁, hK₁⟩ := K.exists_trans K₀ hr
  have heH : H.link.IsRimList c r e' := hagH.symm.isRimList he' fun P hP =>
    openRoundDisc_compl_subset hrH₀ hrHlt hP.2
  obtain ⟨Y, T, r₁, B, a, b, e'', e₁, hlt, hfine, hreg, hwin, hgen, ⟨AY⟩, hcirc, -, hdir, hcore,
    he'', hY'', hmot, he₁, hY₁, hlegs⟩ := exists_twistedSlice_circled CH
      (fun i s u hi h => hfreeH i s hi (h ▸ le_of_lt (α := ℝ) (hcircH u))) σ
      heCH hσH p
  have hcircY : ∀ s, Y.link.shadow B.circle s ∈ Canon.openRoundDisc c r := fun s => by
    rw [show Y.link.shadow B.circle s = H.link.shadow CH.circle s by
      simp only [Canon.Link.shadow, hcirc]]
    exact CH.mem_open s
  have hneY : ∀ s, Y.link.sqDist c B.circle s ≠ r ^ 2 := fun s => (hcircY s).ne
  refine isRigidAt_of_twisted hC hL hA hT hR hM hN hO hfine hreg hwin hgen K₁ hcrU heH
    (fun j => by rw [hK₁, hK₀, hends]) (fun j => ?_) hρ hdisc₀ hA'.chart_disc hfit hplain hrimE
    hA'.rim (hag.trans hA'.agree.symm) hin ((Canon.Link.isRimList_without_iff hneY).1 he'') hmot
    fun M Ed B' m' J hMgen hMin hMout hJ htw => ?_
  · refine (hA'.eqOn fun hx => ?_).trans (hchart j)
    have hout : planeProj (e' j).1 ∉ Canon.openRoundDisc c r := he'.notMem_openRoundDisc j
    refine hout ?_
    rw [← hchart j]
    exact (chart_mem_open_iff hA'.isSelfAdapted_snd hr _).2
      (lt_mem_interior hx)
  obtain ⟨A₁, -, -, hM₁, hA₁⟩ := exists_hybridArcs AU B.arcs J hlt hMin
    (hMout.without fun s h => h (hcircY s)) hcore σ σ (fun _ => rfl)
    (fun i => by
      have h := hJ i
      rw [hσ, hY''] at h
      exact h)
    (fun i l hne s hs u hu hsh hb => by
      obtain ⟨hord, hlow⟩ := hlegs i l hne s hs u hu hsh
      refine hlow ?_
      rw [legBelow_eq_of_dir C.arcs B.arcs (hdir.trans hdH),
        ← hp.below_eq i l hne (swapped_of_crossing hne hord)]
      exact hb)
    he₁ hY₁
  obtain ⟨D, hD⟩ := hMgen.exists_isProjectionOf
  obtain ⟨W⟩ := hD.nonempty_drawing
  obtain ⟨M₀, S, KM, AM, hfM, hrM, hcM, ⟨rM, hrM₀, hrMlt, hagM⟩, hKM, -, hendM,
      hplM⟩ :=
    exists_straightColumn (X := ⟨M, D, W⟩) A₁ (hasUnlinkedEnds_of_slots A₁ hM₁ hA₁ hp.unlinked)
  obtain ⟨Y₀, S', KY, CY, ρY, hfY, hrY, hcY, ⟨rY, hrY₀, hrYlt, hagY⟩, hKY, -, -, hσY, -, -,
      hcircY₀, hsimpY, -, hfreeY, hplY⟩ :=
    exists_freedColumn B (p.symm.trans σ) he₁ (fun i => by simpa using hY₁ (p.symm i)) 1
      (by simpa using hp.unlinked')
  refine isRigidAt_of_straightened hC hL hA hT hR hM hN (M := ⟨M, D, W⟩) htw hlt hMout.symm
    (crossesRim_of_circledArcs AY) hfM hrM hcM
    (hagM.mono (openRoundDisc_compl_subset hrM₀ hrMlt)) hKM hfY hrY hcY
    (hagY.mono (openRoundDisc_compl_subset hrY₀ hrYlt)) hKY fun E₀ B₀ o₁ ρ₁ n₁ htw₀ => ?_
  refine htw₀.isRigidAt_extremum hN AM hplM CY (hplY rfl) hsimpY (fun j s _ u h => ?_) he₁
    (σ := p.symm.trans σ) (fun i => ?_) hσY hp.unlinked
  · exact hfreeY _ s (Y₀.link.withoutIndex_ne _ _) (by
      show (Y₀.link.without CY.circle).shadow _ s ∈ _
      rw [h]
      exact le_of_lt (α := ℝ) (hcircY₀ u))
  · obtain ⟨i, rfl⟩ := p.surjective i
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hendM]
    exact hA₁ i

/-- **Rigidity after a death**: the circle at the first time. -/
theorem isRigidAt_of_deathArcs {k : ℕ} (C : U.link.CircledArcs c r k)
    (σ : Fin n ≃ Fin k × Bool) (AV : V.link.DescendingArcs c r k)
    (hσ : ∀ i, e i = ((U.link.without C.circle).curve (C.arcs.comp (σ i).1)
      (C.arcs.endParam (σ i)), (σ i).2))
    (hσ' : ∀ i, e' i = (V.link.curve (AV.comp (σ i).1) (AV.endParam (σ i)), (σ i).2))
    {p : Equiv.Perm (Fin n)} (hp : CommonSlots C.arcs AV σ σ p)
    (hcrU : Adapted.CrossesRim (Knot.Link.ofPeriodOne U.link (Equiv.refl _)) c r) :
    TangleMaps.IsRigidAt N E A.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * 1) := by
  obtain ⟨Y, T, r₁, B, a, b, e'', e₁, hlt, hfine, hreg, hwin, hgen, ⟨AY⟩, hdir, hcore, he'',
    hY'', hmot, he₁, hY₁, hlegs⟩ := exists_twistedSlice AV σ he' hσ' p
  refine isRigidAt_of_twisted hC hL hA hT hR hM hN hO hfine hreg hwin.toIsWindow hgen K hcrU he'
    hends hchart hρ hdisc₀ hdisc hfit hplain hrimE hrim hag hin he'' hmot
    fun M Ed B' m' J hMgen hMin hMout hJ htw => ?_
  obtain ⟨C₁, -, -, hM₁, hA₁⟩ := exists_hybridArcs_circled C B J hlt hMin hMout hcore σ
    σ (fun _ => rfl)
    (fun i => by
      have h := hJ i
      rw [hσ, hY''] at h
      exact h)
    (fun i l hne s hs u hu hsh hb => by
      obtain ⟨hord, hlow⟩ := hlegs i l hne s hs u hu hsh
      refine hlow ?_
      rw [legBelow_eq_of_dir AV B hdir, ← hp.below_eq i l hne (swapped_of_crossing hne hord)]
      exact hb)
    he₁ hY₁
  obtain ⟨D, hD⟩ := hMgen.exists_isProjectionOf
  obtain ⟨W⟩ := hD.nonempty_drawing
  obtain ⟨M₀, S, KM, CM, ρM, hfM, hrM, hcM, ⟨rM, hrM₀, hrMlt, hagM⟩, hKM, -, -, hσM, -, -,
      hcircM, hsimpM, -, hfreeM, hplM⟩ :=
    exists_freedColumn (X := ⟨M, D, W⟩) C₁ (p.symm.trans σ) hM₁
      (fun i => by simpa using hA₁ (p.symm i)) 1 (by simpa using hp.unlinked)
  obtain ⟨Y₀, S', KY, AY₀, hfY, hrY, hcY, ⟨rY, hrY₀, hrYlt, hagY⟩, hKY, -, hendY,
      hplY⟩ :=
    exists_straightColumn B (hasUnlinkedEnds_of_slots B he₁ hY₁ hp.unlinked')
  refine isRigidAt_of_straightened hC hL hA hT hR hM hN (M := ⟨M, D, W⟩) htw hlt hMout.symm
    (crossesRim_of_descendingArcs AY) hfM hrM hcM
    (hagM.mono (openRoundDisc_compl_subset hrM₀ hrMlt)) hKM hfY hrY hcY
    (hagY.mono (openRoundDisc_compl_subset hrY₀ hrYlt)) hKY fun E₀ B₀ o₁ ρ₁ n₁ htw₀ => ?_
  refine htw₀.isRigidAt_extremum' hN CM (hplM rfl) hsimpM (fun j s _ u h => ?_) AY₀ hplY he₁
    (σ := p.symm.trans σ) hσM (fun i => ?_) hp.unlinked
  · exact hfreeM _ s (M₀.link.withoutIndex_ne _ _) (by
      show (M₀.link.without CM.circle).shadow _ s ∈ _
      rw [h]
      exact le_of_lt (α := ℝ) (hcircM u))
  · obtain ⟨i, rfl⟩ := p.surjective i
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hendY]
    exact hY₁ i

end Cases

/-- **Rigidity over layered Morse windows.** -/
theorem hasLayeredRigidity {N : ℕ} (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hM : HasMoveEquivs N) (hN : 0 < N) (hO : HasApartPassing N) : HasLayeredRigidity N := by
  intro L₀ L₁ G c r a b d e _ _ _ hwin hd he U V hU hV A₀ A E o ρ m₀ m hρ hdisc₀ hdisc hfollow
    hfit hplain _ hrimE hrim hag hin
  obtain ⟨n, eU, eV, heU, heV, hmot, hchart⟩ := hfollow
  obtain ⟨K, hK⟩ := hwin.toIsWindow.exists_rimCarry hU hV
  have hends : ∀ j, K.space (eU j).1 = (eV j).1 := fun j => by
    obtain ⟨-, ξ, hξ, ha, hb, hmem⟩ := hmot j
    rw [← ha, ← hb]
    exact hK ξ hξ hmem
  have hflags : ∀ j, (eU j).2 = (eV j).2 := fun j => (hmot j).1
  have hcrU := Adapted.crossesRim_of_rim hwin.radius_pos hwin.rim_transverse hwin.rim_injective
    (left_mem_Icc.2 hwin.lt.le) hU
  obtain ⟨q, hq, hnd, -⟩ := hwin.exists_critical
  obtain rfl : e = d := by
    rcases he with ⟨h, -⟩ | ⟨-, h⟩
    exacts [absurd hnd.1 (h q hq), h]
  rcases hd q hq hnd.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have hext := fun p hp hc => ((hd p hp hc).resolve_right fun h => absurd h.1 (by norm_num)).2
    obtain ⟨k, σ, p, ⟨AU, C, heC, hσ, hσ', hp⟩ | ⟨C, AV, -, hσ, hσ', hp⟩⟩ :=
      hwin.exists_extremumArcs hext hU hV heU heV hmot
    · exact isRigidAt_of_birthArcs hC hL hA hT hR hM hN hO K heV hends hchart hρ hdisc₀
        hdisc hfit hplain hrimE hrim hag hin AU σ C heC hσ hσ' hp hcrU
    · exact isRigidAt_of_deathArcs hC hL hA hT hR hM hN hO K heV hends hchart hρ hdisc₀
        hdisc hfit hplain hrimE hrim hag hin C σ AV hσ hσ' hp hcrU
  · have hsad := fun p hp hc => ((hd p hp hc).resolve_left fun h => absurd h.1 (by norm_num)).2
    obtain ⟨k, k', AU, σ, AV, σ', p, key, lev, side, hσ, hσ', hp, hpair⟩ :=
      hwin.exists_saddleArcs hsad hU hV heU heV hmot
    exact isRigidAt_of_saddleArcs hC hL hA hT hR hM hN hO K heV hends hchart hρ hdisc₀
      hdisc hfit hplain hrimE hrim hag hin hflags AU σ AV σ' hσ hσ' hp hpair hcrU

end FloerLinks.LocalMaps

end

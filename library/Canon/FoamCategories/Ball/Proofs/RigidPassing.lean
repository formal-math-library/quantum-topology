/-
Rigidity of two diagrams over a disc passes morphisms apart from it.
-/
import Canon.FoamCategories.Ball.Proofs.ApartHeld
import Canon.FoamCategories.Ball.Proofs.LocalEquivs
import Canon.FoamCategories.Ball.Proofs.RigidSlices
import Canon.FoamCategories.Ball.Proofs.TwinExtensions
import Canon.Lemmas.FloerLinks.Locality.RootPowers
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowStretches

/-!
# Rigidity passes morphisms apart

The tangle maps from a diagram to the drawing of a slice pass a monomorphism behind them that is
made apart from the disc: afterwards the same pieces make tangle maps with one root value.  So
two such maps that become homotopic are homotopic.  Only the second diagram has to move by an
isotopy; the first need only draw a link that is that of the second near the rim and outside.

## Main results

* `FloerLinks.LocalMaps.isRigidAt_of_passesDisc`: **rigidity comes back past a monomorphism
  apart from the disc.**
* `FloerLinks.LocalMaps.exists_apartSteps`: an isotopy apart is cut into small columns.
* `FloerLinks.LocalMaps.isRigidAt_of_isotopy_apart`: **rigidity comes back along an isotopy
  apart.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {N : ℕ} {E A E₂ B : GlFoam.DrawnDiagram} {U : Set (ℝ × ℝ)} {m m₂ : ℕ} {d : ℤ}

/-- **Rigidity comes back past a monomorphism apart from the disc.** -/
theorem isRigidAt_of_passesDisc (hN : 0 < N)
    {ε : (⟨E⟩ : FoamKom N) ⟶ ⟨E₂⟩} {χ : (⟨A⟩ : FoamKom N) ⟶ ⟨B⟩} [Mono χ]
    (hag₂ : AgreeOutside E₂ B U m₂) (hinE : SameInside E E₂ U m m₂)
    (hinA : SameInside A B U m m₂) (hpass : PassesDisc N U m m₂ ε χ)
    (h : TangleMaps.IsRigidAt N E₂ B U m₂ d) : TangleMaps.IsRigidAt N E A U m d := by
  intro p f g hf hg hfp hgp
  have key : ∀ {k : GradedChainMap N E A d}, TangleMaps.IsTangleMap U m k →
      TangleMaps.IsRootNormal p k → ∃ (k' : GradedChainMap N E₂ B d) (q : ℤ),
        TangleMaps.IsTangleMap U m₂ k' ∧ TangleMaps.IsRootNormal q k' ∧
          2 * q - 2 * p =
            (((B.resolution (RootValue.orientedState B)).circlesOf Finset.univ : ℤ) -
                (E₂.resolution (RootValue.orientedState E₂)).circlesOf Finset.univ) -
              (((A.resolution (RootValue.orientedState A)).circlesOf Finset.univ : ℤ) -
                (E.resolution (RootValue.orientedState E)).circlesOf Finset.univ) ∧
          FoamKom.homMk (X := (⟨E⟩ : FoamKom N)) (Y := ⟨A⟩) k ≫ χ =
            ε ≫ FoamKom.homMk (X := (⟨E₂⟩ : FoamKom N)) (Y := ⟨B⟩) k' := by
    rintro k ⟨hag, tf, hk, hterms⟩ hkp
    obtain ⟨k', hk', e⟩ := hpass d k tf hk hterms
    obtain ⟨q, hq, hkq⟩ :=
      Locality.exists_isRootNormal_of_sameInside hN hag hag₂ hinE hinA hk hk' hkp
    exact ⟨k', q, .of_sameInside hag₂ hinE hinA hterms hk', hkq, hq, e⟩
  obtain ⟨f', q, hf', hfq, hq, ef⟩ := key hf hfp
  obtain ⟨g', q', hg', hgq, hq', eg⟩ := key hg hgp
  obtain rfl : q = q' := by omega
  refine (FoamKom.homMk_eq_iff (X := (⟨E⟩ : FoamKom N)) (Y := ⟨A⟩)).1 ?_
  rw [← cancel_mono χ, ef, eg,
    (FoamKom.homMk_eq_iff (X := (⟨E₂⟩ : FoamKom N)) (Y := ⟨B⟩)).2 (h q f' g' hf' hg' hfq hgq)]

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}

/-- A surface without critical points in general position over a disc during the interval is cut
there into small elementary columns of degree zero apart from the disc. -/
theorem exists_apartSteps (hT : T.IsFine) (hw : T.IsWindow c r a b)
    (hreg : ∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p)
    (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ (Canon.roundDisc c r))
    (ha : T.IsGenericOver a univ) (hb : T.IsGenericOver b univ) {δ : ℝ} (hδ : 0 < δ) :
    Relation.ReflTransGen (fun u v => a ≤ u ∧ v ≤ b ∧ ∃ (x : ℝ × ℝ) (r' : ℝ),
      Disjoint (Canon.roundDisc x r') (Canon.roundDisc c r) ∧ T.IsElementaryColumn x r' u v 0 ∧
        T.IsSmallColumn δ 0 x r' u v) a b := by
  obtain ⟨x, r', hr', hr'δ, hdisj, hmiss⟩ : ∃ (x : ℝ × ℝ) (r' : ℝ), 0 < r' ∧ r' < δ ∧
      Disjoint (Canon.roundDisc x r') (Canon.roundDisc c r) ∧
        ∀ p ∈ T.carrier, Canon.shadowPoint p ∉ Canon.roundDisc x r' := by
    obtain ⟨R, hR⟩ := T.isCompact.isBounded.exists_norm_le
    have hR0 := abs_nonneg R
    have hc := abs_nonneg c.1
    have hr := hw.radius_pos.le
    refine ⟨(|R| + |c.1| + r + 3, 0), min 1 (δ / 2), lt_min one_pos (half_pos hδ),
      (min_le_right _ _).trans_lt (half_lt_self hδ), disjoint_left.2 fun z hz hz' => ?_,
      fun p hp hz => ?_⟩
    all_goals
      have h₁ : (min (1 : ℝ) (δ / 2)) ^ 2 ≤ 1 :=
        pow_le_one₀ (le_min zero_le_one (half_pos hδ).le) (min_le_left _ _)
      simp only [Canon.roundDisc, mem_ofPred_eq] at hz
    · simp only [Canon.roundDisc, mem_ofPred_eq] at hz'
      nlinarith [abs_le_of_sq_le_sq (hz'.trans' (le_add_of_nonneg_right (sq_nonneg (z.2 - c.2))))
        hr, le_abs_self (z.1 - c.1), le_abs_self c.1, sq_nonneg z.2]
    · have h₂ : |p.1 0| ≤ |R| :=
        ((PiLp.norm_apply_le p.1 0).trans (norm_fst_le p)).trans ((hR p hp).trans (le_abs_self R))
      have h₃ : (Canon.shadowPoint p).1 = p.1 0 := rfl
      rw [h₃] at hz
      nlinarith [le_abs_self (p.1 0), sq_nonneg (Canon.shadowPoint p).2]
  refine (exists_reflTransGen_isWindowStretch hT hT hw hw ⟨ha, ha⟩ ⟨hb, hb⟩ (fun _ _ => Iff.rfl)
    hδ).lift' id ?_
  rintro u v ⟨hau, huv, hvb, ⟨hcol, -⟩ | ⟨y, s, d, hdisj', hel, -, ⟨hsm, -⟩, -⟩⟩
  · have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
    have hall : ∀ τ ∈ Icc u v, T.IsGenericOver τ univ := fun τ hτ =>
      ((hgen τ (hsub hτ)).union (hcol.generic_outside τ hτ)).mono fun z _ =>
        (em (z ∈ Canon.openRoundDisc c r)).imp (fun h => le_of_lt (α := ℝ) h) id
    obtain ⟨n, hn⟩ := exists_nat_gt ((v - u) / δ)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have hstep : (v - u) / n < δ := by rwa [div_lt_iff₀ hn0, mul_comm, ← div_lt_iff₀ hδ]
    have hpos : 0 < (v - u) / n := div_pos (sub_pos.2 huv) hn0
    suffices key : ∀ k ≤ n, Relation.ReflTransGen (fun u v => a ≤ u ∧ v ≤ b ∧
        ∃ (x : ℝ × ℝ) (r' : ℝ), Disjoint (Canon.roundDisc x r') (Canon.roundDisc c r) ∧
          T.IsElementaryColumn x r' u v 0 ∧ T.IsSmallColumn δ 0 x r' u v)
          u (u + k * ((v - u) / n)) by
      have := key n le_rfl
      rwa [mul_div_cancel₀ _ hn0.ne', add_sub_cancel] at this
    intro k hk
    induction k with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have hlo : u ≤ u + k * ((v - u) / n) := le_add_of_nonneg_right (by positivity)
      have hhi : u + (k + 1 : ℝ) * ((v - u) / n) ≤ v := by
        nlinarith [mul_le_mul_of_nonneg_right hkn hpos.le, mul_div_cancel₀ (v - u) hn0.ne']
      refine (ih (by omega)).tail ⟨hau.trans hlo, (by push_cast; linarith), x, r', hdisj,
        isElementaryColumn_of_missed ⟨hr', by push_cast; linarith, fun τ hτ => hw.subset
          (hsub ⟨hlo.trans hτ.1, hτ.2.trans (by push_cast; linarith)⟩),
          hall _ ⟨hlo, by linarith⟩, hall _ ⟨by push_cast; linarith, by push_cast; linarith⟩,
          fun τ hτ => (hall τ ⟨hlo.trans hτ.1, hτ.2.trans (by push_cast; linarith)⟩).mono
            (subset_univ _), fun p hp _ hz => absurd (le_of_eq hz) (hmiss p hp),
          fun p hp q _ _ hz => absurd (le_of_eq hz) (hmiss p hp)⟩ fun p hp _ => hmiss p hp,
        hr'δ, by push_cast; linarith, .inr ⟨norm_nonneg _, fun p hp _ => hmiss p hp⟩⟩
  · rcases hel.kind with ⟨rfl, -⟩ | ⟨hM, -⟩
    · exact .single ⟨hau, hvb, y, s, hdisj', hel, hsm⟩
    · obtain ⟨p, hp, hnd, -⟩ := hM.exists_critical
      exact absurd hnd.1 (hreg p hp.1)

/-- A drawing adapted to a disc is a twin of itself. -/
theorem IsSelfAdapted.isTwin {L : Canon.Link} {A : Drawn L} {o : ℝ × ℝ} {ρ : ℝ}
    (h : IsSelfAdapted c r A o ρ m) : IsTwin c r A A o ρ m :=
  ⟨h.radius_pos, h.agree, h.rim, h.rim, h.chart_disc, h.chart_disc, eqOn_refl _ _⟩

/-- A twin of itself is adapted to the disc. -/
theorem IsTwin.isSelfAdapted {L : Canon.Link} {A : Drawn L} {o : ℝ × ℝ} {ρ : ℝ}
    (h : IsTwin c r A A o ρ m) : IsSelfAdapted c r A o ρ m :=
  ⟨h.radius_pos, h.agree, h.rim, h.rim, h.chart_disc, h.chart_disc, fun i => i.elim,
    fun i => i.elim⟩

/-- **Rigidity comes back along an isotopy apart from the disc** of the second diagram alone: the
first diagram, drawn on a link that is the first slice off a smaller disc, keeps its inside and
goes along outside. -/
theorem isRigidAt_of_isotopy_apart (hC : HasComparisons N) (hL : HasLocalComparisons N)
    (hA : HasAdaptedDrawings) (hT : HasTangleAlgebra N) (hR : HasMissedRigidity N)
    (hM : HasMoveEquivs N) (hN : 0 < N) (hO : HasApartPassing N) (hfine : T.IsFine)
    (hreg : ∀ p ∈ T.carrier, ¬ T.IsCriticalPoint p) (hw : T.IsWindow c r 0 1)
    (hgen : ∀ τ ∈ Icc (0 : ℝ) 1, T.IsGenericOver τ (Canon.roundDisc c r))
    {X : Canon.DrawnDiagram} (hX : T.IsSliceAt 0 X.link) {A : Drawn X.link} {o : ℝ × ℝ} {ρ : ℝ}
    (hAA : IsSelfAdapted c r A o ρ m) (hag : AgreeOutside E A.diagram (Canon.roundDisc o ρ) m)
    (hrim : TouchesRimAtEnds E (Canon.roundDisc o ρ)) {M : Canon.Link} {Ed : Drawn M}
    (hEd : Ed.diagram = E) (hMgen : M.IsGeneric) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀r : r₀ < r)
    (hMX : M.AgreesOn X.link (Canon.roundDisc c r₀)ᶜ)
    (hdiscE : Ed.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (heqE : EqOn Ed.chart A.chart (Canon.openRoundDisc o ρ)ᶜ)
    (hplain : ∀ i : Fin E.numCrossings, m ≤ (i : ℕ) →
      FoamCat.corners E i ⊆ interior (Canon.roundDisc o ρ))
    (h : ∀ (Y : Canon.DrawnDiagram), T.IsSliceAt 1 Y.link →
      ∀ (B : Drawn Y.link) (E' : GlFoam.DrawnDiagram) (m' : ℕ), IsSelfAdapted c r B o ρ m' →
        RimFollows T c r 0 1 A B →
        SameInside A.diagram B.diagram (Canon.roundDisc o ρ) m m' →
        SameInside E E' (Canon.roundDisc o ρ) m m' →
        AgreeOutside E' B.diagram (Canon.roundDisc o ρ) m' →
        TouchesRimAtEnds E' (Canon.roundDisc o ρ) →
          TangleMaps.IsRigidAt N E' B.diagram (Canon.roundDisc o ρ) m' d) :
    TangleMaps.IsRigidAt N E A.diagram (Canon.roundDisc o ρ) m d := by
  obtain ⟨δ, hδ, hpass⟩ := hO hfine hfine hw hw fun _ _ _ _ _ => Iff.rfl
  have hlaw := isLawfulData hC hL hA hasCarriers hR
  have hsteps := exists_apartSteps hfine hw hreg hgen hfine.generic_zero
    hfine.generic_one hδ
  -- the goal at a time, from the end backwards
  let Goal : ℝ → Prop := fun τ => ∀ (W : Canon.DrawnDiagram), T.IsSliceAt τ W.link →
    ∀ (B : Drawn W.link) (E' : GlFoam.DrawnDiagram) (m' : ℕ), IsSelfAdapted c r B o ρ m' →
      RimFollows T c r 0 τ A B →
      SameInside A.diagram B.diagram (Canon.roundDisc o ρ) m m' →
      SameInside E E' (Canon.roundDisc o ρ) m m' →
      AgreeOutside E' B.diagram (Canon.roundDisc o ρ) m' →
      TouchesRimAtEnds E' (Canon.roundDisc o ρ) →
        TangleMaps.IsRigidAt N E' B.diagram (Canon.roundDisc o ρ) m' d
  suffices key : Goal 0 by
    obtain ⟨n, e, he⟩ := hw.exists_isRimList (left_mem_Icc.2 zero_le_one) hX
    refine key X hX A E m hAA ⟨n, e, e, he, he, isRimMotion_refl fun j => ?_,
      fun _ => A.chart.apply_symm_apply _⟩ (TangleMaps.sameInside_refl _ _ _)
      (TangleMaps.sameInside_refl _ _ _) hag hrim
    obtain ⟨i, u, hu, -⟩ := he.1 j
    exact ⟨hX.1.symm.subset (hu ▸ mem_iUnion.2 ⟨i, u, rfl⟩),
      le_antisymm (he.mem_roundDisc j) (not_lt.1 (he.notMem_openRoundDisc j))⟩
  refine Relation.ReflTransGen.head_induction_on (motive := fun τ _ => Goal τ) hsteps
    (fun W hW => h W hW) fun {u v} hstep _ ih => ?_
  intro W hW B E' m' hB hfollow hinB hinE hag' hrim'
  obtain ⟨hu, hv, x, r', hdisj, hel, hsm⟩ := hstep
  have hcolx := hel.toIsColumn
  have huv := hcolx.lt
  obtain ⟨W', hW'⟩ :=
    exists_drawnDiagram (T := T) (hcolx.subset (right_mem_Icc.2 huv.le)) hcolx.generic_end
  obtain ⟨K⟩ := hcolx.exists_columnCut hW hW' W.drawing W'.drawing
  obtain ⟨δ', hδ', hloc⟩ :=
    exists_isLocalEquiv_of_isColumn hC hL hA hT hR hfine hcolx hW hW' K
  obtain ⟨ψ, hψ⟩ := hasSmallValues_equivTheory hC hL hlaw hM hfine hreg δ' 0 hδ' u v W W'
    huv.le (fun _ => hcolx.subset) hW hW'
  have hcut := (isLocalEquiv_ends hcolx hW hW').1 (hloc ψ hψ)
  have hψiso := hcut.isIso
  obtain ⟨n, e₀, e₁, he₀, he₁, hmotion, hchart⟩ := hfollow
  have hu1 : u ≤ 1 := huv.le.trans hv
  obtain ⟨K₁, hK₁⟩ := hw.exists_rimCarry_upTo hu hu1 (hgen u ⟨hu, hu1⟩) hX hW
  obtain ⟨K₀, hK₀⟩ := Canon.Link.RimCarry.exists_of_agreesOn_off hr₀ hr₀r hMX
  obtain ⟨J, hJ⟩ := K₀.exists_trans K₁ hw.radius_pos
  obtain ⟨-, -, -, -, -, hfitE, -, -, -⟩ := id hag
  obtain ⟨F, Fd, r₁, hF, hr₁, hr₁r, hFW, rfl, hdiscF, heqF, -⟩ := exists_drawn_carried J
    (crossesRim_of_agreesOn (hMX.mono (openRoundDisc_compl_subset hr₀ hr₀r))
      (Adapted.crossesRim_of_rim hw.radius_pos hw.rim_transverse hw.rim_injective
        (left_mem_Icc.2 zero_le_one) hX))
    (Adapted.crossesRim_of_rim hw.radius_pos hw.rim_transverse hw.rim_injective ⟨hu, hu1⟩ hW)
    hMgen W.drawing.generic (A₀ := Ed) (A := B) (e := e₀) he₁
    (fun j => by
      obtain ⟨-, ξ, hξ, ha, hs, hmem⟩ := hmotion j
      rw [hJ, hK₀, ← ha, ← hs]
      exact hK₁ ξ hξ hmem)
    (fun j => by
      have hz : A.chart.symm (planeProj (e₀ j).1) ∈ (Canon.openRoundDisc o ρ)ᶜ := by
        rw [mem_compl_iff, ← interior_roundDisc_eq hAA.radius_pos.ne']
        exact symm_notMem_interior hw.radius_pos.ne' hAA.chart_disc (he₀.notMem_openRoundDisc j)
      have hz' : Ed.chart (A.chart.symm (planeProj (e₀ j).1)) = planeProj (e₀ j).1 := by
        rw [heqE hz, A.chart.apply_symm_apply]
      conv_lhs => rw [← hz', Homeomorph.symm_apply_apply]
      exact hchart j)
    hAA.radius_pos hdiscE hB.chart_disc (hEd ▸ hfitE) (hEd ▸ hplain) hag' (hEd ▸ hinE)
  obtain ⟨B₂, B₂', E₂, m₂, ε, χ, χ', -, α, -, β, -, htw, hrims, hinE₂, hinB₂, -, hagE₂, hrimE₂, -,
    hα, -, hβ, -, hχ, -, hpassB, -⟩ := hpass hu hv hdisj hel hel hsm hsm
      (fun τ hτ => ⟨hgen τ ⟨hu.trans hτ.1, hτ.2.trans hv⟩, hgen τ ⟨hu.trans hτ.1, hτ.2.trans hv⟩⟩)
      hW hW hW' hW' hB.isTwin hag' (corners_subset_of_sameInside hinE hplain) hF
      (hFW.mono (openRoundDisc_compl_subset hr₁ hr₁r)) hdiscF heqF K K hcut.1
  have hαi : IsIso α := by
    rw [hC.unique W.drawing.generic hα
      (isComparison_comparisonIso hC W.drawing.generic (drawn W) B)]
    infer_instance
  have hβi : IsIso β := by
    rw [hC.unique W'.drawing.generic hβ
      (isComparison_comparisonIso hC W'.drawing.generic (drawn W') B₂)]
    infer_instance
  have hχi : IsIso χ := by
    have : IsIso (α ≫ χ) := hχ ▸ inferInstance
    exact IsIso.of_isIso_comp_left α χ
  obtain ⟨e₂, he₂, hmotion₂, hchart₂⟩ := hrims n e₁ he₁
  refine isRigidAt_of_passesDisc hN hagE₂ hinE₂ hinB₂ hpassB
    (ih W' hW' B₂ E₂ m₂ (IsTwin.isSelfAdapted ⟨htw.radius_pos, hagE₂.symm.trans hagE₂, htw.rim,
      htw.rim, htw.chart_disc, htw.chart_disc, eqOn_refl _ _⟩)
      ⟨n, e₀, e₂, he₀, he₂, hmotion.trans hmotion₂ hu huv.le, fun j => ?_⟩
      (TangleMaps.sameInside_trans hinB hinB₂) (TangleMaps.sameInside_trans hinE hinE₂)
      hagE₂ hrimE₂)
  rw [← hchart₂ j, ← hchart j, Homeomorph.symm_apply_apply]

end FloerLinks.LocalMaps

end

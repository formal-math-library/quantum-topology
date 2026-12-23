/-
The birth of a circle is pruned.
-/
import Canon.Bridge.Proofs.BarNatan.CircleValue
import Canon.Bridge.Proofs.Knot.Movie.Circle
import Canon.Bridge.Proofs.Knot.Movie.CircleTracks
import Canon.Bridge.Proofs.BarNatan.BigonStates
import Canon.Bridge.Proofs.LevineZemke.MorseDots
import Canon.Bridge.Proofs.LevineZemke.BirthPullback
import Canon.Bridge.Proofs.LevineZemke.SaddleRoundTrip
import Canon.Bridge.Proofs.LevineZemke.StepValues
import Canon.Lemmas.Knot.Cobordism.StepReverse

/-!
# The birth of a circle is pruned

Up to an isotopy the birth of a circle is a birth and a relabelling that keeps the places, and its
reverse is the relabelling back and a death.  At the winding colours the two values multiply to the
sign of the new circle, so with that sign a dot on the new circle gives one and none gives zero.

## Main results

* `Knot.IsBirthStep.exists_componentEquiv`: the circles after a birth;
* `Knot.IsBirthStep.isPruned`.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold

attribute [local instance] Mat_.linear

namespace Canon.LinkHomology

open Sum UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {L₀ L L₁ L' : Link} {D D' : LinkDiagram} {V : D.Drawing L₀} {W : D.addCircle.Drawing L}
  {U : D'.Drawing L₁} {W' : D.addCircle.Drawing L'} {M : D.addCircle.Relabelling D'}
  {M' : D'.Relabelling D.addCircle}
  (hkβ : ∀ p, windingColour ⟨L, _, W⟩ (keptPoint D p) = windingColour ⟨L₀, D, V⟩ p)
  (hkρ : ∀ p, windingColour ⟨L₁, D', U⟩ (M.point p) = windingColour ⟨L, _, W⟩ p)

include hkβ hkρ

/-- The values of a birth with a relabelling and of the death that undoes them multiply to the
sign of the new circle. -/
theorem colourPairing_birth_mul_death (hMp : ∀ p, M'.point (M.point p) = p)
    (hkρ' : ∀ p, windingColour ⟨L', _, W'⟩ (M'.point p) = windingColour ⟨L₁, D', U⟩ p)
    (hkδ : ∀ p, windingColour ⟨L', _, W'⟩ (keptPoint D p) = windingColour ⟨L₀, D, V⟩ p)
    (hMc : ∀ c, M'.crossing (M.crossing c) = c) {β ρ ρ' δ : _}
    (hβ : (MovieStep.birth D).IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram
      W.isPlanar_ofLinkDiagram β)
    (hρ : (MovieStep.relabel M).IsFormalStepMap ℤ W.isPlanar_ofLinkDiagram
      U.isPlanar_ofLinkDiagram ρ)
    (hρ' : (MovieStep.relabel M').IsFormalStepMap ℤ U.isPlanar_ofLinkDiagram
      W'.isPlanar_ofLinkDiagram ρ')
    (hδ : (MovieStep.death D).IsFormalStepMap ℤ W'.isPlanar_ofLinkDiagram
      V.isPlanar_ofLinkDiagram δ) :
    BarNatan.colourPairing (windingCycle ⟨L₀, D, V⟩) (windingCycle ⟨L, _, W⟩) β *
      BarNatan.colourPairing (windingCycle ⟨L, _, W⟩) (windingCycle ⟨L₁, D', U⟩) ρ *
      (BarNatan.colourPairing (windingCycle ⟨L₁, D', U⟩) (windingCycle ⟨L', _, W'⟩) ρ' *
        BarNatan.colourPairing (windingCycle ⟨L', _, W'⟩) (windingCycle ⟨L₀, D, V⟩) δ) =
      windingSign (windingColour ⟨L₁, D', U⟩ (M.point (inr (Fin.last D.numFreeCircles)))) := by
  obtain ⟨hB, hv₂⟩ := colourPairing_relabel hρ hkρ
  obtain ⟨-, hv₁'⟩ := colourPairing_relabel hρ' hkρ'
  have hnew : windingColour (⟨L', _, W'⟩ : DrawnDiagram) (inr (Fin.last D.numFreeCircles)) =
      windingColour ⟨L₁, D', U⟩ (M.point (inr (Fin.last D.numFreeCircles))) :=
    (congrArg (windingColour _) (hMp _)).symm.trans (hkρ' _)
  have hnew' : windingColour (⟨L, _, W⟩ : DrawnDiagram) (inr (Fin.last D.numFreeCircles)) =
      windingColour ⟨L₁, D', U⟩ (M.point (inr (Fin.last D.numFreeCircles))) := (hkρ _).symm
  have hn : inversionsOn M'.crossing (ofLinkDiagram D').orientedLayer.1 =
      inversionsOn M.crossing (ofLinkDiagram D.addCircle).orientedLayer.1 := by
    have hsymm : M'.crossing = M.crossing.symm := Equiv.ext fun c => by
      obtain ⟨c, rfl⟩ := M.crossing.surjective c
      rw [hMc, Equiv.symm_apply_apply]
    refine (congrArg (inversionsOn M'.crossing) hB).trans ?_
    rw [hsymm]
    exact inversionsOn_symm_image M.crossing _
  rw [colourPairing_birth hβ hkβ, hv₂, hv₁', colourPairing_death hδ hkδ, hn, hnew, hnew',
    ← colourWeight_two, show (2 : ℤ) = 1 + 1 from rfl, BarNatan.colourWeight_add]
  generalize BarNatan.colourWeight _ 1 = u
  have key : ∀ n : ℕ, u * (-1) ^ n * ((-1) ^ n * u) = u * u := fun n => by
    rw [show u * (-1) ^ n * ((-1) ^ n * u) = (-1) ^ (n + n) * (u * u) by ring,
      Even.neg_one_pow ⟨n, rfl⟩, one_mul]
  exact key _

variable {R : Type*} [CommRing R]

/-- **A birth with a relabelling, and the death that undoes it, pull back along the birth of a
component.** -/
theorem eqOnHomology_birth_pullback (e : Fin L₁.numComponents ≃ Fin L₀.numComponents ⊕ Unit)
    (hold : ∀ p, e (pointComponent ⟨L₁, D', U⟩ (M.point (keptPoint D p))) =
      .inl (pointComponent ⟨L₀, D, V⟩ p))
    (hnew : e (pointComponent ⟨L₁, D', U⟩ (M.point (inr (Fin.last D.numFreeCircles)))) = .inr ())
    (hinv : relabelChains R M' ∘ₗ relabelChains R M = LinearMap.id)
    {ψ : Chains R D →ₗ[R] Chains R D'} {ψ' : Chains R D' →ₗ[R] Chains R D}
    (hψ : ψ = relabelChains R M ∘ₗ birthChains R D)
    (hψ' : ψ' = deathChains R D ∘ₗ relabelChains R M')
    (hd : khovanovDifferential R D' ∘ₗ ψ = ψ ∘ₗ khovanovDifferential R D)
    (hd' : khovanovDifferential R D ∘ₗ ψ' = ψ' ∘ₗ khovanovDifferential R D')
    (q : MvPolynomial (Fin L₁.numComponents) ℤ) :
    EqOnHomology R
      ((if windingColour ⟨L₁, D', U⟩ (M.point (inr (Fin.last D.numFreeCircles))) then -1 else 1 :
        ℤ) • (ψ' ∘ₗ componentAction R ⟨L₁, D', U⟩ q ∘ₗ ψ))
      (componentAction R ⟨L₀, D, V⟩ (SaddleGraph.bornCoeff _ Unit (MvPolynomial.rename e q))) := by
  set q₁ := M.point (inr (Fin.last D.numFreeCircles)) with hq₁
  set σ := (if windingColour ⟨L₁, D', U⟩ q₁ then -1 else 1 : ℤ) with hσ
  have hj₁ : e.symm (.inr ()) = pointComponent ⟨L₁, D', U⟩ q₁ :=
    (Equiv.symm_apply_eq _).2 hnew.symm
  have hx := eqOnHomology_componentAction_X R ⟨L₁, D', U⟩ q₁
  have hdot : ∀ p, pointDot R D' (M.point p) ∘ₗ relabelChains R M =
      relabelChains R M ∘ₗ pointDot R D.addCircle p := fun p =>
    (relabelChains_comp_pointDot M W.isPlanar_ofLinkDiagram U.isPlanar_ofLinkDiagram p).symm
  rw [← Int.cast_smul_eq_zsmul R]
  refine eqOnHomology_pullback_birth (Z := ⟨L₀, D, V⟩) (W := ⟨L₁, D', U⟩) e hd hd'
    (fun i => ?_) ?_ ?_ ?_ q
  · obtain ⟨p, rfl⟩ := pointComponent_surjective ⟨L₀, D, V⟩ i
    rw [show e.symm (.inl (pointComponent ⟨L₀, D, V⟩ p)) =
        pointComponent ⟨L₁, D', U⟩ (M.point (keptPoint D p)) from
      (Equiv.symm_apply_eq _).2 (hold p).symm]
    refine ((eqOnHomology_componentAction_X R ⟨L₁, D', U⟩ _).comp_right hd).trans
      (EqOnHomology.trans (EqOnHomology.of_eq ?_)
        ((eqOnHomology_componentAction_X R ⟨L₀, D, V⟩ p).symm.comp_left hd))
    rw [signedDot, signedDot, LinearMap.smul_comp, LinearMap.comp_smul, hkρ, hkβ, hψ,
      ← LinearMap.comp_assoc, hdot, LinearMap.comp_assoc, ← birthChains_comp_pointDot,
      LinearMap.comp_assoc]
  · refine EqOnHomology.of_eq ?_
    rw [hψ, hψ', LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (relabelChains R M'),
      hinv, LinearMap.id_comp, deathChains_comp_birthChains]
  · rw [hj₁]
    refine (((hx.comp_right hd).comp_left hd').smul _).trans (EqOnHomology.of_eq ?_)
    have hsq : σ * σ = 1 := by rw [hσ]; split_ifs <;> rfl
    rw [signedDot, LinearMap.smul_comp, LinearMap.comp_smul]
    refine (show ∀ x : Chains R D →ₗ[R] Chains R D, (σ : R) • (σ • x) = x from fun x => by
      rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hsq) with h | h <;> simp [h]) _ |>.trans ?_
    rw [hψ, hψ', LinearMap.comp_assoc,
      ← LinearMap.comp_assoc _ (relabelChains R M) (pointDot R D' q₁), hdot, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc _ _ (relabelChains R M'), hinv, LinearMap.id_comp,
      show (inr (Fin.last D.numFreeCircles) : MarkedPoint D.addCircle.toUnorientedDiagram) =
        newPoint D from rfl, deathChains_comp_pointDot_comp_birthChains]
  · rw [hj₁]
    refine ((hx.comp_right (khovanovDifferential_comp_componentAction R ⟨L₁, D', U⟩ _)).trans
      ((hx.comp_left (khovanovDifferential_comp_signedDot R ⟨L₁, D', U⟩ q₁)).trans
        (EqOnHomology.of_eq ?_)))
    rw [signedDot, LinearMap.smul_comp, LinearMap.comp_smul, ← Module.End.mul_eq_comp,
      pointDot_mul_self, smul_zero, smul_zero]

end Canon.LinkHomology

namespace Knot

open Canon Canon.ClarkMorrisonWalker Canon.LinkHomology Sum
open Canon.VirtualTangleDiagram (gaussianClass gaussianClass_comp)

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The points of a component of the link of period one. -/
theorem range_toPeriodOne_curve {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    range (L.toPeriodOne.curve i) = range (L i) := by
  have hp : Function.Surjective fun t : ℝ => 2 * Real.pi * t :=
    fun y => ⟨y / (2 * Real.pi), mul_div_cancel₀ y (by positivity)⟩
  exact hp.range_comp (L i)

/-- A component after a birth is an old one or avoids the old link. -/
theorem IsBirthStep.exists_range_subset (h : IsBirthStep F G E s) {j : Fin G.n} {θ : ℝ}
    (hθ : G.link j θ ∈ F.link.carrier) : ∃ i, range (G.link j) ⊆ range (F.link i) := by
  obtain ⟨c, r, z, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := h
  set W := vertCylinder (Metric.closedBall c r)
  have hW : IsClosed W := Metric.isClosed_closedBall.preimage Diagram.vertProjL.continuous
  have hav : ∀ x ∈ F.link.carrier, x ∉ W := fun x hx hmem => by
    have h0 := ((hin 0 (left_mem_Icc.2 zero_le_one) x hmem).1
      ((mem_image_zero_iff E x).1 (F.link.image_toPeriodOne ▸ hx))).2
    linarith [(hρ 0 (left_mem_Icc.2 zero_le_one)).1 hτ0, sq_nonneg ‖Diagram.vertProj x - c‖]
  have hiff : ∀ u, G.link j u ∈ F.link.carrier ↔ G.link j u ∉ W := fun u =>
    ⟨hav _, fun hu => (hout 1 (right_mem_Icc.2 zero_le_one) _ hu).1 (E.top_mem_surface j u).1⟩
  have hc : Continuous (G.link j) := (G.link.contDiff j).continuous
  have hopen : IsOpen {u | G.link j u ∈ F.link.carrier} := by
    rw [show {u | G.link j u ∈ F.link.carrier} = (G.link j ⁻¹' W)ᶜ from Set.ext hiff]
    exact (hW.preimage hc).isOpen_compl
  have hclosed : IsClosed {u | G.link j u ∈ F.link.carrier} :=
    (F.link.image_toPeriodOne ▸ F.link.toPeriodOne.isClosed_image).preimage hc
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨θ, hθ⟩
  obtain ⟨i, hi⟩ := exists_forall_mem_range F.link isPreconnected_univ ⟨θ, trivial⟩
    hc.continuousOn fun u _ => huniv.symm.subset (mem_univ u)
  exact ⟨i, range_subset_iff.2 fun u => hi u trivial⟩

/-- **The circles after a birth**: those at the points of the old circles, and the one at the new
point, which avoids the old link. -/
theorem IsBirthStep.exists_componentEquiv (h : IsBirthStep F G E s)
    {M : (X.1.toLinkDiagram X.2).addCircle.Relabelling (Y.1.toLinkDiagram Y.2)}
    (hcp : ∀ k : Fin (X.1.toLinkDiagram X.2).numCrossings,
      G.toDrawing.crossingPoint (M.crossing k) = F.toDrawing.crossingPoint k)
    (hcirc : ∀ k : Fin (X.1.toLinkDiagram X.2).numFreeCircles,
      range (G.link.toPeriodOne.curve (G.toDrawing.freeCircle (M.circle
        (k.castSucc : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1)))).1) =
      range (F.link.toPeriodOne.curve (F.toDrawing.freeCircle k).1)) :
    ∃ e : Fin G.n ≃ Fin F.n ⊕ Unit,
      (∀ p, e (pointComponent G.drawnDiagram (M.point (keptPoint _ p))) =
        .inl (pointComponent F.drawnDiagram p)) ∧
      e (pointComponent G.drawnDiagram
        (M.point (inr (Fin.last (X.1.toLinkDiagram X.2).numFreeCircles)))) = .inr () ∧
      (∀ j i, e j = .inl i → ∃ θ, G.link j θ ∈ range (F.link i)) ∧
      ∀ j b, e j = .inr b → ∃ θ, G.link j θ ∉ F.link.carrier := by
  have hsub := h.restsOver.2
  -- the component at a kept point meets the old one there
  have hmeet : ∀ p, ∃ u, G.link (pointComponent G.drawnDiagram (M.point (keptPoint (X.1.toLinkDiagram X.2) p))) u ∈
      range (F.link (pointComponent F.drawnDiagram p)) := by
    rintro (⟨c, a⟩ | k)
    · have hb : LinkDiagram.isUpper (M.crossing c, a) = LinkDiagram.isUpper (c, a) := rfl
      set V := F.toDrawing
      obtain ⟨ja, hja⟩ := mem_iUnion.1 (hsub (mem_iUnion.2 ⟨_, ⟨(V.strand (c, true)).2, rfl⟩⟩ :
        F.link.toPeriodOne.curve (V.strand (c, true)).1 (V.strand (c, true)).2 ∈
          F.link.toPeriodOne.image))
      obtain ⟨ta, hta⟩ := hja
      obtain ⟨jb, hjb⟩ := mem_iUnion.1 (hsub (mem_iUnion.2 ⟨_, ⟨(V.strand (c, false)).2, rfl⟩⟩ :
        F.link.toPeriodOne.curve (V.strand (c, false)).1 (V.strand (c, false)).2 ∈
          F.link.toPeriodOne.image))
      obtain ⟨tb, htb⟩ := hjb
      have hsame := G.toDrawing.sameParam_strand (c := M.crossing c) (a := (ja, ta)) (b := (jb, tb))
        (by show Canon.Link.shadow _ ja ta = _; simp only [Canon.Link.shadow, hta]; exact (hcp c).symm)
        (by simp only [Canon.Link.shadow, htb]; exact (V.meets c).symm.trans (hcp c).symm)
        (by simp only [hta, htb]; exact V.higher c)
      have hmem : ∀ (b : Bool), ∃ u, G.link (G.toDrawing.strand (M.crossing c, b)).1 u ∈
          range (F.link (V.strand (c, b)).1) := by
        intro b
        cases b
        · exact ⟨2 * Real.pi * tb, hsame.2.1.symm ▸ ⟨_, htb.symm⟩⟩
        · exact ⟨2 * Real.pi * ta, hsame.1.1.symm ▸ ⟨_, hta.symm⟩⟩
      exact hmem (LinkDiagram.isUpper (c, a))
    · exact ⟨2 * Real.pi * 0,
        (range_toPeriodOne_curve F.link _).subset ((hcirc k).subset ⟨0, rfl⟩)⟩
  -- an old component lies in one component
  have huniq : ∀ i j j', range (G.link j) ⊆ range (F.link i) →
      range (G.link j') ⊆ range (F.link i) → j = j' := by
    intro i j j' hj hj'
    obtain ⟨k, hk⟩ := exists_forall_mem_range G.link isPreconnected_univ ⟨0, trivial⟩
      (F.link.contDiff i).continuous.continuousOn fun u _ => by
        rw [← G.link.image_toPeriodOne]
        exact hsub (F.link.image_toPeriodOne ▸ mem_iUnion.2 ⟨i, u, rfl⟩)
    have key : ∀ l, range (G.link l) ⊆ range (F.link i) → l = k := fun l hl => by
      obtain ⟨u, hu⟩ := hl ⟨0, rfl⟩
      obtain ⟨v, hv⟩ := hk u trivial
      exact (G.link.injective (hv.trans hu)).1.symm
    exact (key j hj).trans (key j' hj').symm
  have hrange : ∀ p, range (G.link (pointComponent G.drawnDiagram (M.point (keptPoint (X.1.toLinkDiagram X.2) p)))) ⊆
      range (F.link (pointComponent F.drawnDiagram p)) := fun p => by
    obtain ⟨u, v, hv⟩ := hmeet p
    obtain ⟨i, hi⟩ := h.exists_range_subset (j := pointComponent G.drawnDiagram
      (M.point (keptPoint (X.1.toLinkDiagram X.2) p))) (θ := u) (mem_iUnion.2 ⟨_, v, hv⟩)
    obtain ⟨v', hv'⟩ := hi ⟨u, rfl⟩
    rwa [show pointComponent F.drawnDiagram p = i from
      (F.link.injective (hv.trans hv'.symm)).1]
  set j₁ := pointComponent G.drawnDiagram (M.point (inr (Fin.last (X.1.toLinkDiagram X.2).numFreeCircles))) with hj₁
  have hnew : ∀ p, pointComponent G.drawnDiagram (M.point (keptPoint (X.1.toLinkDiagram X.2) p)) ≠ j₁ := by
    rintro (x | k) e
    · exact (G.toDrawing.freeCircle (M.circle (Fin.last (X.1.toLinkDiagram X.2).numFreeCircles))).2 _ e
    · exact (Fin.castSucc_lt_last k).ne (M.circle.injective
        (G.toDrawing.freeCircle.injective (Subtype.ext e)))
  let t : Fin F.n → Fin G.n := fun i =>
    pointComponent G.drawnDiagram (M.point (keptPoint (X.1.toLinkDiagram X.2) (componentPoint F.drawnDiagram i)))
  have ht : ∀ i, range (G.link (t i)) ⊆ range (F.link i) := fun i => by
    exact (hrange (componentPoint F.drawnDiagram i)).trans_eq
      (congrArg (fun i => range (F.link i)) (pointComponent_componentPoint F.drawnDiagram i))
  have htp : ∀ p, t (pointComponent F.drawnDiagram p) =
      pointComponent G.drawnDiagram (M.point (keptPoint (X.1.toLinkDiagram X.2) p)) := fun p =>
    huniq _ _ _ (ht _) (hrange p)
  have hbij : Function.Bijective (Sum.elim t fun _ : Unit => j₁) := by
    constructor
    · rintro (i | u) (i' | u') he
      · obtain ⟨v, hv⟩ := ht i ⟨0, rfl⟩
        obtain ⟨v', hv'⟩ := ht i' ⟨0, rfl⟩
        rw [show t i = t i' from he] at hv
        exact congrArg Sum.inl (F.link.injective (hv.trans hv'.symm)).1
      · exact absurd he (hnew _)
      · exact absurd (Eq.symm he) (hnew _)
      · rfl
    · intro j
      obtain ⟨q, rfl⟩ := pointComponent_surjective G.drawnDiagram j
      rcases q with ⟨c, a⟩ | k
      · refine ⟨.inl (pointComponent F.drawnDiagram (inl (M.crossing.symm c, a))),
          (htp _).trans (congrArg (pointComponent G.drawnDiagram) ?_)⟩
        exact congrArg inl (Prod.ext (M.crossing.apply_symm_apply c) rfl)
      · obtain ⟨k, rfl⟩ := M.circle.surjective k
        revert k
        show ∀ k : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1), _
        intro k
        induction k using Fin.lastCases with
        | last => exact ⟨.inr (), rfl⟩
        | cast k => exact ⟨.inl (pointComponent F.drawnDiagram (inr k)), htp (inr k)⟩
  refine ⟨(Equiv.ofBijective _ hbij).symm, fun p => ?_, ?_, fun j i hj => ?_, fun j b hj => ?_⟩
  · exact (Equiv.symm_apply_eq (Equiv.ofBijective _ hbij)).2 (htp p).symm
  · exact (Equiv.symm_apply_eq (Equiv.ofBijective _ hbij)).2 rfl
  · obtain rfl : j = t i := (Equiv.symm_apply_eq (Equiv.ofBijective _ hbij)).1 hj
    exact ⟨0, ht i ⟨0, rfl⟩⟩
  · obtain rfl : j = j₁ := (Equiv.symm_apply_eq (Equiv.ofBijective _ hbij)).1 hj
    refine ⟨0, fun hmem => ?_⟩
    obtain ⟨i, hi⟩ := h.exists_range_subset hmem
    exact hnew (componentPoint F.drawnDiagram i) (huniq i (t i) j₁ (ht i) hi)

variable {κ : ∀ Z : Canon.DrawnDiagram,
    FormalComparison (plainFunctor GaussianInt gaussianUnitI) Z.drawing.isPlanar_ofLinkDiagram}
  (hκ : ∀ Z : Canon.DrawnDiagram, (∀ B, (κ Z).IsColouredAt (windingColour Z) B) ∧
    (κ Z).IsTwistedAt (Canon.VirtualTangleDiagram.ofLinkDiagram Z.diagram).orientedLayer.1
      (windingCycle Z).colour)

include hκ in
/-- **The birth of a circle is pruned.** -/
theorem IsBirthStep.isPruned (h : IsBirthStep F G E s) : IsPruned κ F G E := by
  obtain ⟨T, b, L, W, M, hT, hb0, hb1, hsl, hw₁, hw₂, hcp, hcirc⟩ := h.exists_movie
  obtain ⟨T', a, L', W', M', hT', ha0, ha1, hsl', hw₁', hw₂', hcp', hcirc'⟩ :=
    h.reverse.exists_movie
  obtain ⟨e, hold, hnew, hinl, hinr⟩ := h.exists_componentEquiv hcp hcirc
  refine ⟨⟨Unit, inferInstance, 0, e⟩, h.isLabelledBy () (fun _ => rfl) hinl hinr, ?_, ?_⟩
  · rw [h.eulerCharacteristic_eq]
    simp [SaddleGraph.euler]
  -- the second relabelling undoes the first
  have hMc : ∀ c, M'.crossing (M.crossing c) = c := fun c =>
    F.toDrawing.crossingPoint_injective ((hcp' (M.crossing c)).trans (hcp c))
  have hMk : ∀ k, M'.circle (M.circle k) = k := by
    have hcast : ∀ k : Fin (X.1.toLinkDiagram X.2).numFreeCircles, M'.circle (M.circle
        (k.castSucc : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1))) = (k.castSucc : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1)) :=
      fun k => by
        refine M'.circle.eq_symm_apply.1 ?_
        refine G.toDrawing.freeCircle.injective (Subtype.ext ?_)
        obtain ⟨u, hu⟩ := ((hcirc k).trans (hcirc' k).symm).subset ⟨0, rfl⟩
        exact (G.link.toPeriodOne.eq_imp _ _ _ _ hu).1.symm
    show ∀ k : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1), _
    intro k
    induction k using Fin.lastCases with
    | cast k => exact hcast k
    | last =>
      by_contra hne
      obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.2 hne
      exact (Fin.castSucc_lt_last k).ne (M.circle.injective (M'.circle.injective
        ((hcast k).trans hk)))
  have hMp : ∀ p, M'.point (M.point p) = p := by
    rintro (⟨c, i⟩ | k)
    exacts [congrArg inl (Prod.ext (hMc c) rfl), congrArg inr (hMk k)]
  -- the steps and their values
  obtain ⟨χ₁, β, hχ₁, hβ, hl₁⟩ := hw₁.exists_class hκ hb0 (Icc_subset_Icc le_rfl hb1.le)
    T.slice_zero hsl
  obtain ⟨χ₂, ρ, hχ₂, hρ, hl₂⟩ := hw₂.exists_class hκ hb1 (Icc_subset_Icc hb0.le le_rfl)
    hsl T.slice_one
  obtain ⟨χ₁', ρ', hχ₁', hρ', hl₁'⟩ := hw₁'.exists_class hκ ha0 (Icc_subset_Icc le_rfl ha1.le)
    T'.slice_zero hsl'
  obtain ⟨χ₂', δ, hχ₂', hδ, hl₂'⟩ := hw₂'.exists_class hκ ha1 (Icc_subset_Icc ha0.le le_rfl)
    hsl' T'.slice_one
  set P₁ := BarNatan.colourPairing (windingCycle F.drawnDiagram) (windingCycle ⟨L, _, W⟩) β
  set P₂ := BarNatan.colourPairing (windingCycle ⟨L, _, W⟩) (windingCycle G.drawnDiagram) ρ
  set P₁' := BarNatan.colourPairing (windingCycle G.drawnDiagram) (windingCycle ⟨L', _, W'⟩) ρ'
  set P₂' := BarNatan.colourPairing (windingCycle ⟨L', _, W'⟩) (windingCycle F.drawnDiagram) δ
  have hv : E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
      ((κ F.drawnDiagram).liftClass (κ G.drawnDiagram)
        ((Ring.inverse P₁ * Ring.inverse P₂) • gaussianClass (β ≫ ρ))) := by
    refine ⟨T, ((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ hb0 hsl hw₁).cons _ hb1
      T.slice_one hw₂, χ₁ ≫ χ₂, hT, ?_, ?_⟩
    · unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
      refine ⟨_, χ₁, χ₂, ?_, hχ₂, rfl⟩
      unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
      refine ⟨_, 𝟙 _, χ₁, ?_, hχ₁, (Category.id_comp _).symm⟩
      unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
      rfl
    · rw [gaussianClass_comp,
        show (Ring.inverse P₁ * Ring.inverse P₂) • (gaussianClass β ≫ gaussianClass ρ) =
          (Ring.inverse P₁ • gaussianClass β) ≫ (Ring.inverse P₂ • gaussianClass ρ) by
          rw [Linear.smul_comp, Linear.comp_smul, smul_smul],
        ← FormalComparison.liftClass_comp _ (κ ⟨L, _, W⟩), Functor.map_comp, hl₁, hl₂]
  have hv' : E.reverse.toSlab.IsDisorientedValue G.toDrawing F.toDrawing
      ((κ G.drawnDiagram).liftClass (κ F.drawnDiagram)
        ((Ring.inverse P₁' * Ring.inverse P₂') • gaussianClass (ρ' ≫ δ))) := by
    refine ⟨T', ((Canon.LinkHomology.Movie.nil G.toDrawing).cons _ ha0 hsl' hw₁').cons _ ha1
      T'.slice_one hw₂', χ₁' ≫ χ₂', hT', ?_, ?_⟩
    · unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
      refine ⟨_, χ₁', χ₂', ?_, hχ₂', rfl⟩
      unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
      refine ⟨_, 𝟙 _, χ₁', ?_, hχ₁', (Category.id_comp _).symm⟩
      unfold Canon.LinkHomology.Movie.IsDisorientedMovieMap
      rfl
    · rw [gaussianClass_comp,
        show (Ring.inverse P₁' * Ring.inverse P₂') • (gaussianClass ρ' ≫ gaussianClass δ) =
          (Ring.inverse P₁' • gaussianClass ρ') ≫ (Ring.inverse P₂' • gaussianClass δ) by
          rw [Linear.smul_comp, Linear.comp_smul, smul_smul],
        ← FormalComparison.liftClass_comp _ (κ ⟨L', _, W'⟩), Functor.map_comp, hl₁', hl₂']
  -- the colours along the steps
  have hkβ : ∀ p, windingColour ⟨L, _, W⟩ (keptPoint (X.1.toLinkDiagram X.2) p) = windingColour F.drawnDiagram p :=
    hw₁.keepsColours_windingColour hb0 (Icc_subset_Icc le_rfl hb1.le) T.slice_zero hsl
  have hkρ : ∀ p, windingColour G.drawnDiagram (M.point p) = windingColour ⟨L, _, W⟩ p :=
    hw₂.keepsColours_windingColour hb1 (Icc_subset_Icc hb0.le le_rfl) hsl T.slice_one
  have hkρ' : ∀ p, windingColour ⟨L', _, W'⟩ (M'.point p) = windingColour G.drawnDiagram p :=
    hw₁'.keepsColours_windingColour ha0 (Icc_subset_Icc le_rfl ha1.le) T'.slice_zero hsl'
  have hkδ : ∀ p, windingColour ⟨L', _, W'⟩ (keptPoint (X.1.toLinkDiagram X.2) p) = windingColour F.drawnDiagram p :=
    hw₂'.keepsColours_windingColour ha1 (Icc_subset_Icc ha0.le le_rfl) hsl' T'.slice_one
  have hP := colourPairing_birth_mul_death hkβ hkρ hMp hkρ' hkδ hMc hβ hρ hρ' hδ
  refine ⟨β ≫ ρ, ρ' ≫ δ, _, _, hv, hv', fun q => ?_⟩
  rw [show Ring.inverse P₁ * Ring.inverse P₂ * (Ring.inverse P₁' * Ring.inverse P₂') =
      Ring.inverse (P₁ * P₂ * (P₁' * P₂')) by
    rw [← Ring.mul_inverse_rev, ← Ring.mul_inverse_rev, ← Ring.mul_inverse_rev]
    congr 1; ring]
  rw [show P₁ * P₂ * (P₁' * P₂') = _ from hP]
  have hρc' := MovieStep.formalChains_relabel (R := GaussianInt) M' hρ'
  have hδc := MovieStep.formalChains_death (R := GaussianInt) hδ
  have hpull := eqOnHomology_birth_pullback (R := GaussianInt) (V := F.toDrawing)
    (U := G.toDrawing) (M' := M') hkβ hkρ e hold hnew
    ((relabelChains_comp_of_isPlanar (P := identityRelabelling _) (fun c => (hMc c).symm)
      (fun k => (hMk k).symm) W.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram
      W.isPlanar_ofLinkDiagram).trans (relabelChains_identityRelabelling W.isPlanar_ofLinkDiagram))
    (ψ := formalChains GaussianInt (β ≫ ρ)) (ψ' := formalChains GaussianInt (ρ' ≫ δ))
    (by rw [formalChains_comp, MovieStep.formalChains_relabel (R := GaussianInt) M hρ,
      MovieStep.formalChains_birth (R := GaussianInt) hβ])
    (by rw [formalChains_comp, hρc', hδc])
    (khovanovDifferential_comp_formalChains (β ≫ ρ))
    (khovanovDifferential_comp_formalChains (ρ' ≫ δ)) q
  refine EqOnHomology.trans (EqOnHomology.of_eq ?_) (hpull.trans (EqOnHomology.of_eq
    (congrArg _ ?_)))
  · rw [inverse_windingSign, ← Int.cast_smul_eq_zsmul GaussianInt]
    rfl
  · simp [SaddleGraph.pullback, SaddleGraph.poly]
    congr 1

end Knot

end

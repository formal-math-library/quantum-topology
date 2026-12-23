/-
The meridian classes of the components of a link with an oriented code.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Knot.Menasco.SmallLoops
import Canon.Bridge.Proofs.Knot.WirtingerLabels

/-!
# The meridian classes of a link with an oriented code

The group of a link of `ℝ³` with an oriented code is the Wirtinger group of the code, by an
isomorphism that carries a meridian class of each component to a conjugate of a generator.  The
loops near a point of a component are powers of its class up to conjugation.

## Main results

* `Diagram.PD.IsDiagramOf.exists_meridianClasses`: the isomorphism and the classes.
-/

noncomputable section

open Set Filter Topology FundamentalGroup
open scoped Manifold

namespace Diagram.PD.IsDiagramOf

open Canon

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {P : PD} {o : P.Orientation}

/-- **The meridian classes.**  The group of a link of `ℝ³` with an oriented code is the Wirtinger
group of the code.  The components have classes `m i` in it that are conjugate to the generators,
every generator to one of them; near each point of the component `i` the loops off the link are
powers of `m i` up to conjugation, and every neighbourhood has one of them in the class `m i`. -/
theorem exists_meridianClasses (hD : P.IsDiagramOf o L) :
    ∃ (u : L.complement) (E : FundamentalGroup L.complement u ≃* (P.toLinkDiagram o).WirtingerGroup)
      (m : Fin n → FundamentalGroup L.complement u),
      (∀ i, (∃ x, IsConj (E (m i)) ((P.toLinkDiagram o).arcGen x)) ∨
        ∃ k, IsConj (E (m i)) ((P.toLinkDiagram o).circleGen k)) ∧
      (∀ x, ∃ i, IsConj (E (m i)) ((P.toLinkDiagram o).arcGen x)) ∧
      (∀ k, ∃ i, IsConj (E (m i)) ((P.toLinkDiagram o).circleGen k)) ∧
      (∀ i, ∀ p ∈ range (L i), ∃ N ∈ 𝓝 p, ∀ γ : C(Circle, L.complement),
        (∀ z, (γ z).1 ∈ N) → ∃ k : ℤ, IsFreelyConj γ (m i ^ k)) ∧
      ∀ i, ∀ p ∈ range (L i), ∀ N ∈ 𝓝 p, ∃ γ : C(Circle, L.complement),
        (∀ z, (γ z).1 ∈ N) ∧ IsFreelyConj γ (m i) := by
  classical
  obtain ⟨M, hiso, hproj⟩ := PD.isDiagramOf_iff_represents.1 hD
  obtain ⟨e, ψ, g₀, H⟩ := hiso.symm
  obtain ⟨V⟩ := hproj.nonempty_visits
  obtain ⟨x₀, hx₀⟩ := M.isPathConnected_upperRegion.nonempty
  obtain ⟨E₀, gμ, cm, hgμ, hE₀, hE₀c⟩ := V.exists_mulEquiv_wirtingerGroup hx₀
  have hl := V.isWirtingerLabelling_meridian hx₀ hgμ
  obtain ⟨m₀, hm₁, hm₂, hm₃, hm₄⟩ := V.exists_smallLoopClass hx₀ hgμ
  let h : ↥M.complement ≃ₜ L.complement :=
    (Canon.Link.complementHomeomorph e ψ g₀ H).trans L.complementPeriodOne
  let f : C(↥M.complement, L.complement) := h
  let f' : C(L.complement, ↥M.complement) := h.symm
  have hval : ∀ y, (f y).1 = ψ.toFun 1 y.1 := fun _ => rfl
  have hψ : Continuous (ψ.toFun 1) :=
    (ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).continuous
  have hψ' : Continuous (ψ.invFun 1) :=
    (ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).continuous
  let F : FundamentalGroup ↥M.complement x₀ ≃* FundamentalGroup L.complement (f x₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map f x₀)
      (FundamentalGroup.map_homeomorph_bijective h x₀)
  let ι : Fin n ≃ Fin M.numComponents := e.symm
  have hpc := isPathConnected_iff_pathConnectedSpace.1 (Canon.Link.isPathConnected_complement M)
  -- points of the components correspond
  have hpt : ∀ i, ∀ p ∈ range (L i), ψ.invFun 1 p ∈ range (M.curve (ι i)) := by
    rintro i _ ⟨t, rfl⟩
    have hmem : L i t ∈ L.toPeriodOne.image := by
      refine mem_iUnion.2 ⟨i, t / (2 * Real.pi), ?_⟩
      show L i (2 * Real.pi * (t / (2 * Real.pi))) = L i t
      rw [mul_div_cancel₀ t (by positivity)]
    rw [← Canon.Link.image_eq_of_isotopy e ψ g₀ H] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
    have he : L.toPeriodOne.curve (e j) ((g₀ j).toFun s) =
        L.toPeriodOne.curve i (t / (2 * Real.pi)) := by
      rw [← H j s, hyx]
      show L i t = L i (2 * Real.pi * (t / (2 * Real.pi)))
      rw [mul_div_cancel₀ t (by positivity)]
    have hij : ι i = j := by
      rw [show ι i = e.symm i from rfl, ← (L.toPeriodOne.eq_imp _ _ _ _ he).1]
      exact e.symm_apply_apply j
    exact ⟨s, by rw [hij, ← hyx, ψ.left_inv]⟩
  -- the generators
  have hout : ∀ x, ∃ v : Fin (P.toLinkDiagram o).numCrossings × Bool,
      gμ x = gμ (v.1, (P.toLinkDiagram o).outSlot v.1 v.2) := by
    intro x
    cases hx : (P.toLinkDiagram o).isOutgoing x
    · exact ⟨_, (hl.edge x).symm.trans (congrArg gμ ((P.toLinkDiagram o).outSlot_visitOfSlot
        (by rw [LinkDiagram.isOutgoing_edge, hx]; rfl)).symm)⟩
    · exact ⟨_, congrArg gμ ((P.toLinkDiagram o).outSlot_visitOfSlot hx).symm⟩
  have hfree : ∀ i, (∀ v, V.comp v ≠ i) → ∃ k, IsConj (E₀ (m₀ i))
      ((P.toLinkDiagram o).circleGen k) := fun i hi => by
    refine ⟨cm ⟨i, hi⟩, ?_⟩
    have h' := E₀.toMonoidHom.map_isConj (hm₂ i hi)
    rwa [MulEquiv.coe_toMonoidHom, hE₀c ⟨i, hi⟩ 0] at h'
  have hE : ∀ i, (F.symm.trans E₀) (F (m₀ (ι i))) = E₀ (m₀ (ι i)) := fun i => by simp
  refine ⟨f x₀, F.symm.trans E₀, fun i => F (m₀ (ι i)), fun i => ?_, fun x => ?_, fun k => ?_,
    fun i p hp => ?_, fun i p hp N hN => ?_⟩
  · rw [hE]
    by_cases hv : ∀ v, V.comp v ≠ ι i
    · exact .inr (hfree _ hv)
    · obtain ⟨v, hv⟩ := not_forall.1 hv
      refine .inl ⟨(v.1, (P.toLinkDiagram o).outSlot v.1 v.2), ?_⟩
      have h' := E₀.toMonoidHom.map_isConj (hm₁ v)
      rwa [MulEquiv.coe_toMonoidHom, hE₀, not_not.1 hv] at h'
  · obtain ⟨v, hv⟩ := hout x
    refine ⟨ι.symm (V.comp v), ?_⟩
    rw [hE, ι.apply_symm_apply, ← hE₀ x, hv]
    exact E₀.toMonoidHom.map_isConj (hm₁ v)
  · refine ⟨ι.symm (cm.symm k).1, ?_⟩
    rw [hE, ι.apply_symm_apply]
    have h' := E₀.toMonoidHom.map_isConj (hm₂ _ (cm.symm k).2)
    rwa [MulEquiv.coe_toMonoidHom, hE₀c (cm.symm k) 0, cm.apply_symm_apply] at h'
  · obtain ⟨N, hN, hloop⟩ := hm₃ _ _ (hpt i p hp)
    refine ⟨ψ.invFun 1 ⁻¹' N, hψ'.continuousAt.preimage_mem_nhds hN, fun γ hγ => ?_⟩
    obtain ⟨k, hk⟩ := hloop (f'.comp γ) hγ
    refine ⟨k, ?_⟩
    have h' := hk.map f (hpc.joined _ _).somePath
    rw [show f.comp (f'.comp γ) = γ from ContinuousMap.ext fun z => h.apply_symm_apply (γ z),
      map_zpow] at h'
    exact h'
  · obtain ⟨γ, hγ, hk⟩ := hm₄ _ _ (hpt i p hp) (ψ.toFun 1 ⁻¹' N) (by
      refine hψ.continuousAt.preimage_mem_nhds ?_
      rwa [ψ.right_inv])
    exact ⟨f.comp γ, fun z => hγ z, hk.map f (hpc.joined _ _).somePath⟩

end Diagram.PD.IsDiagramOf

end

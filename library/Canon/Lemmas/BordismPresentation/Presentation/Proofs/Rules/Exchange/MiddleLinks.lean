/-
Components across a reversed handle followed by a handle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Colours
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Kernel

/-!
# Components across a middle surface

A composite of a reversed handle and a handle determines where the second handle sends each
component of the middle surface other than a sphere, and it links two outer points only along a
component of the middle which both handles join to them.

## Main results

* `BordismPresentation.Surgery.IsBelt.exists_indicator`: the component of an outgoing point as a
  map of the bordism.
* `BordismPresentation.Surgery.linked_of_middle_eq`: the composite determines the second handle on
  components which are no spheres.
* `BordismPresentation.Surgery.not_linked_reverse_comp`: linking through the middle.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology CategoryTheory BordismB
open Manifold (halfLineMk halfLineCoord)
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {K L M : ClosedOrientedManifold 2}

/-- The component of an outgoing point of a handle of index one as a map of its bordism. -/
theorem IsBelt.exists_indicator {x : L ⟶ M} {γ : C(Circle, M.carrier)} (hx : IsBelt x γ)
    {W : BordismB L M} (e : x = Hom.mk W) (w : M.carrier) :
    ∃ χ : C(W.carrier, Bool), (∀ m, χ (W.outEnd m) = true ↔ m ∈ connectedComponent w) ∧
      ∀ y, χ (W.inEnd y) = true ↔ Linked x y w := by
  classical
  have : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M.carrier
  have hc : Continuous fun m : M.carrier => decide (m ∈ connectedComponent w) :=
    (IsLocallyConstant.iff_eventually_eq _).2 (fun m => Filter.eventually_of_mem
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun m' hm' => decide_eq_decide.2
        ⟨fun h => mem_connectedComponent_trans h (mem_connectedComponent_symm hm'),
          fun h => mem_connectedComponent_trans h hm'⟩) |>.continuous
  obtain ⟨U, hU⟩ := hx.separated W e
  refine ⟨(⟨hc.connectedComponentsLift, hc.connectedComponentsLift_continuous⟩ :
    C(ConnectedComponents M.carrier, Bool)).comp U, fun m => ?_, fun y => ?_⟩
  · show hc.connectedComponentsLift (U (W.outEnd m)) = true ↔ _
    rw [hU, hc.connectedComponentsLift_apply_coe, decide_eq_true_iff]
  · obtain ⟨m, hm⟩ := hx.exists_linked y
    show hc.connectedComponentsLift (U (W.inEnd y)) = true ↔ _
    rw [apply_eq_of_mem_connectedComponent U (hm.mem_rep e), hU,
      hc.connectedComponentsLift_apply_coe, decide_eq_true_iff]
    exact ⟨fun h => hm.congr mem_connectedComponent (mem_connectedComponent_symm h),
      fun h => h.mem hx.separated hm⟩

/-- **Linking through the middle.**  When a point of the reversed handle and a point of the handle
are each linked to one component of the middle, the same one, the composite links the first to
no other component. -/
theorem not_linked_reverse_comp {A : L ⟶ K} {B : L ⟶ M} {c : C(Circle, K.carrier)}
    {β : C(Circle, M.carrier)} (hA : IsBelt A c) (hB : IsBelt B β) {t : L.carrier}
    {k : K.carrier} {w f : M.carrier} (htk : Linked A t k) (htw : Linked B t w)
    (hA1 : ∀ z, Linked A z k → z ∈ connectedComponent t)
    (hB1 : ∀ z, Linked B z w → z ∈ connectedComponent t) (hf : f ∉ connectedComponent w) :
    ¬Linked ((Hom.reverse A : K ⟶ L) ≫ B) k f := by
  intro h
  refine hf ((hA.iff_of_linked_reverse_comp hB (U := (· ∈ connectedComponent k))
    (V := (· ∈ connectedComponent w)) (mem_connectedComponent_congr k)
    (mem_connectedComponent_congr w) (fun z i j hi hj => ⟨fun hk => ?_, fun hw => ?_⟩) h).1
      mem_connectedComponent)
  · exact htw.mem hB.separated (hj.congr_left (mem_connectedComponent_symm
      (hA1 z (hi.congr mem_connectedComponent (mem_connectedComponent_symm hk)))))
  · exact htk.mem hA.separated (hi.congr_left (mem_connectedComponent_symm
      (hB1 z (hj.congr mem_connectedComponent (mem_connectedComponent_symm hw)))))

/-- **A middle component which is no sphere.**  When a reversed handle followed by either of two
handles gives one class, the two handles send a component of the middle which is no sphere to
one component. -/
theorem linked_of_middle_eq {A : L ⟶ K} {B B' : L ⟶ M} {c : C(Circle, K.carrier)}
    {β β' : C(Circle, M.carrier)} (hA : IsBelt A c) (hB : IsBelt B β) (hB' : IsBelt B' β')
    (h : (Hom.reverse A : K ⟶ L) ≫ B = (Hom.reverse A : K ⟶ L) ≫ B') {p : L.carrier}
    (hp : ¬Surface.IsOfType (connectedComponent p) 0 0 0) {w : M.carrier} (hw : Linked B p w) :
    Linked B' p w := by
  by_contra hw'
  apply hp
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep A
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep B
  obtain ⟨W₃, rfl⟩ := Hom.exists_rep B'
  have := pathConnectedSpace_pathComponent p
  have : LocallyPathConnectedSpace L.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  obtain ⟨u, hu, hu'⟩ := exists_componentRetraction L p
  let ρ : C(L.carrier, L.carrier) := ⟨fun y => u y, continuous_subtype_val.comp u.continuous⟩
  have hρp : ∀ y ∈ pathComponent p, ρ y = y := fun y hy => congrArg Subtype.val (hu ⟨y, hy⟩)
  obtain ⟨U₁, hU₁⟩ := (hA.isAscending rfl).exists_extension _ u
  obtain ⟨U₂, hU₂⟩ := (hB.isAscending rfl).exists_extension _ u
  obtain ⟨χ, hIout, hIin⟩ := hB.exists_indicator rfl w
  let V₁ : C(W₁.carrier, L.carrier) :=
    ⟨fun z => U₁ z, continuous_subtype_val.comp U₁.continuous⟩
  -- over the second handle constant off the component of `w`
  let V₂ : C(W₂.carrier, L.carrier) := ⟨fun z => bif χ z then (U₂ z : L.carrier) else p, by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have hz : χ ⁻¹' {χ z} ∈ 𝓝 z :=
      ((isOpen_discrete _).preimage χ.continuous).mem_nhds rfl
    cases hI : χ z
    · exact (continuousAt_const (y := p)).congr (Filter.eventually_of_mem hz fun z' hz' => by
        simp [show χ z' = false from hz'.trans hI])
    · exact ((continuous_subtype_val.comp U₂.continuous).continuousAt).congr
        (Filter.eventually_of_mem hz fun z' hz' => by simp [show χ z' = true from hz'.trans hI])⟩
  have hV₁ : ∀ y, V₁ (W₁.inEnd y) = ρ y := fun y =>
    congrArg Subtype.val (DFunLike.congr_fun hU₁ y)
  have hV₂ : ∀ y, V₂ (W₂.inEnd y) = ρ y := fun y => by
    show (bif χ (W₂.inEnd y) then (U₂ (W₂.inEnd y) : L.carrier) else p) = ρ y
    cases hI : χ (W₂.inEnd y)
    · refine (hu' y fun hy => ?_).symm
      exact Bool.false_ne_true (hI.symm.trans ((hIin y).2 (hw.congr_left
        (pathComponent_eq_connectedComponent p ▸ hy))))
    · exact congrArg Subtype.val (DFunLike.congr_fun hU₂ y)
  let X := glue W₁.reverse W₂
  let X' := glue W₁.reverse W₃
  have hX := isGluing_glue W₁.reverse W₂
  have hX' := isGluing_glue W₁.reverse W₃
  obtain ⟨R, hR₁, hR₂⟩ := Handle.exists_glue_map hX V₁ V₂
    (ContinuousMap.ext fun y => (hV₁ y).trans (hV₂ y).symm)
  have e : Hom.mk X' = Hom.mk X :=
    ((Hom.mk_comp_mk W₁.reverse W₃).symm.trans (congrArg
      (fun z : K ⟶ L => z ≫ (Hom.mk W₃ : L ⟶ M)) (Hom.reverse_mk W₁)).symm).trans
      (h.symm.trans ((congrArg (fun z : K ⟶ L => z ≫ (Hom.mk W₂ : L ⟶ M))
        (Hom.reverse_mk W₁)).trans (Hom.mk_comp_mk W₁.reverse W₂)))
  obtain ⟨Ψ, hin, hout⟩ := BordismB.Equiv.exists_homeomorph (Hom.mk_eq_mk_iff.1 e)
  have h0 : halfLineCoord (halfLineMk 0) = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  let Φ₁ : C(W₁.carrier, L.carrier) :=
    R.comp ⟨fun z => Ψ (W₁.reverse.glueInl W₃ z), Ψ.continuous.comp hX'.continuous_left⟩
  let Φ₃ : C(W₃.carrier, L.carrier) :=
    R.comp ⟨fun z => Ψ (W₁.reverse.glueInr W₃ z), Ψ.continuous.comp hX'.continuous_right⟩
  have e₁ : ∀ k, Φ₁ (W₁.outEnd k) = V₁ (W₁.outEnd k) := fun k => by
    obtain ⟨ε, hε, hj⟩ := hX'.exists_inCollar
    obtain ⟨ε', hε', hj'⟩ := hX.exists_inCollar
    show R (Ψ (W₁.reverse.glueInl W₃ (W₁.reverse.inCollar (halfLineMk 0, k)))) = _
    rw [hj _ (h0.trans_lt hε)]
    exact (congrArg R (hin k)).trans
      ((congrArg R (hj' (halfLineMk 0, k) (h0.trans_lt hε')).symm).trans (hR₁ _))
  have e₃ : ∀ m, Φ₃ (W₃.outEnd m) = V₂ (W₂.outEnd m) := fun m => by
    obtain ⟨ε, hε, hj⟩ := hX'.exists_outCollar
    obtain ⟨ε', hε', hj'⟩ := hX.exists_outCollar
    show R (Ψ (W₁.reverse.glueInr W₃ (W₃.outCollar (halfLineMk 0, m)))) = _
    rw [hj _ (h0.trans_lt hε)]
    exact (congrArg R (hout m)).trans
      ((congrArg R (hj' (halfLineMk 0, m) (h0.trans_lt hε')).symm).trans (hR₂ _))
  have hseam : ∀ y, Φ₃ (W₃.inEnd y) = Φ₁ (W₁.inEnd y) := fun y =>
    congrArg (fun z => R (Ψ z)) ((hX'.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm
  obtain ⟨q, hq⟩ := (hA.isAscending rfl).exists_conj Φ₁ V₁ e₁ p
  obtain ⟨y, s, hs⟩ := (hB'.isAscending rfl).exists_lift p
  have hy : y ∉ connectedComponent w := fun hm => hw' ((show Linked (Hom.mk W₃) p y from
    ⟨W₃, rfl, (isPreconnected_range s.continuous).subset_connectedComponent ⟨1, s.target⟩
      ⟨0, s.source⟩⟩).congr mem_connectedComponent (mem_connectedComponent_symm hm))
  have hconst : ∀ m ∈ connectedComponent y, Φ₃ (W₃.outEnd m) = p := fun m hm => by
    refine (e₃ m).trans ?_
    show (bif χ (W₂.outEnd m) then (U₂ (W₂.outEnd m) : L.carrier) else p) = p
    rw [Bool.eq_false_iff.2 fun hI => hy (mem_connectedComponent_trans ((hIout m).1 hI)
      (mem_connectedComponent_symm hm))]
    rfl
  refine isOfType_zero_of_loops fun γ => ?_
  obtain ⟨δ, hδ⟩ := hs γ
  -- the loop is null on the side of the other handle
  have hnull : (γ.map (Φ₁.comp W₁.inEnd).continuous).Homotopic
      (Path.refl (Φ₁ (W₁.inEnd p))) := by
    have g₁ := (hδ.map Φ₃).pathCast (hseam p).symm (hseam p).symm
    rw [show ((γ.map W₃.inEnd.continuous).map Φ₃.continuous).cast (hseam p).symm (hseam p).symm =
      γ.map (Φ₁.comp W₁.inEnd).continuous from Path.ext (funext fun t => hseam (γ t))] at g₁
    refine g₁.trans ?_
    let a : Path (Φ₁ (W₁.inEnd p)) (Φ₃ (W₃.outEnd y)) :=
      (s.map Φ₃.continuous).cast (hseam p).symm rfl
    have hd : (δ.map W₃.outEnd.continuous).map Φ₃.continuous = Path.refl (Φ₃ (W₃.outEnd y)) :=
      Path.ext (funext fun t => (hconst (δ t) ((isPreconnected_range δ.continuous
        ).subset_connectedComponent ⟨0, δ.source⟩ ⟨t, rfl⟩)).trans
          (hconst y mem_connectedComponent).symm)
    have hcast : ((s.trans ((δ.map W₃.outEnd.continuous).trans s.symm)).map
        Φ₃.continuous).cast (hseam p).symm (hseam p).symm =
          a.trans (((δ.map W₃.outEnd.continuous).map Φ₃.continuous).trans a.symm) := by
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      rfl
    rw [hcast, hd]
    refine Path.Homotopic.Quotient.eq.1 ?_
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl]
    simp
  have hρ₀ : p = V₁ (W₁.inEnd p) := ((hV₁ p).trans (hρp p (mem_pathComponent_self p))).symm
  have hγ : γ.map (V₁.comp W₁.inEnd).continuous = γ.cast hρ₀.symm hρ₀.symm :=
    Path.ext (funext fun t => (hV₁ (γ t)).trans
      (hρp _ ⟨(γ.subpath 0 t).cast γ.source.symm rfl⟩))
  have hconj := (hq γ).symm.trans hnull
  rw [hγ] at hconj
  let a : Path p (Φ₁ (W₁.inEnd p)) := q.cast hρ₀ rfl
  have H₁ : (a.symm.trans (γ.trans a)).Homotopic (Path.refl _) := hconj
  refine Path.Homotopic.Quotient.eq.1 ?_
  have G₁ := Path.Homotopic.Quotient.eq.2 H₁
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at G₁ ⊢
  have key := congrArg (fun z => (Path.Homotopic.Quotient.mk a).trans
    (z.trans (Path.Homotopic.Quotient.mk a).symm)) G₁
  simp [Path.Homotopic.Quotient.trans_assoc] at key
  rw [← Path.Homotopic.Quotient.trans_assoc] at key
  simpa using key

end BordismPresentation.Surgery

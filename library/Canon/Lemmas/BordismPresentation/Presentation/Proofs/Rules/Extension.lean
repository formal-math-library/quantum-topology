/-
Bordisms built on their incoming end by handles of index zero and one.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.HandleTrack
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Pieces
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.Cospan

/-!
# Extension of maps from the incoming end

A bordism built on its incoming end by handles of index at most one is seen from that end as
follows: maps of the end into a path connected space extend over the bordism, and the loops of
the end are, up to tracks, loops of the outgoing end.  Handles of index zero and one have this
property and it passes to gluings.

## Main definitions

* `BordismPresentation.Handle.IsAscending W`: these two properties.

## Main results

* `BordismPresentation.Handle.IsAscending.of_isOneHandle`,
  `BordismPresentation.Handle.IsAscending.of_isZeroHandle`: handles.
* `BordismPresentation.Handle.IsAscending.of_isGluing`: gluings.
* `BordismPresentation.Surgery.IsBelt.isAscending`, `IsBirth.isAscending`: every representative.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Handle

variable {L M N : ClosedOrientedManifold 2}

/-- A bordism over whose incoming end maps into path connected spaces extend and in which the
loops of that end are conjugate to loops of the outgoing end. -/
structure IsAscending (W : BordismB L M) : Prop where
  /-- Maps of the incoming end into path connected spaces extend. -/
  exists_extension : ∀ (T : Type) [TopologicalSpace T] [PathConnectedSpace T]
    (u : C(L.carrier, T)), ∃ U : C(W.carrier, T), U.comp W.inEnd = u
  /-- The loops of the incoming end are conjugate to loops of the outgoing end by a track. -/
  exists_lift : ∀ x : L.carrier, ∃ (y : M.carrier) (p : Path (W.inEnd x) (W.outEnd y)),
    ∀ γ : Path x x, ∃ δ : Path y y, (γ.map W.inEnd.continuous).Homotopic
      (p.trans ((δ.map W.outEnd.continuous).trans p.symm))

/-- A homotopy in a square: the bottom edge is the composite of the other three. -/
theorem homotopic_of_square {X : Type*} [TopologicalSpace X] (G : C(I × I, X)) {a b : X}
    (h₀ : G (0, 0) = a) (h₁ : G (0, 1) = a) (bottom : Path a a) (side : Path a b) (top : Path b b)
    (hbottom : ∀ s, bottom s = G (0, s)) (hside : ∀ t, side t = G (t, 0))
    (hside' : ∀ t, side t = G (t, 1)) (htop : ∀ s, top s = G (1, s)) :
    bottom.Homotopic (side.trans (top.trans side.symm)) := by
  let up : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let ovr : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  let dwn : Path ((1, 1) : I × I) (0, 1) :=
    ⟨⟨fun t => (σ t, 1), by fun_prop⟩, by simp, by simp⟩
  let bot : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : SimplyConnectedSpace (I × I) := SimplyConnectedSpace.ofContractible _
  have hsq : bot.Homotopic (up.trans (ovr.trans dwn)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hb₀ : b = G (1, 0) := by rw [← hside 1, side.target]
  have hb₁ : b = G (1, 1) := by rw [← hside' 1, side.target]
  have key := (hsq.map G).pathCast h₀.symm h₁.symm
  rw [show (bot.map G.continuous).cast h₀.symm h₁.symm = bottom from
    Path.ext (funext fun s => (hbottom s).symm), Path.map_trans, Path.map_trans] at key
  rw [show side = (up.map G.continuous).cast h₀.symm hb₀ from
      Path.ext (funext fun t => hside t),
    show top = (ovr.map G.continuous).cast hb₀ hb₁ from Path.ext (funext fun s => htop s),
    show ((up.map G.continuous).cast h₀.symm hb₀).symm = (dwn.map G.continuous).cast hb₁ h₁.symm
      from Path.ext (funext fun t => by
        show G (σ t, 0) = G (σ t, 1)
        rw [← hside, ← hside'])]
  exact key.trans (Path.Homotopic.refl _)

/-- Loops which avoid a set off which the top of a cylinder lies in the outgoing end are, up to a
track, loops of the outgoing end. -/
theorem exists_lift_of_cylinder {W : BordismB L M} {c : L.carrier × I → W.carrier}
    (hc : IsEndCylinder W c) {F : Set L.carrier} (htop : ∀ x ∉ F, ∃ y, W.outEnd y = c (x, 1))
    (hoff : ∀ x : L.carrier, ∃ x₁, x₁ ∉ F ∧ Joined x x₁)
    (havoid : ∀ {x₁ : L.carrier} (γ : Path x₁ x₁), x₁ ∉ F →
      ∃ q : Path x₁ x₁, (∀ t, q t ∉ F) ∧ γ.Homotopic q) (x : L.carrier) :
    ∃ (y : M.carrier) (p : Path (W.inEnd x) (W.outEnd y)), ∀ γ : Path x x, ∃ δ : Path y y,
      (γ.map W.inEnd.continuous).Homotopic
        (p.trans ((δ.map W.outEnd.continuous).trans p.symm)) := by
  obtain ⟨x₁, hx₁, ⟨s⟩⟩ := hoff x
  obtain ⟨y, hy⟩ := htop x₁ hx₁
  let p₁ : Path (W.inEnd x₁) (W.outEnd y) :=
    { toFun := fun t => c (x₁, t)
      continuous_toFun := hc.continuous.comp (continuous_const.prodMk continuous_id)
      source' := hc.apply_zero x₁
      target' := hy.symm }
  refine ⟨y, (s.map W.inEnd.continuous).trans p₁, fun γ => ?_⟩
  obtain ⟨q, hq, hqh⟩ := havoid (s.symm.trans (γ.trans s)) hx₁
  choose Y hY using fun t => htop (q t) (hq t)
  have hinj : Injective W.outEnd := fun _ _ h => congrArg Prod.snd (W.injective_outCollar h)
  have hYc : Continuous Y :=
    (W.outEnd.continuous.isClosedEmbedding hinj).isEmbedding.continuous_iff.2
      ((hc.continuous.comp (q.continuous.prodMk continuous_const)).congr fun t => (hY t).symm)
  let δ : Path y y :=
    { toFun := Y
      continuous_toFun := hYc
      source' := hinj (by rw [hY, q.source, hy])
      target' := hinj (by rw [hY, q.target, hy]) }
  refine ⟨δ, ?_⟩
  have hsq := homotopic_of_square
    ⟨fun r : I × I => c (q r.2, r.1),
      hc.continuous.comp ((q.continuous.comp continuous_snd).prodMk continuous_fst)⟩
    (show c (q 0, 0) = W.inEnd x₁ by rw [q.source, hc.apply_zero])
    (show c (q 1, 0) = W.inEnd x₁ by rw [q.target, hc.apply_zero])
    (q.map W.inEnd.continuous) p₁ (δ.map W.outEnd.continuous)
    (fun r => (hc.apply_zero (q r)).symm) (fun r => by show c (x₁, r) = c (q 0, r); rw [q.source])
    (fun r => by show c (x₁, r) = c (q 1, r); rw [q.target]) fun r => hY r
  have h₁ := Path.Homotopic.Quotient.eq.2 (hqh.map W.inEnd)
  have h₂ := Path.Homotopic.Quotient.eq.2 hsq
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at h₁
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h₁ h₂
  refine Path.Homotopic.Quotient.eq.1 ?_
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [h₂] at h₁
  have h := congrArg (fun a => (Path.Homotopic.Quotient.mk (s.map W.inEnd.continuous)).trans
    (a.trans (Path.Homotopic.Quotient.mk (s.map W.inEnd.continuous)).symm)) h₁
  simp [Path.Homotopic.Quotient.trans_assoc] at h
  rw [← Path.Homotopic.Quotient.trans_assoc] at h
  simp at h
  simpa [Path.Homotopic.Quotient.trans_assoc] using h

/-- Maps of two bordisms which agree along the seam glue to a map of a gluing. -/
theorem exists_glue_map {W₁ : BordismB L M} {W₂ : BordismB M N} {X : BordismB L N}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    {T : Type*} [TopologicalSpace T] (U₁ : C(W₁.carrier, T)) (U₂ : C(W₂.carrier, T))
    (hs : U₁.comp W₁.outEnd = U₂.comp W₂.inEnd) :
    ∃ U : C(X.carrier, T), (∀ a, U (j₁ a) = U₁ a) ∧ ∀ b, U (j₂ b) = U₂ b := by
  let P : C(W₁.carrier ⊕ W₂.carrier, X.carrier) :=
    ⟨Sum.elim j₁ j₂, h.continuous_left.sumElim h.continuous_right⟩
  let R : C(W₁.carrier ⊕ W₂.carrier, T) :=
    ⟨Sum.elim U₁ U₂, U₁.continuous.sumElim U₂.continuous⟩
  have hPs : Surjective P := fun w => by
    rcases (h.range_union.symm ▸ mem_univ w : w ∈ range j₁ ∪ range j₂) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    exacts [⟨.inl q, rfl⟩, ⟨.inr q, rfl⟩]
  have hm : ∀ a b, j₁ a = j₂ b → U₁ a = U₂ b := fun a b e => by
    obtain ⟨y, rfl, rfl⟩ := (h.eq_iff a b).1 e
    exact DFunLike.congr_fun hs y
  have hfac : FactorsThrough R P := by
    rintro (a | a) (b | b) e <;>
      simp only [P, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr] at e
    · rw [h.injective_left e]
    · exact hm a b e
    · exact (hm b a e.symm).symm
    · rw [h.injective_right e]
  have hq : IsQuotientMap P := P.continuous.isClosedMap.isQuotientMap P.continuous hPs
  exact ⟨hq.lift R hfac, fun a => DFunLike.congr_fun (hq.lift_comp R hfac) (.inl a),
    fun b => DFunLike.congr_fun (hq.lift_comp R hfac) (.inr b)⟩

namespace IsAscending

/-- Handles of index one ascend. -/
theorem of_isOneHandle {W : BordismB L M} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    (hW : IsOneHandle W d) : IsAscending W := by
  obtain ⟨hd, c, h, hc, hh, hhi, hu, h0, h1, hm⟩ := hW
  refine ⟨fun T _ _ u => ?_, exists_lift_of_cylinder hc (F := feet d) (fun x hx => ?_) (fun x => ?_)
    fun γ hγ => exists_path_avoid_feet hd γ hγ hγ⟩
  · obtain ⟨U, hU⟩ := Handle.exists_extension hd hc hh hhi hu h0 h1 hm u
      (PathConnectedSpace.joined _ _)
    exact ⟨U, ContinuousMap.ext fun y => by rw [ContinuousMap.comp_apply, ← hc.apply_zero, hU]⟩
  · exact exists_outEnd_eq_top hc (isCompact_range hh).isClosed hu
      fun ⟨q, hq⟩ => hx (mem_feet_of_eq hc.injective h0 h1 hm hq).1
  · obtain ⟨x₁, hx₁, hx₁d⟩ := exists_notMem_feet hd x
    have : LocallyPathConnectedSpace L.carrier :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
    rw [← pathComponent_eq_connectedComponent] at hx₁
    exact ⟨x₁, hx₁d, hx₁⟩

/-- Handles of index zero ascend. -/
theorem of_isZeroHandle {W : BordismB L M} (hW : IsZeroHandle W) : IsAscending W := by
  obtain ⟨c, b, hc, hb, hbi, hcb⟩ := hW
  have hu : range c ∪ range b = univ := hcb.sup_eq_top
  refine ⟨fun T _ hT u => ?_, exists_lift_of_cylinder hc (F := ∅) (fun x _ => ?_)
    (fun x => ⟨x, notMem_empty x, .refl x⟩) fun γ _ =>
      ⟨γ, fun _ => notMem_empty _, .refl γ⟩⟩
  · let t₀ : T := hT.nonempty.some
    let P : (L.carrier × I) ⊕ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → W.carrier :=
      Sum.elim c b
    let R : (L.carrier × I) ⊕ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → T :=
      Sum.elim (fun q => u q.1) fun _ => t₀
    have hPc : Continuous P := hc.continuous.sumElim hb
    have hRc : Continuous R := (u.continuous.comp continuous_fst).sumElim continuous_const
    have hne : ∀ p q, c p ≠ b q := fun p q e =>
      disjoint_left.1 hcb.disjoint (mem_range_self p) ⟨q, e.symm⟩
    have hfac : R.FactorsThrough P := by
      rintro (a | a) (a' | a') e <;> simp only [P, Sum.elim_inl, Sum.elim_inr] at e
      · rw [hc.injective e]
      · exact (hne _ _ e).elim
      · exact (hne _ _ e.symm).elim
      · rfl
    have hPs : Surjective P := fun w => by
      rcases (hu.symm ▸ mem_univ w : w ∈ range c ∪ range b) with ⟨q, rfl⟩ | ⟨q, rfl⟩
      exacts [⟨.inl q, rfl⟩, ⟨.inr q, rfl⟩]
    have hv : ∀ a, extend P R (fun _ => t₀) (P a) = R a := hfac.extend_apply _
    refine ⟨⟨extend P R fun _ => t₀, (hPc.isClosedMap.isQuotientMap hPc hPs).continuous_iff.2
      (hRc.congr fun a => (hv a).symm)⟩, ContinuousMap.ext fun y => ?_⟩
    show extend P R (fun _ => t₀) (W.inEnd y) = u y
    rw [← hc.apply_zero]
    exact hv (.inl (y, 0))
  · exact exists_outEnd_eq_top hc (isCompact_range hb).isClosed hu
      (disjoint_left.1 hcb.disjoint (mem_range_self _))

/-- The property is kept by homeomorphisms relative to the two ends. -/
theorem of_homeomorph {W W' : BordismB L M} (hW : IsAscending W) (ψ : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ x, ψ (W.inEnd x) = W'.inEnd x) (hout : ∀ y, ψ (W.outEnd y) = W'.outEnd y) :
    IsAscending W' := by
  refine ⟨fun T _ _ u => ?_, fun x => ?_⟩
  · obtain ⟨U, hU⟩ := hW.exists_extension T u
    refine ⟨U.comp (ψ.symm : C(W'.carrier, W.carrier)), ContinuousMap.ext fun z => ?_⟩
    show U (ψ.symm (W'.inEnd z)) = u z
    rw [← hin, ψ.symm_apply_apply]
    exact DFunLike.congr_fun hU z
  · obtain ⟨y, p, hp⟩ := hW.exists_lift x
    refine ⟨y, (p.map ψ.continuous).cast (hin x).symm (hout y).symm, fun γ => ?_⟩
    obtain ⟨δ, hδ⟩ := hp γ
    refine ⟨δ, ?_⟩
    have e : γ.map W'.inEnd.continuous =
        ((γ.map W.inEnd.continuous).map ψ.continuous).cast (hin x).symm (hin x).symm :=
      Path.ext (funext fun t => (hin (γ t)).symm)
    have e' : δ.map W'.outEnd.continuous =
        ((δ.map W.outEnd.continuous).map ψ.continuous).cast (hout y).symm (hout y).symm :=
      Path.ext (funext fun t => (hout (δ t)).symm)
    rw [e, e']
    refine ((hδ.map ⟨ψ, ψ.continuous⟩).pathCast (hin x).symm (hin x).symm).trans ?_
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    exact Path.Homotopic.refl _

/-- The property does not depend on the representative of a class. -/
theorem of_mk_eq {W W' : BordismB L M} (hW : IsAscending W) (e : Hom.mk W = Hom.mk W') :
    IsAscending W' := by
  obtain ⟨ψ, hin, hout⟩ := BordismB.Equiv.exists_homeomorph (Hom.mk_eq_mk_iff.1 e)
  exact hW.of_homeomorph ψ hin hout

/-- A gluing of bordisms which ascend ascends. -/
theorem of_isGluing {W₁ : BordismB L M} {W₂ : BordismB M N} {X : BordismB L N}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) (h₁ : IsAscending W₁) (h₂ : IsAscending W₂) : IsAscending X := by
  have h0 : halfLineCoord (halfLineMk 0) = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hin : ∀ x, j₁ (W₁.inEnd x) = X.inEnd x := fun x => by
    obtain ⟨ε, hε, e⟩ := h.exists_inCollar
    exact e (halfLineMk 0, x) (h0.trans_lt hε)
  have hout : ∀ z, j₂ (W₂.outEnd z) = X.outEnd z := fun z => by
    obtain ⟨ε, hε, e⟩ := h.exists_outCollar
    exact e (halfLineMk 0, z) (h0.trans_lt hε)
  have hseam : ∀ y, j₁ (W₁.outEnd y) = j₂ (W₂.inEnd y) :=
    fun y => (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  refine ⟨fun T _ _ u => ?_, fun x => ?_⟩
  · obtain ⟨U₁, hU₁⟩ := h₁.exists_extension T u
    obtain ⟨U₂, hU₂⟩ := h₂.exists_extension T (U₁.comp W₁.outEnd)
    obtain ⟨U, hU, -⟩ := exists_glue_map h U₁ U₂ hU₂.symm
    refine ⟨U, ContinuousMap.ext fun z => ?_⟩
    rw [ContinuousMap.comp_apply, ← hin, hU]
    exact DFunLike.congr_fun hU₁ z
  · obtain ⟨y, p₁, hp₁⟩ := h₁.exists_lift x
    obtain ⟨z, p₂, hp₂⟩ := h₂.exists_lift y
    let P₁ : Path (X.inEnd x) (j₁ (W₁.outEnd y)) := (p₁.map h.continuous_left).cast (hin x).symm rfl
    let P₂ : Path (j₁ (W₁.outEnd y)) (X.outEnd z) :=
      (p₂.map h.continuous_right).cast (hseam y) (hout z).symm
    refine ⟨z, P₁.trans P₂, fun γ => ?_⟩
    obtain ⟨δ₁, hδ₁⟩ := hp₁ γ
    obtain ⟨δ₂, hδ₂⟩ := hp₂ δ₁
    refine ⟨δ₂, ?_⟩
    have e₀ : γ.map X.inEnd.continuous =
        ((γ.map W₁.inEnd.continuous).map h.continuous_left).cast (hin x).symm (hin x).symm :=
      Path.ext (funext fun t => (hin (γ t)).symm)
    have e₁ : (δ₁.map W₁.outEnd.continuous).map h.continuous_left =
        ((δ₁.map W₂.inEnd.continuous).map h.continuous_right).cast (hseam y) (hseam y) :=
      Path.ext (funext fun t => hseam (δ₁ t))
    have e₂ : δ₂.map X.outEnd.continuous =
        ((δ₂.map W₂.outEnd.continuous).map h.continuous_right).cast (hout z).symm (hout z).symm :=
      Path.ext (funext fun t => (hout (δ₂ t)).symm)
    have H₁ : (γ.map X.inEnd.continuous).Homotopic
        (P₁.trans (((δ₁.map W₁.outEnd.continuous).map h.continuous_left).trans P₁.symm)) := by
      rw [e₀]
      refine ((hδ₁.map ⟨j₁, h.continuous_left⟩).pathCast (hin x).symm (hin x).symm).trans ?_
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      exact Path.Homotopic.refl _
    have H₂ : ((δ₁.map W₁.outEnd.continuous).map h.continuous_left).Homotopic
        (P₂.trans ((δ₂.map X.outEnd.continuous).trans P₂.symm)) := by
      rw [e₁, e₂]
      refine ((hδ₂.map ⟨j₂, h.continuous_right⟩).pathCast (hseam y) (hseam y)).trans ?_
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      exact Path.Homotopic.refl _
    refine Path.Homotopic.Quotient.eq.1 ?_
    have G₁ := Path.Homotopic.Quotient.eq.2 H₁
    have G₂ := Path.Homotopic.Quotient.eq.2 H₂
    simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      at G₁ G₂ ⊢
    rw [G₁, G₂]
    simp [Path.Homotopic.Quotient.trans_assoc]

end IsAscending

end BordismPresentation.Handle

namespace BordismPresentation.Surgery

variable {L M N : ClosedOrientedManifold 2}

/-- Every representative of a piece of index one ascends. -/
theorem IsBelt.isAscending {x : L ⟶ M} {γ : C(Circle, M.carrier)} (hx : IsBelt x γ)
    {W : BordismB L M} (e : x = Hom.mk W) : Handle.IsAscending W := by
  obtain ⟨W', d, c, h, e', hd, hc, hh, hhi, hu, h0, h1, hm, -⟩ := hx
  exact (Handle.IsAscending.of_isOneHandle ⟨hd, c, h, hc, hh, hhi, hu, h0, h1, hm⟩).of_mk_eq
    (e'.symm.trans e)

/-- Every representative of a birth ascends. -/
theorem IsBirth.isAscending {x : L ⟶ M} (hx : IsBirth x) {W : BordismB L M} (e : x = Hom.mk W) :
    Handle.IsAscending W := by
  obtain ⟨W', e', hW'⟩ := hx
  exact (Handle.IsAscending.of_isZeroHandle hW').of_mk_eq (e'.symm.trans e)

/-- Every representative of a composite ascends when those of the factors do. -/
theorem isAscending_comp {x : L ⟶ M} {y : M ⟶ N}
    (hx : ∀ W, x = Hom.mk W → Handle.IsAscending W) (hy : ∀ W, y = Hom.mk W → Handle.IsAscending W)
    {W : BordismB L N} (e : x ≫ y = Hom.mk W) : Handle.IsAscending W := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep x
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep y
  obtain ⟨j₁, j₂, h⟩ := Hom.mk_comp_mk_eq_mk_iff.1 e
  exact .of_isGluing h (hx _ rfl) (hy _ rfl)

end BordismPresentation.Surgery

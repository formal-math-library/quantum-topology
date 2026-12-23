/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.SigningSupport
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.StrandSpots

/-!
# The states of closed curves as signs at spots

At parameter one the coefficient of a normal diagram of closed curves counts the compatible states
without bad arcs with its exponent. In side coordinates these are the signs at the spots of the
colouring that agree at glued spots and are, on no strand, negative at the end on the later side
and positive at the other end.

## Main definitions

* `Canon.TriangleGluing.IsSpotState`, `Canon.TriangleGluing.spotExponent`

## Main results

* `Canon.SurfaceGluing.IsNormal.map_repr_eq_card_spotStates`
* `Canon.SurfaceGluing.IsNormal.exists_map_repr_eq_natCast`
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon

open Skein BasedQuantumTorus MulOpposite TriangleGluing

namespace TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F} {c : F × Fin 3 → ℕ}

/-- Signs at the spots of a colouring that agree at glued spots and make no strand bad. -/
def IsSpotState (hc : G.IsCornerData fun k => (c k : ℤ)) (s : Spot c → ℤˣ) : Prop :=
  (∀ q, s (glueSpot hc q) = s q) ∧
    ∀ k, ¬(s (strandEnd c (k, true)) = -1 ∧ s (strandEnd c (k, false)) = 1)

variable (G) in
/-- The exponent of signs at spots: on each edge the sum of the signs along one side of it. -/
def spotExponent (s : Spot c → ℤˣ) (e : E) : ℤ :=
  ∑ x : Fin (c (G.exists_side_eq e).choose + c (prevSide (G.exists_side_eq e).choose)),
    (s ⟨_, x⟩ : ℤ)

/-- Signs that agree at glued spots have their exponent along every side. -/
theorem spotExponent_side {hc : G.IsCornerData fun k => (c k : ℤ)} {s : Spot c → ℤˣ}
    (hs : ∀ q, s (glueSpot hc q) = s q) (h : F × Fin 3) :
    spotExponent G s (G.side h.1 h.2) = ∑ x : Fin (c h + c (prevSide h)), (s ⟨h, x⟩ : ℤ) := by
  rw [spotExponent]
  have he := (G.exists_side_eq (G.side h.1 h.2)).choose_spec
  revert he
  generalize (G.exists_side_eq (G.side h.1 h.2)).choose = h'
  intro he
  rcases eq_or_ne h' h with rfl | hne
  · rfl
  obtain rfl : G.glueSide h = h' := glueSide_eq_of_side_eq hne he
  rw [← (finCongr (card_spot_glueSide hc h).symm).sum_comp, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← hs ⟨h, x⟩, glueSpot, if_neg hne]
  rfl

end TriangleGluing

namespace SurfaceGluing

open IdealTriangulation

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
  {α : StatedTangle S.punctured} {β : ∀ k, Skein.Tangle (G.piece k).punctured}
  {c : Fin T.numFaces × Fin 3 → ℕ}

variable {R R' : Type*} [CommRing R] [CommRing R'] {ω : Rˣ}
  {g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ}

open scoped Classical in
/-- A homomorphism that sends the parameter to one sends the coefficients of the state sum of a
normal diagram to natural numbers. -/
theorem IsNormal.exists_map_repr_eq_natCast (φ : R →+* R') (hφ : Units.map (φ : R →* R') ω = 1)
    (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun α =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ α)))
    (hn : G.IsNormal Tp α.toTangle β) {x : T.gluing.ChekhovFockAlgebra ω}
    (hx : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    (a : Fin T.numEdges → ℤ) :
    ∃ n : ℕ, φ ((basis ω T.gluing.skewAdjacency).repr x a) = n := by
  choose b hb using fun k i => exists_side_succ_of_ne (hpiece k) (Tp k) ((Tp k).endEdge (β k))
    (hn.endEdge_ne k i)
  choose v hv hv' using fun k (s : (β k).End → ℤˣ) =>
    exists_coeff_and_map_eq_prod (hpiece k) (Tp k) φ hφ (g k) (hcorner k) ⟨β k, s⟩
      (hn.isPreimage.isEmbeddedDiagram hn.isEmbeddedDiagram k) (hn.numLoops_eq k) (b k) (hb k)
  rw [repr_eq_sum_ite_of_sum (u := ω) π hG.2.1 (G.compatibleStates α β) _ hx
    (fun s k => v k (s k)) (fun s k => signSum ((Tp k).endEdge (β k)) (s k))
    (fun s _ k => hv k (s k)), map_sum]
  suffices h : ∑ s ∈ G.compatibleStates α β,
      φ (if ∀ k, signSum ((Tp k).endEdge (β k)) (s k) = a ∘ π k then ∏ k, v k (s k) else 0) ∈
      (Nat.castRingHom R').rangeS from h.imp fun n hn' => hn'.symm
  refine sum_mem fun s _ => ?_
  rw [apply_ite φ, map_zero, map_prod]
  split_ifs
  exacts [prod_mem fun k _ => by
    rw [hv']
    exact prod_mem fun i _ => by
      split_ifs
      exacts [zero_mem _, one_mem _], zero_mem _]

open scoped Classical in
/-- **The states of closed curves.** A homomorphism that sends the parameter to one sends the
coefficient of the state sum of a normal diagram without arcs to the number of signs at spots
with that exponent. -/
theorem IsNormal.map_repr_eq_card_spotStates
    (φ : R →+* R') (hφ : Units.map (φ : R →* R') ω = 1)
    (hpiece : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun α =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ α)))
    (hn : G.IsNormal Tp α.toTangle β) (harc : α.numArcs = 0)
    (hc : T.IsNormalWithColour α.toTangle c)
    {x : T.gluing.ChekhovFockAlgebra ω}
    (hx : gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π x =
      ∑ s ∈ G.compatibleStates α β, PiTensorProduct.tprod R fun k =>
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    (a : Fin T.numEdges → ℤ) :
    φ ((basis ω T.gluing.skewAdjacency).repr x a) =
      ((Finset.univ.filter fun s : Spot c → ℤˣ =>
        IsSpotState hc.isCornerData s ∧ spotExponent T.gluing s = a).card : R') := by
  obtain ⟨P⟩ := hn.nonempty_sideCoordinates hpiece hG hc
  choose b hb using fun k i => exists_side_succ_of_ne (hpiece k) (Tp k) ((Tp k).endEdge (β k))
    (hn.endEdge_ne k i)
  have hemb : ∀ k, (β k).IsEmbeddedDiagram := fun k =>
    hn.isPreimage.isEmbeddedDiagram hn.isEmbeddedDiagram k
  choose v hv hv' using fun k (s : (β k).End → ℤˣ) =>
    exists_coeff_and_map_eq_prod (hpiece k) (Tp k) φ hφ (g k) (hcorner k) ⟨β k, s⟩ (hemb k)
      (hn.numLoops_eq k) (b k) (hb k)
  rw [repr_eq_sum_ite_of_sum (u := ω) π hG.2.1 (G.compatibleStates α β) _ hx
    (fun s k => v k (s k)) (fun s k => signSum ((Tp k).endEdge (β k)) (s k))
    (fun s _ k => hv k (s k)), map_sum]
  let Good : (∀ k, (β k).End → ℤˣ) → Prop := fun s => HasNoBadArc b s ∧
    ∀ k, signSum ((Tp k).endEdge (β k)) (s k) = a ∘ π k
  rw [Finset.sum_congr rfl fun s _ => show _ = ((if Good s then 1 else 0 : ℕ) : R') by
    rw [apply_ite φ, map_zero, map_prod]
    simp only [hv']
    by_cases he : ∀ k, signSum ((Tp k).endEdge (β k)) (s k) = a ∘ π k
    · rw [if_pos he]
      by_cases hbad : HasNoBadArc b s
      · rw [if_pos ⟨hbad, he⟩, Nat.cast_one]
        exact Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun i _ => if_neg (hbad k i)
      · rw [if_neg fun h => hbad h.1, Nat.cast_zero]
        simp only [HasNoBadArc, not_forall, not_not] at hbad
        obtain ⟨k, i, hi⟩ := hbad
        exact Finset.prod_eq_zero (Finset.mem_univ k)
          (Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi))
    · rw [if_neg he, if_neg fun h => he h.2, Nat.cast_zero],
    ← Nat.cast_sum, ← Finset.card_filter]
  refine congrArg Nat.cast ?_
  have hcd := hc.isCornerData
  let Φ : Spot c ≃ Σ k, (β k).End :=
    Equiv.ofBijective P.spotEnd ⟨P.spotEnd_injective, P.spotEnd_surjective⟩
  let toSigns : (∀ k, (β k).End → ℤˣ) → Spot c → ℤˣ := fun s q => s (Φ q).1 (Φ q).2
  let ofSigns : (Spot c → ℤˣ) → ∀ k, (β k).End → ℤˣ := fun t k p => t (Φ.symm ⟨k, p⟩)
  have hof : ∀ s, ofSigns (toSigns s) = s := fun s => funext fun k => funext fun p => by
    show s (Φ (Φ.symm ⟨k, p⟩)).1 (Φ (Φ.symm ⟨k, p⟩)).2 = s k p
    rw [Φ.apply_symm_apply]
  have hto : ∀ t, toSigns (ofSigns t) = t := fun t => funext fun q => by
    show t (Φ.symm ⟨(Φ q).1, (Φ q).2⟩) = t q
    rw [Sigma.eta, Φ.symm_apply_apply]
  -- ends over one point of the surface are over one point of the thickening
  have hthick : ∀ e e' : Σ k, (β k).End,
      G.proj e.1 ((β e.1).endPoint e.2).proj.1 = G.proj e'.1 ((β e'.1).endPoint e'.2).proj.1 →
      G.thickProj e.1 ((β e.1).endPoint e.2).proj =
        G.thickProj e'.1 ((β e'.1).endPoint e'.2).proj := fun e e' h => by
    have hmem : ∀ e : Σ k, (β k).End,
        G.thickProj e.1 ((β e.1).endPoint e.2).proj ∈ α.toTangle.image := fun e =>
      ⟨_, (hn.isPreimage _).subset ((β _).endPoint_mem_support e.2), rfl⟩
    exact hn.isEmbeddedDiagram.injOn_fst (hmem e) (hmem e') h
  -- the ends of a strand
  have hlow : ∀ k : Strand c, P.spotEnd (strandEnd c (k, false)) = P.lowEnd k.1 k.2.2 :=
    fun k => P.endAt_congr rfl (by simp only [strandEnd, cond_false, sideCount]; omega)
  have hflag : ∀ k : Strand c,
      (P.lowEnd k.1 k.2.2).2.2 = !b _ (P.lowEnd k.1 k.2.2).2.1 := fun k => by
    refine Bool.eq_not.2 fun h => ?_
    obtain ⟨f, m, h₁, h₂⟩ := hb _ (P.lowEnd k.1 k.2.2).2.1
    rw [← h] at h₁ h₂
    exact P.endEdge_lowEnd hpiece k.2.2 f m ⟨h₁, h₂⟩
  have hbad : ∀ s, HasNoBadArc b s ↔ ∀ k, ¬(toSigns s (strandEnd c (k, true)) = -1 ∧
      toSigns s (strandEnd c (k, false)) = 1) := fun s => by
    have key : ∀ k, toSigns s (strandEnd c (k, true)) =
          s _ ((P.lowEnd k.1 k.2.2).2.1, b _ (P.lowEnd k.1 k.2.2).2.1) ∧
        toSigns s (strandEnd c (k, false)) =
          s _ ((P.lowEnd k.1 k.2.2).2.1, !b _ (P.lowEnd k.1 k.2.2).2.1) := fun k => by
      refine ⟨?_, ?_⟩
      · show s (P.spotEnd _).1 (P.spotEnd _).2 = _
        rw [show strandEnd c (k, true) = otherEnd c (strandEnd c (k, false)) from
          (otherEnd_strandEnd c k false).symm, P.spotEnd_otherEnd, hlow]
        exact congrArg (s _) (Prod.ext rfl (by simp [flipEnd, hflag k]))
      · show s (P.spotEnd _).1 (P.spotEnd _).2 = _
        rw [hlow]
        exact congrArg (s _) (Prod.ext rfl (hflag k))
    refine ⟨fun h k => by rw [(key k).1, (key k).2]; exact h _ _, fun h k i => ?_⟩
    obtain ⟨l, p, hp, he | he⟩ := P.exists_lowEnd ⟨k, (i, false)⟩
    all_goals
      have h' := h ⟨l, ⟨p, hp⟩⟩
      rw [(key _).1, (key _).2] at h'
      obtain ⟨rfl, hq⟩ := Sigma.mk.inj he
      obtain rfl : i = (P.lowEnd l hp).2.1 := congrArg Prod.fst (eq_of_heq hq)
      exact h'
  have hcompat : ∀ s, G.IsCompatibleState α β s ↔
      ∀ q, toSigns s (glueSpot hcd q) = toSigns s q := fun s => by
    refine ⟨fun h q => h.1 _ _ _ _ (hthick _ _ (P.spotPoint_glueSpot hcd q)),
      fun h => ⟨fun k p k' p' e => ?_, fun k p r => (Fin.cast harc r.1).elim0⟩⟩
    rw [show s k p = toSigns s (Φ.symm ⟨k, p⟩) from (congrFun₂ (hof s) k p).symm,
      show s k' p' = toSigns s (Φ.symm ⟨k', p'⟩) from (congrFun₂ (hof s) k' p').symm]
    rcases P.eq_or_eq_glueSpot_of_spotPoint_eq hG hcd hn hpiece
      (q := Φ.symm ⟨k', p'⟩) (r := Φ.symm ⟨k, p⟩) (by
        show G.proj (Φ _).1 ((β (Φ _).1).endPoint (Φ _).2).proj.1 =
          G.proj (Φ _).1 ((β (Φ _).1).endPoint (Φ _).2).proj.1
        rw [Φ.apply_symm_apply, Φ.apply_symm_apply]
        exact congrArg Prod.fst e) with hq | hq
    · rw [hq]
    · rw [hq, h]
  have hexp : ∀ s f m, signSum ((Tp (P.piece f)).endEdge (β (P.piece f))) (s (P.piece f))
      (P.edge f m) = ∑ x, (toSigns s ⟨(f, m), x⟩ : ℤ) := fun s f m => by
    rw [signSum, Finset.sum_subtype _ (p := fun p => (Tp (P.piece f)).endEdge (β _) p = P.edge f m)
      (fun p => by simp), ← (P.place (f, m)).sum_comp, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : P.spotEnd ⟨(f, m), x⟩ = P.endAt (f, m) (Fin.rev x) :=
      P.endAt_congr rfl (by
        have := Fin.val_rev x
        have := x.2
        simp only [sideCount] at *
        omega)
    show _ = ((s (P.spotEnd _).1 (P.spotEnd _).2 : ℤˣ) : ℤ)
    rw [this]
    rfl
  refine Finset.card_nbij' toSigns ofSigns (fun s hs => ?_) (fun t ht => ?_)
    (fun s _ => hof s) fun t _ => hto t
  · obtain ⟨hs, hs₁, hs₂⟩ : G.IsCompatibleState α β s ∧ Good s := by
      simpa [compatibleStates] using hs
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
    refine ⟨⟨(hcompat s).1 hs, (hbad s).1 hs₁⟩, funext fun e => ?_⟩
    obtain ⟨⟨f, m⟩, rfl⟩ := T.gluing.exists_side_eq e
    rw [spotExponent_side ((hcompat s).1 hs) (f, m), ← hexp, hs₂, Function.comp_apply, P.π_edge]
    rfl
  · obtain ⟨⟨ht₁, ht₂⟩, ht₃⟩ : IsSpotState hcd t ∧ spotExponent T.gluing t = a := by
      simpa using ht
    have hs : G.IsCompatibleState α β (ofSigns t) := (hcompat _).2 (by rwa [hto])
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, compatibleStates, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨hs, (hbad _).2 (by rwa [hto]), fun k => funext fun e => ?_⟩
    obtain ⟨f, rfl⟩ := P.piece.surjective k
    obtain ⟨m, rfl⟩ := (P.edge f).surjective e
    rw [hexp, hto, Function.comp_apply, P.π_edge, ← ht₃]
    exact (spotExponent_side ht₁ (f, m)).symm

end SurfaceGluing

end Canon

end

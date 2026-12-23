/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Oriented
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FreeTriangles
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Join
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkEnds
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimPoints
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct
import Canon.Lemmas.Manifold.FundamentalClassGenerator

/-!
# The double of a system of a collar

Two copies of a cobordism that is the product of its outgoing end with an interval, glued along
the incoming end, make the cylinder over the outgoing end.  A system of such a cobordism whose
free faces lie in the incoming end or are the triangles of a mark of the outgoing one gives, with
its mirror in the lower copy, an oriented system of the cylinder whose free faces are the
triangles of two copies of the mark.

## Main definitions

* `FieldTheoryResults.RimSystem.mirror`: a system with all signs turned.
* `FieldTheoryResults.RimSystem.cylinderTop`, `cylinderBot`, `cylinderFold`: the two copies in the cylinder
  and the map that folds them back.

## Main results

* `FieldTheoryResults.RimSystem.exists_freeFace_eq`: the free faces of an oriented system cover the ends.
* `FieldTheoryResults.RimSystem.exists_cylinderDouble`: the double of a system.
-/

open Function Set AlgebraicTopology Module HQFT HQFT.StateSum
open Manifold.ProdOverHalfSpace (ofProd toProd)
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT
open scoped Manifold ContDiff unitInterval

universe v'

noncomputable section

namespace FieldTheoryResults.RimSystem

section Mirror

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)

/-- The system with all signs turned. -/
def mirror : TetraSystem W B where
  card := T.card
  cell := T.cell
  positive t := !T.positive t
  mate := T.mate
  mate_symm := T.mate_symm
  mate_ne := T.mate_ne
  cell_face := T.cell_face
  direction a b hab := by
    have h := T.direction a b hab
    revert h
    cases T.positive a.1 <;> cases T.positive b.1 <;> cases DualModel.isUpper a.2 <;>
      cases DualModel.isUpper b.2 <;> decide
  cell_injective := T.cell_injective
  cell_surjective := T.cell_surjective
  mem_boundary := T.mem_boundary

variable {T}

/-- The mirror of a glued system is glued. -/
theorem isGlued_mirror (hT : T.IsGlued) : (mirror T).IsGlued :=
  hT

/-- The dual strand of the mirror crosses each face the other way. -/
theorem outgoing_mirror (a : Fin T.card × Fin 4) :
    (mirror T).outgoing a = !T.outgoing a := by
  show ((!T.positive a.1) == DualModel.isUpper a.2) = _
  unfold TetraSystem.outgoing
  cases T.positive a.1 <;> cases DualModel.isUpper a.2 <;> rfl

end Mirror

variable {X : Type v'} [TopologicalSpace X] {x : X}

section Levels

variable {M : XManifold.{0} X x 2} {W : Type} [TopologicalSpace W] (h : M.M × I ≃ₜ W)

/-- The level of a point of the double before it was folded. -/
def foldLevel (t : I) : I :=
  ⟨min (2 * (t : ℝ)) (2 - 2 * t), le_min (by linarith [t.2.1]) (by linarith [t.2.2]), by
    rcases le_total (2 * (t : ℝ)) 1 with ht | ht
    exacts [(min_le_left _ _).trans ht, (min_le_right _ _).trans (by linarith)]⟩

theorem continuous_foldLevel : Continuous foldLevel :=
  Continuous.subtype_mk (by fun_prop) _

/-- The upper copy in the cylinder: the outgoing end at the top. -/
def cylinderTop : C(W, M.cylinderCobordism.W) :=
  ⟨fun p => M.slice (⟨1 - ((h.symm p).2 : ℝ) / 2, by linarith [(h.symm p).2.2.2],
      by linarith [(h.symm p).2.2.1]⟩ : Icc (0 : ℝ) 1) (h.symm p).1,
    (Manifold.ModelChange.homeomorph _ _ _).continuous.comp
      ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))⟩

/-- The lower copy in the cylinder: the outgoing end at the bottom. -/
def cylinderBot : C(W, M.cylinderCobordism.W) :=
  ⟨fun p => M.slice (⟨((h.symm p).2 : ℝ) / 2, by linarith [(h.symm p).2.2.1],
      by linarith [(h.symm p).2.2.2]⟩ : Icc (0 : ℝ) 1) (h.symm p).1,
    (Manifold.ModelChange.homeomorph _ _ _).continuous.comp
      ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop))⟩

/-- The level and the point of the manifold of a point of the cylinder. -/
def cylinderCoords : C(M.cylinderCobordism.W, Icc (0 : ℝ) 1 × M.M) :=
  ⟨fun q => toProd (m := 2) (P := Icc (0 : ℝ) 1 × M.M) q,
    (Manifold.ModelChange.homeomorph _ _ _).symm.continuous⟩

/-- The map that folds both copies back. -/
def cylinderFold : C(M.cylinderCobordism.W, W) :=
  ⟨fun q => h ((cylinderCoords q).2, foldLevel (cylinderCoords q).1),
    h.continuous.comp ((cylinderCoords.continuous.snd).prodMk
      (continuous_foldLevel.comp cylinderCoords.continuous.fst))⟩

theorem cylinderFold_cylinderTop (p : W) : cylinderFold h (cylinderTop h p) = p := by
  show h ((h.symm p).1, foldLevel (cylinderCoords (cylinderTop h p)).1) = p
  rw [show foldLevel (cylinderCoords (cylinderTop h p)).1 = (h.symm p).2 from Subtype.ext ?_]
  · exact h.apply_symm_apply p
  show min (2 * (1 - ((h.symm p).2 : ℝ) / 2)) (2 - 2 * (1 - ((h.symm p).2 : ℝ) / 2)) = _
  rw [min_eq_right (by linarith [(h.symm p).2.2.2])]
  ring

theorem cylinderFold_cylinderBot (p : W) : cylinderFold h (cylinderBot h p) = p := by
  show h ((h.symm p).1, foldLevel (cylinderCoords (cylinderBot h p)).1) = p
  rw [show foldLevel (cylinderCoords (cylinderBot h p)).1 = (h.symm p).2 from Subtype.ext ?_]
  · exact h.apply_symm_apply p
  show min (2 * (((h.symm p).2 : ℝ) / 2)) (2 - 2 * (((h.symm p).2 : ℝ) / 2)) = _
  rw [min_eq_left (by linarith [(h.symm p).2.2.2])]
  ring

theorem injective_cylinderTop : Injective (cylinderTop h) :=
  LeftInverse.injective (cylinderFold_cylinderTop h)

theorem injective_cylinderBot : Injective (cylinderBot h) :=
  LeftInverse.injective (cylinderFold_cylinderBot h)

theorem cylinderTop_apply_zero (m : M.M) :
    cylinderTop h (h (m, 0)) = M.cylinderCobordism.incl₁ m := by
  show ofProd (_, (h.symm (h (m, 0))).1) = M.slice ⊤ m
  exact congrArg ofProd (Prod.ext (Subtype.ext (by
    show 1 - ((h.symm (h (m, 0))).2 : ℝ) / 2 = 1
    simp)) (by simp))

theorem cylinderBot_apply_zero (m : M.M) :
    cylinderBot h (h (m, 0)) = M.cylinderCobordism.incl₀ m := by
  show ofProd (_, (h.symm (h (m, 0))).1) = M.slice ⊥ m
  exact congrArg ofProd (Prod.ext (Subtype.ext (by
    show ((h.symm (h (m, 0))).2 : ℝ) / 2 = 0
    simp)) (by simp))

/-- The upper copy meets the boundary of the cylinder in its outgoing end. -/
theorem cylinderTop_mem_boundary {p : W} :
    cylinderTop h p ∈ (𝓡∂ (2 + 1)).boundary M.cylinderCobordism.W ↔ (h.symm p).2 = 0 := by
  rw [← M.cylinderCobordism.range_union]
  constructor
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩) <;>
    · have e : (_ : ℝ) = 1 - ((h.symm p).2 : ℝ) / 2 :=
        congrArg Subtype.val (Prod.ext_iff.1 (congrArg cylinderCoords hm)).1
      exact Subtype.ext (by
        show ((h.symm p).2 : ℝ) = 0
        first
          | (change (0 : ℝ) = _ at e; linarith [(h.symm p).2.2.2])
          | (change (1 : ℝ) = _ at e; linarith))
  · intro hp
    refine Or.inr ⟨(h.symm p).1, (cylinderTop_apply_zero h _).symm.trans (congrArg _ ?_)⟩
    rw [← hp]
    exact h.apply_symm_apply p

/-- The lower copy meets the boundary of the cylinder in its incoming end. -/
theorem cylinderBot_mem_boundary {p : W} :
    cylinderBot h p ∈ (𝓡∂ (2 + 1)).boundary M.cylinderCobordism.W ↔ (h.symm p).2 = 0 := by
  rw [← M.cylinderCobordism.range_union]
  constructor
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩) <;>
    · have e : (_ : ℝ) = ((h.symm p).2 : ℝ) / 2 :=
        congrArg Subtype.val (Prod.ext_iff.1 (congrArg cylinderCoords hm)).1
      exact Subtype.ext (by
        show ((h.symm p).2 : ℝ) = 0
        first
          | (change (0 : ℝ) = _ at e; linarith)
          | (change (1 : ℝ) = _ at e; linarith [(h.symm p).2.2.2]))
  · intro hp
    refine Or.inl ⟨(h.symm p).1, (cylinderBot_apply_zero h _).symm.trans (congrArg _ ?_)⟩
    rw [← hp]
    exact h.apply_symm_apply p

/-- The copies meet at the level one only, in equal points. -/
theorem eq_of_cylinderTop_eq_cylinderBot {p q : W} (e : cylinderTop h p = cylinderBot h q) :
    p = q ∧ ((h.symm p).2 : ℝ) = 1 := by
  have hpq : p = q :=
    (cylinderFold_cylinderTop h p).symm.trans
      ((congrArg (cylinderFold h) e).trans (cylinderFold_cylinderBot h q))
  subst hpq
  have e' : 1 - ((h.symm p).2 : ℝ) / 2 = ((h.symm p).2 : ℝ) / 2 :=
    congrArg Subtype.val (Prod.ext_iff.1 (congrArg cylinderCoords e)).1
  exact ⟨rfl, by linarith⟩

/-- At the level one the copies agree. -/
theorem cylinderTop_eq_cylinderBot {p : W} (hp : ((h.symm p).2 : ℝ) = 1) :
    cylinderTop h p = cylinderBot h p :=
  congrArg ofProd (Prod.ext (Subtype.ext (by
    show 1 - ((h.symm p).2 : ℝ) / 2 = ((h.symm p).2 : ℝ) / 2
    linarith)) rfl)

/-- The two copies cover the cylinder. -/
theorem mem_range_cylinderTop_or_cylinderBot (q : M.cylinderCobordism.W) :
    q ∈ range (cylinderTop h) ∨ q ∈ range (cylinderBot h) := by
  set u := (cylinderCoords q).1 with hu
  rcases le_total (1 / 2 : ℝ) u with hle | hle
  · refine Or.inl ⟨cylinderFold h q, (congrArg₂ M.slice (Subtype.ext ?_) ?_).trans
      (show M.slice (cylinderCoords q).1 (cylinderCoords q).2 = q from rfl)⟩
    · show 1 - ((h.symm (h _)).2 : ℝ) / 2 = u
      rw [h.symm_apply_apply]
      show 1 - min (2 * (u : ℝ)) (2 - 2 * u) / 2 = u
      rw [min_eq_right (by linarith)]
      ring
    · show (h.symm (h _)).1 = _
      rw [h.symm_apply_apply]
  · refine Or.inr ⟨cylinderFold h q, (congrArg₂ M.slice (Subtype.ext ?_) ?_).trans
      (show M.slice (cylinderCoords q).1 (cylinderCoords q).2 = q from rfl)⟩
    · show ((h.symm (h _)).2 : ℝ) / 2 = u
      rw [h.symm_apply_apply]
      show min (2 * (u : ℝ)) (2 - 2 * u) / 2 = u
      rw [min_eq_left (by linarith)]
      ring
    · show (h.symm (h _)).1 = _
      rw [h.symm_apply_apply]

/-- The cylinder over a connected manifold is connected. -/
theorem connectedSpace_cylinderCobordism [ConnectedSpace M.M] :
    ConnectedSpace M.cylinderCobordism.W := by
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc zero_le_one)
  exact (show Surjective (fun p : Icc (0 : ℝ) 1 × M.M => (M.slice p.1 p.2 : M.cylinderCobordism.W))
    from fun q => ⟨cylinderCoords q, rfl⟩).connectedSpace
      (Manifold.ModelChange.homeomorph _ _ _).continuous

end Levels

/-- **The free faces of an oriented system cover the ends**: near a point off all of them its
chain would have no boundary. -/
theorem exists_freeFace_eq {cob : XCobordism.{0} X x 2}
    {T : TetraSystem cob.W ((𝓡∂ (2 + 1)).boundary cob.W)}
    (hor : T.IsOriented cob.orientation.toOrientation) {p : cob.W}
    (hp : p ∈ range cob.incl₀ ∪ range cob.incl₁) :
    ∃ a, T.mate a = none ∧ ∃ w, Orbifold.faceMapping T a w = p := by
  by_contra hno
  push Not at hno
  have hD : singularChainBoundary cob.W 3 T.chain ∈ singularChainsIn cob.W {p}ᶜ 2 := by
    rw [boundary_chain]
    refine Submodule.sum_mem _ fun a ha => single_mem_singularChainsIn_of_forall_mem _
      (fun w => ?_) _
    rw [SingularSimplex.toMap_ofMap]
    exact hno a (Finset.mem_filter.1 ha).2 w
  let Wb := cobordismBordism cob
  obtain ⟨y, y', hy, hy', hb⟩ := Wb.exists_isFundamentalCycle_ends hor
  have hne : ∀ a b, Wb.inEnd a ≠ Wb.outEnd b := fun _ _ h => Wb.inCollar_ne_outCollar _ _ h
  rcases hp with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hj : Wb.inEnd m = cob.incl₀ m := cobordismBordism_inCollar cob m
    have key := homologousRel_of_disjoint_ends (W := Wb.carrier) (x := m) (c := 0) (e := -1)
      (g := 0)
      Wb.isClosedEmbedding_inCollar_zero.injective hne
      (D := singularChainBoundary Wb.carrier 3 T.chain) (y := y) (y' := y')
      (by rw [neg_one_zsmul]; exact hb.trans (sub_eq_neg_add _ _))
      (Submodule.sub_mem _ (hj.symm ▸ hD) (Submodule.smul_mem _ _ (by simp)))
    have hm : (𝓡 2).IsInteriorPoint m := BoundarylessManifold.isInteriorPoint
    refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1)
      finrank_euclideanSpace_fin hm (hy.2.2 m hm) (N := -1) (by norm_num) ?_
    rw [zero_smul] at key
    exact key.symm
  · have hj : Wb.outEnd m = cob.incl₁ m := cobordismBordism_outCollar cob m
    have key := homologousRel_of_disjoint_ends (W := Wb.carrier) (x := m) (c := 0) (e := 1)
      (g := 0)
      Wb.isClosedEmbedding_outCollar_zero.injective (fun a b h => hne b a h.symm)
      (D := singularChainBoundary Wb.carrier 3 T.chain) (y := y') (y' := -y)
      (by rw [one_zsmul, map_neg, ← sub_eq_add_neg]; exact hb)
      (Submodule.sub_mem _ (hj.symm ▸ hD) (Submodule.smul_mem _ _ (by simp)))
    have hm : (𝓡 2).IsInteriorPoint m := BoundarylessManifold.isInteriorPoint
    refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1)
      finrank_euclideanSpace_fin hm (hy'.2.2 m hm) (N := 1) one_ne_zero ?_
    rw [zero_smul] at key
    exact key.symm

/-- **A system of the cylinder over an end is oriented by a triangle of that end** that it shares,
with the same sign, with an oriented system of the cobordism. -/
theorem isOriented_of_end {cob : XCobordism.{0} X x 2} [ConnectedSpace cob.xBase₁.M]
    {T : TetraSystem cob.W ((𝓡∂ (2 + 1)).boundary cob.W)}
    (hor : T.IsOriented cob.orientation.toOrientation)
    {U : TetraSystem cob.xBase₁.cylinderCobordism.W
      ((𝓡∂ (2 + 1)).boundary cob.xBase₁.cylinderCobordism.W)}
    {z₀ : singularChain cob.xBase₁.cylinderCobordism.W 3}
    (hz₀ : Manifold.IsFundamentalCycle cob.xBase₁.cylinderCobordism.orientation.toOrientation z₀)
    {a : Fin T.card × Fin 4} {b : Fin U.card × Fin 4} (ha : T.mate a = none) (hb : U.mate b = none)
    (hout : U.outgoing b = T.outgoing a) {τ : C(stdSimplex ℝ (Fin 3), cob.xBase₁.M)}
    (hτ : ∀ w, Orbifold.faceMapping T a w = cob.incl₁ (τ w))
    (hτ' : ∀ w, Orbifold.faceMapping U b w = cob.xBase₁.cylinderCobordism.incl₁ (τ w)) :
    U.IsOriented cob.xBase₁.cylinderCobordism.orientation.toOrientation := by
  let Z := cob.xBase₁.cylinderCobordism
  have : ConnectedSpace Z.W := connectedSpace_cylinderCobordism
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := finrank_euclideanSpace_fin
  have hclosed : IsClosed ((𝓡∂ (2 + 1)).boundary Z.W) :=
    (𝓡∂ (2 + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  -- an inner point
  have hx₀ : U.cell b.1 centre ∈ (𝓡∂ (2 + 1)).interior Z.W := by
    rw [← (𝓡∂ (2 + 1)).compl_boundary, mem_compl_iff]
    intro hmem
    obtain ⟨j, hj, -⟩ := (U.mem_boundary b.1 centre (Finset.card_le_one.2 fun i hi =>
      absurd (Finset.mem_filter.1 hi).2 (show (1 / 4 : ℝ) ≠ 0 by norm_num))).1 hmem
    exact (show (1 / 4 : ℝ) ≠ 0 by norm_num) hj
  have hU := U.boundary_chain_mem hclosed
  have hx₀' : singularChainBoundary Z.W 3 U.chain ∈
      singularChainsIn Z.W {U.cell b.1 centre}ᶜ 2 :=
    singularChainsIn_mono (fun w hw (hwx : w = _) => by
      rw [← (𝓡∂ (2 + 1)).compl_boundary, mem_compl_iff] at hx₀
      exact hx₀ (hwx ▸ hw)) 2 hU
  have hz := Manifold.isFundamentalCycle_iff.1 hz₀
  obtain ⟨n, hn⟩ := Manifold.IsLocalCycleAt.exists_homologousRel_zsmul (d := 2) hfin
    hx₀ (hz.2.2 _ hx₀) hx₀'
  -- a multiple of the fundamental cycle taken off makes it fundamental
  have hw₀ : Manifold.IsLocalCycleAt Z.orientation.toOrientation (U.chain - (n - 1) • z₀)
      (U.cell b.1 centre) := by
    refine (hz.2.2 _ hx₀).of_homologousRel ?_
    have e := hn.add (HomologousRel.refl _ (-((n - 1) • z₀)))
    rwa [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_smul, sub_sub_cancel, one_smul] at e
  have hbdw : singularChainBoundary Z.W 3 (U.chain - (n - 1) • z₀) ∈
      singularChainsIn Z.W ((𝓡∂ (2 + 1)).boundary Z.W) 2 := by
    rw [map_sub, map_smul]
    exact Submodule.sub_mem _ hU (Submodule.smul_mem _ _ hz.2.1)
  have hw : Manifold.IsFundamentalCycle Z.orientation.toOrientation (U.chain - (n - 1) • z₀) := by
    refine Manifold.isFundamentalCycle_iff.2 ⟨hfin, hbdw, fun z hzi => ?_⟩
    refine Manifold.IsLocalCycleAt.of_isPreconnected hfin
      ((𝓡∂ (2 + 1)).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0))
      FieldTheoryResults.CutOrientation.isPreconnected_interior (fun _ h => h) ?_ hx₀ hzi hw₀
    refine singularChainsIn_mono (fun w hw hwi => ?_) 2 hbdw
    rw [← (𝓡∂ (2 + 1)).compl_boundary, mem_compl_iff] at hwi
    exact hwi hw
  -- both boundaries near a point of the triangle
  let Wb := cobordismBordism cob
  let Zb := cobordismBordism Z
  obtain ⟨y, y', hy, hy', hD⟩ := Wb.exists_isFundamentalCycle_ends hor
  obtain ⟨u, u', hu, hu', hDw⟩ := Zb.exists_isFundamentalCycle_ends hw
  obtain ⟨v, v', hv, hv', hDz⟩ := Zb.exists_isFundamentalCycle_ends hz₀
  have hDU : singularChainBoundary Z.W 3 U.chain = (1 : ℤ) • singularChainPush 2 Zb.outEnd
      (u' + (n - 1) • v') + singularChainPush 2 Zb.inEnd (-(u + (n - 1) • v)) := by
    have e : singularChainBoundary Z.W 3 U.chain =
        singularChainBoundary Z.W 3 (U.chain - (n - 1) • z₀) +
          (n - 1) • singularChainBoundary Z.W 3 z₀ := by
      rw [map_sub, map_smul, sub_add_cancel]
    have alg : ∀ (f g : singularChain cob.xBase₁.M 2 →ₗ[ℤ] singularChain Z.W 2) a b c d,
        (f a - g b) + (n - 1) • (f c - g d) =
          (1 : ℤ) • f (a + (n - 1) • c) + g (-(b + (n - 1) • d)) := fun f g a b c d => by
      simp only [one_zsmul, map_add, map_neg, map_smul, smul_sub]
      abel
    have hsum : ∀ {p q r r' : singularChain Z.W 2}, p = r → q = r' →
        p + (n - 1) • q = r + (n - 1) • r' := fun hp hq => by rw [hp, hq]
    exact e.trans ((hsum hDw hDz).trans (alg _ _ _ _ _ _))
  obtain ⟨q, hq, -⟩ := exists_card_zero_le_one a.2
  have hne : ∀ (V : BordismB (toClosedSurface cob.xBase₀) (toClosedSurface cob.xBase₁)) a b,
      V.outEnd a ≠ V.inEnd b := fun V _ _ h => V.inCollar_ne_outCollar _ _ h.symm
  have h₁ := homologousRel_of_free_triangle T ha Wb.isClosedEmbedding_outCollar_zero.injective
    (fun a b h => hne Wb a b h) (e := 1) (y := y') (y' := -y)
    (by rw [one_zsmul, map_neg, ← sub_eq_add_neg]; exact hD)
    (fun w => (hτ w).trans (cobordismBordism_outCollar cob (τ w)).symm) hq
  have h₂ := homologousRel_of_free_triangle U hb Zb.isClosedEmbedding_outCollar_zero.injective
    (fun a b h => Zb.inCollar_ne_outCollar _ _ h.symm) (e := 1) hDU
    (fun w => (hτ' w).trans (cobordismBordism_outCollar Z (τ w)).symm)
    (Orbifold.card_zero_map_succAbove hq b.2).1
  rw [hout] at h₂
  let x₁ : (toClosedSurface cob.xBase₁).carrier := τ q
  have hxi : (𝓡 2).IsInteriorPoint x₁ := BoundarylessManifold.isInteriorPoint
  have hyv : HomologousRel {x₁}ᶜ y' v' :=
    Manifold.IsLocalCycleAt.homologousRel (M := (toClosedSurface cob.xBase₁).carrier) hy'.1 hxi
      (hy'.2.2 _ hxi) (hv'.2.2 _ hxi)
  have huv : HomologousRel {x₁}ᶜ u' v' :=
    Manifold.IsLocalCycleAt.homologousRel (M := (toClosedSurface cob.xBase₁).carrier) hu'.1 hxi
      (hu'.2.2 _ hxi) (hv'.2.2 _ hxi)
  have hn1 : n - 1 = 0 := by
    by_contra hn0
    refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero (d := 1)
      (M := (toClosedSurface cob.xBase₁).carrier) finrank_euclideanSpace_fin hxi
      (hv'.2.2 _ hxi) hn0 ?_
    have key : ∀ {c c' w z : singularChain cob.xBase₁.M 2} {k : ℤ},
        HomologousRel {τ q}ᶜ c ((1 : ℤ) • c') → HomologousRel {τ q}ᶜ c ((1 : ℤ) • (w + k • z)) →
        HomologousRel {τ q}ᶜ c' z → HomologousRel {τ q}ᶜ w z →
        HomologousRel {τ q}ᶜ (k • z) 0 := fun {c c' w z k} h h' hc hw => by
      rw [one_zsmul] at h h'
      have e := ((hc.symm.trans (h.symm.trans h')).trans
        (hw.add (HomologousRel.refl _ (k • z)))).add (HomologousRel.refl _ (-z))
      rw [add_neg_cancel, add_neg_cancel_comm] at e
      exact e.symm
    exact key h₁ h₂ hyv huv
  rw [hn1, zero_smul, sub_zero] at hw
  exact hw

/-- **The double of a system**: an oriented system of the cylinder over the outgoing end with the
system as upper part and its mirror as lower part, with two copies of the mark as free faces. -/
theorem exists_cylinderDouble {cob : XCobordism.{0} X x 2} [ConnectedSpace cob.xBase₁.M]
    (h : cob.xBase₁.M × I ≃ₜ cob.W) (h₁ : ∀ m, h (m, 0) = cob.incl₁ m)
    (h₀ : ∀ m (s : I), h (m, s) ∈ range cob.incl₀ ↔ (s : ℝ) = 1)
    {T : TetraSystem cob.W ((𝓡∂ (2 + 1)).boundary cob.W)} (hT : T.IsGlued)
    (hor : T.IsOriented cob.orientation.toOrientation) {m : Mark x cob.xBase₁}
    (hmark : ∀ t : m.T.Simplex 2, cob.incl₁ ∘ t.toSingular ∈ Orbifold.freeFaces T)
    (hrest : ∀ f ∈ Orbifold.freeFaces T, (∀ w, f w ∈ range cob.incl₀) ∨
      ∃ t : m.T.Simplex 2, f = cob.incl₁ ∘ t.toSingular)
    {z₀ : singularChain cob.xBase₁.cylinderCobordism.W 3}
    (hz₀ : Manifold.IsFundamentalCycle cob.xBase₁.cylinderCobordism.orientation.toOrientation z₀) :
    ∃ (U : TetraSystem cob.xBase₁.cylinderCobordism.W
        ((𝓡∂ (2 + 1)).boundary cob.xBase₁.cylinderCobordism.W))
      (e : Fin T.card ⊕ Fin (mirror T).card ≃ Fin U.card),
      IsPart T U (cylinderTop h) (e ∘ Sum.inl) ∧
      IsPart (mirror T) U (cylinderBot h) (e ∘ Sum.inr) ∧ U.IsGlued ∧
      U.IsOriented cob.xBase₁.cylinderCobordism.orientation.toOrientation ∧
      Orbifold.freeFaces U = markFaces (W := cob.xBase₁.cylinderCobordism) m m := by
  classical
  let Z := cob.xBase₁.cylinderCobordism
  set T' := mirror T
  have hin : ∀ p, p ∈ range cob.incl₀ ↔ ((h.symm p).2 : ℝ) = 1 := fun p => by
    have := h₀ (h.symm p).1 (h.symm p).2
    rwa [Prod.mk.eta, h.apply_symm_apply] at this
  have hlevel : ∀ m' : cob.xBase₁.M, (h.symm (cob.incl₁ m')).2 = 0 := fun m' => by
    rw [← h₁, h.symm_apply_apply]
  have hout₁ : ∀ p, (h.symm p).2 = 0 → p ∈ range cob.incl₁ := fun p hp =>
    ⟨(h.symm p).1, by rw [← h₁, ← hp, Prod.mk.eta, h.apply_symm_apply]⟩
  have hnot : ∀ p, p ∈ range cob.incl₀ → p ∉ range cob.incl₁ := fun p hp hp' =>
    Set.disjoint_left.1 cob.disjoint_range hp hp'
  have htop : ∀ m' : cob.xBase₁.M, cylinderTop h (cob.incl₁ m') = Z.incl₁ m' := fun m' => by
    rw [← h₁]; exact cylinderTop_apply_zero h m'
  have hbot : ∀ m' : cob.xBase₁.M, cylinderBot h (cob.incl₁ m') = Z.incl₀ m' := fun m' => by
    rw [← h₁]; exact cylinderBot_apply_zero h m'
  -- free faces at the incoming end and at the outgoing one
  have hmem : ∀ a, T.mate a = none → Orbifold.faceMapping T a ∈ Orbifold.freeFaces T :=
    fun a ha => ⟨a, ha, rfl⟩
  have hrim : ∀ a w, T.mate a = none → Orbifold.faceMapping T a w ∈ range cob.incl₀ →
      ∀ w', Orbifold.faceMapping T a w' ∈ range cob.incl₀ := fun a w ha hw => by
    rcases hrest _ (hmem a ha) with hf | ⟨t, ht⟩
    · exact hf
    · exact absurd ⟨t.toSingular w, (congrFun ht w).symm⟩ (hnot _ hw)
  have hself : ∀ a, T.mate a = none → (∀ w, Orbifold.faceMapping T a w ∈ range cob.incl₀) →
      IsMatched T T' (cylinderTop h) (cylinderBot h) a a := fun a ha hf =>
    ⟨ha, ha, fun w => cylinderTop_eq_cylinderBot h ((hin _).1 (hf w))⟩
  have hmatched : ∀ a b, IsMatched T T' (cylinderTop h) (cylinderBot h) a b →
      a = b ∧ ∀ w, Orbifold.faceMapping T a w ∈ range cob.incl₀ := fun a b hab =>
    ⟨eq_of_faceMapping_eq hab.1 (eq_of_cylinderTop_eq_cylinderBot h (hab.2.2 _)).1,
      fun w => (hin _).2 (eq_of_cylinderTop_eq_cylinderBot h (hab.2.2 w)).2⟩
  have hseam : IsSeam T T' (cylinderTop h) (cylinderBot h) := by
    refine isSeam_of_isGlued (injective_cylinderTop h) (injective_cylinderBot h)
      (mem_range_cylinderTop_or_cylinderBot h) (fun a b hab => ?_) (fun p q hpq => ?_) hT
      (isGlued_mirror hT)
    · obtain ⟨rfl, -⟩ := hmatched a b hab
      exact ((congrArg not (outgoing_mirror a)).trans (Bool.not_not _)).symm
    · obtain ⟨-, hp⟩ := eq_of_cylinderTop_eq_cylinderBot h hpq
      obtain ⟨a, ha, w, hw⟩ := exists_freeFace_eq hor (Or.inl ((hin p).2 hp))
      exact ⟨a, a, w, hself a ha (hrim a w ha (hw ▸ (hin p).2 hp)), hw⟩
  have hends : (𝓡∂ (2 + 1)).boundary cob.W = range cob.incl₀ ∪ range cob.incl₁ :=
    cob.range_union.symm
  -- what lies on the boundary of the cylinder
  have hB : ∀ (t : Fin T.card) y, (Finset.univ.filter fun i => y i = 0).card ≤ 1 →
      ((h.symm (T.cell t y)).2 = 0 ↔ ∃ j, y j = 0 ∧ T.mate (t, j) = none ∧
        ∃ t' : m.T.Simplex 2, Orbifold.faceMapping T (t, j) = cob.incl₁ ∘ t'.toSingular) := by
    intro t y hy
    constructor
    · intro hp
      obtain ⟨m', hm'⟩ := hout₁ _ hp
      obtain ⟨j, hj, hjn⟩ := (T.mem_boundary t y hy).1 (hends.ge (Or.inr ⟨m', hm'⟩))
      refine ⟨j, hj, hjn, ?_⟩
      obtain ⟨w, rfl⟩ := exists_eq_map_succAbove hj
      rcases hrest _ (hmem (t, j) hjn) with hf | ht
      · exact absurd ⟨m', hm'⟩ (hnot _ (hf w))
      · exact ht
    · rintro ⟨j, hj, -, t', ht'⟩
      obtain ⟨w, rfl⟩ := exists_eq_map_succAbove hj
      rw [show T.cell t _ = cob.incl₁ (t'.toSingular w) from congrFun ht' w]
      exact hlevel _
  have hfree : ∀ (t : Fin T.card) (j : Fin 4),
      (∀ b, ¬IsMatched T T' (cylinderTop h) (cylinderBot h) (t, j) b) →
      T.mate (t, j) = none →
      ∃ t' : m.T.Simplex 2, Orbifold.faceMapping T (t, j) = cob.incl₁ ∘ t'.toSingular :=
    fun t j hun hjn => (hrest _ (hmem (t, j) hjn)).resolve_left fun hf => hun _ (hself _ hjn hf)
  have hunmatched : ∀ {a b} {t' : m.T.Simplex 2},
      Orbifold.faceMapping T a = cob.incl₁ ∘ t'.toSingular →
      ¬IsMatched T T' (cylinderTop h) (cylinderBot h) a b ∧
        ¬IsMatched T T' (cylinderTop h) (cylinderBot h) b a := by
    intro a b t' ht'
    have hout : Orbifold.faceMapping T a stdSimplex.barycenter ∈ range cob.incl₁ :=
      ⟨_, (congrFun ht' _).symm⟩
    refine ⟨fun hab => hnot _ ((hmatched _ _ hab).2 _) hout, fun hab => ?_⟩
    obtain ⟨rfl, hf⟩ := hmatched _ _ hab
    exact hnot _ (hf _) hout
  obtain ⟨U, e, hp₁, hp₂, hU, -, -, -, hF⟩ := hseam.exists_join
    ((𝓡∂ (2 + 1)).boundary Z.W)
    (fun t y hy => by
      refine (cylinderTop_mem_boundary h).trans ((hB t y hy).trans (exists_congr fun j => ?_))
      refine and_congr_right fun _ => and_congr_right fun hjn => ⟨?_, fun hun => hfree t j hun hjn⟩
      rintro ⟨t', ht'⟩ b
      exact (hunmatched ht').1)
    (fun t y hy => by
      refine (cylinderBot_mem_boundary h).trans ((hB t y hy).trans (exists_congr fun j => ?_))
      refine and_congr_right fun _ => and_congr_right fun hjn => ⟨?_, fun hun => hfree t j
        (fun b hb => hun (t, j) (by obtain ⟨rfl, -⟩ := hmatched _ _ hb; exact hb)) hjn⟩
      rintro ⟨t', ht'⟩ b
      exact (hunmatched ht').2)
  have hfaces : Orbifold.freeFaces U = markFaces (W := Z) m m := by
    refine hF.trans (Eq.trans (congrArg₂ (· ∪ ·) ?_ ?_) (union_comm _ _)) <;>
    · refine Set.ext fun f => ⟨?_, ?_⟩
      · rintro ⟨⟨t, j⟩, hjn, hun, rfl⟩
        obtain ⟨t', ht'⟩ := hfree t j
          (fun b hb => hun _ (by obtain ⟨rfl, -⟩ := hmatched _ _ hb; exact hb)) hjn
        exact ⟨t', funext fun w => (by
          first
            | exact ((congrArg (cylinderTop h) (congrFun ht' w)).trans (htop _)).symm
            | exact ((congrArg (cylinderBot h) (congrFun ht' w)).trans (hbot _)).symm)⟩
      · rintro ⟨t', rfl⟩
        obtain ⟨a, ha, hat⟩ := hmark t'
        refine ⟨a, ha, fun b => ?_, funext fun w => ?_⟩
        · first
            | exact (hunmatched hat).1
            | exact (hunmatched hat).2
        · first
            | exact ((congrArg (cylinderTop h) (congrFun hat w)).trans (htop _)).symm
            | exact ((congrArg (cylinderBot h) (congrFun hat w)).trans (hbot _)).symm
  -- a triangle of the mark and the sign there
  obtain ⟨m'⟩ := (inferInstance : Nonempty cob.xBase₁.M)
  obtain ⟨a, ha, w, hw⟩ := exists_freeFace_eq hor (p := cob.incl₁ m') (Or.inr ⟨m', rfl⟩)
  obtain ⟨t', ht'⟩ := (hrest _ (hmem a ha)).resolve_left fun hf =>
    hnot _ (hf w) ⟨m', hw.symm⟩
  obtain ⟨b, hb, hbt⟩ : Z.incl₁ ∘ t'.toSingular ∈ Orbifold.freeFaces U :=
    hfaces ▸ Or.inr ⟨t', rfl⟩
  have hb' : b = (e (.inl a.1), a.2) := by
    refine eq_of_faceMapping_eq hb (Eq.trans (congrFun hbt _) ?_)
    show Z.incl₁ _ = U.cell (e (.inl a.1)) _
    exact ((hp₁.cell_eq a.1 _).trans
      ((congrArg (cylinderTop h) (congrFun ht' _)).trans (htop _))).symm
  refine ⟨U, e, hp₁, hp₂, hU, isOriented_of_end hor hz₀ ha hb ?_ (τ := t'.toSingular)
    (congrFun ht') (congrFun hbt), hfaces⟩
  subst hb'
  exact congrArg (fun p => p == DualModel.isUpper a.2) (hp₁.positive_eq a.1)

end FieldTheoryResults.RimSystem

end

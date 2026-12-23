/-
The normal form of a restricted diagram covers the part of the normal form.
-/
import Canon.Bridge.Proofs.CGP.PresentationReading
import Canon.Bridge.Proofs.CGP.State.ValueRestrict
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.ClopenPart

/-!
# Normal forms of restricted diagrams

A clopen set of the manifold that cuts out, through the embedding of a diagram, the pieces in a
part of space gets the same strands and coupons from the normal form of the diagram and from that
of the restricted diagram.

## Main results

* `RibbonGraphB.Diagram.Realisation.strandsAlong_restrict`,
  `RibbonGraphB.Diagram.Realisation.couponsAlong_restrict`.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB.Diagram.Realisation

open QuantumGroup UnrolledSl2 CGP

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {A B : Boundary (WeightModuleB r)} {D : Diagram A B}
  (R : D.Realisation)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {K : Set (ℝ × ℝ × ℝ)} (hK : D.Separates K) (hfree : ∀ b, ¬ D.graph.IsFree b)
  {ψ : ℝ × ℝ × ℝ → M} {N N' : Set (ℝ × ℝ × ℝ)}
  (hψ : IsEmbeddingOn I ψ N) (hN : D.support ⊆ N)
  (hψ' : IsEmbeddingOn I ψ N') (hN' : (D.restrict hK hfree).support ⊆ N')
  {U : Set M} (hUK : ∀ p ∈ D.support, ψ p ∈ U ↔ p ∈ K)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [r.AtLeastTwo] [TopologicalSpace M] in
private theorem strand_mem_iff (hK : D.Separates K) (hUK : ∀ p ∈ D.support, ψ p ∈ U ↔ p ∈ K)
    (i : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ψ (D.strand i s) ∈ U ↔ D.strand i 0 ∈ K :=
  (hUK _ (Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩))).trans (hK.1 i s hs)

/-- The ribbons of a given kind of the restricted diagram are those with a start in the set. -/
private def kindEquiv (hK : D.Separates K) (hfree : ∀ b, ¬ D.graph.IsFree b)
    (hUK : ∀ p ∈ D.support, ψ p ∈ U ↔ p ∈ K) (a : Bool) :
    {i // (D.restrict hK hfree).graph.annular i = a} ≃
      {i : {i // D.graph.annular i = a} //
        ψ (D.strand i.1 (dirParam (D.graph.dir i.1) 0)) ∈ U} where
  toFun i := ⟨⟨(D.graph.keptRibbon (D.ribbonsOutside K) i.1).1, i.2⟩,
    (strand_mem_iff hK hUK _ (dirParam_mem_Icc (left_mem_Icc.2 zero_le_one))).2
      (notMem_ribbonsOutside.1 (D.graph.keptRibbon (D.ribbonsOutside K) i.1).2)⟩
  invFun i := ⟨(D.graph.keptRibbon (D.ribbonsOutside K)).symm ⟨i.1.1, notMem_ribbonsOutside.2
      ((strand_mem_iff hK hUK _ (dirParam_mem_Icc (left_mem_Icc.2 zero_le_one))).1 i.2)⟩, by
    show D.graph.annular (D.graph.keptRibbon (D.ribbonsOutside K) _).1 = a
    rw [Equiv.apply_symm_apply]
    exact i.1.2⟩
  left_inv i := Subtype.ext ((D.graph.keptRibbon (D.ribbonsOutside K)).symm_apply_apply i.1)
  right_inv i := by
    refine Subtype.ext (Subtype.ext ?_)
    show (D.graph.keptRibbon (D.ribbonsOutside K)
      ((D.graph.keptRibbon (D.ribbonsOutside K)).symm ⟨i.1.1, _⟩)).1 = i.1.1
    rw [Equiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
include hUK in
/-- **The strands of the restricted normal form are those of the normal form in the set.** -/
theorem strandsAlong_restrict (hU : IsClopen U) :
    ((R.restrict hK hfree).embedded (weightLabelling (D.restrict hK hfree).colouring) hψ' hN'
        (D.restrict hK hfree).not_isFree_empty).1.strandsAlong I id univ =
      (R.embedded (weightLabelling D.colouring) hψ hN hfree).1.strandsAlong I id U := by
  let fL := ((loopIndex (D.restrict hK hfree)).trans (kindEquiv hK hfree hUK true)).trans
    ((loopIndex D).subtypeEquivOfSubtype
      (p := fun i => ψ (D.strand i.1 (dirParam (D.graph.dir i.1) 0)) ∈ U)).symm
  let fE := ((edgeIndex (D.restrict hK hfree)).trans (kindEquiv hK hfree hUK false)).trans
    ((edgeIndex D).subtypeEquivOfSubtype
      (p := fun i => ψ (D.strand i.1 (dirParam (D.graph.dir i.1) 0)) ∈ U)).symm
  have hL : ∀ i, (loopIndex D (fL i).1).1 =
      (D.graph.keptRibbon (D.ribbonsOutside K) (loopIndex (D.restrict hK hfree) i).1).1 := fun i =>
    by simp [fL, kindEquiv, Equiv.subtypeEquivOfSubtype, Equiv.subtypeEquiv]
  have hE : ∀ i, (edgeIndex D (fE i).1).1 =
      (D.graph.keptRibbon (D.ribbonsOutside K) (edgeIndex (D.restrict hK hfree) i).1).1 := fun i =>
    by simp [fE, kindEquiv, Equiv.subtypeEquivOfSubtype, Equiv.subtypeEquiv]
  exact Canon.EmbeddedRibbonGraph.strandsAlong_of_pieces
    (P := ((R.restrict hK hfree).embedded (weightLabelling (D.restrict hK hfree).colouring) hψ' hN'
      (D.restrict hK hfree).not_isFree_empty).1)
    (L := (R.embedded (weightLabelling D.colouring) hψ hN hfree).1) fL fE hU
    (fun i => congrArg (R.band I ψ) (hL i).symm) (fun i => congrArg (R.band I ψ) (hE i).symm)
    (fun i => congrArg (weightLabelling D.colouring).col (hL i).symm)
    (fun i => congrArg (weightLabelling D.colouring).col (hE i).symm)

omit [FiniteDimensional ℝ E] in
include hUK in
/-- **The coupons of the restricted normal form are those of the normal form in the set.** -/
theorem couponsAlong_restrict :
    ((R.restrict hK hfree).embedded (weightLabelling (D.restrict hK hfree).colouring) hψ' hN'
        (D.restrict hK hfree).not_isFree_empty).1.couponsAlong id =
      (R.embedded (weightLabelling D.colouring) hψ hN hfree).1.couponsAlong id ∩
        {q | ∀ p, q.2 p ∈ U} := by
  have hsq : ∀ {q : ℝ × ℝ}, q ∈ Icc (0 : ℝ × ℝ) 1 → q ∈ unitSquare := fun h =>
    ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩
  have hmem : ∀ c, ∀ q : ℝ × ℝ, q ∈ Icc (0 : ℝ × ℝ) 1 →
      (R.coupon hψ hN c q ∈ U ↔ D.plaque c (0, 0) ∈ K) := fun c q hq => by
    have hs := (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
      (R.isSquareShear.pos c)).mapsTo (hsq hq)
    rw [R.coupon_eq hψ hN c (hsq hq)]
    exact (hUK _ (Or.inr (mem_iUnion.2 ⟨c, _, hs, rfl⟩))).trans (hK.2 c _ hs)
  have key : ∀ c, (((R.restrict hK hfree).embedded
      (weightLabelling (D.restrict hK hfree).colouring) hψ' hN'
      (D.restrict hK hfree).not_isFree_empty).1.label c,
        fun p : ↥(Icc (0 : ℝ × ℝ) 1) => id ((R.restrict hK hfree).coupon hψ' hN' c p)) =
      ((weightLabelling D.colouring).lab (D.graph.keptCoupon (D.couponsOutside K) c).1,
        fun p : ↥(Icc (0 : ℝ × ℝ) 1) =>
          id (R.coupon hψ hN (D.graph.keptCoupon (D.couponsOutside K) c).1 p)) := by
    refine fun c => Prod.ext ?_ (funext fun p => ?_)
    · refine Bridge.RibbonTransfer.labelling_lab_eq _ (D.colouring.restrict hK.mem_couponsOutside)
        D.colouring (fun top => ?_) (arrowMk_eqToHom_comp _ _ _)
      show List.map _ (restrictLegs hK.mem_couponsOutside c top) = List.map _ _
      rw [← map_restrictLegs hK.mem_couponsOutside c top, List.map_map]
      rfl
    · show (R.restrict hK hfree).coupon hψ' hN' c p = R.coupon hψ hN _ p
      rw [(R.restrict hK hfree).coupon_eq hψ' hN' c (hsq p.2), R.coupon_eq hψ hN _ (hsq p.2)]
      rfl
  refine Set.ext fun q => ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    refine ⟨⟨_, (key c).symm⟩, fun p => ?_⟩
    exact (congrFun (congrArg Prod.snd (key c)) p).symm ▸
      (hmem _ _ p.2).2 (notMem_couponsOutside.1 (D.graph.keptCoupon (D.couponsOutside K) c).2)
  · rintro ⟨⟨c, rfl⟩, hU'⟩
    have hc : c ∉ D.couponsOutside K := notMem_couponsOutside.2
      ((hmem c _ (left_mem_Icc.2 zero_le_one)).1 (hU' ⟨0, left_mem_Icc.2 zero_le_one⟩))
    obtain ⟨c', hc'⟩ := (D.graph.keptCoupon (D.couponsOutside K)).surjective ⟨c, hc⟩
    obtain rfl : (D.graph.keptCoupon (D.couponsOutside K) c').1 = c := congrArg Subtype.val hc'
    exact ⟨c', key c'⟩

end RibbonGraphB.Diagram.Realisation

end

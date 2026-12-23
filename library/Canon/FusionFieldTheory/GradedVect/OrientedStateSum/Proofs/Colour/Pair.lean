/-
The classifying pair of rotations with colours: the product with a universal bundle of colours.
-/
import Canon.Bordism.Higher.StructureGroup.Proofs.PullbackBundle
import Canon.FiniteGauge.PrincipalBundle
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Base
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.Topology.PrincipalBundle
import Canon.Topology.ClassifyingReduction

/-!
# The coloured classifying pair

Let `(X, E)` be a classifying pair of a homomorphism `χ : H → O(n)` and `B` the base of a
principal bundle of a discrete group `G` with weakly contractible total space.  The compactly
generated product `ColourBase X B`, with the bundle pulled back from `X`, is a classifying pair
of the composite of `χ` with the projection `H × G → H`.  So a structure for `H × G` is a
structure for `H` together with a map to `B`.

## Main definitions and results

* `FusionFieldTheory.colourBundle B E`: the bundle on `ColourBase X B`.
* `FusionFieldTheory.colourFrame`, `FusionFieldTheory.colourAction`: its frames and the action.
* `FusionFieldTheory.isClassifyingReduction_colourFrame`: the classifying pair.
-/

open Bundle Topology FiniteGauge

noncomputable section

namespace FusionFieldTheory

variable {X : Type} [TopologicalSpace X] (B : Type) [TopologicalSpace B] (E : X → Type)

/-- The bundle pulled back along the projection that forgets the colour in `B`. -/
abbrev colourBundle : ColourBase X B → Type :=
  (ColourBase.fst : C(ColourBase X B, X)) *ᵖ E

variable [eg : ∀ x, NormedAddCommGroup (E x)] [ei : ∀ x, InnerProductSpace ℝ (E x)]

instance colourBundle.normedAddCommGroup (p : ColourBase X B) : NormedAddCommGroup (colourBundle B E p) :=
  eg (ColourBase.fst p)

instance colourBundle.innerProductSpace (p : ColourBase X B) : InnerProductSpace ℝ (colourBundle B E p) :=
  ei (ColourBase.fst p)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The bundle structure, for the topology of the norms of the fibres. -/
instance : @FiberBundle (ColourBase X B) F _ _ (colourBundle B E) _
    (fun p => (inferInstance : PseudoMetricSpace (colourBundle B E p)).toUniformSpace.toTopologicalSpace) :=
  FiberBundle.pullback (F := F) (E := E) (ColourBase.fst : C(ColourBase X B, X))

instance : @VectorBundle ℝ (ColourBase X B) F (colourBundle B E) _
    (fun p => (colourBundle.normedAddCommGroup B E p).toAddCommGroup.toAddCommMonoid)
    (fun p => (colourBundle.innerProductSpace B E p).toNormedSpace.toModule) _ _ _ _
    (fun p => (colourBundle.normedAddCommGroup B E p).toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) _ :=
  VectorBundle.pullback ℝ (F := F) (E := E) (ColourBase.fst : C(ColourBase X B, X))

/-- The same for the topology of the fibres of a pullback, as inference finds it. -/
instance : @VectorBundle ℝ (ColourBase X B) F (colourBundle B E) _
    (fun p => (colourBundle.normedAddCommGroup B E p).toAddCommGroup.toAddCommMonoid)
    (fun p => (colourBundle.innerProductSpace B E p).toNormedSpace.toModule) _ _ _ _ _ _ :=
  VectorBundle.pullback ℝ (F := F) (E := E) (ColourBase.fst : C(ColourBase X B, X))

variable [IsContinuousRiemannianBundle F E]

set_option backward.isDefEq.respectTransparency false in
instance : IsContinuousRiemannianBundle F (colourBundle B E) := by
  obtain ⟨g, hg, hg'⟩ := IsContinuousRiemannianBundle.exists_continuous (F := F) (E := E)
  refine ⟨fun p => g (ColourBase.fst p), continuous_iff_continuousAt.2 fun p => ?_,
    fun p => hg' (ColourBase.fst p)⟩
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  set x₀ := ColourBase.fst p with hx₀
  have h := (continuousAt_hom_bundle (RingHom.id ℝ) (x₀ := x₀)
    (fun x : X => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) x (g x))).1 hg.continuousAt
  have hfst : ContinuousAt (ColourBase.fst : ColourBase X B → X) p :=
    ColourBase.fst.continuous.continuousAt
  refine (h.2.comp hfst).congr_of_eventuallyEq ?_
  filter_upwards [hfst.preimage_mem_nhds ((trivializationAt F E x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt F E x₀))] with q hq
  ext v w
  simp only [Function.comp_apply]
  rw [inCoordinates_apply_eq₂ hq hq (Set.mem_univ _),
    inCoordinates_apply_eq₂ (E₁ := colourBundle B E) (E₂ := colourBundle B E)
      (E₃ := Bundle.Trivial (ColourBase X B) ℝ) hq hq (Set.mem_univ _)]
  have hsymm : ∀ u : F,
      ((trivializationAt F E x₀).pullback (ColourBase.fst : C(ColourBase X B, X))).symm q u =
      (trivializationAt F E x₀).symm (ColourBase.fst q) u := fun u => by
    have h₁ := ((trivializationAt F E x₀).pullback
      (ColourBase.fst : C(ColourBase X B, X))).apply_mk_symm (b := q) hq u
    have h₂ : ((trivializationAt F E x₀) ⟨ColourBase.fst q, ((trivializationAt F E x₀).pullback
        (ColourBase.fst : C(ColourBase X B, X))).symm q u⟩).2 = u :=
      congrArg Prod.snd h₁
    conv_rhs => rw [← h₂]
    exact ((trivializationAt F E x₀).symm_apply_apply_mk (b := ColourBase.fst q) hq _).symm
  simp only [hx₀] at hsymm ⊢
  simp [hsymm]
  rfl

variable {Q : Type} [TopologicalSpace Q] {H : Type} [Group H] [TopologicalSpace H]
  [ContinuousInv H] [MulAction H Q] {n : ℕ} {pr : Q → X}
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The product of a principal bundle with a bundle of colours is a principal bundle for the
product of the groups. -/
theorem isPrincipalBundle_prodMap (hpr : IsPrincipalBundle H pr) (W : FiniteGauge.PrincipalBundleB G B)
    [MulAction (H × G) (Q × W.TotalSpace)]
    (hact : ∀ (h : H) (g : G) (q : Q) (w : W.TotalSpace), (h, g) • (q, w) = (h • q, MulOpposite.op g⁻¹ • w)) :
    IsPrincipalBundle (H × G) (Prod.map pr W.proj) := by
  let _ : MulAction G W.TotalSpace :=
    MulAction.compHom W.TotalSpace (MulEquiv.inv' G).toMonoidHom
  have hW : IsPrincipalBundle G W.proj :=
    (W.isQuotientCoveringMap.comp_mulEquiv (MulEquiv.inv' G)).isPrincipalBundle
  have : ContinuousInv G := ⟨continuous_of_discreteTopology⟩
  refine IsPrincipalBundle.of_leftChart fun x => ?_
  obtain ⟨e, hxe, he⟩ := hpr.exists_leftChart x.1
  obtain ⟨c, hxc, hc⟩ := hW.exists_leftChart x.2
  let T : Trivialization (H × G) (Prod.map pr W.proj) :=
    { toOpenPartialHomeomorph := (e.toOpenPartialHomeomorph.prod c.toOpenPartialHomeomorph).transHomeomorph
        (Homeomorph.prodProdProdComm X H B G)
      baseSet := e.baseSet ×ˢ c.baseSet
      open_baseSet := e.open_baseSet.prod c.open_baseSet
      source_eq := by
        ext p
        simp [e.source_eq, c.source_eq, Prod.map]
      target_eq := by
        ext p
        simp [e.target_eq, c.target_eq, Homeomorph.prodProdProdComm, Equiv.prodProdProdComm]
      proj_toFun := fun p hp => Prod.ext (e.proj_toFun p.1 hp.1) (c.proj_toFun p.2 hp.2) }
  refine ⟨T, ⟨hxe, hxc⟩, fun p hp hg => ?_⟩
  obtain ⟨q, w⟩ := p
  obtain ⟨h, g⟩ := hg
  obtain ⟨h1, h2⟩ := he q hp.1 h
  obtain ⟨h3, h4⟩ := hc w hp.2 g
  rw [hact]
  refine ⟨⟨h1, h3⟩, ?_⟩
  change (((e (h • q)).1, (c (g • w)).1), ((e (h • q)).2, (c (g • w)).2)) =
    (((e q).1, (c w).1), (h * (e q).2, g * (c w).2))
  rw [h2, h4]

/-- The action of the product of the groups on the frames with colours. -/
@[reducible] def colourAction (W : FiniteGauge.PrincipalBundleB G B) :
    MulAction (H × G) (Q × W.TotalSpace) where
  smul a z := (a.1 • z.1, MulOpposite.op a.2⁻¹ • z.2)
  one_smul z := Prod.ext (one_smul H z.1) (by
    change MulOpposite.op (1 : G)⁻¹ • z.2 = z.2
    rw [inv_one, MulOpposite.op_one, one_smul])
  mul_smul a b z := Prod.ext (mul_smul a.1 b.1 z.1) (by
    change MulOpposite.op (a.2 * b.2)⁻¹ • z.2 = _
    rw [mul_inv_rev, MulOpposite.op_mul, mul_smul]
    rfl)

/-- The frames with colours, over the compactly generated product. -/
abbrev ColourTotal (pr : Q → X) (W : FiniteGauge.PrincipalBundleB G B) : Type :=
  {z : ColourBase X B × (Q × W.TotalSpace) // Prod.map pr W.proj z.2 = ColourBase.toProd z.1}

/-- A frame with a colour as a frame of the bundle of colours. -/
def colourFrame (φ : Q → OrthonormalFrameB n E) (W : FiniteGauge.PrincipalBundleB G B)
    (z : ColourTotal B pr W) : OrthonormalFrameB n (colourBundle B E) :=
  ⟨ColourBase.mk (φ z.1.2.1).proj (W.proj z.1.2.2), (φ z.1.2.1).basis⟩

variable {E} [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- **The coloured classifying pair.** The product of a classifying pair of `χ` with a bundle of
colours with weakly contractible total space is a classifying pair of `χ` after the projection. -/
theorem isClassifyingReduction_colourFrame {χ : H →* Matrix.orthogonalGroup (Fin n) ℝ}
    {φ : Q → (orthonormalFrameBundle n E).TotalSpace} (h : IsClassifyingReduction χ pr φ)
    (W : FiniteGauge.PrincipalBundleB G B) (hne : Nonempty W.TotalSpace)
    (hW : ∀ (k : ℕ) (w : W.TotalSpace), Subsingleton (HomotopyGroup.Pi k W.TotalSpace w)) :
    letI := colourAction (H := H) (Q := Q) B W
    letI := CobordismGeneral.StructureGroup.pullbackAction
      (isPrincipalBundle_prodMap B h.1 W fun _ _ _ _ => rfl) ColourBase.toProd
    IsClassifyingReduction (χ.comp (MonoidHom.fst H G))
      (fun z : ColourTotal B pr W => z.1.1) (colourFrame B E φ W) := by
  let _ := colourAction (H := H) (Q := Q) B W
  let _ := CobordismGeneral.StructureGroup.pullbackAction
    (isPrincipalBundle_prodMap B h.1 W fun _ _ _ _ => rfl)
    (ColourBase.toProd : C(ColourBase X B, X × B))
  have hbase : ∀ z : ColourTotal B pr W,
      ColourBase.mk (φ z.1.2.1).proj (W.proj z.1.2.2) = z.1.1 := fun z => by
    rw [show (φ z.1.2.1).proj = pr z.1.2.1 from h.2.2.2.1 z.1.2.1]
    exact z.2
  have hbasec : Continuous fun z : ColourTotal B pr W =>
      ColourBase.mk (φ z.1.2.1).proj (W.proj z.1.2.2) := by
    simp only [hbase]
    exact continuous_fst.comp continuous_subtype_val
  refine ⟨CobordismGeneral.StructureGroup.isPrincipalBundle_pullback
    (isPrincipalBundle_prodMap B h.1 W fun _ _ _ _ => rfl) ColourBase.toProd,
    ⟨?_, fun k z => ?_⟩, ?_, fun z => hbase z, fun a z => ?_⟩
  · obtain ⟨q⟩ := h.2.1.1
    obtain ⟨w⟩ := hne
    exact ⟨⟨(ColourBase.mk (pr q) (W.proj w), (q, w)), rfl⟩⟩
  · refine subsingleton_iff.2 fun u v => Quotient.inductionOn₂ u v fun g₁ g₂ => ?_
    have hsub : Subsingleton (HomotopyGroup.Pi k (Q × W.TotalSpace) z.1.2) :=
      HomotopyGroup.subsingleton_prod (h.2.1.2 k z.1.2.1) (hW k z.1.2.2)
    let p : C(ColourTotal B pr W, Q × W.TotalSpace) :=
      ⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩
    obtain ⟨K⟩ := Quotient.exact (Subsingleton.elim (α := HomotopyGroup.Pi k (Q × W.TotalSpace) z.1.2)
      ⟦GenLoop.map p g₁⟧ ⟦GenLoop.map p g₂⟧)
    have hinj : Function.Injective p := fun a b e => Subtype.ext (Prod.ext
      ((show ColourBase.toProd a.1.1 = ColourBase.toProd b.1.1 by
        rw [← a.2, ← b.2]; exact congrArg (Prod.map pr W.proj) e) :) e)
    have hK : Continuous fun x => ColourBase.mk (pr (K x).1) (W.proj (K x).2) :=
      ColourBase.continuous_mk (h.1.continuous.comp (continuous_fst.comp K.continuous))
        (W.isQuotientCoveringMap.continuous.comp (continuous_snd.comp K.continuous))
    let K' : C(unitInterval × (Fin k → unitInterval), ColourTotal B pr W) :=
      ⟨fun x => ⟨(ColourBase.mk (pr (K x).1) (W.proj (K x).2), K x), rfl⟩,
        (hK.prodMk K.continuous).subtype_mk _⟩
    refine Quotient.sound ⟨⟨⟨K', fun y => hinj (K.apply_zero y), fun y => hinj (K.apply_one y)⟩,
      fun t y hy => hinj ?_⟩⟩
    exact K.prop' t y hy
  · refine OrthonormalFrameB.isInducing_toProd.continuous_iff.2
      (hbasec.prodMk (continuous_pi fun i => ?_))
    refine (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin n)) E
      (ColourBase.fst : C(ColourBase X B, X))).continuous_iff.2 (hbasec.prodMk ?_)
    exact (OrthonormalFrameB.continuous_basis_apply i).comp
      (h.2.2.1.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
  · obtain ⟨⟨x, q, w⟩, hz⟩ := z
    have he := h.2.2.2.2 a.1 q
    change (⟨ColourBase.mk (φ (a.1 • q)).proj (W.proj (MulOpposite.op a.2⁻¹ • w)),
      (φ (a.1 • q)).basis⟩ : OrthonormalFrameB n (colourBundle B E)) = _
    rw [he, W.isQuotientCoveringMap.map_smul]
    rfl

end FusionFieldTheory

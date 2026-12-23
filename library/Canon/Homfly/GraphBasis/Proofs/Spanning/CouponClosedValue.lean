/-
The value of a closed decorated cobordism is linear in the colour of each coupon.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.CouponPresentation
import Canon.Homfly.GraphBasis.Proofs.Spanning.DrawnSubstitution
import Canon.Homfly.GraphBasis.Proofs.Theory.ClosedValue

/-!
# The closed value as a function of the colour of a coupon

A cobordism with another colour at one coupon has the same parts, and only the invariant of the
part with this coupon changes, linearly in the colour.

## Main definitions

* `SkeinStructure.GraphBasis.updateVertex`: the cobordism with a colour at one coupon.

## Main results

* `SkeinStructure.GraphBasis.figure_updateVertex`: its figure.
* `SkeinStructure.GraphBasis.isLinearMap_closedValue_updateVertex`: linearity of the value.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning BordismB RibbonGraphB Set Function
  TopologicalSpace TensorCat
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

section Figure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} (M : DecoratedCobordism S S')

/-- The cobordism with the colour `x` at the coupon `c`. -/
abbrev updateVertex (c : Fin M.graph.diagram.graph.coupons) (x : CouponSpace M.graph.diagram c) :
    DecoratedCobordism S S' :=
  { M with graph := { M.graph with diagram := updateCoupon M.graph.diagram c x } }

/-- A coupon is in the domain of the chart. -/
theorem plaque_mem_nhd (c : Fin M.graph.diagram.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    M.graph.diagram.plaque c q ∈ M.graph.nhd :=
  M.graph.mem_nhd_of_mem_coupon (mem_range_self c) ⟨q, hq⟩

/-- The figure with a new colour at one coupon. -/
theorem figure_updateVertex (c : Fin M.graph.diagram.graph.coupons)
    (x : CouponSpace M.graph.diagram c) (h : M.graph.nhd.Nonempty) :
    (updateVertex M c x).graph.figure =
      (M.graph.figure.1, setSquareColour M.graph.figure.2
        (M.graph.chart h ∘ unitSquare.domRestrict (M.graph.diagram.plaque c)) (Arrow.mk x)) := by
  rw [figure_eq_image_innerFigure M.graph h]
  refine (figure_eq_image_innerFigure (updateVertex M c x).graph h).trans (Prod.ext rfl ?_)
  exact image_snd_updateCoupon (I := 𝓡∂ (2 + 1)) M.graph.diagram (M.graph.chart h)
    (M.graph.injOn_chart h)
    (fun d q hq => plaque_mem_nhd M d hq) c x

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Only the new colour is seen in a set that holds the square. -/
theorem part_setSquareColour {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (F : BordismFigure C Y)
    {w : unitSquare → Y} {K : Set Y} (hw : Disjoint (range w) K) (a : Arrow C)
    (ha : ∀ p ∈ F.2, IsSameCoupon w p.1 → ∃ q, p.1 q ∉ K) :
    BordismFigure.part ((F.1, setSquareColour F.2 w a) : BordismFigure C Y) K = F.part K := by
  refine Prod.ext rfl (Set.ext fun p => ⟨?_, fun hp => ⟨Or.inl ⟨hp.1, fun hs => ?_⟩, hp.2⟩⟩)
  · rintro ⟨⟨hp, -⟩ | ⟨hs, -⟩, hK⟩
    · exact ⟨hp, hK⟩
    · exact absurd (hK ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)
        (disjoint_left.1 hw (hs.range_eq ▸ mem_range_self _))
  · obtain ⟨q, hq⟩ := ha p hp.1 hs
    exact hq (hp.2 q)

end Figure

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- The invariant of a part depends on the graph there only. -/
theorem partInvariant_eq_of_part_eq (X : Closed C) (G : CobordismGraph X.toBordismB)
    (U : Opens X.toBordismB.carrier) (h : G.figure.part (U : Set X.toBordismB.carrier) =
      X.graph.figure.part (U : Set X.toBordismB.carrier)) :
    partInvariant k θ D { X with graph := G } U = partInvariant k θ D X U := by
  have e : IsPartInvariant k θ D { X with graph := G } U = IsPartInvariant k θ D X U := by
    funext z
    simp only [IsPartInvariant, DecoratedCobordism.IsPartGraph, h]
  simp only [partInvariant]
  split_ifs with h₁ h₂ h₂
  · congr 1
  · exact absurd (e ▸ h₁) h₂
  · exact absurd (e ▸ h₂) h₁
  · rfl

/-- **The value of a closed cobordism is linear in the colour of a coupon.** -/
theorem isLinearMap_closedValue_updateVertex (hmod : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ)
    (huniq : HasUniqueInvariant k θ D) (X : Closed C) (c : Fin X.graph.diagram.graph.coupons) :
    IsLinearMap k fun x => closedValue k θ D (updateVertex X c x) := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) X.toBordismB.carrier
  let q₀ : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hne : X.graph.nhd.Nonempty := ⟨_, plaque_mem_nhd X c q₀.2⟩
  set w : unitSquare → X.toBordismB.carrier :=
    X.graph.chart hne ∘ unitSquare.domRestrict (X.graph.diagram.plaque c) with hw
  obtain ⟨U₀, hcc⟩ : ∃ U : Opens X.toBordismB.carrier,
      (U : Set X.toBordismB.carrier) = connectedComponent (w q₀) :=
    ⟨⟨_, isOpen_connectedComponent⟩, rfl⟩
  have hU₀ : U₀ ∈ componentSet X := by
    show IsClosed _ ∧ _root_.IsConnected _
    rw [hcc]
    exact ⟨isClosed_connectedComponent, isConnected_connectedComponent⟩
  have hwU : range w ⊆ U₀ := by
    have hsq : _root_.IsPreconnected unitSquare := isPreconnected_Icc.prod isPreconnected_Icc
    have hc : ContinuousOn (X.graph.chart hne ∘ X.graph.diagram.plaque c) unitSquare :=
      (X.graph.contMDiffOn_chart hne).continuousOn.comp
        (X.graph.diagram.plaque_contDiff c).continuous.continuousOn fun q hq =>
          plaque_mem_nhd X c hq
    rintro _ ⟨q, rfl⟩
    rw [hcc]
    exact (hsq.image _ hc).subset_connectedComponent ⟨q₀, q₀.2, rfl⟩ ⟨q, q.2, rfl⟩
  have hrest : ∀ x, ∀ U ∈ componentSet X \ {U₀},
      partInvariant k θ D (updateVertex X c x) U = partInvariant k θ D X U := by
    rintro x U ⟨hU, hne₀⟩
    refine partInvariant_eq_of_part_eq X _ U ?_
    have hdis : Disjoint (range w) (U : Set X.toBordismB.carrier) := by
      refine disjoint_left.2 fun p hp hpU => hne₀ (Opens.ext ?_)
      exact (hU.2.isPreconnected.subset_connectedComponent hpU).antisymm
        (IsClopen.connectedComponent_subset ⟨hU.1, U.isOpen⟩ hpU) |>.trans
        ((connectedComponent_eq (hcc ▸ hwU hp)).symm.trans hcc.symm)
    refine (congrArg (BordismFigure.part · _) (figure_updateVertex X c x hne)).trans
      (part_setSquareColour _ hdis _ fun p _ hs => ⟨q₀, fun hp => ?_⟩)
    exact disjoint_left.1 hdis (hs.range_eq ▸ mem_range_self q₀) hp
  -- the part with the coupon
  have hex : ∀ x, ∃ T, (updateVertex X c x).IsPartGraph U₀ T := fun x =>
    @DecoratedCobordism.exists_isPartGraph _ _ _ _ (updateVertex X c x) U₀ hU₀.1
      ⟨⟨w q₀, hwU (mem_range_self q₀)⟩⟩
  choose T hT using hex
  obtain ⟨N, hN, f, hf⟩ := X.toBordismB.exists_partModel U₀ hU₀.1 hU₀.2
  let wU : unitSquare → U₀ := fun q => ⟨w q, hwU (mem_range_self q)⟩
  let R : Set ((unitSquare → U₀) × Arrow C) := {p | (Subtype.val ∘ p.1, p.2) ∈ X.graph.figure.2}
  have hstr : ∀ x, (T x).strands = (T 0).strands := fun x => by
    have e : BordismFigure.map (Subtype.val : U₀ → X.toBordismB.carrier) (T x).figure =
        (updateVertex X c x).graph.figure.part U₀ := hT x
    have e' : BordismFigure.map (Subtype.val : U₀ → X.toBordismB.carrier) (T 0).figure =
        (updateVertex X c 0).graph.figure.part U₀ := hT 0
    rw [figure_updateVertex X c _ hne] at e e'
    refine Function.Injective.image_injective ?_
      ((congrArg Prod.fst e).trans (congrArg Prod.fst e').symm)
    rintro ⟨p, a, b, d⟩ ⟨p', a', b', d'⟩ hpp
    obtain rfl : p = p' := Subtype.ext (congrArg Sigma.fst hpp)
    have hpp' := eq_of_heq (Sigma.mk.inj hpp).2
    rw [Manifold.mfderiv_opens_subtype_val] at hpp'
    exact congrArg (Sigma.mk p) hpp'
  have hcoup : ∀ x, (T x).coupons = setSquareColour R wU (Arrow.mk x) := fun x => by
    refine Set.ext fun p => ?_
    have e := Set.ext_iff.1 (congrArg Prod.snd ((hT x).trans
      (congrArg (BordismFigure.part · _) (figure_updateVertex X c x hne))))
      (Subtype.val ∘ p.1, p.2)
    have hinj : Injective fun p : (unitSquare → U₀) × Arrow C =>
        ((Subtype.val ∘ p.1, p.2) : (unitSquare → X.toBordismB.carrier) × Arrow C) :=
      fun a b hab => Prod.ext (Subtype.val_injective.comp_left (congrArg Prod.fst hab))
        (congrArg Prod.snd hab :)
    refine ((hinj.mem_set_image).symm.trans e).trans ?_
    have hsame : IsSameCoupon w (Subtype.val ∘ p.1) ↔ IsSameCoupon wU p.1 :=
      ⟨fun ⟨ρ, hρ, hb⟩ => ⟨ρ, fun q => Subtype.val_injective (hρ q), hb⟩, fun h => h.comp_left _⟩
    refine ⟨fun h => h.1.imp (fun h => ⟨h.1, fun hs => h.2 (hsame.2 hs)⟩)
      (fun h => ⟨hsame.1 h.1, h.2⟩), fun h => ⟨h.imp (fun h => ⟨h.1, fun hs => h.2 (hsame.1 hs)⟩)
      (fun h => ⟨hsame.2 h.1, h.2⟩), fun q => (p.1 q).2⟩⟩
  have himg : ∀ x, ((T x).mapDiffeomorph f hf).figure =
      (((T 0).mapDiffeomorph f hf).strands,
        setSquareColour ((fun p => (f ∘ p.1, p.2)) '' R) (f ∘ wU) (Arrow.mk x)) := fun x => by
    refine Prod.ext (congrArg (image _) (hstr x)) ?_
    show (fun p => (f ∘ p.1, p.2)) '' (T x).coupons = _
    rw [hcoup]
    refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨p, (⟨hp, hn⟩ | ⟨hs, ha⟩), rfl⟩
      · exact Or.inl ⟨⟨p, hp, rfl⟩, fun ⟨ρ, hρ, hb⟩ =>
          hn ⟨ρ, fun q => f.injective (hρ q), hb⟩⟩
      · exact Or.inr ⟨hs.comp_left _, ha⟩
    · rintro (⟨⟨p, hp, rfl⟩, hn⟩ | ⟨hs, ha⟩)
      · exact ⟨p, Or.inl ⟨hp, fun h => hn (h.comp_left _)⟩, rfl⟩
      · obtain ⟨p, a⟩ := p
        refine ⟨(f.symm ∘ p, a), Or.inr ⟨?_, ha⟩,
          Prod.ext (funext fun q => f.apply_symm_apply _) rfl⟩
        have e : (f.symm ∘ (f ∘ wU) : unitSquare → U₀) = wU := funext fun q => f.symm_apply_apply _
        exact e ▸ hs.comp_left f.symm
  obtain ⟨z, hz, hzT⟩ := exists_linear_isGraphInvariant hmod hS hD
    (fun x => (T x).mapDiffeomorph f hf) _ _ _ himg
  have key : ∀ x, closedValue k θ D (updateVertex X c x) = (D / gaussSum k θ (-1)) ^ X.weight *
      (z x * ∏ᶠ U ∈ componentSet X \ {U₀}, partInvariant k θ D X U) := fun x => by
    rw [closedValue, componentProduct]
    show _ * ∏ᶠ U ∈ componentSet X, partInvariant k θ D (updateVertex X c x) U = _
    rw [finprod_mem_congr (insert_sdiff_self_of_mem hU₀).symm fun _ _ => rfl,
      finprod_mem_insert _ (show U₀ ∉ componentSet X \ {U₀} from fun h => h.2 rfl)
        ((finite_componentSet X).sdiff),
      finprod_mem_congr rfl (hrest x)]
    refine congrArg (fun a : k => (D / gaussSum k θ (-1)) ^ X.weight *
      (a * ∏ᶠ U ∈ componentSet X \ {U₀}, partInvariant k θ D X U)) ?_
    exact partInvariant_eq (X := updateVertex X c x) huniq hU₀
      ⟨T x, hT x, isGraphInvariant_of_mapDiffeomorph f hf (hzT x)⟩
  constructor <;> intros <;>
    simp only [key, hz.map_add, hz.map_smul, smul_eq_mul, mul_add, add_mul, mul_assoc,
      mul_left_comm]

end SkeinStructure.GraphBasis

end

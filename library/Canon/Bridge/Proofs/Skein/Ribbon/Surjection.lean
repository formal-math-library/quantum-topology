import Canon.Bridge.Proofs.Skein.Ribbon.Isotopy
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Other.Proofs.Skein.RibbonSkeinModule
import Canon.Skein.Module.RibbonCoefficients

/-!
# The skein module of the other part of the library maps onto ours

Sending a closed graph by curves and squares to the class of a picture of it is a linear map from
the skein module of the other part of the library onto ours, as soon as every closed graph is upright in a
chart of space, drawn families are isotopies, and pictures carry relations to relations.
That every ribbon graph is a picture makes the map onto.

## Main results

* `RibbonSkein.OtherBridge.exists_surjective_of_pictures`: the surjection.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour TangleEnd SlicedTangle RibbonCategory
  RibbonSkeinModule)

variable {k : Type w} [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- **The surjection.** Pictures give a linear map of the skein module of the other part of the library onto
ours, given upright charts, drawn families as isotopies, and relations carried to relations. -/
theorem exists_surjective_of_pictures (θ : 𝟭 V ≅ 𝟭 V) (o : Manifold.Orientation (𝓡 3) M)
    (hupright : ∀ T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
      ∃ φ : SpaceChart o, IsUprightIn φ T)
    (hdrawn : ∀ (P P' : RibbonGraphB.InManifold.Drawing V o)
      (F : RibbonGraphB.Diagram.Family (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary V)
        RibbonGraphB.Boundary.empty (Set.Icc (0 : ℝ) 1)),
      P'.nhd = P.nhd → P'.chart = P.chart →
      F.diagram 0 (Set.left_mem_Icc.2 zero_le_one) = P.diagram →
      F.diagram 1 (Set.right_mem_Icc.2 zero_le_one) = P'.diagram →
      (∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), (F.diagram t ht).support ⊆ P.nhd) →
      EmbeddedRibbonGraph.Isotopic P.graph P'.graph)
    (hrelation : ∀ {φ : EuclideanSpace ℝ (Fin 3) → M}
      {K : Canon.Skein.RibbonPicture V (CouponColour V) (𝓡 3) M} {n : ℕ}
      {s t : List (TangleEnd V)} {d : Fin n → SlicedTangle V (CouponColour V) s t}
      {P : Fin n → Canon.Skein.SpacePicture V (CouponColour V)}
      {T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
      {T' : Fin n → RibbonGraphB.InManifold V o} {c : Fin n → k},
      Canon.Skein.IsPositiveEmbedding o.toOther φ →
      (∀ i, Canon.Skein.IsDrawing (P i) (d i) ∧ Canon.Skein.GraphAgreesWith φ K (P i) (T i)) →
      ∑ i, c i • (d i).eval id (fun _ _ f => f) = 0 → (∀ i, IsPictureOf (T i) (T' i)) →
      ∑ i, c i • skeinModule.mk k θ (T' i) = 0) :
    ∃ F : RibbonSkeinModule o.toOther k V →ₗ[k] skeinModule k θ o, Function.Surjective F := by
  choose φ hφ using hupright
  choose pic hpic using fun T => exists_isPictureOf (o := o) (hφ T)
  have hisotopic : ∀ {T₁ T₂ : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
      {T₁' T₂' : RibbonGraphB.InManifold V o}, ClosedEmbeddedRibbonGraph.IsIsotopic T₁ T₂ →
      IsPictureOf T₁ T₁' → IsPictureOf T₂ T₂' → EmbeddedRibbonGraph.Isotopic T₁' T₂' :=
    fun h hA hB => rel_of_isIsotopic (Relation.EqvGen.is_equivalence _) hdrawn
      (fun T => ⟨φ T, hφ T⟩) h hA hB
  let f : Quotient (ClosedEmbeddedRibbonGraph.isotopySetoid V (CouponColour V) (𝓡 3) M) →
      EmbeddedRibbonGraph.Class V o :=
    Quotient.lift (fun T => EmbeddedRibbonGraph.Class.mk (pic T))
      fun T₁ T₂ h => Quotient.sound (hisotopic h (hpic T₁) (hpic T₂))
  let g := Finsupp.linearCombination k fun q =>
    (Submodule.Quotient.mk (Finsupp.single (f q) 1) : skeinModule k θ o)
  have hg : Canon.Skein.ribbonRelations o.toOther k V ≤ LinearMap.ker g := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨φ, K, n, s, t, d, P, T, c, hφ, hT, hc, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (hrelation hφ hT hc fun i => hpic (T i))
    exact Finsupp.linearCombination_single k (c i) _
  refine ⟨(Canon.Skein.ribbonRelations o.toOther k V).liftQ g hg, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, (map_zero _).trans (map_zero _).symm⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    refine ⟨a' + b', ?_⟩
    rw [map_add, ha', hb']
    exact (map_add (Submodule.mkQ _) a b).symm
  | single q r =>
    induction q using Quotient.ind with
    | _ T' =>
      obtain ⟨T, hT⟩ := exists_graph_isPictureOf T'
      refine ⟨Submodule.Quotient.mk (Finsupp.single ⟦T⟧ r), ?_⟩
      have he : f ⟦T⟧ = EmbeddedRibbonGraph.Class.mk T' :=
        Quotient.sound (hisotopic (Relation.EqvGen.refl T) (hpic T) hT)
      refine (Finsupp.linearCombination_single k r _).trans ?_
      rw [he]
      refine ((Submodule.mkQ _).map_smul r _).symm.trans (congrArg _ ?_)
      rw [Finsupp.smul_single', mul_one]
      rfl

end RibbonSkein.OtherBridge

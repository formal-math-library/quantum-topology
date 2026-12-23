/-
Two product coordinates with the same ends give equivalent algebras on the line.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.LocallyConstant
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.BandComparison
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.Components
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.ProductIndependence.PieceInvertible
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.BandLinks
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IntervalMotion
import Canon.Lemmas.FactorizationHomology.IntervalSqueeze

/-!
# Product coordinates with the same ends

Let a surface `N` be homeomorphic to `Y × ℝ` in two ways, for a curve `Y` without end points,
such that on every component that is not contractible the two heights tend to infinity at the
same end.  The two heights are then linked through bands: three times, two product coordinates
agree on an open set that is, over short intervals, either everything or one contractible piece
of each component.  So a functor with descent along discs that inverts the embeddings of the
plane in contractible surfaces gives equivalent algebras on the line for the two coordinates.

## Main results

* `FactorizationHomology.Bridge.HasDiscDescent.isInvertibleEdge_of_isBandLarge`
* `FactorizationHomology.Bridge.areNaturallyEquivalentOver_preimage_of_ends`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Set InfinityCat TopologicalSpace
open FactorizationHomology.Mfld2Op (singleHom)

noncomputable section

namespace FactorizationHomology.Bridge

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [hq : IsSymmetricMonoidal q]
  {F : (Mfld2Op.{u} s).1 ⟶ V} {N : Surface.{u} s} {P : Opens N → Prop} {pts : Set N}

/-- A functor with descent along discs that inverts the embeddings of the plane in contractible
surfaces inverts the traces on a large open set of the preimages of intervals in the band. -/
theorem HasDiscDescent.isInvertibleEdge_of_isBandLarge [LocallyConnectedSpace N]
    (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F)
    (hdesc : HasDiscDescent (underlyingMap F hF.1) N P pts)
    (hplane : ∀ U : Surface.{u} s, ContractibleSpace U → ∀ g : Surface.plane.{u} s ⟶ U,
      IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom g)))))
    {B : Set ℝ} (X : C(N, ℝ)) (O : Opens N)
    (hlarge : ∀ x, IsBandLarge (connectedComponent x) X B (O : Set N))
    {g : ℝ → ℝ} (hg : Continuous g) (hm : StrictMono g) (hgB : range g ⊆ B)
    (U : Set ℝ) (hU : IntervalOp.IsDiscLike univ U) :
    IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom (N.homOfLE
      (inf_le_left : N.preimageOpens X (fun _ => mem_univ _)
          ⟨g '' U, IntervalOp.isDiscLike_image hg hm hU⟩ ⊓ O ≤
        N.preimageOpens X (fun _ => mem_univ _)
          ⟨g '' U, IntervalOp.isDiscLike_image hg hm hU⟩)))))) := by
  classical
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  obtain ⟨k, I, hI, hd, rfl⟩ := hU
  choose r hr using fun i : ConnectedComponents N => ConnectedComponents.surjective_coe i
  have ho : ∀ j, IsOpen (g '' I j) := fun j =>
    (IntervalSqueeze.isOpenEmbedding_of_strictMono hg hm).isOpenMap _ (hI j).isOpen
  let piece : ConnectedComponents N × Fin k → Opens N := fun i =>
    ⟨connectedComponent (r i.1) ∩ X ⁻¹' (g '' I i.2),
      isOpen_connectedComponent.inter ((ho i.2).preimage X.continuous)⟩
  refine hdesc.isInvertibleEdge_of_pieces hF piece (fun i j hij => ?_) _ _ _ (fun i x hx => ?_)
    (fun x hx => ?_) fun i => ?_
  · refine disjoint_left.2 fun x hi hj => hij (Prod.ext ?_ ?_)
    · exact (hr i.1).symm.trans ((ConnectedComponents.coe_eq_coe'.2 hi.1).symm.trans
        ((ConnectedComponents.coe_eq_coe'.2 hj.1).trans (hr j.1)))
    · by_contra h
      exact disjoint_left.1 ((disjoint_image_iff hm.injective).2 (hd h)) hi.2 hj.2
  · exact image_mono (subset_iUnion I i.2) hx.2
  · obtain ⟨t, ht, htx⟩ := hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 ht
    exact mem_iUnion.2 ⟨(ConnectedComponents.mk x, j),
      ConnectedComponents.coe_eq_coe'.1 (hr _).symm, t, hj, htx⟩
  · have he : ((piece i ⊓ (N.preimageOpens X (fun _ => mem_univ _)
        ⟨g '' (⋃ j, I j), IntervalOp.isDiscLike_image hg hm ⟨k, I, hI, hd, rfl⟩⟩ ⊓ O) :
          Opens N) : Set N) = connectedComponent (r i.1) ∩ X ⁻¹' (g '' I i.2) ∩ O :=
      Subset.antisymm (fun x hx => ⟨hx.1, hx.2.2⟩)
        fun x hx => ⟨hx.1, image_mono (subset_iUnion I i.2) hx.1.2, hx.2⟩
    rcases hlarge (r i.1) with h | h
    · have same : ∀ {A A' : Opens N} (hAA' : A ≤ A'), A = A' → IsInvertibleEdge
          (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom (N.homOfLE hAA'))))) := by
        rintro A _ hAA' rfl
        rw [N.homOfLE_refl A]
        exact Mfld2Op.isInvertibleEdge_map_id F _
      exact same _ (SetLike.coe_injective (he.trans (inter_eq_left.2 fun x hx =>
        h ⟨hx.1, hgB (image_subset_range g _ hx.2)⟩)))
    · obtain ⟨h₁, h₂⟩ := h (g '' I i.2) ((image_subset_range g _).trans hgB) (ho i.2)
        ((hI i.2).2.2.1.isPreconnected.image g hg.continuousOn).ordConnected
        ((hI i.2).2.1.image g)
      have hB : ContractibleSpace (N.restrict (piece i)) := h₁
      have hA : ContractibleSpace (N.restrict (piece i ⊓ (N.preimageOpens X (fun _ => mem_univ _)
          ⟨g '' (⋃ j, I j), IntervalOp.isDiscLike_image hg hm ⟨k, I, hI, hd, rfl⟩⟩ ⊓ O))) :=
        (Homeomorph.setCongr he).contractibleSpace
      exact Mfld2Op.isInvertibleEdge_map_of_contractibleSpace F hplane _

variable {Y : Type u} [TopologicalSpace Y]

/-- Two product coordinates whose heights are linked over a band give equivalent algebras. -/
theorem areNaturallyEquivalentOver_preimage_of_isBandLink [LocallyConnectedSpace N]
    (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F)
    (hdesc : HasDiscDescent (underlyingMap F hF.1) N P pts)
    (hplane : ∀ U : Surface.{u} s, ContractibleSpace U → ∀ g : Surface.plane.{u} s ⟶ U,
      IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom g)))))
    (hY : IsManifoldWithCorners 1 Y) (h h' : N ≃ₜ Y × ℝ) (c : ℝ) (O : Opens N)
    (hlink : ∀ x, IsBandLink (connectedComponent x) (fun z => (h z).2) (fun z => (h' z).2)
      (bandAround c) (O : Set N)) :
    AreNaturallyEquivalentOver q
      ((Mfld2Op.preimage N univ (ContinuousMap.snd.comp (h : C(N, Y × ℝ)))
        (fun _ => mem_univ _)).1.1 ≫ F)
      ((Mfld2Op.preimage N univ (ContinuousMap.snd.comp (h' : C(N, Y × ℝ)))
        (fun _ => mem_univ _)).1.1 ≫ F) := by
  let g : ℝ → ℝ := fun t => c + Real.arctan t / (4 * Real.pi)
  have hg : Continuous g := continuous_const.add (Real.continuous_arctan.div_const _)
  have hm : StrictMono g := fun a b hab => by
    have := Real.pi_pos
    exact add_lt_add_right (div_lt_div_of_pos_right (Real.arctan_strictMono hab) (by positivity)) _
  have hgB : range g ⊆ bandAround c := by
    rintro _ ⟨t, rfl⟩
    have hπ := Real.pi_pos
    have h₁ : Real.arctan t / (4 * Real.pi) < 1 / 8 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [Real.arctan_lt_pi_div_two t]
    have h₂ : -(1 / 8) < Real.arctan t / (4 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [Real.neg_pi_div_two_lt_arctan t]
    constructor <;> simp only [g] <;> linarith
  exact Mfld2Op.areNaturallyEquivalentOver_preimage_of_band hF N O _ _
    (isE1Algebra_preimage_product hF hplane hY hdesc h)
    (isE1Algebra_preimage_product hF hplane hY hdesc h')
    (fun x hx => ((hlink x).eqOn ⟨mem_connectedComponent, hx⟩).symm) g hg hm
    (hdesc.isInvertibleEdge_of_isBandLarge hF hplane _ O (fun x => (hlink x).left) hg hm hgB)
    (hdesc.isInvertibleEdge_of_isBandLarge hF hplane _ O (fun x => (hlink x).right) hg hm hgB)

/-- **Product coordinates with the same ends give equivalent algebras.**  The surface has no
boundary in the sense that every point of `Y` lies in an open arc; on every component that is not
contractible the two heights tend to infinity at the same end. -/
theorem areNaturallyEquivalentOver_preimage_of_ends
    (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F)
    (hdesc : HasDiscDescent (underlyingMap F hF.1) N P pts)
    (hplane : ∀ U : Surface.{u} s, ContractibleSpace U → ∀ g : Surface.plane.{u} s ⟶ U,
      IsInvertibleEdge (Edge.mk' (F.app _ (OperadicNerve.edge (singleHom g)))))
    (hY : IsManifoldWithCorners 1 Y) (h h' : N ≃ₜ Y × ℝ)
    (harc : ∀ y : Y, ∃ g : ℝ → Y, Topology.IsOpenEmbedding g ∧ y ∈ range g)
    (hend : ∀ x₀ : N, ContractibleSpace (connectedComponent x₀) ∨
      ∃ t, ∀ x ∈ connectedComponent x₀, (h' x).2 ≤ 0 → (h x).2 ≤ t) :
    AreNaturallyEquivalentOver q
      ((Mfld2Op.preimage N univ (ContinuousMap.snd.comp (h : C(N, Y × ℝ)))
        (fun _ => mem_univ _)).1.1 ≫ F)
      ((Mfld2Op.preimage N univ (ContinuousMap.snd.comp (h' : C(N, Y × ℝ)))
        (fun _ => mem_univ _)).1.1 ≫ F) := by
  have := locallyConnectedSpace_of_arcs harc
  have : LocallyConnectedSpace N := h.isOpenEmbedding.locallyConnectedSpace
  have : InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V :=
    quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  obtain ⟨Φ, Φ', O₁, O₂, O₃, hlink⟩ := exists_isBandChain
    (X := fun z => (h z).2) (X' := fun z => (h' z).2)
    (N.exists_product_coordinates h harc) (N.exists_product_coordinates h' harc) hend
  exact ((areNaturallyEquivalentOver_preimage_of_isBandLink hF hdesc hplane hY h (Φ.trans h) 0 O₁
      fun x => (hlink x).1).trans_of_nerve
    (areNaturallyEquivalentOver_preimage_of_isBandLink hF hdesc hplane hY (Φ.trans h) (Φ'.trans h')
      5 O₂ fun x => (hlink x).2.1)).trans_of_nerve
    (areNaturallyEquivalentOver_preimage_of_isBandLink hF hdesc hplane hY (Φ'.trans h') h' 0 O₃
      fun x => (hlink x).2.2)

end FactorizationHomology.Bridge

end

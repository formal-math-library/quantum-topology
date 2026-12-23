import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceEdges
import Canon.Lemmas.DerivedGeometry.Sieves.ConerveExistence
import Canon.Lemmas.InfinityCat.CoherentFunctorDiagram

/-!
# Descent cones that trivialise the points of a classifying stack

Every point of a classifying stack is the value at the apex of a descent cone over whose diagram
it is trivial: the Čech conerve of an étale covering over which it receives an arrow from the
trivial torsor, moved so that its apex is the algebra of the point and its augmentation is the
covering followed by a map.

## Main results

* `DerivedGeometry.exists_conerve_augmentation`: conerves with a given apex.
* `DerivedGeometry.exists_cone_torsor_of_conerve`: the cone of a given conerve.
* `DerivedGeometry.exists_descentCone_torsor`: the cones.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat InfinityCat.LeftLocalization Opposite
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Every covering is refined by the augmentation of a Čech conerve of a covering with the same
source as apex. -/
theorem exists_conerve_augmentation (hT : InfinityCat.IsEquivalence (toAnimated k))
    {a b : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (f : SSet.Edge a b)
    (hf : f.edge ∈ etaleCoverings k) :
    ∃ (b' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌) (f' : SSet.Edge a b')
      (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k)
      (u : SSet.Edge a (X.app _ (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌)))))
      (r : SSet.Edge b (X.app _ (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌))))),
      f'.edge ∈ etaleCoverings k ∧ IsAugmentedCechConerve f' X ∧
        u.edge = (InfinityCat.augmentationEdge.map X).edge ∧
        Nonempty (SSet.Edge.CompStruct f r u) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨b', f', q, X₀, hq, hfq, hX₀⟩ := exists_isAugmentedCechConerve hT f
  have hf' : f'.edge ∈ etaleCoverings k := by
    have key : homotopyHom f' = homotopyHom (SSet.Edge.id a) ≫ homotopyHom f ≫ homotopyHom q :=
      hfq.symm.trans ((congrArg (· ≫ homotopyHom f ≫ homotopyHom q)
        (homMk_id_toTruncated a)).trans (Category.id_comp _)).symm
    exact ⟨animatedAlgebras.IsEtale.of_homMk_eq (isInvertibleEdge_id a) hq key hf.1,
      animatedAlgebras.IsFaithfullyFlat.of_homMk_eq (isInvertibleEdge_id a) hq key hf.2⟩
  obtain ⟨p, q₀, hp, -, hpq⟩ := hX₀.exists_homMk_augmentation
  let z : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj WithInitial.star)
  let v : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌))
  have hchoice : ∀ x, ∃ (y : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
      (ε : SSet.Edge y (X₀.app _ x)), IsInvertibleEdge ε ∧
        (x = z → y = a ∧ ε.edge = p.edge) := fun x => by
    by_cases hx : x = z
    · subst hx
      exact ⟨a, p, hp, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨_, SSet.Edge.id _, isInvertibleEdge_id _, fun h => absurd h hx⟩
  choose y ε hε hεz using hchoice
  obtain ⟨K, hK₁, hK₀, hKc⟩ := exists_homotopy_of_components X₀ y ε hε
  have hK : AreNaturallyEquivalent (ι₀ ≫ K) X₀ :=
    ⟨K, rfl, hK₁, fun x => isInvertibleEdge_of_edge_eq (f := ε x) (hKc x).symm (hε x)⟩
  have hsrc : (ι₀ ≫ K).app _ z = a := (hK₀ z).trans (hεz z rfl).1
  have hcomp : (MapEdge.component K rfl hK₁ z).edge = p.edge := (hKc z).trans (hεz z rfl).2
  have hsq := homMk_component_square K rfl hK₁ InfinityCat.augmentationEdge
  have hinv : IsIso (homotopyHom (MapEdge.component K rfl hK₁ v)) :=
    (isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f := ε v) (hKc v).symm (hε v))
  suffices key : ∀ (a' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
      (c : SSet.Edge a' (X₀.app _ z)) (w : SSet.Edge a' ((ι₀ ≫ K).app _ v)), a' = a →
      c.edge = p.edge → w.edge = (InfinityCat.augmentationEdge.map (ι₀ ≫ K)).edge →
      homotopyHom c ≫ homotopyHom (InfinityCat.augmentationEdge.map X₀) =
        homotopyHom w ≫ homotopyHom (MapEdge.component K rfl hK₁ v) → _ from
    key _ _ _ hsrc hcomp rfl hsq
  rintro a' c w rfl hc hw hcw
  obtain rfl : c = p := SSet.Edge.ext hc
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq (homotopyHom q ≫ homotopyHom q₀ ≫
    @inv _ _ _ _ (homotopyHom (MapEdge.component K rfl hK₁ v)) hinv)
  refine ⟨b', f', ι₀ ≫ K, w, r, hf', hX₀.of_areNaturallyEquivalent hK, hw,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  change homotopyHom f ≫ homotopyHom r = homotopyHom w
  rw [show homotopyHom r = _ from hr, ← Category.assoc,
    show homotopyHom f ≫ homotopyHom q = homotopyHom f' from hfq, ← Category.assoc,
    IsIso.comp_inv_eq]
  exact hpq.symm.trans hcw

omit [Algebra ℚ k] in
/-- A point with an edge to a point that receives one from the trivial torsor is the apex of a cone
over which it is trivial, for every conerve of a covering whose augmentation factors through the
image of that edge. -/
theorem exists_cone_torsor_of_conerve {H : Type u} [CommRing H] [HopfAlgebra k H]
    {W : Over (animatedAlgebras k : SSet.{u + 1})} {η : classifyingPoints k H ⟶ W}
    (hW : leftFibrations W.hom) {w y : W.left _⦋0⦌} (e : SSet.Edge w y)
    (o : SSet.Edge (torsorVertex H η) y) {a' b' : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
    {f' : SSet.Edge a' b'} (hf' : f'.edge ∈ etaleCoverings k)
    {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k}
    (hX : IsAugmentedCechConerve f' X)
    (u : SSet.Edge (W.hom.app _ w)
      (X.app _ (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌)))))
    (r : SSet.Edge (W.hom.app _ y)
      (X.app _ (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌)))))
    (hu : u.edge = (InfinityCat.augmentationEdge.map X).edge)
    (σ : SSet.Edge.CompStruct (e.map W.hom) r u) :
    let c : DescentCone k := .inr ⟨a', b', ⟨f', hf'.1, hf'.2⟩, X, hX⟩
    ∃ (b₀ : c.cone ⟶ W) (t : c.cone.left _⦋0⦌),
      SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ _) ∧ b₀.left.app _ t = w ∧
        ∀ s : c.diagram.left _⦋0⦌, ∃ v : (slice (torsorVertex H η)) _⦋0⦌,
          (sliceEnd (torsorVertex H η)).app _ v = b₀.left.app _ (c.inclusion.left.app _ s) := by
  intro c
  have := animatedAlgebras.quasicategory k
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  let t : (nerve (AsSmall.{u + 1} AugmentedSimplexCategory) : SSet.{u + 1}) _⦋0⦌ :=
    ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star)
  have ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ _) :=
    leftAnodyne_const_asSmall WithInitial.starInitial
  have ht' : t = nerveEquiv.symm (AsSmall.up.obj WithInitial.star) := nerveEquiv.injective rfl
  have hXt : X.app _ t = W.hom.app _ w := by
    rw [ht', ← (InfinityCat.augmentationEdge.map X).src_eq, ← hu]
    exact u.src_eq
  have := ht W.hom hW
  have sq : CommSq (SSet.const w : (Δ[0] : SSet.{u + 1}) ⟶ W.left) (SSet.const t) W.hom X :=
    ⟨by rw [SSet.const_comp, SSet.const_comp, hXt]⟩
  have hlt : sq.lift.app _ t = w := by
    have h := congrArg SSet.yonedaEquiv sq.fac_left
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    exact h
  refine ⟨Over.homMk sq.lift sq.fac_right, t, ht, hlt, fun s => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, s = ComposableArrows.mk₀ j := ⟨_, ComposableArrows.ext₀ rfl⟩
  let aug := InfinityCat.augmentationEdge.map sq.lift
  let e' : SSet.Edge w (sq.lift.app _ (nerveEquiv.symm (AsSmall.up.obj (WithInitial.of ⦋0⦌)))) :=
    SSet.Edge.mk aug.edge (aug.src_eq.trans ((congrArg (sq.lift.app _) ht'.symm).trans hlt))
      aug.tgt_eq
  obtain ⟨d, -⟩ := hW.exists_edge_over_compStruct e e' σ rfl
    ((ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋1⦌)) _).trans hu.symm)
  let m : (AsSmall.up.obj (WithInitial.of ⦋0⦌) : AsSmall.{u + 1} AugmentedSimplexCategory) ⟶
      AsSmall.up.obj (WithInitial.of (AsSmall.down.obj j)) :=
    AsSmall.up.map (WithInitial.incl.map (SimplexCategory.const ⦋0⦌ (AsSmall.down.obj j) 0))
  obtain ⟨g, -⟩ := InfinityCat.exists_compStruct o d
  obtain ⟨g', -⟩ := InfinityCat.exists_compStruct g ((nerve.edgeMk m).map sq.lift)
  obtain ⟨v, hv, -⟩ := exists_sliceEdge_eq g'
  refine ⟨v, hv.trans (congrArg (sq.lift.app (op ⦋0⦌)) ?_)⟩
  exact (nerveEquiv.injective rfl : nerveEquiv.symm _ =
    (cosimplicialInclusion.{u}).app (op ⦋0⦌) (ComposableArrows.mk₀ j))

/-- **Every point of a classifying stack is the apex of a descent cone over which it is
trivial.** -/
theorem exists_descentCone_torsor (hT : InfinityCat.IsEquivalence (toAnimated k))
    (H : Type u) [CommRing H] [HopfAlgebra k H] {W : Over (animatedAlgebras k : SSet.{u + 1})}
    {η : classifyingPoints k H ⟶ W} (hη : IsUniversalMapTo IsDerivedStack η)
    (w : W.left _⦋0⦌) :
    ∃ (c : DescentCone k) (b₀ : c.cone ⟶ W) (t : c.cone.left _⦋0⦌),
      SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ _) ∧ b₀.left.app _ t = w ∧
        ∀ s : c.diagram.left _⦋0⦌, ∃ v : (slice (torsorVertex H η)) _⦋0⦌,
          (sliceEnd (torsorVertex H η)).app _ v = b₀.left.app _ (c.inclusion.left.app _ s) := by
  obtain ⟨y, e, he, ⟨o⟩⟩ := exists_covering_edge_trivialTorsor hT hη w
  obtain ⟨b', f', X, u, r, hf', hX, hu, ⟨σ⟩⟩ := exists_conerve_augmentation hT (e.map W.hom) he
  exact ⟨_, exists_cone_torsor_of_conerve hη.1 e o hf' hX u r hu σ⟩

end DerivedGeometry

end

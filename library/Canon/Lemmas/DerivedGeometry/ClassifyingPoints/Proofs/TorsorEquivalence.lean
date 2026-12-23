import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteCoverings
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.CoveringCone
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictedDescent
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.LocallyTrivial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorStack
import Canon.Lemmas.InfinityCat.FullyFaithfulSection
import Canon.Lemmas.InfinityCat.LocalComparison
import Canon.Lemmas.InfinityCat.PathFibreProduct.SectionFibre
import Canon.Lemmas.InfinityCat.PathFibreProductRestriction
import Canon.Lemmas.InfinityCat.PathReplacementEquivalence
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.SSet.Anodyne
import Canon.Lemmas.SSet.ArrowVertex

/-!
# Torsors are the points of the classifying stack over algebras

Let `Y` be the stack `pt/G`, `η` from the classifying points and `ψ` its extension to locally
trivial torsors.  Replace `ψ`, over the nerve of algebras, by the paths that end in its image: the
projection to the points of `Y` over algebras is a left fibration, fully faithful at the trivial
torsor when the loops of `Y` there are `G`.  On both sides every point comes from the trivial
torsor after an étale covering of algebras and there is descent along these, so the projection is
a trivial fibration and `ψ` is an equivalence over algebras.

## Main definitions

* `DerivedGeometry.torsorsOver`, `DerivedGeometry.restrictionToAlgebras`.
* `DerivedGeometry.torsorsToRestriction`: the comparison map.
* `DerivedGeometry.trivialTorsorReplacement`: the trivial torsors, in the path replacement.

## Main results

* `DerivedGeometry.rlp_fst_torsorsToRestriction`: the trivial fibration.
* `DerivedGeometry.isEquivalenceOver_torsorsToRestriction`: the equivalence.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SSet InfinityCat
open InfinityCat.LeftLocalization SSet.ArrowVertex

noncomputable section

namespace SSet

/-- An edge of a fibre product from edges of the factors over the same edge. -/
theorem exists_pullback_edge {A B C : SSet.{u}} {p : A ⟶ C} {q : B ⟶ C}
    {v w : (pullback p q) _⦋0⦌}
    (a : Edge ((pullback.fst p q).app _ v) ((pullback.fst p q).app _ w))
    (b : Edge ((pullback.snd p q).app _ v) ((pullback.snd p q).app _ w))
    (h : p.app _ a.edge = q.app _ b.edge) : Nonempty (Edge v w) := by
  let E := yonedaEquiv (pullback.lift (yonedaEquiv.symm a.edge) (yonedaEquiv.symm b.edge)
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h]) : Δ[1] ⟶ pullback p q)
  have ha : (pullback.fst p q).app _ E = a.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hb : (pullback.snd p q).app _ E = b.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  refine ⟨Edge.mk E (pullback_vertex_ext ?_ ?_) (pullback_vertex_ext ?_ ?_)⟩
  · rw [δ_naturality_apply, ha, a.src_eq]
  · rw [δ_naturality_apply, hb, b.src_eq]
  · rw [δ_naturality_apply, ha, a.tgt_eq]
  · rw [δ_naturality_apply, hb, b.tgt_eq]

end SSet

namespace DerivedGeometry

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The locally trivial torsors over algebras. -/
abbrev torsorsOver : Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  Over.mk (ClassicalPrestack.torsors k H).pointsProjection

/-- The trivial torsor over each algebra, as a point of the classifying prestack. -/
def trivialPointsFunctor :
    CommAlgCat.{u} k ⥤
      ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) where
  obj R := ⟨R, PUnit.unit⟩
  map f := ⟨f, 1, rfl⟩
  map_id _ := rfl
  map_comp _ _ := ActedFunctor.QuotientPoint.Hom.ext rfl
    (((one_mul _).trans (map_one _)).symm)

/-- The trivial torsor over each algebra. -/
def trivialTorsorsFunctor : CommAlgCat.{u} k ⥤ LocallyTrivialTorsor k H :=
  trivialPointsFunctor k H ⋙ torsorClassifyingFunctor k H

variable {k H}

/-- The points over algebras of a simplicial set over animated algebras. -/
abbrev restrictionToAlgebras (Y : Over (animatedAlgebras k)) :
    Over (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) :=
  Over.mk (pullback.snd Y.hom (animatedAlgebras.ofAlgebraFunctor k))

variable {Y : Over (animatedAlgebras k)}

/-- The map from torsors to the points over algebras. -/
def torsorsToRestriction (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Y) :
    torsorsOver k H ⟶ restrictionToAlgebras Y :=
  Over.homMk (pullback.lift ψ.left (ClassicalPrestack.torsors k H).pointsProjection (Over.w ψ))
    (pullback.lift_snd _ _ _)

variable (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ Y)

/-- The path replacement of `torsorsToRestriction`, over the points over algebras. -/
abbrev replacementToRestriction :
    pathFibreProduct (𝟙 (restrictionToAlgebras Y)) (torsorsToRestriction ψ) ⟶
      restrictionToAlgebras Y :=
  pathFibreProduct.fst (𝟙 (restrictionToAlgebras Y)) (torsorsToRestriction ψ)

/-- The trivial torsors with constant paths at their images. -/
def trivialTorsorReplacement :
    Over.mk (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) ⟶
      pathFibreProduct (𝟙 (restrictionToAlgebras Y)) (torsorsToRestriction ψ) :=
  let s₀ : Over.mk (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) ⟶ torsorsOver k H :=
    Over.homMk (nerveMap (trivialTorsorsFunctor k H)) rfl
  pathFibreProduct.lift (s₀ ≫ torsorsToRestriction ψ) s₀ (Category.comp_id _)

variable [Algebra ℚ k]

/-- **The path replacement of the torsors is trivially fibred over the points of the classifying
stack over algebras**, the loops at the trivial torsor being given to be `G`. -/
theorem rlp_fst_torsorsToRestriction (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))
    {η : classifyingPoints k H ⟶ Y} (hη : IsUniversalMapTo IsDerivedStack η)
    (hψ : AreNaturallyEquivalentOver Y.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hloop : ∀ (R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)
      (v : (pullback (imagesOfPair (replacementToRestriction ψ) (replacementToRestriction ψ))
        (VerticalPath.ends (restrictionToAlgebras Y).hom)) _⦋0⦌),
      (pullback.fst (imagesOfPair (replacementToRestriction ψ) (replacementToRestriction ψ))
          (VerticalPath.ends (restrictionToAlgebras Y).hom) ≫
        pullback.fst (pathFibreProduct (𝟙 _) (torsorsToRestriction ψ)).hom
          (pathFibreProduct (𝟙 _) (torsorsToRestriction ψ)).hom).app _ v =
        (trivialTorsorReplacement ψ).left.app _ R →
      (pullback.fst (imagesOfPair (replacementToRestriction ψ) (replacementToRestriction ψ))
          (VerticalPath.ends (restrictionToAlgebras Y).hom) ≫
        pullback.snd (pathFibreProduct (𝟙 _) (torsorsToRestriction ψ)).hom
          (pathFibreProduct (𝟙 _) (torsorsToRestriction ψ)).hom).app _ v =
        (trivialTorsorReplacement ψ).left.app _ R →
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
        (pullback.snd (pathsToFibreProduct (replacementToRestriction ψ))
          (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _))) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (replacementToRestriction ψ).left := by
  have := animatedAlgebras.quasicategory k
  let r := animatedAlgebras.ofAlgebraFunctor k
  let M := restrictionToAlgebras Y
  let T := torsorsOver k H
  let W := pathFibreProduct (𝟙 M) (torsorsToRestriction ψ)
  let f : W ⟶ M := pathFibreProduct.fst (𝟙 M) (torsorsToRestriction ψ)
  let π : W ⟶ T := pathFibreProduct.snd (𝟙 M) (torsorsToRestriction ψ)
  let s := (trivialTorsorReplacement ψ).left
  let s₀ : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ T.left :=
    nerveMap (trivialTorsorsFunctor k H)
  have hY : IsDerivedStack Y := hη.2.1
  have hM : leftFibrations M.hom :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback Y.hom r) hY.1
  have hTl : leftFibrations T.hom := ClassicalPrestack.leftFibrations_pointsProjection _
  have hW : leftFibrations W.hom := pathFibreProduct.leftFibrations_hom _ _ hM hTl hM
  have hf : leftFibrations f.left := pathFibreProduct.leftFibrations_fst _ _ hTl hM
  have hπ : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp π.left :=
    pathFibreProduct.trivialFibrations_snd_id _ hM
  have hπl : leftFibrations π.left := leftFibrations.of_rlp_monomorphisms hπ
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  have := hM.innerFibration
  have : Quasicategory M.left := quasicategory_of_innerFibration M.hom
  have := hY.1.innerFibration
  have : Quasicategory Y.left := quasicategory_of_innerFibration Y.hom
  have hs : s ≫ W.hom = 𝟙 _ := Over.w (trivialTorsorReplacement ψ)
  have hsπ : s ≫ π.left = s₀ :=
    pullback.lift_fst_assoc _ _ _ _ |>.trans (pullback.lift_snd _ _ _)
  have hsf : s ≫ f.left = s₀ ≫ (torsorsToRestriction ψ).left :=
    pullback.lift_fst_assoc _ _ _ _ |>.trans (pullback.lift_fst _ _ _)
  let P : Set (W.left _⦋0⦌) := {x | ∃ z, Nonempty (Edge (s.app _ z) x)}
  let Q : Set (M.left _⦋0⦌) := {y | ∃ z, Nonempty (Edge ((s ≫ f.left).app _ z) y)}
  have hQ : ∀ x y, Edge x y → x ∈ Q → y ∈ Q := fun _ _ e hx =>
    leftFibrations.reached_of_edge (s ≫ f.left) e hx
  have hP : ∀ x y, Edge x y → x ∈ P → y ∈ P := fun _ _ e hx =>
    leftFibrations.reached_of_edge s e hx
  -- descent
  have hMd := hasClassicalEtaleDescent_restriction hY hconerve
  refine leftFibrations.rlp_monomorphisms_of_locally_mem hW hM f hf P Q hP hQ
    (leftFibrations.rlp_monomorphisms_reached_of_section hW hM f hf s hs hloop)
    (fun x => ?_) fun y => ?_
  · -- a torsor is trivial after a covering
    obtain ⟨U, hU⟩ := nerveEquiv.symm.surjective (π.left.app _ x)
    obtain ⟨a, m, hm₁, hm₂⟩ := U.exists_hom_classifying
    obtain ⟨K, K', g, hg, t, hres, ht, htR, hcone⟩ := exists_coveringCone m.base hm₁ hm₂
    have hres' : Restricts g W := Restricts.pathFibreProduct _ _ (hres M hM hMd)
      (hres T hTl (hasClassicalEtaleDescent_torsors k H)) (hres M hM hMd)
    have hWx : W.hom.app _ x = nerveEquiv.symm U.base := by
      rw [← Over.w π]
      exact (congrArg (T.hom.app _) hU.symm).trans (nerveMap_app_mk₀ _ _)
    refine ⟨K, K', g, hg, t, hres', hres M hM hMd, ht, htR.trans hWx.symm, fun b hb j =>
      hcone W hW b P hP ?_ j⟩
    obtain ⟨y, e, -, he⟩ := hπl.exists_edge_lift x (b := T.left.δ 0 (nerve.edgeMk m).edge)
      ((Edge.mk (nerve.edgeMk m).edge ((nerve.edgeMk m).src_eq.trans hU) rfl))
    refine ⟨e.edge, e.src_eq.trans hb.symm, ?_, ?_⟩
    · rw [← Over.w π]
      exact (congrArg (T.hom.app _) he).trans (ComposableArrows.ext₁ rfl rfl rfl)
    · refine ⟨nerveEquiv.symm a.base, ?_⟩
      have hy : π.left.app _ (W.left.δ 0 e.edge) =
          π.left.app _ (s.app (op ⦋0⦌) (nerveEquiv.symm a.base)) := by
        rw [δ_naturality_apply, he]
        refine Eq.trans ?_
          (congrArg (fun F => F.app (op ⦋0⦌) (nerveEquiv.symm a.base)) hsπ).symm
        exact (nerve.edgeMk m).tgt_eq.trans (nerveMap_app_mk₀ _ _).symm
      exact SSet.KanHomotopy.nonempty_edge_of_rlp π.left hπ ((Edge.id _).ofEq rfl hy.symm)
  · -- a point of the stack is trivial after a covering
    obtain ⟨R, hR⟩ := nerveEquiv.symm.surjective (M.hom.app _ y)
    let y₁ : Y.left _⦋0⦌ := (pullback.fst Y.hom r).app _ y
    have hy₁ : Y.hom.app _ y₁ = discreteVertex R :=
      (pullback_vertex_condition y).trans (congrArg (r.app _) hR.symm)
    obtain ⟨y', e, he, ⟨g₀⟩⟩ := exists_covering_edge_trivialTorsor hT hη y₁
    obtain ⟨S, φ, hφ₁, hφ₂, c, ⟨σ⟩⟩ :=
      exists_discreteEdge_of_etaleCovering ((e.map Y.hom).ofEq hy₁ rfl) he
    obtain ⟨K, K', g, hg, t, hres, ht, htR, hcone⟩ := exists_coveringCone φ hφ₁ hφ₂
    refine ⟨K, K', g, hg, t, Restricts.pathFibreProduct _ _ (hres M hM hMd)
      (hres T hTl (hasClassicalEtaleDescent_torsors k H)) (hres M hM hMd), hres M hM hMd, ht,
      htR.trans hR, fun b hb j => hcone M hM b Q hQ ?_ j⟩
    obtain ⟨zM, eM, hzM, heM⟩ := hM.exists_edge_lift y (b := nerveEquiv.symm S)
      ((nerve.edgeMk φ).ofEq hR rfl)
    refine ⟨eM.edge, eM.src_eq.trans hb.symm, heM, ?_⟩
    rw [eM.tgt_eq]
    refine ⟨nerveEquiv.symm S, ?_⟩
    -- the edges in the stack
    let ε := eM.map (pullback.fst Y.hom r)
    have hε : Y.hom.app _ ε.edge = (discreteEdge φ).edge :=
      (congrArg (fun F => F.app _ eM.edge) (pullback.condition (f := Y.hom) (g := r))).trans
        (congrArg (r.app _) heM)
    obtain ⟨d, -⟩ := hY.1.exists_edge_over_compStruct e ε σ rfl hε
    let z : Y.left _⦋0⦌ := (pullback.fst Y.hom r).app _ zM
    obtain ⟨g₁, -⟩ := InfinityCat.exists_compStruct g₀ d
    let o : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) :=
      ⟨S, PUnit.unit⟩
    let m₀ : (⟨CommAlgCat.of k k, PUnit.unit⟩ :
        ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) ⟶ o :=
      ⟨CommAlgCat.ofHom (Algebra.ofId k S), 1, rfl⟩
    let h₀ : Edge (η.left.app _ (trivialTorsor k H))
        (η.left.app (op ⦋0⦌) (nerveEquiv.symm o)) :=
      ((nerve.edgeMk m₀).ofEq rfl rfl).map η.left
    have hηhom : ∀ p, Y.hom.app (op ⦋0⦌) (η.left.app _ p) =
        (classifyingPoints k H).hom.app _ p := fun p =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) p
    have ho : Y.hom.app _ (η.left.app (op ⦋0⦌) (nerveEquiv.symm o)) = discreteVertex S :=
      (hηhom _).trans (congrArg (r.app _) (nerveMap_app_mk₀ _ _))
    have hz : Y.hom.app _ z = discreteVertex S :=
      (pullback_vertex_condition zM).trans (congrArg (r.app _) hzM)
    let i : Edge (Y.hom.app _ (η.left.app (op ⦋0⦌) (nerveEquiv.symm o))) (Y.hom.app _ z) :=
      (Edge.id (discreteVertex S)).ofEq ho.symm hz.symm
    have hk : IsStronglyInitial (Y.hom.app _ (η.left.app _ (trivialTorsor k H))) := by
      rw [hηhom]
      exact (congrArg (fun v => IsStronglyInitial (r.app _ v)) (ComposableArrows.ext₀ rfl)).mpr
        (isStronglyInitial_ofAlgebraFunctor_ground k)
    obtain ⟨d₀, hd₀⟩ := hY.1.exists_edge_over_compStruct h₀ g₁
      (hk.nonempty_compStruct (h₀.map Y.hom) i (g₁.map Y.hom)).some
      rfl rfl
    -- the image of the trivial torsor
    let x₀ : Y.left _⦋0⦌ :=
      (pullback.fst Y.hom r).app _ ((s ≫ f.left).app _ (nerveEquiv.symm S))
    have hlift : (torsorsToRestriction ψ).left ≫ pullback.fst Y.hom r = ψ.left :=
      pullback.lift_fst _ _ _
    have hx₀ : x₀ =
        (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left.app (op ⦋0⦌)
          (nerveEquiv.symm o) :=
      (congrArg ((pullback.fst Y.hom r).app _)
          (congrArg (fun F => F.app (op ⦋0⦌) (nerveEquiv.symm S)) hsf)).trans
        ((congrArg (fun F => F.app (op ⦋0⦌) (s₀.app (op ⦋0⦌) (nerveEquiv.symm S)))
            hlift).trans
          (congrArg (ψ.left.app _)
            ((nerveMap_app_mk₀ _ _).trans (nerveMap_app_mk₀ _ _).symm)))
    have hc : AreNaturallyEquivalentOver Y.hom (SSet.const x₀ : (Δ[0] : SSet.{u + 1}) ⟶ Y.left)
        (SSet.const (η.left.app (op ⦋0⦌) (nerveEquiv.symm o))) := by
      refine (congrArg₂ (AreNaturallyEquivalentOver Y.hom) ?_ (SSet.const_comp _ _)).mp
        (CatTransfer.areNaturallyEquivalentOver_comp_left
          (SSet.const (nerveEquiv.symm o) : (Δ[0] : SSet.{u + 1}) ⟶ _) hψ)
      rw [hx₀]
      exact SSet.const_comp _ _
    obtain ⟨q₁, hq₁⟩ := leftFibrations.exists_edge_of_equivalent
      (CatTransfer.areNaturallyEquivalentOver_symm hY.1.isCoCartesianFibration hc)
    -- two vertical edges out of the trivial torsor give a vertical edge
    have hq₁' : Y.hom.app _ q₁.edge = (Edge.id (discreteVertex S)).edge := by
      rw [hq₁, ho, Edge.id_edge]
    obtain ⟨a, ha⟩ := hY.1.exists_edge_over_compStruct q₁ d₀
      (Edge.CompStruct.idComp (Edge.id (discreteVertex S))) hq₁' hd₀
    exact SSet.exists_pullback_edge a
      ((Edge.id (nerveEquiv.symm S)).ofEq (by
          have hsm : (s ≫ f.left) ≫ M.hom = 𝟙 _ := by rw [Category.assoc, Over.w f, hs]
          exact (congrArg (fun F => F.app (op ⦋0⦌) (nerveEquiv.symm S)) hsm).symm)
        hzM.symm)
      (ha.trans (by
        rw [Edge.id_edge]
        exact (σ_naturality_apply r 0 (nerveEquiv.symm S)).symm))

/-- **Torsors are the points of the classifying stack over algebras**, the loops at the trivial
torsor being given to be `G`. -/
theorem isEquivalenceOver_torsorsToRestriction (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))
    {η : classifyingPoints k H ⟶ Y} (hη : IsUniversalMapTo IsDerivedStack η)
    (hψ : AreNaturallyEquivalentOver Y.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (hloop : ∀ (R : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌)
      (v : (pullback (imagesOfPair (replacementToRestriction ψ) (replacementToRestriction ψ))
        (VerticalPath.ends (restrictionToAlgebras Y).hom)) _⦋0⦌),
      (pullback.fst (imagesOfPair (replacementToRestriction ψ) (replacementToRestriction ψ))
          (VerticalPath.ends (restrictionToAlgebras Y).hom) ≫
        pullback.fst (pathFibreProduct (𝟙 _) (torsorsToRestriction ψ)).hom
          (pathFibreProduct (𝟙 _) (torsorsToRestriction ψ)).hom).app _ v =
        (trivialTorsorReplacement ψ).left.app _ R →
      (pullback.fst (imagesOfPair (replacementToRestriction ψ) (replacementToRestriction ψ))
          (VerticalPath.ends (restrictionToAlgebras Y).hom) ≫
        pullback.snd (pathFibreProduct (𝟙 _) (torsorsToRestriction ψ)).hom
          (pathFibreProduct (𝟙 _) (torsorsToRestriction ψ)).hom).app _ v =
        (trivialTorsorReplacement ψ).left.app _ R →
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
        (pullback.snd (pathsToFibreProduct (replacementToRestriction ψ))
          (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _))) :
    IsEquivalenceOver (torsorsOver k H).hom (restrictionToAlgebras Y).hom
      (torsorsToRestriction ψ).left :=
  have := animatedAlgebras.quasicategory k
  pathFibreProduct.isEquivalenceOver_of_rlp_monomorphisms_fst_id _
    (ClassicalPrestack.leftFibrations_pointsProjection _)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback Y.hom (animatedAlgebras.ofAlgebraFunctor k)) hη.2.1.1)
    (rlp_fst_torsorsToRestriction ψ hT hconerve hη hψ hloop)

end DerivedGeometry

end

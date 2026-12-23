import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasMembers
import Canon.Lemmas.DerivedGeometry.Postnikov.MemberLocality
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance
import Canon.Lemmas.InfinityCat.TowerLifts

/-!
# Stacks with a locally surjective atlas are local along Postnikov squares and towers

Let `p : E ⟶ W` be a left fibration to a derived stack, with `E` trivial over animated algebras,
every point of `W` étale locally in the image, and `E ×_W E` Postnikov local and lifting backwards
along maps bijective on `H₀`.  Then `W` is local along the squares of the stages of every semifree
algebra and along its Postnikov tower: descend along the conerves that trivialise a point to
diagrams in the image, which are those of `E`.

## Main results

* `DerivedGeometry.isLocalAlong_member_of_atlas`: the criterion at a family of cones.
* `DerivedGeometry.isLocalAlong_squareCone_of_atlas`, `DerivedGeometry.isLocalAlong_tower_of_atlas`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.LeftLocalization CommDGAlgCat
open SSet (leftFibrations Edge locallyIn)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {E W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **The criterion at a family of cones.** -/
theorem isLocalAlong_member_of_atlas (hT : InfinityCat.IsEquivalence (toAnimated k)) {J : Type}
    [SmallCategory J] {S₀ : StrictSemifree k}
    (C : Under S₀ ⥤ (WithInitial J ⥤ CommDGAlgCat.{u} k))
    (η : underInclusion S₀ ⟶ C.flip.obj WithInitial.star)
    (hconn : ∀ l (c : Under S₀), ∀ i < 0, ((C.flip.obj l).obj c).obj.deg i = ⊥)
    (hpush : ∀ l {c c' : Under S₀} (f : c ⟶ c'), IsFlatMap f.right.hom →
      IsPushout (zeroRingMap ((levelUnit η l).app c)) (zeroRingMap f.right.hom)
        (zeroRingMap ((C.flip.obj l).map f)) (zeroRingMap ((levelUnit η l).app c')))
    (hflat : ∀ l {c c' : Under S₀} (f : c ⟶ c'),
      IsFlatMap f.right.hom → IsFlatMap ((C.flip.obj l).map f))
    (c : J)
    (hl : ∀ (S : Under S₀) (l : WithInitial J),
      l = WithInitial.star ∨ l = WithInitial.of c →
        ∃ π : ((C.flip.obj l).obj S).homologyZero →+* S.right.obj.homologyZero,
          π.comp (CommDGAlgCat.homologyZeroMap ((levelUnit η l).app S)) = RingHom.id _ ∧
            IsNilpotent (RingHom.ker π))
    (p : E ⟶ W) (hW : IsDerivedStack W) (hp : leftFibrations p.left)
    (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom)
    (htriv : ∀ x, x ∈ locallyIn (etaleCoverings k) W (Set.range (p.left.app (op ⦋0⦌))))
    (hR : ∀ S, SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S)))
      (Over.mk (pullback.snd p.left p.left ≫ E.hom)))
    (hlift : ∀ S (y : Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶ W),
      (∀ j, y.left.app _ j ∈ Set.range (p.left.app (op ⦋0⦌))) → ∃ e, e ≫ p = y)
    (hc : ∀ S (y : Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶ W),
      y.left.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj c) :
          (nerve (AsSmall.{u + 1} J)) _⦋0⦌) ∈ Set.range (p.left.app (op ⦋0⦌)) →
        ∀ j, y.left.app _ j ∈ Set.range (p.left.app (op ⦋0⦌)))
    (S : Under S₀) :
    SSet.IsLocalAlong (Over.homMk (nerveMap (shapeIncl.{u} J)) rfl :
        Over.mk (nerveMap (shapeIncl.{u} J) ≫ resolvedDiagram (C.obj S)) ⟶
          Over.mk (resolvedDiagram (C.obj S))) W := by
  have := mono_nerveMap_shapeIncl.{u} J
  have hψ : ∀ T : Under S₀, lift (𝟙 _) (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj T) :
      (semifreeIndex S₀) _⦋0⦌)) ≫ coneFamily C = resolvedDiagram (C.obj T) := coneFamily_at C
  have hTr : ∀ x y, Edge x y → x ∈ Set.range (p.left.app (op ⦋0⦌)) →
      y ∈ Set.range (p.left.app (op ⦋0⦌)) := fun x y d hd => hp.range_edge d hd
  have hR' : leftFibrations (pullback.snd p.left p.left ≫ E.hom) :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hp)
      (SSet.leftFibrations.of_rlp_monomorphisms hE)
  refine isLocalAlong_member_of_locally_mem C c hW.1 _ hTr (fun T => ?_) hc
    (fun T l hl' x hx => exists_descentCone_trivialising hT C (fun l => levelUnit η l) hconn hpush
      hflat hW _ hTr T l (hl T l hl') x hx (htriv x)) S
  let i := nerveMap (shapeIncl.{u} J)
  refine (isLocalAlong_homMk_iff_of_eq i (hψ T) _).1 (SSet.isLocalAlong_of_restricts
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ hTr) hW.1)
    (restricts_range_atlas (ψ := coneFamily C) (i := i) hW.1 p hp
      (SSet.leftFibrations.of_rlp_monomorphisms hE)
      (ComposableArrows.mk₀ (AsSmall.up.obj WithInitial.star))
      (leftAnodyne_const_asSmall WithInitial.starInitial) _ hTr (restricts_of_rlp _ hE)
      ((SSet.isLocalAlong_iff_restricts _ hR').1
        ((isLocalAlong_homMk_iff_of_eq i (hψ T) _).2 (hR T)))
      (exists_lift_of_eq i p (hψ T)
        (fun v => ∀ j, v.app (op ⦋0⦌) j ∈ Set.range (p.left.app (op ⦋0⦌))) (hlift T))))

omit [Algebra ℚ k] in
/-- A map that is bijective on `H₀` has a retraction with nilpotent kernel there. -/
theorem exists_nilpotent_retraction_of_bijective {A B : CommDGAlgCat.{u} k} {f : A ⟶ B}
    (hf : Function.Bijective (CommDGAlgCat.homologyZeroMap f)) :
    ∃ π : B.homologyZero →+* A.homologyZero,
      π.comp (CommDGAlgCat.homologyZeroMap f) = RingHom.id _ ∧ IsNilpotent (RingHom.ker π) := by
  let r := RingEquiv.ofBijective _ hf
  refine ⟨r.symm.toRingHom, RingHom.ext fun x => r.symm_apply_apply x, 1, ?_⟩
  rw [pow_one, Ideal.zero_eq_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).1 r.symm.injective

variable (p : E ⟶ W) (hW : IsDerivedStack W) (hp : leftFibrations p.left)
  (hE : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp E.hom)
  (htriv : ∀ x, x ∈ locallyIn (etaleCoverings k) W (Set.range (p.left.app (op ⦋0⦌))))

include hW hp hE htriv

/-- **Locality along the squares of the stages.** -/
theorem isLocalAlong_squareCone_of_atlas (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hback : HasBackLifts p)
    (hR : IsPostnikovLocal (Over.mk (pullback.snd p.left p.left ≫ E.hom)))
    {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥) (hs : IsSemifree A) (n : ℕ) :
    SSet.IsLocalAlong (coneInclusion (postnikovSquareZero hA n).squareCone) W := by
  let S₀ : StrictSemifree k := ⟨A, hs⟩
  refine isLocalAlong_member_of_atlas hT (squareFamily S₀ n) (squareUnit S₀ n)
    (squareFamily_connective S₀ n) (fun l _ _ f _ => isPushout_squareUnit S₀ n l f)
    (fun l _ _ f hf => isFlatMap_squareCones S₀ n l f hf) WalkingCospan.left
    (fun S l _ => exists_nilpotent_retraction_of_bijective (bijective_squareUnit S₀ n l S))
    p hW hp hE htriv (fun S => (hR.tower _ S.right.deg_eq_bot S.right.property).2 n)
    (fun S y hy => ?_) (fun S y hy v => ?_) (Under.mk (𝟙 S₀))
  · let Q := postnikovSquareZero S.right.deg_eq_bot n
    obtain ⟨e, he⟩ := exists_lift_cospanDiagram hback hW.1 hp hE (cospan Q.toBase Q.bottom)
      (fun j => squareFamily_connective S₀ n (WithInitial.of j) S)
      (bijective_homologyZeroMap_bottom S n) (Over.homMk y.left (Over.w y)) hy
    exact ⟨Over.homMk e.left (Over.w e), Over.OverMorphism.ext (congrArg CommaMorphism.left he :)⟩
  · let Q := postnikovSquareZero S.right.deg_eq_bot n
    obtain ⟨⟨j⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
    have hedge : ∀ {i j : WalkingCospan} (g : i ⟶ j),
        W.hom.app _ ((nerve.edgeMk (AsSmall.up.map g)).map y.left).edge =
          (resolutionEdge ((cospan Q.toBase Q.bottom).map g)).edge := fun g =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w y) _) _).trans
        (resolvedDiagram_edge (cospan Q.toBase Q.bottom) g)
    have ho := hp.range_edge
      ((nerve.edgeMk (AsSmall.up.map WalkingCospan.Hom.inl)).map y.left) hy
    match j with
    | WalkingCospan.left => exact hy
    | WalkingCospan.one => exact ho
    | WalkingCospan.right =>
      exact mem_range_of_retraction p hW.1 hp Q.bottom_baseRetraction _
        (hedge WalkingCospan.Hom.inr) ho

/-- **Locality along the Postnikov tower.** -/
theorem isLocalAlong_tower_of_atlas (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hback : HasBackLifts p)
    (hR : IsPostnikovLocal (Over.mk (pullback.snd p.left p.left ≫ E.hom)))
    {A : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥) (hs : IsSemifree A) :
    SSet.IsLocalAlong (coneInclusion (postnikovCone hA)) W := by
  let S₀ : StrictSemifree k := ⟨A, hs⟩
  -- the edge of a diagram on the tower over a step
  have hedge : ∀ (S : Under S₀)
      (y : Over.mk (nerveMap (shapeIncl.{u} ℕᵒᵖ) ≫ resolvedDiagram ((towerFamily S₀).obj S)) ⟶ W)
      (m : ℕ), W.hom.app _ (y.left.app _ (TowerSections.edge m)) =
        (resolutionEdge (postnikovStep S.right.deg_eq_bot m)).edge := fun S y m =>
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w y) _) _).trans
      (resolvedDiagram_edge (Functor.ofOpSequence (postnikovStep S.right.deg_eq_bot))
        (homOfLE (Nat.le_succ m)).op)).trans
      (congrArg (fun g => (resolutionEdge g).edge) (Functor.ofOpSequence_map_homOfLE_succ _ m))
  have hc₀ : ∀ (S : Under S₀)
      (y : Over.mk (nerveMap (shapeIncl.{u} ℕᵒᵖ) ≫ resolvedDiagram ((towerFamily S₀).obj S)) ⟶ W),
      y.left.app (op ⦋0⦌) (TowerSections.vertex 0) ∈
          Set.range (p.left.app (op ⦋0⦌)) →
        ∀ m, y.left.app _ (TowerSections.vertex m) ∈ Set.range (p.left.app (op ⦋0⦌)) :=
    fun S y hy m => by
      induction m with
      | zero => exact hy
      | succ m ih =>
        exact mem_range_postnikovStep hback hW.1 hp hE S m
          (isLocalAlong_squareCone_of_atlas p hW hp hE htriv hT hback hR S.right.deg_eq_bot
            S.right.property m)
          ((nerve.edgeMk (AsSmall.up.map (homOfLE (Nat.le_succ m)).op)).map y.left)
          (hedge S y m) ih
  refine isLocalAlong_member_of_atlas hT (towerFamily S₀) (towerUnit S₀)
    (towerFamily_connective S₀) (fun l _ _ f _ => isPushout_towerUnit S₀ l f)
    (fun l _ _ f hf => isFlatMap_towerCones S₀ l f hf) (op 0)
    (fun S l _ => exists_nilpotent_retraction_of_bijective (bijective_towerUnit S₀ l S))
    p hW hp hE htriv (fun S => (hR.tower _ S.right.deg_eq_bot S.right.property).1)
    (fun S y hy => ?_) (fun S y hy v => ?_) (Under.mk (𝟙 S₀))
  · obtain ⟨e, he⟩ := TowerSections.exists_lift hp y.left (hy _) fun m e he =>
      hback.exists_edge_to hW.1 hp hE
        (fun i hi => postnikov_connective S.right.deg_eq_bot (m + 1) i hi)
        (fun i hi => postnikov_connective S.right.deg_eq_bot m i hi)
        (bijective_homologyZeroMap_postnikovStep S.right.deg_eq_bot m) _ (hedge S y m)
        (by rw [← SSet.δ_naturality_apply]; exact hy _) e
        ((he.trans (congrArg (y.left.app _) (TowerSections.δ₀_edge m).symm)).trans
          (SSet.δ_naturality_apply y.left 0 _))
    exact ⟨Over.homMk e (by rw [← Over.w p, ← Category.assoc, he]; exact Over.w y),
      Over.OverMorphism.ext he⟩
  · obtain ⟨⟨⟨m⟩⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
    exact hc₀ S y hy m

end DerivedGeometry

end

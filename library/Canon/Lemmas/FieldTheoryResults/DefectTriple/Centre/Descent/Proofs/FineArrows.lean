/-
Fine arrows out of a vertex of the little cubes.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ArrowClass
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.BoxCover
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ContractEdge

/-!
# Fine arrows out of a vertex of the little cubes

An arrow of little cubes is fine when its map of pointed sets is injective off the base point.
The contraction of the maps with given anchors onto the morphism of boxes separating the anchors
runs along fine arrows.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.IsFineArrow`
* `FieldTheoryResults.DefectTriple.contractionPath_mem_arrowClass`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite CoherentNerve
open CategoryTheory.SimplicialNerve.HornFilling (pt mkChain)
open SSet.coneSlice InfinityCat
open SSet.overVertex (fullSlice)
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d : ℕ}

/-- An arrow of little cubes between vertices of a class is fine when the map of pointed sets of
the morphism it is the edge of is injective off the base point. -/
def IsFineArrow {Q : (SimplicialNerve (CubeFam d)) _⦋0⦌ → Prop}
    (b : ((ihom (Δ[1] : SSet.{0})).obj
      ((SimplicialNerve (CubeFam d)).fullSubcomplex_o Q : SSet.{0})) _⦋0⦌) : Prop :=
  ∀ (W U : (SimplicialNerve (CubeFam d)) _⦋0⦌) (f : point W ⟶ point U),
    SSet.sectionVertexMap b ≫ ((SimplicialNerve (CubeFam d)).fullSubcomplex_o Q).ι = edgeOf f →
      IsFineHom f

/-- A map whose anchors are separated has an injective map of pointed sets. -/
theorem isFineHom_of_separates {k m : ℕ} {P : Fin k → RectEmb d}
    {p : Fin m → PUnit.{1} ⊕ (Fin d → ℝ)}
    {R : BoxRefinement P} (hR : R.Separates p) (x : Fin m → openCube d)
    {f : CubeFam.Hom d m R.card} (hf : (boxAnchors x R.disjoint f).1 = p) : IsFineHom f := by
  intro i i' u hi hi'
  have key : ∀ i, f.index i = some u → ∃ y, p i = Sum.inr y ∧ y ∈ (R.box u).image := fun i hi => by
    change (f.1 i).index = some u at hi
    rcases hs : f.1 i with q | ⟨u', c⟩
    · rw [hs] at hi
      exact absurd hi (by simp [CubeFam.Slot.index])
    · rw [hs] at hi
      obtain rfl : u' = u := Option.some.inj hi
      refine ⟨(R.box u').toFun (c.toFun (x i).1), ?_, ⟨_, c.toFun_mem (x i).2, rfl⟩⟩
      rw [← hf]
      show slotAnchor R.box x i (f.1 i) = _
      rw [hs]
      rfl
  obtain ⟨z, hz, hzu⟩ := key i hi
  obtain ⟨z', hz', hzu'⟩ := key i' hi'
  exact hR.2 i i' z z' u hz hz' hzu hzu'

/-- Fineness along equal ends. -/
theorem isFineHom_of_heq {A W U B : CubeFam d} (eA : A = W) (eB : U = B) {L : SimplexCategoryᵒᵖ}
    {f : A ⟶ U} {u : (SimplicialCategory.sHom W B).obj L} (h : constSimplex f L ≍ u)
    (hu : ∀ f' : W ⟶ B, constSimplex f' L = u → IsFineHom f') : IsFineHom f := by
  subst eA eB
  exact hu f (eq_of_heq h)

/-- The origin in each cube. -/
abbrev cubeCentres (z : (SimplicialNerve (CubeFam d)) _⦋0⦌) : Fin (cubeCount z) → openCube d :=
  fun _ => ⟨0, zero_mem_openCube d⟩

theorem apply_eq_of_comp_eq_const {A B B' X : SSet.{0}} (F : A ⟶ B) (G : B ⟶ B') (E : B' ⟶ X)
    {x : X _⦋0⦌} (h : F ≫ G ≫ E = SSet.const x) (z : A _⦋0⦌) :
    E.app _ (G.app _ (F.app _ z)) = X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x := by
  rw [← Category.assoc] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) z

/-- The paths of a collapse start over the vertex of the sources. -/
theorem apply_path_zero {L X : SSet.{0}} {D : L ⊗ Δ[1] ⟶ L} {v : L _⦋0⦌}
    (hD : SSet.IsCollapse D v) (H : L.Subcomplex) (π : L ⟶ X) {x : X _⦋0⦌}
    (hH : H.ι ≫ π = SSet.const x) (z : (H : SSet.{0}) _⦋0⦌) :
    (Canon.evalVertex (SSet.intervalVertex 0) X).app _
        (((ihom _).map π).app _ ((SSet.IsCollapse.path H D).app (op ⦋0⦌) z)) =
      X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x := by
  have e : SSet.IsCollapse.path H D ≫ (ihom _).map π ≫ Canon.evalVertex (SSet.intervalVertex 0) X =
      SSet.const x :=
    (congrArg (SSet.IsCollapse.path H D ≫ ·)
      (Canon.ihom_map_evalVertex π (SSet.intervalVertex 0))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ π) (hD.path_evalVertex_zero H)).trans hH))
  exact apply_eq_of_comp_eq_const _ _ _ e z

variable {y : (SimplicialNerve (CubeFam d)) _⦋0⦌} {P : Fin (cubeCount y) → RectEmb d}
  (hP : AreDisjointBoxes P) {Q : (SimplicialNerve (CubeFam d)) _⦋0⦌ → Prop}
  (a : (Δ[0] : SSet.{0}) ⟶ ((SimplicialNerve (CubeFam d)).fullSubcomplex_o Q : SSet.{0}))
  (p : Anchors (Fin (cubeCount (underVertex a))) (boxUnion P))

/-- The part of the fibre with given anchors. -/
abbrev anchorPart : (fullSlice y Q : SSet.{0}).Subcomplex :=
  pointPart (anchorsMap (cubeCentres (underVertex a)) hP)
    (singVertex (A := TopCat.of (Anchors (Fin (cubeCount (underVertex a))) (boxUnion P))) p)

variable (hQ : ∀ t z, point z = (sepArrows p t).obj → Q z) (t : (nerve (SepBoxes p)) _⦋0⦌)

/-- The contraction onto separating boxes runs along fine arrows. -/
theorem contractionPath_mem_arrowClass
    (z : ((anchorPart hP a p).preimage (landingFamily (sepArrows p) Q t).ι : SSet.{0}) _⦋0⦌) :
    ((ihom _).map ((landingFamily (sepArrows p) Q t).ι ≫
      toPart (fullSlice y Q) le_rfl)).app (op ⦋0⦌)
        ((SSet.IsCollapse.path ((anchorPart hP a p).preimage (landingFamily (sepArrows p) Q t).ι)
          (contractAt (isGrowing_sepArrows hP) hQ t)).app (op ⦋0⦌) z) ∈
      (SSet.arrowClass (SSet.yonedaEquiv a) IsFineArrow).obj (op ⦋0⦌) := by
  let L := landingFamily (sepArrows p) Q t
  let H := (anchorPart hP a p).preimage L.ι
  let D := contractAt (isGrowing_sepArrows hP) hQ t
  refine ⟨?_, fun i => ?_⟩
  · refine apply_path_zero (isCollapse_contractAt (isGrowing_sepArrows hP) hQ t) H
      (L.ι ≫ toPart (fullSlice y Q) le_rfl) ?_ z
    let j : (H : SSet.{0}) ⟶ (anchorPart hP a p : SSet.{0}) := SSet.Subcomplex.lift (H.ι ≫ L.ι) (by
      rintro m - ⟨σ, rfl⟩
      exact σ.2)
    show (j ≫ (anchorPart hP a p).ι) ≫ toPart (fullSlice y Q) le_rfl = _
    rw [Category.assoc, pointPart_ι_toPart, SSet.comp_const]
  rw [Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ i) (𝟙 _), op_id,
    Functor.map_id_apply]
  intro W U f hE
  -- the edge of the contraction
  let σ := z.1.1.1
  let G : Fin 2 → Arrow (point (C := CubeFam d) y) :=
    arrowsAt (sepArrows p) ((nerve (SepBoxes p)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op t)
  have hG : IsArrowChain (m := op ⦋1⦌) G := (isGrowing_sepArrows hP).isArrowChain _
  let σ₁ : (L : SSet.{0}) _⦋1⦌ :=
    (L : SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z.1
  have hF : FactorsChain (m := op ⦋1⦌) G
      ((SSet.overVertex y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op σ) runningTime :=
    factorsChain_of_mem ((SSet.mappingSimplex.fibre (landingFamily (sepArrows p) Q) t).app _ σ₁) _
  have hedge : (edgeOf f).app _ runningTime = (SSet.overVertex.forget y).app _
      (chainContract G ((SSet.overVertex y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op σ) runningTime
        hG hF) := by
    rw [← hE, SSet.sectionVertexMap_map, SSet.IsCollapse.path, SSet.sectionVertexMap_curry]
    refine congrArg ((SSet.overVertex.forget y).app (op ⦋1⦌)) ?_
    exact contractAt_app_val (isGrowing_sepArrows hP) hQ t σ₁ runningTime
  -- the map at the vertex
  obtain ⟨⟨c, hc⟩, hcσ⟩ := z.2
  have hσ : σ = ofCube c := (congrArg Subtype.val hcσ).symm
  have eW : σ.1.obj (pt (0 : Fin 2)) = point (underVertex a) := by
    rw [hσ]
    exact ofCube_obj c (0 : Fin 1)
  let q : SimplicialNerve.HornFilling.Chain.{0} (0 : Fin 2) (1 : Fin 2) (op ⦋0⦌) :=
    mkChain (fun _ =>
      { I := {v | v.down = 0 ∨ v.down = 1}
        left := Or.inl rfl
        right := Or.inr rfl
        left_le := fun v _ => ULift.down_le.1 (Fin.zero_le _)
        le_right := fun v _ => ULift.down_le.1 (Fin.le_last _) }) fun _ _ _ _ h => h
  obtain ⟨hU, u, hu, q', hu'⟩ := exists_value_chainContract_edge σ G hG hF eW q
  rw [← hedge] at hU hu
  have eW' : point W = point (underVertex a) := by
    refine Eq.trans ?_ eW
    refine (congrArg (fun E : (SimplicialNerve (CubeFam d)).obj (op ⦋1⦌) => E.obj (pt (0 : Fin 2)))
      hedge).trans ?_
    show (chainCorner G _ runningTime (0 : Fin 2).castSucc).obj = _
    rw [chainCorner_fixed (by decide)]
    rfl
  refine isFineHom_of_heq eW' hU hu fun f' hf' => ?_
  have hGt : G 1 = sepArrows p t := arrowsAt_const t _ 1
  revert u f'
  rw [hGt]
  intro u _ hu' f' hf'
  subst hf'
  let R := boxesAt t
  refine isFineHom_of_separates (x := cubeCentres (underVertex a)) (t.obj 0).2 ?_
  -- the anchors of the map at the vertex
  have hval : (c.app (op ⦋0⦌) (chainOf q')).down =
      sComp (constSimplex f' (op ⦋0⦌)) (constSimplex R.arrow.hom (op ⦋0⦌)) := by
    refine eq_of_heq ((HEq.trans hu' ?_).symm)
    rw [hσ]
    exact value_ofCube_heq (a := (0 : Fin 1)) c q'
  have hanch := (mem_preimage_singVertex
    (TopCat.ofHom (boxAnchors (cubeCentres (underVertex a)) hP))
    p (c.app (op ⦋0⦌) (chainOf q')).down).1 (hc _ _) default
  rw [hval] at hanch
  change boxAnchors _ hP _ = p at hanch
  have e := (R.toSSetObjEquiv_sComp_toHom (constSimplex f' (op ⦋0⦌)) default).trans
    (congrArg (CubeFam.Hom.comp · R.toHom) (CubeFam.toSSetObjEquiv_constSimplex f' _ default))
  refine ((R.boxAnchors_comp_toHom hP (cubeCentres (underVertex a)) f').symm.trans ?_)
  refine Eq.trans ?_ (congrArg Subtype.val hanch)
  exact (congrArg (fun g => (boxAnchors (cubeCentres (underVertex a)) hP g).1) e).symm

end FieldTheoryResults.DefectTriple

import Canon.HigherCat.PointedMorita
import Canon.HigherCat.PointedMorita.Witnesses.Labelled.Composite
import Canon.Lemmas.HigherCat.AlgUpleIso
import Canon.Lemmas.HigherCat.AlgUpleTruthValues
import Canon.Lemmas.HigherCat.LabelledAmbient
import Canon.Lemmas.HigherCat.LabelledPowerEdges
import Canon.Lemmas.HigherCat.LabelledRows

/-!
# The algebras of the labelled rows

For every number of multiplications the composite algebras of the row at `0` of the labelled
cells are the pushforwards of families of natural numbers, and the algebras of the row `[l]`
with composite underlying algebras are the pushforwards of families with labels along `[l]`:
they form the nerve of the category of these families.

## Main results

* `HigherCat.mem_compositeAlg_labelled_iff`
* `HigherCat.rowAlg_labelledRows`: the algebras of a row are the range of
  `InfinityCat.LabFam.shapeAlg`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace LabFam

variable {A : Type} [AddCommMonoid A] (n : ℕ) (k : HigherCat.SegalGamma)
  (I : Fin n → SimplexCategory)

/-- Every edge of a pushforward is coCartesian. -/
theorem isCoCartesianEdge_shapePairing (z : (nerve (Fibre A (shapeCard n k I))) _⦋0⦌)
    (e : (nerve (ShapeIndex n k I)) _⦋1⦌) :
    IsCoCartesianEdge (proj A) ((lift (nerveMap (CategoryTheory.Prod.fst _ _))
      (lift (nerveMap (CategoryTheory.Prod.snd _ _))
        (SSet.const z)) ≫ shapePairing A n k I).app _ e) := by
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective z
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : (lift (nerveMap (CategoryTheory.Prod.fst _ _))
      (lift (nerveMap (CategoryTheory.Prod.snd _ _))
        (SSet.const (ComposableArrows.mk₀ x))) ≫ shapePairing A n k I).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ ((liftFunctor (shapeBase n k I) (shapePoint n k I)).map
        (CategoryTheory.Prod.mkHom f (𝟙 x))) := by
    refine (congrArg ((nerveMap (shapeFunctor n k I)).app (op ⦋1⦌)) ?_).trans
      (nerveMap_app_mk₁ _ (CategoryTheory.Prod.mkHom f.1 (CategoryTheory.Prod.mkHom f.2 (𝟙 x))))
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hp := isPushHom_liftFunctor (A := A) (shapeBase n k I) (shapePoint n k I) f x
  exact h.symm ▸ isCoCartesianEdge_mk₁ _ hp.1 hp.2

variable [Subsingleton A] in
/-- Without labels the algebra of pushforwards is the one among the ordered elements. -/
theorem orderedShapeAlg_comp_orderedToPower (x : Fin (shapeCard n k I) → ℕ) :
    orderedShapeAlg k x ≫ orderedToPower A n k =
      (homVertexEquiv _ _).symm ((shapeAlg A n k I).app _ (ComposableArrows.mk₀ ⟨x⟩)) := by
  rw [← cancel_mono (deltaPower (proj A) n k).ι]
  refine Eq.trans ?_ (homVertexEquiv_symm_shapeAlg_ι (A := A)
    (ComposableArrows.mk₀ ⟨x⟩ : (nerve (Fibre A (shapeCard n k I))) _⦋0⦌)).symm
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, orderedToPower_ι_fst, Category.assoc, shapeAmbient,
      lift_fst, ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.curry ?_
    have hF : (𝟭 (Under (FinPtd.ofGamma.{0}.obj k))).prod (orderedShapeFunctor k x) ⋙
        orderedPairFunctor A n k =
        CategoryTheory.Prod.sectL _ (⟨x⟩ : Fibre A (shapeCard n k I)) ⋙
          prod.associator _ _ _ ⋙ shapeFunctor n k I :=
      thin_functor_ext rfl fun a => congrArg (LabFam.mk (A := A) _) (by
        refine (SumFam.push_bind _ _ _).symm.trans ?_
        refine congrArg (fun α => SumFam.push α x) ?_
        change FinPtd.smash.map
            (CategoryTheory.Prod.mkHom (𝟙 _) ((DeltaN.cut.{0} n).map a.2.unop.hom.op)) ≫
          FinPtd.smash.map (CategoryTheory.Prod.mkHom a.1.hom (𝟙 _)) =
          FinPtd.smash.map
            (CategoryTheory.Prod.mkHom a.1.hom ((DeltaN.cut.{0} n).map a.2.unop.hom.op))
        refine (FinPtd.smash.map_comp _ _).symm.trans (congrArg FinPtd.smash.map ?_)
        exact Prod.ext (Category.id_comp _) (Category.comp_id _))
    refine Eq.trans ?_ ((congrArg (fun F => nerveProd _ _ ≫ nerveMap F) hF).trans ?_)
    · ext Δ σ
      rfl
    · ext Δ σ
      rfl
  · rw [Category.assoc, Category.assoc, orderedToPower, Subcomplex.lift_ι_assoc, lift_snd,
      Category.assoc, shapeAmbient, lift_snd, lift_fst_assoc, Category.id_comp]
    exact (nerveMap_comp' _ _).symm

variable {n k I} in
/-- A map to the maps into the power that lies over the base and sends every vertex to a
pushforward factors through the pushforwards. -/
theorem exists_comp_shapeAlg (hA : ∀ a b : A, a + b = 0 → a = 0) {Z : SSet.{0}}
    (g : Z ⟶ (ihom (NDelta.over.{0} I)).obj (deltaPower (proj A) n k : SSet.{0}))
    (hπ : g ≫ (ihom (NDelta.over.{0} I)).map (deltaPower.proj (proj A) n k) =
      SSet.const (homVertexEquiv _ _ (NDelta.overProj I)))
    (hv : ∀ z : Z _⦋0⦌, ∃ x, g.app _ z = (shapeAlg A n k I).app _ x) :
    ∃ g₀, g₀ ≫ shapeAlg A n k I = g := by
  let D := (deltaPower (proj A) n k : SSet.{0})
  let G := MonoidalClosed.uncurry g
  have hG : G ≫ deltaPower.proj (proj A) n k = fst _ _ ≫ NDelta.overProj I :=
    HigherCat.uncurry_comp_of_comp_eq_const _ _ _ hπ
  let f := MonoidalClosed.uncurry (G ≫ (deltaPower (proj A) n k).ι ≫ fst _ _)
  have hf : f ≫ proj A = gammaUnder.{0}.obj (op k) ◁ (fst _ _ ≫ NDelta.overProj I) ≫
      gammaBase.{0} n k := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
      deltaPower_ι_fst_comp, ← Category.assoc (deltaPower (proj A) n k).ι, ← deltaPower.proj,
      ← Category.assoc G, hG, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  let r : nerve (ShapeIndex n k I) ⊗ Z ⟶
      gammaUnder.{0}.obj (op k) ⊗ (NDelta.over.{0} I ⊗ Z) :=
    lift (fst _ _ ≫ nerveMap (CategoryTheory.Prod.fst _ _))
      (nerveMap (CategoryTheory.Prod.snd _ _) ▷ Z)
  let i₀ : (nerve (ShapeIndex n k I)) _⦋0⦌ := nerveEquiv.symm (shapeInit n k I)
  let e := lift (SSet.const i₀) (𝟙 Z) ≫ r ≫ f
  have he : e ≫ proj A = SSet.const (NFin.pt (shapeCard n k I)) := by
    rw [Category.assoc, Category.assoc, hf]
    refine nerve_hom_ext_of_edges fun w => ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (shapeBase n k I).map_id (shapeInit n k I)
  have hle : Subcomplex.range e ≤ fibre (proj A) (NFin.pt (shapeCard n k I)) :=
    range_le_fibre (proj A) _ _ he
  let g₀ := Subcomplex.lift e hle ≫ (fibreIso (shapeCard n k I)).inv
  have hg₀ : g₀ ≫ nerveMap (fibreIncl (A := A) (shapeCard n k I)) = e := by
    rw [show nerveMap (fibreIncl (A := A) (shapeCard n k I)) =
      (fibreIso (shapeCard n k I)).hom ≫ (fibre (proj A) (NFin.pt (shapeCard n k I))).ι from rfl,
      Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.lift_ι]
  refine ⟨g₀, ?_⟩
  have key : gammaUnder.{0}.obj (op k) ◁ (NDelta.over.{0} I ◁ g₀) ≫ shapePairing A n k I = f := by
    have hr : r ≫ gammaUnder.{0}.obj (op k) ◁ (NDelta.over.{0} I ◁ g₀) ≫ shapePairing A n k I =
        r ≫ f := by
      refine tensor_hom_ext_of_isCoCartesianEdge hA (shapeInitHom n k I)
        (fun u => shapeInitHom_comp n k I u) ?_ (fun z a => ?_) (fun z a => ?_) ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, hf, shapePairing_comp,
          MonoidalCategory.whiskerLeft_comp_assoc]
        rfl
      · have h : lift (𝟙 (nerve (ShapeIndex n k I))) (SSet.const z) ≫ r ≫
            gammaUnder.{0}.obj (op k) ◁ (NDelta.over.{0} I ◁ g₀) ≫ shapePairing A n k I =
            lift (nerveMap (CategoryTheory.Prod.fst _ _))
              (lift (nerveMap (CategoryTheory.Prod.snd _ _)) (SSet.const (g₀.app _ z))) ≫
              shapePairing A n k I := by
          rw [← const_comp]
          ext Δ σ
          rfl
        exact h.symm ▸ isCoCartesianEdge_shapePairing n k I _ _
      · obtain ⟨x, hw⟩ := hv z
        have h₁ : lift (𝟙 (NDelta.over.{0} I)) (SSet.const z) ≫ G ≫ (deltaPower (proj A) n k).ι =
            lift (𝟙 _) (SSet.const x) ≫ shapeAmbient A n k I := by
          rw [← homVertexEquiv_symm_shapeAlg_ι, ← hw,
            homVertexEquiv_symm_app_eq_lift_comp_uncurry, Category.assoc]
        have h₂ := congrArg (fun φ => lift (nerveMap (CategoryTheory.Prod.fst _ _))
          (nerveMap (CategoryTheory.Prod.snd _ _)) ≫ MonoidalClosed.uncurry (φ ≫ fst _ _)) h₁
        simp only [shapeAmbient] at h₂
        have h : lift (𝟙 (nerve (ShapeIndex n k I))) (SSet.const z) ≫ r ≫ f =
            lift (nerveMap (CategoryTheory.Prod.fst _ _))
              (lift (nerveMap (CategoryTheory.Prod.snd _ _))
                (SSet.const x)) ≫ shapePairing A n k I := by
          refine Eq.trans ?_ (h₂.trans ?_)
          · simp only [f, MonoidalClosed.uncurry_natural_left]
            ext Δ σ
            rfl
          · ext Δ σ
            rfl
        rw [h]
        exact isCoCartesianEdge_shapePairing n k I x _
      · refine Eq.trans ?_ hg₀
        rw [← shapePairing_init]
        ext Δ σ
        rfl
    let s : gammaUnder.{0}.obj (op k) ⊗ (NDelta.over.{0} I ⊗ Z) ⟶
        nerve (ShapeIndex n k I) ⊗ Z :=
      lift (gammaUnder.{0}.obj (op k) ◁ fst _ _ ≫ nerveProd _ _) (snd _ _ ≫ snd _ _)
    have hs : s ≫ r = 𝟙 _ := by
      ext Δ σ
      all_goals rfl
    rw [← Category.id_comp (gammaUnder.{0}.obj (op k) ◁ (NDelta.over.{0} I ◁ g₀) ≫ _), ← hs,
      Category.assoc, hr, ← Category.assoc, hs, Category.id_comp]
  have hmono := mono_shapeAlg
  rw [← cancel_mono ((ihom (NDelta.over.{0} I)).map (deltaPower (proj A) n k).ι),
    Category.assoc, shapeAlg_ι, ← MonoidalClosed.curry_natural_left,
    MonoidalClosed.curry_eq_iff, MonoidalClosed.uncurry_natural_right]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, shapeAmbient, lift_fst, Category.assoc,
      ← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_eq_iff]
    exact key
  · rw [Category.assoc, shapeAmbient, lift_snd, whiskerLeft_fst_assoc, Category.assoc]
    exact hG.symm

end LabFam

end InfinityCat

namespace HigherCat

open InfinityCat LabFam

/-- The algebra of pushforwards at a family, as a vertex. -/
noncomputable abbrev shapeVertex (A : Type) [AddCommMonoid A] (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (x : Fin (shapeCard n k I) → ℕ) :
    ((ihom (NDelta.over.{0} I)).obj (deltaPower (LabFam.proj A) n k : SSet.{0})) _⦋0⦌ :=
  (shapeAlg A n k I).app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨x⟩ : Fibre A (shapeCard n k I)))

/-- Every vertex of the algebras of pushforwards is the pushforwards of a family of numbers. -/
theorem exists_eq_shapeVertex {A : Type} [AddCommMonoid A] {n : ℕ} {k : SegalGamma}
    {I : Fin n → SimplexCategory} (w : (nerve (Fibre A (shapeCard n k I))) _⦋0⦌) :
    ∃ x, (shapeAlg A n k I).app _ w = shapeVertex A n k I x := by
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective w
  exact ⟨x.mem, rfl⟩

variable {n : ℕ} {k : SegalGamma} {I : Fin n → SimplexCategory}

/-- Without labels the composite algebras are the pushforwards of families of numbers. -/
theorem mem_compositeAlg_labelled_iff {A : Type} [AddCommMonoid A] [Subsingleton A]
    (M : ((ihom (NDelta.over.{0} I)).obj (deltaPower (LabFam.proj A) n k : SSet.{0})) _⦋0⦌) :
    M ∈ (compositeAlg (deltaPower.proj (LabFam.proj A) n k) I).obj (op ⦋0⦌) ↔
      ∃ x, M = shapeVertex A n k I x := by
  let e := orderedPowerIso A n k
  have h : e.hom ≫ deltaPower.proj (LabFam.proj A) n k = shapeOrderProj n k :=
    orderedToPower_proj n k
  have hv : ∀ x, ((ihom (NDelta.over.{0} I)).map e.hom).app _
      (homVertexEquiv _ _ (orderedShapeAlg k x)) = shapeVertex A n k I x := fun x =>
    (homVertexEquiv_comp _ _).symm.trans ((congrArg (homVertexEquiv _ _)
      (orderedShapeAlg_comp_orderedToPower n k I x)).trans (Equiv.apply_symm_apply _ _))
  constructor
  · intro hM
    have hM' := map_mem_compositeAlg e.symm
      (show e.inv ≫ shapeOrderProj n k = deltaPower.proj (LabFam.proj A) n k by
        rw [← h, e.inv_hom_id_assoc]) I M hM
    obtain ⟨N, hN⟩ := (homVertexEquiv _ _).surjective
      (((ihom (NDelta.over.{0} I)).map e.inv).app _ M)
    obtain ⟨x, rfl⟩ := exists_eq_orderedShapeAlg N
      ((homVertexEquiv_mem_compositeAlg_iff _ I N).1 (hN.symm ▸ hM'))
    refine ⟨x, Eq.trans ?_ (hv x)⟩
    rw [hN]
    exact ((congrArg (fun φ => φ.app (op ⦋0⦌) M) (((ihom (NDelta.over.{0} I)).map_comp e.inv
      e.hom).symm.trans ((congrArg _ e.inv_hom_id).trans ((ihom _).map_id _)))).trans rfl).symm
  · rintro ⟨x, rfl⟩
    rw [← hv]
    exact map_mem_compositeAlg e h I _
      ((homVertexEquiv_mem_compositeAlg_iff _ I _).2 (isComposite_orderedShapeAlg k x))

variable (n k I)

/-- The labels of the row `[l]`. -/
abbrev rowLabels (l : Fin 1 → SimplexCategory) : Type := Differences (l 0)

/-- The images of the algebras of pushforwards of the row at `0` are those of the row `[l]`. -/
theorem map_shapeVertex_zero (l : Fin 1 → SimplexCategory) (x : Fin (shapeCard n k I) → ℕ) :
    ((ihom (NDelta.over.{0} I)).map ((deltaPower (labelledRows.app (op (zeroIndex 1))) n k).ι ≫
        (ihom (gammaUnder.{0}.obj (op k))).map (labelledRowsFunctor.map (toZero l).op) ▷
          NDelta.{0} n)).app (op ⦋0⦌) (shapeVertex (rowLabels (zeroIndex 1)) n k I x) =
      ((ihom (NDelta.over.{0} I)).map (deltaPower (labelledRows.app (op l)) n k).ι).app (op ⦋0⦌)
        (shapeVertex (rowLabels l) n k I x) := by
  have h : shapeAlg (rowLabels (zeroIndex 1)) n k I ≫
      (ihom (NDelta.over.{0} I)).map ((deltaPower (labelledRows.app (op (zeroIndex 1))) n k).ι ≫
        (ihom (gammaUnder.{0}.obj (op k))).map (labelledRowsFunctor.map (toZero l).op) ▷
          NDelta.{0} n) =
      nerveMap (mapFibre (Differences.restrict ((toZero l) 0)) (shapeCard n k I)) ≫
        shapeAlg (rowLabels l) n k I ≫
          (ihom (NDelta.over.{0} I)).map (deltaPower (labelledRows.app (op l)) n k).ι := by
    refine (congrArg (shapeAlg (rowLabels (zeroIndex 1)) n k I ≫ ·)
      ((ihom (NDelta.over.{0} I)).map_comp _ _)).trans ?_
    exact ((reassoc_of% (shapeAlg_ι (A := rowLabels (zeroIndex 1)) n k I)) _).trans
      ((curry_shapeAmbient_mapLab _).symm.trans (congrArg (nerveMap _ ≫ ·)
        (shapeAlg_ι (A := rowLabels l) n k I).symm))
  exact (congrArg (fun φ : nerve (Fibre (rowLabels (zeroIndex 1)) (shapeCard n k I)) ⟶ _ =>
      φ.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨x⟩)) h).trans
    (congrArg (fun v => ((ihom (NDelta.over.{0} I)).map
        (deltaPower (labelledRows.app (op l)) n k).ι).app (op ⦋0⦌)
      ((shapeAlg (rowLabels l) n k I).app (op ⦋0⦌) v)) (nerveMap_app_mk₀ _ _))

/-- The algebras of pushforwards lie over the base. -/
theorem shapeAlg_comp_proj (A : Type) [AddCommMonoid A] :
    shapeAlg A n k I ≫ (ihom (NDelta.over.{0} I)).map (deltaPower.proj (LabFam.proj A) n k) =
      SSet.const (homVertexEquiv _ _ (NDelta.overProj I)) := by
  refine (congrArg (shapeAlg A n k I ≫ ·) ((ihom (NDelta.over.{0} I)).map_comp _ _)).trans ?_
  exact ((reassoc_of% (shapeAlg_ι (A := A) n k I)) _).trans
    ((MonoidalClosed.curry_natural_right _ _).symm.trans
      ((congrArg MonoidalClosed.curry (lift_snd _ _)).trans (const_homVertexEquiv _).symm))

/-- If no label but `0` has a negative, the algebras of pushforwards are algebras: all their
edges are coCartesian, being pushforwards at the identity of `⟨k⟩`. -/
theorem isDeltaAlg_shapeVertex {A : Type} [AddCommMonoid A]
    (hA : ∀ a b : A, a + b = 0 → a = 0) (x : Fin (shapeCard n k I) → ℕ) :
    IsDeltaAlg (NDelta.overProj I) (deltaPower.proj (LabFam.proj A) n k)
      ((homVertexEquiv _ _).symm (shapeVertex A n k I x)) := by
  refine ⟨?_, fun e _ _ => isCoCartesianEdge_deltaPower_proj hA _ ?_⟩
  · exact (homVertexEquiv_symm_ihom_map _ _).symm.trans ((congrArg (homVertexEquiv _ _).symm
      (congrArg (fun φ : nerve (Fibre A (shapeCard n k I)) ⟶ _ =>
        φ.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨x⟩)) (shapeAlg_comp_proj n k I A))).trans
      ((congrArg (homVertexEquiv _ _).symm (const_app_vertex _ _)).trans
        (Equiv.symm_apply_apply _ _)))
  · obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    let u := PropFam.underInit.{0} k
    let w : (u, a) ⟶ (u, b) := CategoryTheory.Prod.mkHom (𝟙 u) f
    refine Eq.mp (congrArg (IsCoCartesianEdge _) ?_)
      (isCoCartesianEdge_shapePairing (A := A) n k I (ComposableArrows.mk₀ ⟨x⟩)
        (ComposableArrows.mk₁ w))
    have h := congrArg (fun φ => (lift (SSet.const (PropFam.underInitVertex.{0} k)) (𝟙 _) ≫
        MonoidalClosed.uncurry (φ ≫ fst _ _)).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (homVertexEquiv_symm_shapeAlg_ι (A := A) (n := n) (k := k) (I := I)
        (ComposableArrows.mk₀ ⟨x⟩))
    simp only [shapeAmbient, Category.assoc, lift_fst, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry] at h
    refine Eq.trans ?_ h.symm
    refine congrArg ((shapePairing A n k I).app (op ⦋1⦌)) ?_
    refine Prod.ext ((nerveMap_app_mk₁ _ w).trans ?_) (Prod.ext (nerveMap_app_mk₁ _ w) rfl)
    exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- The algebras of the row `[l]` whose vertices come from composite algebras of the row at `0`
are the pushforwards of the families with labels along `[l]`. -/
theorem rowAlg_labelledRows (l : Fin 1 → SimplexCategory) :
    rowAlg labelledRows n k I l =
      Subcomplex.range (shapeAlg (rowLabels l) n k I) := by
  let D : SSet.{0} := deltaPower (labelledRows.app (op l)) n k
  apply le_antisymm
  · intro Δ y hy
    induction Δ using Opposite.rec with | _ Δ => ?_
    let g : stdSimplex.{0}.obj Δ ⟶ (ihom (NDelta.over.{0} I)).obj D := SSet.yonedaEquiv.symm y
    have hg : Subcomplex.range g ≤ rowAlg labelledRows n k I l := by
      rintro Δ' _ ⟨a, rfl⟩
      exact (rowAlg labelledRows n k I l).map _ hy
    have hπ : g ≫ (ihom (NDelta.over.{0} I)).map
        (deltaPower.proj (labelledRows.app (op l)) n k) =
        SSet.const (homVertexEquiv _ _ (NDelta.overProj I)) := by
      have hle := hg.trans (inf_le_left.trans inf_le_left)
      rw [← Subcomplex.lift_ι g hle, Category.assoc, fibre_ι_comp, comp_const]
    obtain ⟨g₀, hg₀⟩ := exists_comp_shapeAlg
      Differences.eq_zero_of_add_eq_zero g hπ (fun z => by
        obtain ⟨w, hw, hwz⟩ := ((vertex_mem_fullSubcomplex_iff _).1 (hg _ ⟨z, rfl⟩).2 :)
        obtain ⟨x, rfl⟩ := (mem_compositeAlg_labelled_iff (A := rowLabels (zeroIndex 1)) w).1 hw
        refine ⟨ComposableArrows.mk₀ ⟨x⟩, (mono_iff_injective _).1
          ((NatTrans.mono_iff_mono_app _).1
            ((ihom (NDelta.over.{0} I)).map_mono (deltaPower (labelledRows.app (op l)) n k).ι) _)
          (hwz.symm.trans
            (map_shapeVertex_zero n k I l x))⟩)
    refine ⟨SSet.yonedaEquiv g₀, ?_⟩
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hg₀).trans (SSet.yonedaEquiv.apply_symm_apply y))
  · rintro Δ _ ⟨w, rfl⟩
    have hvert : ∀ v : ⦋0⦌ ⟶ Δ.unop, ∃ x,
        ((ihom (NDelta.over.{0} I)).obj D).map v.op ((shapeAlg (rowLabels l) n k I).app Δ w) =
          shapeVertex (rowLabels l) n k I x := fun v => by
      obtain ⟨x, hx⟩ := exists_eq_shapeVertex
        ((nerve (Fibre (rowLabels l) (shapeCard n k I))).map v.op w)
      exact ⟨x, (NatTrans.naturality_apply _ _ _).symm.trans hx⟩
    refine ⟨⟨?_, fun v => ?_⟩, fun v => ?_⟩
    · exact range_le_fibre _ _ _ (shapeAlg_comp_proj n k I (rowLabels l)) Δ ⟨w, rfl⟩
    · obtain ⟨x, hx⟩ := hvert v
      change IsDeltaAlg _ _ ((homVertexEquiv _ _).symm _)
      exact hx ▸ isDeltaAlg_shapeVertex n k I Differences.eq_zero_of_add_eq_zero x
    · obtain ⟨x, hx⟩ := hvert v
      exact hx ▸ ⟨shapeVertex (rowLabels (zeroIndex 1)) n k I x,
        (mem_compositeAlg_labelled_iff _).2 ⟨x, rfl⟩, map_shapeVertex_zero n k I l x⟩

end HigherCat

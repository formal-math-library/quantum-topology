import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.UniversalArrows

/-!
# Universal arrows are determined by their targets

For an adjunction between complete Segal spaces the target is a trivial fibration on the universal
arrows: every object is the target of the counit, and two universal arrows with one target differ
by an invertible arrow of their sources, which completeness contracts.

## Main results

* `HigherFusion.SegalAdjunction.rlp_universalTarget`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

namespace HigherFusion

/-- Simplices of maps into a product are equal when their two components are. -/
theorem ihom_prod_ext {K A B : SSet.{0}} {n : ℕ} {σ σ' : ((ihom K).obj (A ⊗ B)) _⦋n⦌}
    (h : ((ihom K).map (fst A B)).app _ σ = ((ihom K).map (fst A B)).app _ σ')
    (h' : ((ihom K).map (snd A B)).app _ σ = ((ihom K).map (snd A B)).app _ σ') : σ = σ' := by
  refine SSet.yonedaEquiv.symm.injective (uncurry_injective
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_))
  · rw [← uncurry_natural_right, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_comp, h]
  · rw [← uncurry_natural_right, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_comp, h']

/-- Maps into chosen components are homotopic when they are as maps into the whole. -/
theorem IsHomotopic.of_componentsSubcomplex {K X : SSet.{0}} [SSet.KanComplex X]
    {S : Set (SSet.π₀ X)} {v w : K ⟶ (componentsSubcomplex X S : SSet.{0})}
    (h : IsHomotopic (v ≫ (componentsSubcomplex X S).ι) (w ≫ (componentsSubcomplex X S).ι)) :
    IsHomotopic v w := by
  obtain ⟨H, hH₀, hH₁⟩ := h.exists_homotopy
  refine .of_homotopy (componentsLift S H fun x ↦ ?_)
    ((cancel_mono (componentsSubcomplex X S).ι).1 (by rw [Category.assoc, componentsLift_ι, hH₀]))
    ((cancel_mono (componentsSubcomplex X S).ι).1 (by rw [Category.assoc, componentsLift_ι, hH₁]))
  rw [π₀_mk_homotopy H x, hH₀]
  exact π₀_mk_mem_of_componentsSubcomplex S _

/-- The ends of a family of edges. -/
theorem vertexMap_ihomVertex (X : SimplicialSpace.{0}) {K : SSet.{0}} (e : K ⟶ X _⦋1⦌) :
    (vertexMap (X ⋙ ihom K) ⦋1⦌ 0).app _ (ihomVertex e) = ihomVertex (e ≫ X.face₁ 1) ∧
      (vertexMap (X ⋙ ihom K) ⦋1⦌ 1).app _ (ihomVertex e) = ihomVertex (e ≫ X.face₁ 0) := by
  rw [(face₁_eq_vertex X).1, (face₁_eq_vertex X).2]
  exact ⟨ihom_map_ihomVertex _ _, ihom_map_ihomVertex _ _⟩

/-- A family of edges whose members are invertible in the cotensor is invertible at every
point. -/
theorem isInvertibleEdge_app_of_ihomVertex {X : SimplicialSpace.{0}} {K : SSet.{0}}
    {f : K ⟶ X _⦋1⦌} (hf : IsInvertibleEdge (X ⋙ ihom K) (ihomVertex f)) (k : K _⦋0⦌) :
    X.IsInvertibleEdge (f.app _ k) := by
  let ev : X ⋙ ihom K ⟶ X :=
    { app := fun a ↦ evalVertex k (X.obj a)
      naturality := fun a b θ ↦ ihom_map_evalVertex (X.map θ) k }
  exact evalVertex_ihomVertex f k ▸ hf.map ev

open HomotopyCategory in
/-- Families of edges with one morphism are joined by a homotopy with constant ends. -/
theorem exists_homotopy_of_homOf_eq {X : SimplicialSpace.{0}} (hS : X.IsSegalSpace)
    (hF : X.IsDiscretelyFibrant) {K : SSet.{0}} {a b : K ⟶ X _⦋0⦌} {e e' : K ⟶ X _⦋1⦌}
    {x z : ((X ⋙ ihom K) _⦋0⦌) _⦋0⦌} (hx : x = ihomVertex a) (hz : z = ihomVertex b)
    {u₀ u₁ u₀' u₁'}
    (h : homOf (IsSegalSpace.cotensor hS hF K) (ihomVertex e) (x := x) (y := z) u₀ u₁ =
      homOf (IsSegalSpace.cotensor hS hF K) (ihomVertex e') (x := x) (y := z) u₀' u₁') :
    ∃ H : K ⊗ Δ[1] ⟶ X _⦋1⦌, SSet.ι₀ ≫ H = e ∧ SSet.ι₁ ≫ H = e' ∧
      H ≫ X.face₁ 1 = fst _ _ ≫ a ∧ H ≫ X.face₁ 0 = fst _ _ ≫ b := by
  subst hx hz
  obtain ⟨r, hr₀, hr₁⟩ := exists_path_of_homOf_eq (IsSegalSpace.cotensor hS hF K)
      (IsDiscretelyFibrant.cotensor hF K) h
  let c : K ⟶ X _⦋0⦌ ⊗ X _⦋0⦌ := lift b a
  have key : ∀ (g : X _⦋0⦌ ⊗ X _⦋0⦌ ⟶ X _⦋0⦌) (f : X _⦋1⦌ ⟶ X _⦋0⦌),
      edgeEnds X ≫ g = f →
      ((ihom K).map f).app _ r.edge = (SSet.Edge.id (ihomVertex (c ≫ g))).edge →
      ((ihom K).map g).app _ (((ihom K).map (edgeEnds X)).app _ r.edge) =
        ((ihom K).map g).app _ (SSet.Edge.id (ihomVertex c)).edge := by
    intro g f hgf hf
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, hgf, hf]
    refine Eq.trans ?_ (SSet.σ_naturality_apply ((ihom K).map g) 0 (ihomVertex c)).symm
    rw [ihom_map_ihomVertex]
    rfl
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_homotopy_of_edge (p := edgeEnds X) (c := c) r
    (ihom_prod_ext
      (key (fst _ _) (X.face₁ 0) (CartesianMonoidalCategory.lift_fst _ _) (by
        rw [CartesianMonoidalCategory.lift_fst, (face₁_eq_vertex X).1]
        exact hr₁))
      (key (snd _ _) (X.face₁ 1) (CartesianMonoidalCategory.lift_snd _ _) (by
        rw [CartesianMonoidalCategory.lift_snd, (face₁_eq_vertex X).2]
        exact hr₀)))
  refine ⟨H, hH₀, hH₁, ?_, ?_⟩
  · have := hH =≫ snd _ _
    simp only [Category.assoc, edgeEnds, c, CartesianMonoidalCategory.lift_snd] at this
    exact this
  · have := hH =≫ fst _ _
    simp only [Category.assoc, edgeEnds, c, CartesianMonoidalCategory.lift_fst] at this
    exact this

namespace SegalAdjunction

variable {C₀ C₁ : SimplicialSpace.{0}} (A : SegalAdjunction C₀ C₁)
  (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace)
  (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)

include h₀ hF₁

/-- The target of the arrows out of the image is a fibration. -/
theorem fibration_arrowTarget : Fibration A.arrowTarget := by
  have : SSet.KanComplex (C₀ _⦋0⦌) := h₀.isKan _
  have := hF₁.fibration_edgeEnds
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro P Q i hi
  refine ⟨fun {a b} w ↦ ?_⟩
  have := ((SSet.modelCategoryQuillen.fibration_iff (terminal.from (C₀ _⦋0⦌))).1 inferInstance) i hi
  have sy : CommSq (a ≫ pullback.fst _ _) i (terminal.from (C₀ _⦋0⦌)) (terminal.from Q) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  have := ((SSet.modelCategoryQuillen.fibration_iff (edgeEnds C₁)).1 inferInstance) i hi
  have se : CommSq (a ≫ pullback.snd _ _) i (edgeEnds C₁)
      (lift b (sy.lift ≫ A.left.app (op ⦋0⦌))) := by
    refine ⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · simp only [Category.assoc, edgeEnds, CartesianMonoidalCategory.lift_fst]
      exact w.w
    · simp only [Category.assoc, edgeEnds, CartesianMonoidalCategory.lift_snd,
        sy.fac_left_assoc]
      exact congrArg (a ≫ ·) pullback.condition.symm
  have hs : sy.lift ≫ A.left.app (op ⦋0⦌) = se.lift ≫ C₁.face₁ 1 := by
    have := se.fac_right =≫ snd _ _
    simp only [Category.assoc, edgeEnds, CartesianMonoidalCategory.lift_snd] at this
    exact this.symm
  refine CommSq.HasLift.mk' ⟨pullback.lift sy.lift se.lift hs, pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst, sy.fac_left]
  · rw [Category.assoc, pullback.lift_snd, se.fac_left]
  · have := se.fac_right =≫ fst _ _
    simp only [Category.assoc, edgeEnds, CartesianMonoidalCategory.lift_fst] at this
    rw [pullback.lift_snd_assoc]
    exact this

include h₁ in
/-- The arrows form a Kan complex. -/
theorem kanComplex_arrows : SSet.KanComplex A.arrows := by
  have := A.fibration_arrowTarget h₀ hF₁
  have : SSet.KanComplex (C₁ _⦋0⦌) := h₁.isKan _
  exact isFibrant_of_fibration A.arrowTarget

omit h₀ in
/-- Arrows out of one source with one morphism are homotopic over their target. -/
theorem exists_homotopy_arrows_of_homOf_eq (hS : C₁.IsSegalSpace) {K : SSet.{0}}
    {y : K ⟶ C₀ _⦋0⦌} {z : K ⟶ C₁ _⦋0⦌} {e e' : K ⟶ C₁ _⦋1⦌}
    (he : y ≫ A.left.app (op ⦋0⦌) = e ≫ C₁.face₁ 1)
    (he' : y ≫ A.left.app (op ⦋0⦌) = e' ≫ C₁.face₁ 1)
    {u₀ u₁ u₀' u₁'}
    (h : HomotopyCategory.homOf (IsSegalSpace.cotensor hS hF₁ K) (ihomVertex e)
        (x := ((Functor.whiskerRight A.left (ihom K)).app (op ⦋0⦌)).app _ (ihomVertex y))
        (y := ihomVertex z) u₀ u₁ =
      HomotopyCategory.homOf (IsSegalSpace.cotensor hS hF₁ K) (ihomVertex e')
        (x := ((Functor.whiskerRight A.left (ihom K)).app (op ⦋0⦌)).app _ (ihomVertex y))
        (y := ihomVertex z) u₀' u₁') :
    ∃ H : K ⊗ Δ[1] ⟶ A.arrows, SSet.ι₀ ≫ H = pullback.lift y e he ∧
      SSet.ι₁ ≫ H = pullback.lift y e' he' ∧ H ≫ A.arrowTarget = fst _ _ ≫ z := by
  obtain ⟨H, hH₀, hH₁, hsrc, htgt⟩ := exists_homotopy_of_homOf_eq hS hF₁
    (a := y ≫ A.left.app (op ⦋0⦌)) (b := z) (ihom_map_ihomVertex _ _) rfl h
  have hs : (fst K Δ[1] ≫ y) ≫ A.left.app (op ⦋0⦌) = H ≫ C₁.face₁ 1 :=
    (Category.assoc _ _ _).trans hsrc.symm
  refine ⟨pullback.lift (fst _ _ ≫ y) H hs, ?_, ?_,
      (pullback.lift_snd_assoc _ _ _ _).trans htgt⟩ <;>
    refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc]
    simp
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hH₀]
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, ← Category.assoc]
    simp
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hH₁]

omit h₀ in
/-- The long sides of triangles with the same short sides are homotopic over a source. -/
theorem isHomotopic_arrows_of_triangles (hS : C₁.IsSegalSpace) {K : SSet.{0}}
    {y : K ⟶ C₀ _⦋0⦌} {τ τ' : K ⟶ C₁ _⦋2⦌} (h₂ : τ ≫ C₁.face₂ 2 = τ' ≫ C₁.face₂ 2)
    (h₀' : τ ≫ C₁.face₂ 0 = τ' ≫ C₁.face₂ 0)
    (hy : y ≫ A.left.app (op ⦋0⦌) = (τ ≫ C₁.face₂ 1) ≫ C₁.face₁ 1)
    (hy' : y ≫ A.left.app (op ⦋0⦌) = (τ' ≫ C₁.face₂ 1) ≫ C₁.face₁ 1) :
    IsHomotopic (pullback.lift y (τ ≫ C₁.face₂ 1) hy : K ⟶ A.arrows)
      (pullback.lift y (τ' ≫ C₁.face₂ 1) hy') := by
  let p := pullback.lift (C₁.face₂ 2) (C₁.face₂ 0) δ_two_δ_zero
  let g : K ⟶ pullback (C₁.face₁ 0) (C₁.face₁ 1) := τ ≫ p
  have hp : (MorphismProperty.monomorphisms SSet.{0}).rlp (pullback.snd p g) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{0}).rlp)
      (IsPullback.of_hasPullback p g) (hF₁.isStrictSegal hS).triangle
  have e' : τ' ≫ p = 𝟙 K ≫ g := by
    rw [Category.id_comp]
    refine pullback.hom_ext ?_ ?_
    · simp only [g, p, Category.assoc, pullback.lift_fst, h₂]
    · simp only [g, p, Category.assoc, pullback.lift_snd, h₀']
  have hcond : (pullback.snd p g ≫ y) ≫ A.left.app (op ⦋0⦌) =
      (pullback.fst p g ≫ C₁.face₂ 1) ≫ C₁.face₁ 1 := by
    rw [Category.assoc, hy, Category.assoc, Category.assoc, ← δ_two_δ_one]
    have := pullback.condition (f := p) (g := g) =≫ pullback.fst _ _ ≫ C₁.face₁ 1
    simpa only [g, p, Category.assoc, pullback.lift_fst_assoc] using this.symm
  let m : pullback p g ⟶ A.arrows := pullback.lift _ _ hcond
  have h := (isHomotopic_of_rlp hp
    (u := pullback.lift τ (𝟙 K) (Category.id_comp g).symm) (v := pullback.lift τ' (𝟙 K) e')
    (by rw [pullback.lift_snd, pullback.lift_snd])).postcomp m
  refine ((IsHomotopic.of_eq ?_).trans h).trans (.of_eq ?_) <;> refine pullback.hom_ext ?_ ?_ <;>
    simp only [m, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc, Category.id_comp]

include h₁ hF₀

/-- Universal arrows with one target are homotopic. -/
theorem isHomotopic_of_universalTarget_eq {K : SSet.{0}}
    {v v' : K ⟶ (A.universalArrows : SSet.{0})}
    (h : v ≫ A.universalTarget = v' ≫ A.universalTarget) : IsHomotopic v' v := by
  have := A.kanComplex_arrows h₀ h₁ hF₁
  have := h₀.isKan (op ⦋1⦌)
  refine IsHomotopic.of_componentsSubcomplex ?_
  let H₀ := IsSegalSpace.cotensor h₀.toIsSegalSpace hF₀ K
  let H₁ := IsSegalSpace.cotensor h₁.toIsSegalSpace hF₁ K
  let S := A.cotensor h₀ h₁ K
  let y := v ≫ A.universalArrows.ι ≫ pullback.fst _ _
  let y' := v' ≫ A.universalArrows.ι ≫ pullback.fst _ _
  let e := v ≫ A.universalArrows.ι ≫ pullback.snd _ _
  let e' := v' ≫ A.universalArrows.ι ≫ pullback.snd _ _
  let z := v ≫ A.universalTarget
  have hye : y ≫ A.left.app (op ⦋0⦌) = e ≫ C₁.face₁ 1 := by
    simp only [y, e, Category.assoc, pullback.condition]
  have hye' : y' ≫ A.left.app (op ⦋0⦌) = e' ≫ C₁.face₁ 1 := by
    simp only [y', e', Category.assoc, pullback.condition]
  have he₀ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 0).app _ (ihomVertex e) =
      ((Functor.whiskerRight A.left (ihom K)).app (op ⦋0⦌)).app _ (ihomVertex y) :=
    (vertexMap_ihomVertex C₁ e).1.trans ((congrArg ihomVertex hye.symm).trans
      (ihom_map_ihomVertex _ _).symm)
  have he₀' : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 0).app _ (ihomVertex e') =
      ((Functor.whiskerRight A.left (ihom K)).app (op ⦋0⦌)).app _ (ihomVertex y') :=
    (vertexMap_ihomVertex C₁ e').1.trans ((congrArg ihomVertex hye'.symm).trans
      (ihom_map_ihomVertex _ _).symm)
  have he₁ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 1).app _ (ihomVertex e) = ihomVertex z :=
    (vertexMap_ihomVertex C₁ e).2.trans (congrArg ihomVertex (by
      simp only [e, z, universalTarget, arrowTarget, Category.assoc]))
  have he₁' : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 1).app _ (ihomVertex e') = ihomVertex z :=
    (vertexMap_ihomVertex C₁ e').2.trans (congrArg ihomVertex (by
      simp only [z, h]
      simp only [e', universalTarget, arrowTarget, Category.assoc]))
  let α := HomotopyCategory.homOf H₁ (ihomVertex e) he₀ he₁
  let α' := HomotopyCategory.homOf H₁ (ihomVertex e') he₀' he₁'
  have hα : IsIso (S.unitHom H₀ H₁ ⟨ihomVertex y⟩ ≫ (S.rightFunctor H₀ H₁).map α) :=
    A.isIso_transpose_of_universalArrows h₀ h₁ hF₀ hF₁ v y z e rfl rfl
      (he₀.trans (ihom_map_ihomVertex _ _)) he₁
  have hα' : IsIso (S.unitHom H₀ H₁ ⟨ihomVertex y'⟩ ≫ (S.rightFunctor H₀ H₁).map α') :=
    A.isIso_transpose_of_universalArrows h₀ h₁ hF₀ hF₁ v' y' z e' rfl rfl
      (he₀'.trans (ihom_map_ihomVertex _ _)) he₁'
  obtain ⟨b, hb⟩ := (S.bijective_comp_of_isIso H₀ H₁ (IsDiscretelyFibrant.cotensor hF₀ K)
      (IsDiscretelyFibrant.cotensor hF₁ K)
    (x := ⟨ihomVertex y'⟩) (y := ⟨ihomVertex y⟩) α).2 α'
  obtain ⟨b', hb'⟩ := (S.bijective_comp_of_isIso H₀ H₁ (IsDiscretelyFibrant.cotensor hF₀ K)
      (IsDiscretelyFibrant.cotensor hF₁ K)
    (x := ⟨ihomVertex y⟩) (y := ⟨ihomVertex y'⟩) α').2 α
  dsimp only at hb hb'
  have hiso : IsIso b := by
    refine ⟨⟨b', (S.bijective_comp_of_isIso H₀ H₁ (IsDiscretelyFibrant.cotensor hF₀ K)
        (IsDiscretelyFibrant.cotensor hF₁ K)
      (x := ⟨ihomVertex y'⟩) (y := ⟨ihomVertex y'⟩) α').1 ?_,
      (S.bijective_comp_of_isIso H₀ H₁ (IsDiscretelyFibrant.cotensor hF₀ K)
          (IsDiscretelyFibrant.cotensor hF₁ K)
      (x := ⟨ihomVertex y⟩) (y := ⟨ihomVertex y⟩) α).1 ?_⟩⟩
    · exact (congrArg (· ≫ α') ((S.leftFunctor H₀ H₁).map_comp b b')).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hb').trans (hb.trans
          ((Category.id_comp _).symm.trans
            (congrArg (· ≫ α') ((S.leftFunctor H₀ H₁).map_id _).symm)))))
    · exact (congrArg (· ≫ α) ((S.leftFunctor H₀ H₁).map_comp b' b)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hb).trans (hb'.trans
          ((Category.id_comp _).symm.trans
            (congrArg (· ≫ α) ((S.leftFunctor H₀ H₁).map_id _).symm)))))
  obtain ⟨w, hw₀, hw₁, rfl⟩ := HomotopyCategory.exists_homOf H₀ (IsDiscretelyFibrant.cotensor hF₀
      K) b
  obtain ⟨β, rfl⟩ := ihomVertex_surjective w
  have hβ₁ : β ≫ C₀.face₁ 1 = y' :=
    ihomVertex_injective ((vertexMap_ihomVertex C₀ β).1.symm.trans hw₀)
  have hβ₀ : β ≫ C₀.face₁ 0 = y :=
    ihomVertex_injective ((vertexMap_ihomVertex C₀ β).2.symm.trans hw₁)
  have hinv := isInvertibleEdge_app_of_ihomVertex
    ((HomotopyCategory.isInvertibleEdge_iff_isIso_homOf H₀ _ _ _).2 hiso)
  have hT : (β ≫ A.left.app (op ⦋1⦌)) ≫ C₁.face₁ 0 = e ≫ C₁.face₁ 1 := by
    rw [Category.assoc, ← face₁_naturality, reassoc_of% hβ₀, hye]
  obtain ⟨τ, hτ⟩ := exists_comp_eq_of_rlp (hF₁.isStrictSegal h₁.toIsSegalSpace).triangle
    (pullback.lift _ _ hT)
  have hτ₂ : τ ≫ C₁.face₂ 2 = β ≫ A.left.app (op ⦋1⦌) := by
    simpa only [Category.assoc, pullback.lift_fst] using hτ =≫ pullback.fst _ _
  have hτ₀ : τ ≫ C₁.face₂ 0 = e := by
    simpa only [Category.assoc, pullback.lift_snd] using hτ =≫ pullback.snd _ _
  let R := pullback (A.left.app (op ⦋1⦌)) (C₁.face₂ 2)
  have : Fibration (C₁.face₂ 2) := hF₁.fibration_map (SimplexCategory.δ (2 : Fin 3))
  let Φ : R ⟶ A.arrows := pullback.lift (pullback.fst _ _ ≫ C₀.face₁ 1)
    (pullback.snd _ _ ≫ C₁.face₂ 1) (by
      rw [Category.assoc, face₁_naturality, pullback.condition_assoc, δ_two_δ_one, Category.assoc])
  let Ψ : R ⟶ A.arrows := pullback.lift (pullback.fst _ _ ≫ C₀.face₁ 0)
    (pullback.snd _ _ ≫ C₁.face₂ 0) (by
      rw [Category.assoc, face₁_naturality, pullback.condition_assoc, δ_two_δ_zero,
        Category.assoc])
  let p : K ⟶ R := pullback.lift β τ hτ₂.symm
  have hdeg : IsHomotopic β (y ≫ C₀.degeneracy ⦋1⦌) := by
    have := (h₀.isHomotopic_invertibleEdges 1).precomp
      (componentsLift C₀.invertibleClasses β fun k ↦ ⟨_, rfl, hinv k⟩)
    refine (IsHomotopic.of_eq ?_).trans (this.trans (.of_eq ?_))
    · exact (componentsLift_ι _ _ _).symm
    · refine (componentsLift_ι_assoc _ _ _ _).trans ?_
      rw [← Category.assoc β, ← (face₁_eq_vertex C₀).1, hβ₀]
  have : Fibration (pullback.fst (A.left.app (op ⦋1⦌)) (C₁.face₂ 2)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.pullback_fst _ _
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
  obtain ⟨p', hp', hpp'⟩ := IsHomotopic.exists_lift (pullback.fst _ _) p
    (w := y ≫ C₀.degeneracy ⦋1⦌)
    ((IsHomotopic.of_eq (pullback.lift_fst _ _ _)).trans hdeg)
  let τ' : K ⟶ C₁ _⦋2⦌ := p' ≫ pullback.snd _ _
  have hd : ∀ i : Fin 2, C₀.degeneracy ⦋1⦌ ≫ C₀.face₁ i = 𝟙 _ := fun i ↦ by
    rw [show C₀.face₁ i = C₀.map (SimplexCategory.δ i).op from rfl, degeneracy, ← C₀.map_comp,
      ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id, C₀.map_id]
  have hsrc : y ≫ A.left.app (op ⦋0⦌) = (τ' ≫ C₁.face₂ 1) ≫ C₁.face₁ 1 := by
    simp only [τ', Category.assoc, ← δ_two_δ_one]
    rw [← pullback.condition_assoc, reassoc_of% hp', ← face₁_naturality, reassoc_of% (hd 1)]
  let τ'' : K ⟶ C₁ _⦋2⦌ := (τ' ≫ C₁.face₂ 0) ≫ C₁.deg₁ 0
  have d₁ : C₁.deg₁ 0 ≫ C₁.face₂ 1 = 𝟙 _ := C₁.δ_comp_σ_succ (i := (0 : Fin 2))
  have d₀ : C₁.deg₁ 0 ≫ C₁.face₂ 0 = 𝟙 _ := C₁.δ_comp_σ_self (i := (0 : Fin 2))
  have d₂ : C₁.deg₁ 0 ≫ C₁.face₂ 2 = C₁.face₁ 1 ≫ C₁.deg₀ :=
    C₁.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
  have h2 : τ' ≫ C₁.face₂ 2 = τ'' ≫ C₁.face₂ 2 := by
    have e₀ : (τ' ≫ C₁.face₂ 0) ≫ C₁.face₁ 1 = y ≫ A.left.app (op ⦋0⦌) := by
      simp only [τ', Category.assoc, ← δ_two_δ_zero]
      rw [← pullback.condition_assoc, reassoc_of% hp', ← face₁_naturality, reassoc_of% (hd 0)]
    simp only [τ'', Category.assoc]
    rw [d₂, reassoc_of% e₀]
    simp only [τ', Category.assoc]
    rw [← pullback.condition, reassoc_of% hp']
    refine congrArg (y ≫ ·) ((A.left.naturality _).trans (congrArg (_ ≫ ·) ?_))
    exact congrArg (fun θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ C₁.map θ.op) (Subsingleton.elim _ _)
  have hΦΨ : IsHomotopic (p' ≫ Φ) (p' ≫ Ψ) := by
    have := A.isHomotopic_arrows_of_triangles hF₁ h₁.toIsSegalSpace (τ := τ') (τ' := τ'') h2
      (by simp only [τ'', Category.assoc, d₀, Category.comp_id]) hsrc (by
        simp only [τ'', Category.assoc, reassoc_of% d₁, ← δ_two_δ_zero]
        simp only [τ', Category.assoc]
        rw [← pullback.condition_assoc, reassoc_of% hp', ← face₁_naturality, reassoc_of% (hd 0)])
    refine ((IsHomotopic.of_eq ?_).trans this).trans (.of_eq ?_) <;> refine pullback.hom_ext ?_ ?_
    · simp only [Φ, Category.assoc, pullback.lift_fst, reassoc_of% hp', hd, Category.comp_id]
    · simp only [Φ, τ', Category.assoc, pullback.lift_snd]
    · simp only [Ψ, Category.assoc, pullback.lift_fst, reassoc_of% hp', hd, Category.comp_id]
    · simp only [Ψ, τ', τ'', Category.assoc, pullback.lift_snd, d₁, Category.comp_id]
  have hsrc' : y' ≫ A.left.app (op ⦋0⦌) = (τ ≫ C₁.face₂ 1) ≫ C₁.face₁ 1 := by
    rw [Category.assoc τ, ← δ_two_δ_one, reassoc_of% hτ₂, ← face₁_naturality, reassoc_of% hβ₁]
  have hhom : IsHomotopic (pullback.lift y' (τ ≫ C₁.face₂ 1) hsrc' : K ⟶ A.arrows)
      (pullback.lift y' e' hye') := by
    suffices h' : ∃ u₀ u₁, HomotopyCategory.homOf H₁ (ihomVertex (τ ≫ C₁.face₂ 1))
        (x := ((Functor.whiskerRight A.left (ihom K)).app (op ⦋0⦌)).app _ (ihomVertex y'))
        (y := ihomVertex z) u₀ u₁ = α' by
      obtain ⟨_, _, h'⟩ := h'
      obtain ⟨H, hH₀, hH₁, -⟩ :=
        A.exists_homotopy_arrows_of_homOf_eq hF₁ h₁.toIsSegalSpace hsrc' hye' h'
      exact .of_homotopy H hH₀ hH₁
    refine ⟨?_, ?_, ?_⟩
    · exact (vertexMap_ihomVertex C₁ _).1.trans ((congrArg ihomVertex hsrc'.symm).trans
        (ihom_map_ihomVertex _ _).symm)
    · refine (vertexMap_ihomVertex C₁ _).2.trans ((congrArg ihomVertex ?_).trans
        ((vertexMap_ihomVertex C₁ e).2.symm.trans he₁))
      rw [Category.assoc τ, δ_one_δ_zero, reassoc_of% hτ₀]
    · refine Eq.trans ?_ hb
      erw [HomotopyCategory.map_map_homOf]
      refine (HomotopyCategory.homOf_triangle H₁ (ihomVertex τ) ?_ ?_ ?_ _ _ _ _ _ _).symm
      · exact (ihom_map_ihomVertex _ _).trans ((congrArg ihomVertex hτ₂).trans
          (ihom_map_ihomVertex _ _).symm)
      · exact (ihom_map_ihomVertex _ _).trans (congrArg ihomVertex hτ₀)
      · exact ihom_map_ihomVertex _ _
  refine (((IsHomotopic.of_eq ?_).trans hhom.symm).trans
    ((IsHomotopic.of_eq ?_).trans (((hpp'.postcomp Φ).trans hΦΨ).trans
      (hpp'.postcomp Ψ).symm))).trans (.of_eq ?_) <;> refine pullback.hom_ext ?_ ?_
  · simp only [y', Category.assoc, pullback.lift_fst]
  · simp only [e', Category.assoc, pullback.lift_snd]
  · simp only [Φ, p, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hβ₁]
  · simp only [Φ, p, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
  · simp only [Ψ, p, y, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hβ₀]
  · simp only [Ψ, p, e, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hτ₀]

/-- The target is a trivial fibration on the universal arrows. -/
theorem rlp_universalTarget :
    (MorphismProperty.monomorphisms SSet.{0}).rlp A.universalTarget := by
  have := h₁.isKan (op ⦋0⦌)
  have := A.fibration_arrowTarget h₀ hF₁
  have : Fibration A.universalArrows.ι := fibration_componentsSubcomplex_ι _ _
  have hfib : Fibration A.universalTarget := inferInstance
  have : SSet.KanComplex (A.universalArrows : SSet.{0}) := isFibrant_of_fibration A.universalTarget
  refine (IsWeakEquivalence.of_bijective_ihom_map fun K ↦ ⟨fun c c' h ↦ ?_, fun c ↦ ?_⟩
    ).rlp_of_fibration
  · induction c using π₀_ihom_induction with
    | h v =>
      induction c' using π₀_ihom_induction with
      | h v' =>
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ihom_map_ihomVertex, ihom_map_ihomVertex] at h
        obtain ⟨v'', hv'', hh⟩ := IsHomotopic.exists_lift A.universalTarget v h
        exact hh.trans (A.isHomotopic_of_universalTarget_eq h₀ h₁ hF₀ hF₁ hv''.symm)
  · induction c using π₀_ihom_induction with
    | h w =>
      obtain ⟨v, rfl⟩ := A.exists_universalArrows_over h₀ hF₀ w
      exact ⟨SSet.π₀.mk (ihomVertex v), by rw [SSet.mapπ₀_mk, ihom_map_ihomVertex]⟩

end SegalAdjunction

end HigherFusion

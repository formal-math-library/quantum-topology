import Canon.Lemmas.FoundationalLemmas.Spectrification.FinalSquare
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.Stable.Additive.IsoEdge
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Squares of invertible edges

A left fibration is a Kan fibration over the invertible edges, so its restriction to them is local
along every anodyne map.

## Main results

* `ComplementaryLemmas.DeformationTheory.isLocalAlong_of_anodyneExtensions`
* `ComplementaryLemmas.DeformationTheory.isLocalAlong_squareCospan`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open HomotopicalAlgebra InfinityCat FoundationalLemmas.Spectrification
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

variable {X : SSet.{u}}

/-- Left fibrations are local along anodyne maps over invertible edges. -/
theorem isLocalAlong_of_anodyneExtensions [Quasicategory X] {T T' : Over X} (g : T ⟶ T')
    (hg : anodyneExtensions g.left) {W : Over X} (hW : leftFibrations W.hom)
    (h : Subcomplex.range T'.hom ≤ core X) : IsLocalAlong g W := by
  have := kanComplex_core_of_innerHorns X
  refine isLocalAlong_of_restricts hW fun P Q a ha => ?_
  have : Mono a := ha
  refine LeftLocalization.hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) g.left a
  let t : sq.pt ⟶ W.left := sq.isPushout.desc u v huv
  have hl : sq.inl ≫ t = u := sq.isPushout.inl_desc _ _ _
  have hr : sq.inr ≫ t = v := sq.isPushout.inr_desc _ _ _
  let c : T'.left ⊗ Q ⟶ (core X : SSet.{u}) := fst _ _ ≫ Subcomplex.lift T'.hom h
  have ht : t ≫ W.hom = sq.ι ≫ fst _ _ ≫ T'.hom := by
    apply sq.hom_ext
    · rw [reassoc_of% hl, hu, sq.inl_ι_assoc]
      exact (whiskerLeft_fst_assoc _ _ _).symm
    · rw [reassoc_of% hr, hv, sq.inr_ι_assoc]
      exact ((whiskerRight_fst_assoc _ _ _).trans (by rw [Over.w g])).symm
  have : Fibration (pullback.snd W.hom (core X).ι) := leftFibrations.fibration_of_kanComplex
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hW)
  have hs : CommSq (pullback.lift t (sq.ι ≫ c) (by simp [ht, c])) sq.ι
      (pullback.snd W.hom (core X).ι) c := ⟨pullback.lift_snd _ _ _⟩
  have := anodyneExtensions_pushoutObjObjι' sq hg (pullback.snd W.hom (core X).ι)
    ((fibration_iff _).1 this)
  have hw : sq.ι ≫ hs.lift ≫ pullback.fst _ _ = t := by
    rw [hs.fac_left_assoc, pullback.lift_fst]
  refine ⟨hs.lift ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, hs.fac_right_assoc]
    simp [c]
  · exact ((sq.inl_ι_assoc _).symm.trans (congrArg (sq.inl ≫ ·) hw)).trans hl
  · exact ((sq.inr_ι_assoc _).symm.trans (congrArg (sq.inr ≫ ·) hw)).trans hr

/-- The cospan of the square is anodyne in it. -/
theorem anodyneExtensions_squareCospan :
    anodyneExtensions (squareCospan : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).Subcomplex).ι := by
  have h : ∀ {d : SimplexCategoryᵒᵖ} (y : (Δ[1] : SSet.{u}).obj d),
      y ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj d ↔
        ∀ l, stdSimplex.asOrderHom y l = 1 := fun y => by
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    refine ⟨fun ⟨a, ha⟩ l => ?_, fun h => ⟨0, ?_⟩⟩
    · have h₁ : stdSimplex.asOrderHom y l ≠ a := fun h => ha (Or.inl ⟨l, h⟩)
      have h₂ : a ≠ 1 := fun h => ha (Or.inr h)
      omega
    · rintro (⟨l, hl⟩ | hl)
      exacts [absurd ((h l).symm.trans hl) (by decide), absurd hl (by decide)]
  have e : squareCospan = (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd Λ[1, 1] := by
    ext d x
    exact (or_comm.trans (or_congr (h _).symm (h _).symm)).trans
      (Subcomplex.mem_unionProd_iff _ _ _).symm
  rw [e]
  exact SSet.anodyneExtensions_unionProd_ι _ _ (SSet.anodyneExtensions.horn_ι 1)

/-- **A left fibration takes a square of invertible edges to a pullback.** -/
theorem isLocalAlong_squareCospan [Quasicategory X] {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (h : ∀ i j : Fin 2, X.IsInvertibleEdge
      (z.app _ (unitSquareEdge i j 1 1 (Fin.le_last _) (Fin.le_last _)).edge))
    {W : Over X} (hW : leftFibrations W.hom) :
    IsLocalAlong (Over.homMk squareCospan.ι rfl : Over.mk (squareCospan.ι ≫ z) ⟶ Over.mk z) W := by
  refine isLocalAlong_of_anodyneExtensions _ anodyneExtensions_squareCospan hW ?_
  rintro d _ ⟨x, rfl⟩ e
  let y : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
    ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).map e.op x
  let t (p : (Δ[1] : SSet.{u}) _⦋1⦌) : (Δ[1] : SSet.{u}) _⦋2⦌ :=
    stdSimplex.triangle (stdSimplex.asOrderHom p 0) (stdSimplex.asOrderHom p 1) 1
      ((stdSimplex.asOrderHom p).monotone (Fin.zero_le _)) (Fin.le_last _)
  have ht : ∀ (j : Fin 3) (w : ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋1⦌),
      ((Δ[1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).δ j (t y.1, t y.2) = w →
        X.δ j (z.app _ (t y.1, t y.2)) = z.app _ w := fun j w hw =>
    (SSet.δ_naturality_apply z j _).symm.trans (congrArg _ hw)
  have h₂ : X.δ 2 (z.app _ (t y.1, t y.2)) = z.app _ y := ht 2 y (Prod.ext
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' (X.δ 2 (z.app _ (t y.1, t y.2))))
    (h₂.trans (NatTrans.naturality_apply z e.op x))
    (CoreKan.isInvertibleEdge_face _ 2 fun j hj => (isInvertibleEdge_iff_edge _).2 ?_)
  obtain rfl | rfl : j = 0 ∨ j = 1 := by
    clear h₂ ht
    revert j
    decide
  · refine (congrArg X.IsInvertibleEdge (ht 0 _ (Prod.ext ?_ ?_))).mpr
      (h (stdSimplex.asOrderHom y.1 1) (stdSimplex.asOrderHom y.2 1)) <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · refine (congrArg X.IsInvertibleEdge (ht 1 _ (Prod.ext ?_ ?_))).mpr
      (h (stdSimplex.asOrderHom y.1 0) (stdSimplex.asOrderHom y.2 0)) <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- In a pullback square whose right edge is invertible the left edge is invertible. -/
theorem isInvertibleEdge_left [Quasicategory X] {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h : X.IsInvertibleEdge (z.app _ (unitSquareEdge 1 0 1 1 le_rfl (by decide)).edge)) :
    X.IsInvertibleEdge (z.app _ (unitSquareEdge 0 0 0 1 le_rfl (by decide)).edge) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have hop : ∀ i : Fin 2, X.op.IsInvertibleEdge
      ((unitSquareEdge 0 i 1 i (by decide) le_rfl).map (opSquare z)).edge ↔ X.IsInvertibleEdge
        ((unitSquareEdge i.rev 0 i.rev 1 le_rfl (by decide)).map z).edge := fun i => by
    rw [← isInvertibleEdge_iff_edge ((unitSquareEdge i.rev 0 i.rev 1 le_rfl (by decide)).map z),
      ← isInvertibleEdge_opEdge_iff, isInvertibleEdge_iff_edge]
    refine iff_of_eq (congrArg _ (congrArg (fun v => opObjEquiv.symm (z.app (op ⦋1⦌) v)) ?_))
    refine Prod.ext ?_ ?_ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases l <;> fin_cases i <;> rfl
  exact (hop 1).1 ((isInvertibleEdge_iff_isIso_homMk _).2 (isIso_homMk_bottom (opSquare z)
    ((isPullbackSquare_iff_opSquare z).1 hz)
    ((isInvertibleEdge_iff_isIso_homMk _).1 ((hop 0).2 h))))

/-- The right edge of a square. -/
theorem square_app_right (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    z.app _ (unitSquareEdge 1 0 1 1 le_rfl (by decide)).edge =
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ z) := by
  rw [SSet.yonedaEquiv_comp]
  refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
  exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- The lower edge of a square. -/
theorem square_app_lower (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) :
    z.app _ (unitSquareEdge 0 1 1 1 (by decide) le_rfl).edge =
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ z) := by
  rw [SSet.yonedaEquiv_comp]
  refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
  exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- **A left fibration takes a pullback square to a pullback** if the two edges that end in its last
corner are invertible. -/
theorem isLocalAlong_of_isPullbackSquare [Quasicategory X] {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h₀ : X.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ z)))
    (h₁ : X.IsInvertibleEdge
      (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ z)))
    {W : Over X} (hW : leftFibrations W.hom) :
    IsLocalAlong (Over.homMk squareCospan.ι rfl : Over.mk (squareCospan.ι ≫ z) ⟶ Over.mk z) W := by
  rw [← square_app_right] at h₀
  rw [← square_app_lower] at h₁
  refine isLocalAlong_squareCospan (fun i j => ?_) hW
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · let t := (unitSquareTriangle 0 1).map z
    refine (congrArg X.IsInvertibleEdge t.d₁).mp ((isInvertibleEdge_iff_edge (Edge.mk' _)).1
      (CoreKan.isInvertibleEdge_face t.simplex 1 fun j hj => (isInvertibleEdge_iff_edge _).2 ?_))
    obtain rfl | rfl : j = 0 ∨ j = 2 := by
      clear h₀ h₁
      revert j
      decide
    exacts [(congrArg X.IsInvertibleEdge t.d₀).mpr h₁,
      (congrArg X.IsInvertibleEdge t.d₂).mpr (isInvertibleEdge_left hz h₀)]
  · exact h₁
  · exact h₀
  · refine ⟨(Edge.InvStruct.invStructId (z.app _ (unitSquareVertex 1 1))).ofEq
      ((SSet.σ_naturality_apply z 0 _).symm.trans (congrArg (z.app _) (Prod.ext ?_ ?_)))⟩ <;>
    exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

end ComplementaryLemmas.DeformationTheory

end

/-
Composite algebras in the category of operators of finitely cocomplete linear categories.
-/
import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.Criterion
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.ValueCocone
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.PairTensor
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Rows
import Canon.Lemmas.InfinityCat.CutAxis

/-!
# Composite algebras in the category of operators

An algebra in the category of operators of finitely cocomplete linear categories is composite if
the cocones of its values over the active maps are universal: they are universal among the cocones
with active 1-cells to a category.

* `ComparisonTheorems.TCPresentation.IsUniversalActive`: universal cocones with active 1-cells.
* `ComparisonTheorems.TCPresentation.isComposite_of_isUniversalActive`: composite algebras.
-/

universe w

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategory CartesianMonoidalCategory InfinityCat Limits

noncomputable section

namespace ComparisonTheorems.TCPresentation

open Diagrams

variable {k : Type w} [CommRing k]

variable (k) in
/-- The projection of the Duskin nerve of the category of operators to the pointed finite sets. -/
abbrev operatorProj : duskinNerve (RexOp.{w} k) ⟶ NFin.{w + 2} :=
  firstRow (RexOp.{w} k) ≫ rowProj k ⦋0⦌

/-- The edge of the pointed finite sets under a 1-cell. -/
theorem operatorProj_cellEdge {X Y : RexOp.{w} k} (f : X ⟶ Y) :
    (operatorProj k).app _ (cellEdge f) = ComposableArrows.mk₁ f.index :=
  (congrArg ((rowProj k ⦋0⦌).app _) (firstRow_cellEdge f)).trans (rowsProj_app_cellEdge _ _ _)

/-- A cocone is universal among the cocones with active 1-cells to a category: these factor through
it, and the isomorphisms between active 1-cells are the isomorphisms of the cocones. -/
structure IsUniversalActive {K : SSet.{w + 2}} {X : Diagrams K (RexOp.{w} k)} {Z : RexOp.{w} k}
    (F : X ⟶ Diagrams.const K Z) : Prop where
  /-- Every cocone with active 1-cells to a category factors through it. -/
  exists_iso {W : RexCat.{w, w, w + 1} k} (G : X ⟶ Diagrams.const K (RexOp.one W)) :
    (∀ x i, (leg G x).index i ≠ none) → ∃ g : Z ⟶ RexOp.one W,
      (∀ i, g.index i ≠ none) ∧ Nonempty (F ≫ constMap K g ≅ G)
  /-- The isomorphisms between active 1-cells are the isomorphisms of the composites. -/
  bijective {W : RexCat.{w, w, w + 1} k} {g g' : Z ⟶ RexOp.one W} :
    (∀ i, g.index i ≠ none) → (∀ i, g'.index i ≠ none) → Function.Bijective fun θ : g ≅ g' =>
      whiskerLeftIso F ((constPseudofunctor K (RexOp.{w} k)).map₂Iso θ)

/-- The invertible 2-cells between right exact functors are those between the operations. -/
theorem map₂Iso_onePseudofunctor_bijective {C D : RexCat.{w, w, w + 1} k} (f g : C ⟶ D) :
    Function.Bijective fun θ : f ≅ g => onePseudofunctor.map₂Iso θ :=
  ⟨(RexOp.oneFunctor C D).mapIso_injective, fun θ =>
    ⟨(RexOp.oneFunctor C D).preimageIso θ, Iso.ext ((RexOp.oneFunctor C D).map_preimage _)⟩⟩

/-- A family with a single member is a category. -/
theorem RexOp.exists_one_eq {X : RexOp.{w} k} (h : X.size = 1) :
    ∃ C : RexCat.{w, w, w + 1} k, RexOp.one C = X := by
  obtain ⟨n, X⟩ := X
  obtain rfl : n = 1 := h
  exact ⟨X 0, congrArg (Sigma.mk 1) (funext fun i => congrArg X (Subsingleton.elim _ _))⟩

/-- A universal cocone to a category is universal among the cocones over its own edges. -/
theorem IsUniversalActive.isUniversalAmong {K : SSet.{w + 2}} {X : Diagrams K (RexOp.{w} k)}
    {C : RexCat.{w, w, w + 1} k} {F : X ⟶ Diagrams.const K (RexOp.one C)}
    (hF : ∀ x i, (leg F x).index i ≠ none) (hu : IsUniversalActive F) :
    IsUniversalAmong onePseudofunctor (fun x _ f => (operatorProj k).app _ (cellEdge f) =
      (operatorProj k).app _ (cellEdge (leg F x))) F := by
  have hone {W : RexCat.{w, w, w + 1} k} (g : RexOp.one C ⟶ RexOp.one W)
      (hg : ∀ i, g.index i ≠ none) : ∃ f, (RexOp.oneFunctor C W).obj f = g := by
    refine RexOp.exists_oneFunctor_obj_eq g (funext fun i => ?_)
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hg i)
    exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  refine ⟨fun {W} G hG => ?_, fun {W} g g' => ?_⟩
  · obtain ⟨g, hg, ⟨α⟩⟩ := hu.exists_iso G fun x i => by
      have h := (operatorProj_cellEdge _).symm.trans ((hG x).trans (operatorProj_cellEdge _))
      have h : (leg G x).index = (leg F x).index :=
        eq_of_heq (congr_arg_heq (fun A : ComposableArrows FinPtd.{w + 2} 1 => A.hom) h)
      exact fun e => hF x i ((congrFun h i).symm.trans e)
    obtain ⟨g, rfl⟩ := hone g hg
    exact ⟨g, ⟨α⟩⟩
  · exact (hu.bijective (g := (RexOp.oneFunctor C W).obj g) (g' := (RexOp.oneFunctor C W).obj g')
      (fun i => Option.some_ne_none _) fun i => Option.some_ne_none _).comp
      (map₂Iso_onePseudofunctor_bijective g g')

end ComparisonTheorems.TCPresentation

namespace ComparisonTheorems.TCPresentation

open Diagrams

variable {k : Type w} [Field k] {n : ℕ} {E : SSet.{w + 2}}
  {t : E ⟶ duskinNerve (Chains (RexOp.{w} k) ⦋0⦌)} {p : E ⟶ NDelta.{w + 2} n}

/-- The 1-cells of a cocone over active maps lie over the cuts of these maps, so they are active. -/
theorem operatorProj_leg_and_ne_none (sq : IsPullback t p (rowProj k ⦋0⦌) (NDelta.cut.{w + 2} n))
    {K : SSet.{w + 2}} {g : K ⊗ Δ[1] ⟶ E} (hg : ∀ v : K _⦋0⦌, NDelta.IsActiveEdge
      (p.app _ (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ g))))
    {c : K ⊗ Δ[1] ⟶ duskinNerve (RexOp.{w} k)} (hc : g ≫ t = c ≫ firstRow _)
    {X : Diagrams K (RexOp.{w} k)} {Z : RexOp.{w} k} {F : X ⟶ Diagrams.const K Z}
    (hF : IsReadAs c F) (v : K _⦋0⦌) : (operatorProj k).app _ (cellEdge (leg F v)) =
      (NDelta.cut.{w + 2} n).app _
        (p.app _ (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ g))) ∧
          ∀ i, (leg F v).index i ≠ none := by
  have hq' : (operatorProj k).app _ (cellEdge (leg F v)) = (NDelta.cut.{w + 2} n).app _
      (p.app _ (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ g))) := by
    refine (congrArg _ (hF.component v).symm).trans ?_
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    simp only [Category.assoc]
    rw [← sq.w, ← Category.assoc g t, hc, Category.assoc]
  have key : ∀ {A B : ComposableArrows FinPtd.{w + 2} 1}, A = B → (∀ i, B.hom i ≠ none) →
    ∀ i, A.hom i ≠ none := fun h => h ▸ id
  exact ⟨hq', key ((operatorProj_cellEdge _).symm.trans hq')
    (DeltaN.cut_map_ne_none_of_isActive (hg v))⟩

/-- A universal cocone over active maps gives a relative colimit. -/
theorem IsUniversalActive.exists_isColimitCocone
    (sq : IsPullback t p (rowProj k ⦋0⦌) (NDelta.cut.{w + 2} n)) {K : SSet.{w + 2}}
    {g : K ⊗ Δ[1] ⟶ E} {x : (deltaUnderlying n p : SSet.{w + 2}) _⦋0⦌}
    (hx : ι₁ ≫ g = SSet.const x.1) (hg : ∀ v : K _⦋0⦌, NDelta.IsActiveEdge
      (p.app _ (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ g))))
    {c : K ⊗ Δ[1] ⟶ duskinNerve (RexOp.{w} k)} (hc : g ≫ t = c ≫ firstRow _)
    {X : Diagrams K (RexOp.{w} k)} {Z : RexOp.{w} k}
    (hZ : t.app _ x.1 = (firstRow _).app _ (cellVertex Z)) {F : X ⟶ Diagrams.const K Z}
    (hF : IsReadAs c F) (hu : IsUniversalActive F) :
    ∃ (G : K ⊗ Δ[2] ⟶ E) (h : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{w + 2})),
      K ◁ stdSimplex.δ 1 ≫ G = g ∧ IsActivePushforward p (K ◁ stdSimplex.δ 2 ≫ G) ∧
        K ◁ stdSimplex.δ 0 ≫ G = h ≫ (deltaUnderlying n p).ι ∧ IsColimitCocone h x := by
  have sq₁ : IsPullback (firstRow (RexOp.{w} k)) (operatorProj k) (rowProj k ⦋0⦌) (𝟙 _) :=
    .of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have sq' : IsPullback (t ≫ inv (firstRow (RexOp.{w} k))) p (operatorProj k)
      (NDelta.cut.{w + 2} n) :=
    sq.of_iso (Iso.refl _) (asIso (firstRow (RexOp.{w} k))).symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  obtain ⟨C, rfl⟩ := RexOp.exists_one_eq (X := Z) (by
    have h : (operatorProj k).app _ (cellVertex Z) = NFin.pt 1 :=
      (congrArg ((rowProj k ⦋0⦌).app _) hZ).symm.trans ((congrArg (fun φ => φ.app _ x.1) sq.w).trans
        ((congrArg ((NDelta.cut.{w + 2} n).app _) ((vertex_mem_fibre_iff _ _ _).1 x.2)).trans
          (NDelta.cut_corolla n)))
    exact congrArg ULift.down (Functor.congr_obj h (0 : Fin 1)))
  obtain ⟨ε, hε⟩ := exists_fibre_iso_of_isPullback sq₁ (s := NFin.pt 1) (v := NFin.pt 1) rfl
  have he : (asIso (toFirstRow k) ≪≫ ε.symm).hom ≫ (underlying (operatorProj k)).ι =
      duskinMap onePseudofunctor := by
    rw [← cancel_mono (firstRow (RexOp.{w} k)), ← toFirstRow_comp_ι]
    simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc, ← hε, Iso.inv_hom_id_assoc]
  refine Diagrams.IsUniversalAmong.exists_isColimitCocone (.of_isPullback sq₁
    (RexOp.isSymmetricMonoidal_rowsProj k _).isCoCartesianFibration) sq' he
    (fun f g => map₂Iso_onePseudofunctor_bijective f g) hx hg (Z := C) ?_ (F := F) ?_
    (hu.isUniversalAmong fun v => (operatorProj_leg_and_ne_none sq hg hc hF v).2)
  · refine (congrArg ((inv (firstRow (RexOp.{w} k))).app _) hZ).trans ?_
    exact congrArg (fun φ => φ.app _ (cellVertex (RexOp.one C))) (IsIso.hom_inv_id (firstRow _))
  · rwa [← Category.assoc, hc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **Composite algebras.** An algebra in the category of operators is composite if the cocones of
its values over the active maps are universal. -/
theorem isComposite_of_isUniversalActive {I : Fin n → SimplexCategory}
    (sq : IsPullback t p (rowProj k ⦋0⦌) (NDelta.cut.{w + 2} n)) {M : NDelta.over.{w + 2} I ⟶ E}
    (hM : IsDeltaAlg (NDelta.overProj I) p M) {X : Diagram (NDelta.over.{w + 2} I) (RexOp.{w} k)}
    (hX : M ≫ t = Diagram.homEquiv X ≫ firstRow _)
    (h : ∀ ξ : DeltaN.corolla.{w + 2} n ⟶ DeltaN.of I,
      (∀ v i, (leg (valueCocone (DeltaN.ActCell.cocone ξ) X) v).index i ≠ none) →
        IsUniversalActive (valueCocone (DeltaN.ActCell.cocone ξ) X)) :
    DeltaAlg.IsComposite p I M := by
  have hq : IsSymmetricMonoidal (rowProj k ⦋0⦌) :=
    RexOp.isSymmetricMonoidal_rowsProj k (op fun _ => ⦋0⦌)
  refine ⟨isDeltaMonoidal_of_isPullback_cut sq hq, fun i D r hr =>
    hasGoodRelativeTensorProducts_rexProj k
      (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨t, sq⟩ hr), hM, fun ξ => ?_⟩
  let v : (NDelta.over.{w + 2} I) _⦋0⦌ := nerveEquiv.symm (op (Over.mk ξ))
  have hξ : M.app _ v ∈ (deltaUnderlying n p).obj (op ⦋0⦌) := by
    refine (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app _ v) hM.1).trans ?_)
    exact ComposableArrows.ext₀ rfl
  have hg (a : (nerve (DeltaN.ActCell ξ)ᵒᵖ) _⦋0⦌) : NDelta.IsActiveEdge (p.app _
      (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫
        nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M))) := by
    have h : (M ≫ p).app _ (legEdge (DeltaN.ActCell.cocone ξ) a).edge =
      (NDelta.overProj I).app _ (legEdge (DeltaN.ActCell.cocone ξ) a).edge := by rw [hM.1]
    rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveCocone]
    exact (congrArg NDelta.IsActiveEdge h).mpr (nerveEquiv a).unop.2.1
  have hc : (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M) ≫ t =
      (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ Diagram.homEquiv X) ≫ firstRow _ := by
    rw [Category.assoc, Category.assoc, hX]
  have hF := isReadAs_valueCocone (DeltaN.ActCell.cocone ξ) X
  obtain ⟨G, f, h₁, h₂, h₀, hc⟩ := (h ξ fun v => (operatorProj_leg_and_ne_none sq hg hc hF v).2)
    |>.exists_isColimitCocone sq (x := ⟨_, hξ⟩)
      ((ι₁_nerveCocone_assoc _ M).trans (const_comp v M)) hg hc
        ((congrArg (fun φ => φ.app _ v) hX).trans
          (congrArg ((firstRow _).app _) (homEquiv_app_vertex X v))) hF
  exact ⟨G, f, _, h₁, h₂, h₀, hc⟩

end ComparisonTheorems.TCPresentation

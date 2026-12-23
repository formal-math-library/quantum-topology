/-
Composite algebras in a bicategory over pointed finite sets, from universal cocones along lines.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.LineCocones
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Fibre.CellularValues
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.CompositeFaces

/-!
# Composite algebras in a bicategory over pointed finite sets

Let the rows of a bicategory `B` over pointed finite sets be symmetric monoidal, and let the objects
over `{*, 1}` form the bicategory `C`.  An algebra in `B` is composite if the cocones of its values
at the end points of `[2]`, along all lines, are universal among the cocones with active 1-cells to
an object of `C`.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.IsActiveToOne`: the active 1-cells to an object over `{*, 1}`.
* `ComparisonTheorems.TCPresentation.IsUnderlyingBicategory`: the bicategory of the objects over `{*, 1}`.
* `ComparisonTheorems.TCPresentation.isComposite_of_isUniversalWithin`: composite algebras.
* `ComparisonTheorems.TCPresentation.isComposite_of_lineCocones`: the criterion on lines.
* `ComparisonTheorems.TCPresentation.isComposite_of_triangleCocones`: the case of one tensor product.
-/

universe v

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategory CartesianMonoidalCategory InfinityCat Limits

noncomputable section

namespace ComparisonTheorems.TCPresentation

open Diagrams

variable {B C : Type (v + 1)} [Bicategory.{v, v} B] [Bicategory.{v, v} C]

section

variable (π : Pseudofunctor B (LocallyDiscrete FinPtd.{v + 1}))

/-- The first row of a bicategory over pointed finite sets. -/
abbrev pointedRow : duskinNerve (Chains B ⦋0⦌) ⟶ NFin.{v + 1} :=
  (rowsProj π).app (op fun _ => ⦋0⦌)

/-- The projection of the Duskin nerve of a bicategory over pointed finite sets. -/
abbrev pointedProj : duskinNerve B ⟶ NFin.{v + 1} :=
  firstRow B ≫ pointedRow π

/-- The edge of the pointed finite sets under a 1-cell. -/
theorem pointedProj_cellEdge {X Y : B} (f : X ⟶ Y) :
    (pointedProj π).app _ (cellEdge f) = ComposableArrows.mk₁ (baseMap π f) :=
  (congrArg ((pointedRow π).app _) (firstRow_cellEdge f)).trans
    (rowsProj_app_cellEdge _ _ _)

/-- A 1-cell is *active to one* if its target lies over `{*, 1}` and only the base point is sent to
the base point. -/
def IsActiveToOne ⦃Y W : B⦄ (f : Y ⟶ W) : Prop :=
  (π.obj W).as.card = 1 ∧ ∀ a, baseMap π f a ≠ none

/-- The bicategory `C` is the bicategory of the objects over `{*, 1}`: its Duskin nerve is the fibre
of the projection, its objects are all the objects over `{*, 1}`, its 1-cells are the active ones,
and its invertible 2-cells are all of them. -/
structure IsUnderlyingBicategory (J : StrictlyUnitaryPseudofunctor C B) : Prop where
  exists_iso : ∃ e : duskinNerve C ≅ (underlying (pointedProj π) : SSet.{v + 1}),
    e.hom ≫ (underlying (pointedProj π)).ι = duskinMap J
  exists_obj_eq {Z : B} : (π.obj Z).as.card = 1 → ∃ c, J.obj c = Z
  exists_map_eq {c d : C} {g : J.obj c ⟶ J.obj d} : IsActiveToOne π g → ∃ f, J.map f = g
  isActiveToOne {c d : C} (f : c ⟶ d) : IsActiveToOne π (J.map f)
  bijective {c d : C} (f g : c ⟶ d) : Function.Bijective fun θ : f ≅ g => J.map₂Iso θ

end

variable {J : StrictlyUnitaryPseudofunctor C B}
  {π : Pseudofunctor B (LocallyDiscrete FinPtd.{v + 1})}

/-- A cocone that is universal for the active 1-cells is universal among the cocones over its own
edges. -/
theorem IsUnderlyingBicategory.isUniversalAmong (hJ : IsUnderlyingBicategory π J) {K : SSet.{v + 1}}
    {X : Diagrams K B} {Z : C} {F : X ⟶ Diagrams.const K (J.obj Z)}
    (hF : ∀ x, IsActiveToOne π (leg F x)) (hu : IsUniversalWithin (IsActiveToOne π) F) :
    IsUniversalAmong J (fun x _ f => (pointedProj π).app _ (cellEdge f) =
      (pointedProj π).app _ (cellEdge (leg F x))) F := by
  refine ⟨fun {W} G hG => ?_, fun {W} g g' => ?_⟩
  · obtain ⟨g, hg, ⟨α⟩⟩ := hu.exists_iso G fun x => by
      have h := (pointedProj_cellEdge π _).symm.trans ((hG x).trans (pointedProj_cellEdge π _))
      have h₁ : (π.obj (J.obj W)).as = (π.obj (J.obj Z)).as := Functor.congr_obj h (1 : Fin 2)
      have key : ∀ {a b b' : FinPtd.{v + 1}} {f : a ⟶ b} {f' : a ⟶ b'},
          ComposableArrows.mk₁ f = ComposableArrows.mk₁ f' → b = b' →
            (b'.card = 1 ∧ ∀ i, f' i ≠ none) → b.card = 1 ∧ ∀ i, f i ≠ none := by
        rintro a b _ f f' h rfl h'
        obtain rfl : f = f' := eq_of_heq
          (congr_arg_heq (fun A : ComposableArrows FinPtd.{v + 1} 1 => A.hom) h)
        exact h'
      exact key h h₁ (hF x)
    obtain ⟨g, rfl⟩ := hJ.exists_map_eq hg
    exact ⟨g, ⟨α⟩⟩
  · exact (hu.bijective (hJ.isActiveToOne g) (hJ.isActiveToOne g')).comp (hJ.bijective g g')

section Composite

variable {n : ℕ} {E : SSet.{v + 1}}
  {t : E ⟶ duskinNerve (Chains B ⦋0⦌)} {p : E ⟶ NDelta.{v + 1} n}

/-- The 1-cells of a cocone over active maps lie over the cuts of these maps, so they are active. -/
theorem pointedProj_leg_and_ne_none
    (sq : IsPullback t p (pointedRow π) (NDelta.cut.{v + 1} n))
    {K : SSet.{v + 1}} {g : K ⊗ Δ[1] ⟶ E} (hg : ∀ k : K _⦋0⦌, NDelta.IsActiveEdge
      (p.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g))))
    {c : K ⊗ Δ[1] ⟶ duskinNerve B} (hc : g ≫ t = c ≫ firstRow _)
    {X : Diagrams K B} {Z : B} {F : X ⟶ Diagrams.const K Z}
    (hF : IsReadAs c F) (k : K _⦋0⦌) : (pointedProj π).app _ (cellEdge (leg F k)) =
      (NDelta.cut.{v + 1} n).app _
        (p.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g))) ∧
          ∀ i, baseMap π (leg F k) i ≠ none := by
  have hq' : (pointedProj π).app _ (cellEdge (leg F k)) = (NDelta.cut.{v + 1} n).app _
      (p.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g))) := by
    refine (congrArg _ (hF.component k).symm).trans ?_
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    simp only [Category.assoc]
    rw [← sq.w, ← Category.assoc g t, hc, Category.assoc]
  have key : ∀ {A B : ComposableArrows FinPtd.{v + 1} 1}, A = B → (∀ i, B.hom i ≠ none) →
    ∀ i, A.hom i ≠ none := fun h => h ▸ id
  exact ⟨hq', key ((pointedProj_cellEdge π _).symm.trans hq')
    (DeltaN.cut_map_ne_none_of_isActive (hg k))⟩

/-- A universal cocone over active maps gives a relative colimit. -/
theorem IsUnderlyingBicategory.exists_isColimitCocone (hJ : IsUnderlyingBicategory π J)
    (hq : IsCoCartesianFibration (pointedRow π))
    (sq : IsPullback t p (pointedRow π) (NDelta.cut.{v + 1} n))
    {K : SSet.{v + 1}} {g : K ⊗ Δ[1] ⟶ E} {x : (deltaUnderlying n p : SSet.{v + 1}) _⦋0⦌}
    (hx : ι₁ ≫ g = SSet.const x.1) (hg : ∀ k : K _⦋0⦌, NDelta.IsActiveEdge
      (p.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g))))
    {c : K ⊗ Δ[1] ⟶ duskinNerve B} (hc : g ≫ t = c ≫ firstRow _)
    {X : Diagrams K B} {Z : B}
    (hZ : t.app _ x.1 = (firstRow _).app _ (cellVertex Z)) {F : X ⟶ Diagrams.const K Z}
    (hF : IsReadAs c F) (hZ₁ : (π.obj Z).as.card = 1)
    (hu : IsUniversalWithin (IsActiveToOne π) F) :
    ∃ (G : K ⊗ Δ[2] ⟶ E) (h : K ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{v + 1})),
      K ◁ stdSimplex.δ 1 ≫ G = g ∧ IsActivePushforward p (K ◁ stdSimplex.δ 2 ≫ G) ∧
        K ◁ stdSimplex.δ 0 ≫ G = h ≫ (deltaUnderlying n p).ι ∧ IsColimitCocone h x := by
  have sq' : IsPullback (t ≫ inv (firstRow B)) p (pointedProj π) (NDelta.cut.{v + 1} n) :=
    sq.of_iso (Iso.refl _) (asIso (firstRow B)).symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  have hq' : IsCoCartesianFibration (pointedProj π) :=
    .of_isPullback (.of_horiz_isIso ⟨(Category.comp_id _).symm⟩ :
      IsPullback (firstRow B) (pointedProj π) (pointedRow π) (𝟙 _)) hq
  obtain ⟨c₀, rfl⟩ := hJ.exists_obj_eq hZ₁
  obtain ⟨e, he⟩ := hJ.exists_iso
  refine Diagrams.IsUniversalAmong.exists_isColimitCocone hq' sq' he
    (fun f g => hJ.bijective f g) hx hg (Z := c₀) ?_ (F := F) ?_
    (hJ.isUniversalAmong (fun k => ⟨hZ₁, (pointedProj_leg_and_ne_none sq hg hc hF k).2⟩) hu)
  · refine (congrArg ((inv (firstRow B)).app _) hZ).trans ?_
    exact congrArg (fun φ => φ.app _ (cellVertex (J.obj c₀))) (IsIso.hom_inv_id (firstRow _))
  · rwa [← Category.assoc, hc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **Composite algebras.** An algebra in a bicategory over pointed finite sets is composite if the
cocones of its values over the active maps are universal for the active 1-cells. -/
theorem isComposite_of_isUniversalWithin (hJ : IsUnderlyingBicategory π J)
    (hq : IsSymmetricMonoidal (pointedRow π))
    (good : ∀ (D : SSet.{v + 1}) (r : D ⟶ NDelta.{v + 1} 1),
      IsDeltaOfSymmetric (pointedRow π) r → HasGoodRelativeTensorProducts r)
    (sq : IsPullback t p (pointedRow π) (NDelta.cut.{v + 1} n)) {I : Fin n → SimplexCategory}
    {M : NDelta.over.{v + 1} I ⟶ E} (hM : IsDeltaAlg (NDelta.overProj I) p M)
    {X : Diagram (NDelta.over.{v + 1} I) B} (hX : M ≫ t = Diagram.homEquiv X ≫ firstRow _)
    (h : ∀ ξ : DeltaN.corolla.{v + 1} n ⟶ DeltaN.of I,
      (∀ k, IsActiveToOne π (leg (valueCocone (DeltaN.ActCell.cocone ξ) X) k)) →
        IsUniversalWithin (IsActiveToOne π) (valueCocone (DeltaN.ActCell.cocone ξ) X)) :
    DeltaAlg.IsComposite p I M := by
  refine ⟨isDeltaMonoidal_of_isPullback_cut sq hq, fun _ _ _ hr => good _ _
    (.of_isUnderlyingMonoidal ⟨t, sq⟩ hr), hM, fun ξ => ?_⟩
  let v₀ : (NDelta.over.{v + 1} I) _⦋0⦌ := nerveEquiv.symm (op (Over.mk ξ))
  have hξ : M.app _ v₀ ∈ (deltaUnderlying n p).obj (op ⦋0⦌) := by
    refine (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app _ v₀) hM.1).trans ?_)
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
  have hZ : t.app _ (M.app _ v₀) = (firstRow _).app _ (cellVertex (X.obj v₀)) :=
    (congrArg (fun φ => φ.app _ v₀) hX).trans
      (congrArg ((firstRow _).app _) (homEquiv_app_vertex X v₀))
  have hZ₁ : (π.obj (X.obj v₀)).as.card = 1 := by
    have h : (pointedProj π).app _ (cellVertex (X.obj v₀)) = NFin.pt 1 :=
      (congrArg ((pointedRow π).app _) hZ).symm.trans
        ((congrArg (fun φ => φ.app _ (M.app _ v₀)) sq.w).trans
          ((congrArg ((NDelta.cut.{v + 1} n).app _) ((vertex_mem_fibre_iff _ _ _).1 hξ)).trans
            (NDelta.cut_corolla n)))
    exact congrArg ULift.down (Functor.congr_obj h (0 : Fin 1))
  obtain ⟨G, f, h₁, h₂, h₀, hc⟩ := hJ.exists_isColimitCocone hq.isCoCartesianFibration sq
    (x := ⟨_, hξ⟩)
    ((ι₁_nerveCocone_assoc _ M).trans (const_comp v₀ M)) hg hc hZ hF hZ₁
      (h ξ fun k => ⟨hZ₁, (pointedProj_leg_and_ne_none sq hg hc hF k).2⟩)
  exact ⟨G, f, _, h₁, h₂, h₀, hc⟩

end Composite

section Lines

/-- A cocone on a category with a terminal object is universal for every class of 1-cells if its
1-cell at this object is an identity. -/
theorem isUniversalWithin_of_isTerminal {P : ∀ ⦃Y W : B⦄, (Y ⟶ W) → Prop} {D : Type (v + 1)}
    [Category.{0} D] {p : D} (hp : IsTerminal p) {X : Diagrams (nerve D) B} {Z : B}
    {F : X ⟶ const (nerve D) Z} (h : X.as.obj (nerveEquiv.symm p) = Z)
    (hF : leg F (nerveEquiv.symm p) ≍ 𝟙 Z) : IsUniversalWithin P F := by
  subst h
  have hF := eq_of_heq hF
  refine ⟨fun {W} G hG => ⟨leg G (nerveEquiv.symm p), hG _, ⟨?_⟩⟩, fun {W g g'} _ _ => ?_⟩
  · exact (fullyFaithfulLegFunctor hp X _).preimageIso (whiskerRightIso (eqToIso hF) _ ≪≫ λ_ _)
  · refine (Function.Bijective.of_comp_iff' (fullyFaithfulLegFunctor hp X _).isoEquiv.bijective
      _).1 ?_
    exact bijective_whiskerLeftIso_of_eq_id hF g g'

variable {n : ℕ}

/-- The cocone of the values of an algebra at a cellular morphism is universal for every class of
1-cells. -/
theorem isUniversalWithin_of_isCellular {P : ∀ ⦃Y W : B⦄, (Y ⟶ W) → Prop}
    {I : Fin n → SimplexCategory} {ξ : DeltaN.corolla.{v + 1} n ⟶ DeltaN.of I}
    (hξ : DeltaN.IsCellular ξ) (X : Diagram (NDelta.over.{v + 1} I) B) :
    IsUniversalWithin P (valueCocone (DeltaN.ActCell.cocone ξ) X) := by
  refine isUniversalWithin_of_isTerminal (isTerminalOfCellular hξ) ?_ ?_
  · exact congrArg X.obj (ComposableArrows.ext₀ rfl)
  · refine (X.map_heq (e' := .id _) ?_).trans (heq_of_eq (X.map_id _))
    refine ComposableArrows.ext₁ rfl rfl ?_
    have h {D : Type (v + 1)} [Category.{0} D] {a : D} {f : a ⟶ a} (hf : f = 𝟙 a) :
        f = eqToHom rfl ≫ 𝟙 a ≫ eqToHom rfl := by simp [hf]
    exact h rfl

variable {E : SSet.{v + 1}} {t : E ⟶ duskinNerve (Chains B ⦋0⦌)} {p : E ⟶ NDelta.{v + 1} n}

open CompositeAlgebra in
/-- The restriction along a map of shapes, along a line, is the restriction along the image of the
line. -/
theorem comap_lineMap {I I' : Fin n → SimplexCategory} {k : Fin n}
    (g' : DeltaN.of.{v + 1} (lineShape k) ⟶ DeltaN.of I) (g : I ⟶ I')
    (X : Diagram (NDelta.over.{v + 1} I') B) :
    (X.comap ((NDelta.overFunctor n).map g)).comap (lineMap g') =
      X.comap (lineMap (g' ≫ (DeltaN.lift n).map g)) :=
  rfl

open CompositeAlgebra FurtherNotions.CompositeChains in
/-- **Composite algebras and lines.** An algebra in a bicategory over pointed finite sets is
composite if the cocones of its values at the end points of `[2]`, along all lines, are universal
for the active 1-cells. -/
theorem isComposite_of_lineCocones (hn : 1 ≤ n) (hJ : IsUnderlyingBicategory π J)
    (hq : IsSymmetricMonoidal (pointedRow π))
    (good : ∀ (D : SSet.{v + 1}) (r : D ⟶ NDelta.{v + 1} 1),
      IsDeltaOfSymmetric (pointedRow π) r → HasGoodRelativeTensorProducts r)
    (sq : IsPullback t p (pointedRow π) (NDelta.cut.{v + 1} n)) {I : Fin n → SimplexCategory}
    {M : NDelta.over.{v + 1} I ⟶ E} (hM : IsDeltaAlg (NDelta.overProj I) p M)
    {X : Diagram (NDelta.over.{v + 1} I) B} (hX : M ≫ t = Diagram.homEquiv X ≫ firstRow _)
    (h : ∀ (k : Fin n) (g : DeltaN.of.{v + 1} (lineShape k) ⟶ DeltaN.of I),
      (∀ a, IsActiveToOne π
        (leg (valueCocone (DeltaN.ActCell.cocone endPoints) (X.comap (lineMap g))) a)) →
      IsUniversalWithin (IsActiveToOne π)
        (valueCocone (DeltaN.ActCell.cocone endPoints) (X.comap (lineMap g)))) :
    DeltaAlg.IsComposite p I M := by
  refine isComposite_of_lines hn (isDeltaMonoidal_of_isPullback_cut sq hq) (fun _ _ _ hr =>
    good _ _ (.of_isUnderlyingMonoidal ⟨t, sq⟩ hr)) hM fun j g => ?_
  refine isComposite_of_isUniversalWithin hJ hq good sq (isDeltaAlg_overFunctor_map_comp hM g)
    (X := X.comap ((NDelta.overFunctor n).map g)) ?_ fun ξ hξ => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg ((NDelta.overFunctor n).map g ≫ ·) hX).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ firstRow _) (homEquiv_comap _ _).symm)))
  · by_cases hc : DeltaN.IsCellular ξ
    · exact isUniversalWithin_of_isCellular hc _
    · refine isUniversalWithin_of_line hc (A := IsActiveToOne π) hξ fun g' => ?_
      have h' := h j (g' ≫ (DeltaN.lift n).map g)
      rwa [← comap_lineMap] at h'

end Lines

section Triangles

variable {E : SSet.{v + 1}} {t : E ⟶ duskinNerve (Chains B ⦋0⦌)} {p : E ⟶ NDelta.{v + 1} 1}

open FurtherNotions.CompositeChains in
/-- **Composite algebras and triangles.** For one tensor product, an algebra is composite if the
cocones of its values at the end points of `[2]`, along all maps from `[2]`, are universal for the
active 1-cells. -/
theorem isComposite_of_triangleCocones (hJ : IsUnderlyingBicategory π J)
    (hq : IsSymmetricMonoidal (pointedRow π))
    (good : ∀ (D : SSet.{v + 1}) (r : D ⟶ NDelta.{v + 1} 1),
      IsDeltaOfSymmetric (pointedRow π) r → HasGoodRelativeTensorProducts r)
    (sq : IsPullback t p (pointedRow π) (NDelta.cut.{v + 1} 1)) {I : Fin 1 → SimplexCategory}
    {M : NDelta.over.{v + 1} I ⟶ E} (hM : IsDeltaAlg (NDelta.overProj I) p M)
    {X : Diagram (NDelta.over.{v + 1} I) B} (hX : M ≫ t = Diagram.homEquiv X ≫ firstRow _)
    (h : ∀ g : DeltaN.two ⟶ I,
      (∀ a, IsActiveToOne π (leg (valueCocone (DeltaN.ActCell.cocone endPoints)
        (X.comap ((NDelta.overFunctor 1).map g))) a)) →
      IsUniversalWithin (IsActiveToOne π) (valueCocone (DeltaN.ActCell.cocone endPoints)
        (X.comap ((NDelta.overFunctor 1).map g)))) :
    DeltaAlg.IsComposite p I M := by
  refine isComposite_of_triangles le_rfl (isDeltaMonoidal_of_isPullback_cut sq hq) (fun _ _ _ hr =>
    good _ _ (.of_isUnderlyingMonoidal ⟨t, sq⟩ hr)) hM fun g => ?_
  refine isComposite_of_isUniversalWithin hJ hq good sq (isDeltaAlg_overFunctor_map_comp hM g)
    (X := X.comap ((NDelta.overFunctor 1).map g)) ?_ fun ξ hξ' => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg ((NDelta.overFunctor 1).map g ≫ ·) hX).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ firstRow _) (homEquiv_comap _ _).symm)))
  · by_cases hξ : DeltaN.IsCellular ξ
    · exact isUniversalWithin_of_isCellular hξ _
    · obtain ⟨h₀, h₁⟩ := DeltaN.ActCell.toOrderHom_eq_of_not_isCellular ξ hξ
      obtain rfl : ξ = endPoints := funext fun k => by
        obtain rfl : k = 0 := Subsingleton.elim k 0
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
        fin_cases i
        · exact h₀
        · exact h₁
      exact h g hξ'

end Triangles

end ComparisonTheorems.TCPresentation

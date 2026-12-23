import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.RigidVertex
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroSection
import Canon.Lemmas.InfinityCat.ColimitUnique

/-!
# The comparison of an initial object is invertible

Let `e = (x, M)` be initial under the triangle `A ⟶ B ⟶ B` of a map.  The zero pair of `B` is
also under the triangle, so there is a map `r : x ⟶ B`, left inverse to the comparison
`β : B ⟶ x`.  The unit `(x, M) ⟶ (x, 0)` and `β` both give maps under the triangle to `(x, 0)`,
so `β` is right inverse to `r` as well.

## Main results

* `DerivedGeometry.Cotangent.isInvertibleEdge_comparison`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace InfinityCat.LocalizationExistence

/-- A side of a square is invertible if the two sides not meeting its start are, and the
adjacent side followed by some edge is. -/
theorem isInvertibleEdge_of_square_of_triangle {E : SSet.{u}} [SSet.Quasicategory E]
    (H : Δ[1] ⊗ Δ[1] ⟶ E)
    (h₀ : E.IsInvertibleEdge ((sqEdge (le_refl 0) zero_le_one).map H).edge)
    (h₁ : E.IsInvertibleEdge ((sqEdge zero_le_one (le_refl 1)).map H).edge)
    (σ : E _⦋2⦌) (hσ : E.δ 2 σ = ((sqEdge (le_refl 1) zero_le_one).map H).edge)
    (h : E.IsInvertibleEdge (E.δ 1 σ)) :
    E.IsInvertibleEdge ((sqEdge zero_le_one (le_refl 0)).map H).edge := by
  let r := (sqEdge.{u} (le_refl (1 : Fin 2)) zero_le_one).map H
  let g : SSet.Edge (H.app _ (sqVertex 1 1)) (E.δ 0 (E.δ 0 σ)) :=
    SSet.Edge.mk (E.δ 0 σ) (by
      rw [← r.tgt_eq, ← hσ]
      exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm) rfl
  let d : SSet.Edge (H.app _ (sqVertex 1 0)) (E.δ 0 (E.δ 0 σ)) :=
    SSet.Edge.mk (E.δ 1 σ) (by
      rw [← r.src_eq, ← hσ]
      exact (SSet.δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σ).symm) (by
      exact (SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ))
  have e := SSet.Truncated.HomotopyCategory.homMk_comp_homMk
    (SSet.Edge.CompStruct.mk σ (e₀₁ := r) (e₁₂ := g) (e₀₂ := d) hσ rfl rfl).toTruncated
  have e₁ := SSet.Truncated.HomotopyCategory.homMk_comp_homMk
    ((sqTriangle (zero_le_one (α := Fin 2)) (le_refl 1) (le_refl 0) zero_le_one).map H).toTruncated
  have e₂ := SSet.Truncated.HomotopyCategory.homMk_comp_homMk
    ((sqTriangle (le_refl (0 : Fin 2)) zero_le_one zero_le_one (le_refl 1)).map H).toTruncated
  rw [SSet.isInvertibleEdge_iff_isIso_homMk] at h₀ h₁
  have hd := (SSet.isInvertibleEdge_iff_isIso_homMk d).1 h
  rw [SSet.isInvertibleEdge_iff_isIso_homMk]
  have hrg : IsIso (SSet.Truncated.HomotopyCategory.homMk r.toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk g.toTruncated) := by
    rw [e]; exact hd
  have hbr : IsIso (SSet.Truncated.HomotopyCategory.homMk
      ((sqEdge.{u} zero_le_one (le_refl (0 : Fin 2))).map H).toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk r.toTruncated) := by
    rw [e₁, ← e₂]; infer_instance
  have : IsIso (SSet.Truncated.HomotopyCategory.homMk r.toTruncated) := by
    have := (IsSplitEpi.mk' ⟨inv (_ ≫ SSet.Truncated.HomotopyCategory.homMk r.toTruncated) ≫
      SSet.Truncated.HomotopyCategory.homMk
        ((sqEdge.{u} zero_le_one (le_refl (0 : Fin 2))).map H).toTruncated,
      (Category.assoc _ _ _).trans (IsIso.inv_hom_id _)⟩ :
        IsSplitEpi (SSet.Truncated.HomotopyCategory.homMk r.toTruncated))
    have := (IsSplitMono.mk' ⟨SSet.Truncated.HomotopyCategory.homMk g.toTruncated ≫
      inv (SSet.Truncated.HomotopyCategory.homMk r.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk g.toTruncated),
      (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id _)⟩ :
        IsSplitMono (SSet.Truncated.HomotopyCategory.homMk r.toTruncated))
    exact isIso_of_mono_of_isSplitEpi _
  exact IsIso.of_isIso_comp_right _ (SSet.Truncated.HomotopyCategory.homMk r.toTruncated)

end InfinityCat.LocalizationExistence

namespace DerivedGeometry.Cotangent

open Prism InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k] {f : (animatedAlgebraMaps k) _⦋0⦌} {T : SSet.{u + 1}}

/-- A map of the vertices of the prism and an interval to those of the prism, monotone. -/
def prismMap (w : Fin 3 → Fin 2 → Fin 2 → Fin 3) (z : Fin 3 → Fin 2 → Fin 2 → Fin 2)
    (hw : ∀ i j r s a b, i ≤ j → r ≤ s → a ≤ b → w i r a ≤ w j s b ∧ z i r a ≤ z j s b) :
    prism.{u + 1} ⊗ Δ[1] ⟶ prism where
  app d := ↾fun x =>
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom (n := d.unop.len) (m := 2)
      ⟨fun i => w (SSet.stdSimplex.asOrderHom x.1.1 i) (SSet.stdSimplex.asOrderHom x.1.2 i)
          (SSet.stdSimplex.asOrderHom x.2 i),
        fun _ _ h => (hw _ _ _ _ _ _ ((SSet.stdSimplex.asOrderHom x.1.1).monotone h)
          ((SSet.stdSimplex.asOrderHom x.1.2).monotone h)
          ((SSet.stdSimplex.asOrderHom x.2).monotone h)).1⟩),
     SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom (n := d.unop.len) (m := 1)
      ⟨fun i => z (SSet.stdSimplex.asOrderHom x.1.1 i) (SSet.stdSimplex.asOrderHom x.1.2 i)
          (SSet.stdSimplex.asOrderHom x.2 i),
        fun _ _ h => (hw _ _ _ _ _ _ ((SSet.stdSimplex.asOrderHom x.1.1).monotone h)
          ((SSet.stdSimplex.asOrderHom x.1.2).monotone h)
          ((SSet.stdSimplex.asOrderHom x.2).monotone h)).2⟩))
  naturality _ _ _ := rfl

/-- The deformation of the prism that moves its bottom row to the last vertex. -/
def unitPrism : prism.{u + 1} ⊗ Δ[1] ⟶ prism :=
  prismMap (fun i r a => if a = 0 ∨ r = 0 then i else 2) (fun _ r _ => r) (by decide)

/-- The deformation of the prism from its top row to the last vertex of the bottom row. -/
def comparisonPrism : prism.{u + 1} ⊗ Δ[1] ⟶ prism :=
  prismMap (fun i r _ => if r = 0 then i else 2) (fun _ r a => if r = 0 then 0 else a) (by decide)

theorem row_zero_unitPrism : row.{u + 1} 0 ▷ (Δ[1] : SSet.{u + 1}) ≫ unitPrism =
    fst _ _ ≫ row 0 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) (SSet.stdSimplex.ext _ _ fun i => rfl)
  have key : ∀ (c : Fin 3) (a : Fin 2),
      (if a = 0 ∨ (0 : Fin 2) = 0 then c else (2 : Fin 3)) = c := by decide
  exact key _ _

theorem row_one_unitPrism : row.{u + 1} 1 ▷ (Δ[1] : SSet.{u + 1}) ≫ unitPrism =
    collapseLast ≫ row 1 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) (SSet.stdSimplex.ext _ _ fun i => rfl)
  have key : ∀ (c : Fin 3) (a : Fin 2),
      (if a = 0 ∨ (1 : Fin 2) = 0 then c else (2 : Fin 3)) = if a = 0 then c else 2 := by decide
  exact key _ _

theorem row_zero_comparisonPrism : row.{u + 1} 0 ▷ (Δ[1] : SSet.{u + 1}) ≫ comparisonPrism =
    fst _ _ ≫ row 0 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact Prod.ext (SSet.stdSimplex.ext _ _ fun i => rfl) (SSet.stdSimplex.ext _ _ fun i => rfl)

theorem row_one_comparisonPrism : row.{u + 1} 1 ▷ (Δ[1] : SSet.{u + 1}) ≫ comparisonPrism =
    snd _ _ ≫ comparisonEdge := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) (SSet.stdSimplex.ext _ _ fun i => ?_)
  · have key : ∀ a : Fin 2,
        (2 : Fin 3) = (![0, 1, 2, 2] : Fin 4 → Fin 3) (Fin.succAbove 0 (Fin.succAbove 0 a)) := by
      decide
    exact key _
  · have key : ∀ a : Fin 2,
        a = (![0, 0, 0, 1] : Fin 4 → Fin 2) (Fin.succAbove 0 (Fin.succAbove 0 a)) := by decide
    exact key _

theorem unitPrism_zero :
    lift (𝟙 prism.{u + 1}) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ unitPrism = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) (SSet.stdSimplex.ext _ _ fun i => rfl)
  have key : ∀ (c : Fin 3) (r : Fin 2),
      (if (0 : Fin 2) = 0 ∨ r = 0 then c else (2 : Fin 3)) = c := by decide
  exact key _ (SSet.stdSimplex.asOrderHom x.2 i)

theorem unitPrism_one :
    lift (𝟙 prism.{u + 1}) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ unitPrism =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ comparisonPrism := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) (SSet.stdSimplex.ext _ _ fun i => ?_)
  · have key : ∀ (c : Fin 3) (r : Fin 2),
        (if (1 : Fin 2) = 0 ∨ r = 0 then c else (2 : Fin 3)) = if r = 0 then c else 2 := by decide
    exact key _ _
  · have key : ∀ r : Fin 2, r = if r = 0 then (0 : Fin 2) else 1 := by decide
    exact key _

/-- Pulling a family back along a deformation of the prism. -/
theorem row_pullback (κ : prism.{u + 1} ⊗ Δ[1] ⟶ prism) (e : T ⟶ trianglesUnder f) (i : Fin 2)
    (l : (Δ[2] : SSet.{u + 1}) ⊗ Δ[1] ⟶ prism) (hl : row i ▷ (Δ[1] : SSet.{u + 1}) ≫ κ = l) :
    row i ▷ ((Δ[1] : SSet.{u + 1}) ⊗ T) ≫ (α_ prism (Δ[1] : SSet.{u + 1}) T).inv ≫ κ ▷ T ≫
        prismFamily e = (α_ _ _ _).inv ≫ l ▷ T ≫ prismFamily e := by
  rw [← hl, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]

/-- The comparison of a family, as a family of maps of algebras. -/
theorem exists_comparisonFamily (e : T ⟶ trianglesUnder f) :
    ∃ b : (Δ[1] : SSet.{u + 1}) ⊗ T ⟶ animatedAlgebras k,
      b ≫ animatedAlgebras.ι k = comparisonEdge ▷ T ≫ prismFamily e := by
  have h : SSet.Subcomplex.range (comparisonEdge ▷ T ≫ prismFamily e) ≤
      InfinityCat.fullSubcomplex _ {F | IsProductPreservingAlgebra k (SSet.homOfVertex F)} := by
    refine range_le_fullSubcomplex _ fun c => ?_
    obtain ⟨t, v⟩ := c
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · have h : (comparisonEdge ▷ T ≫ prismFamily e).app _
          (SSet.stdSimplex.obj₀Equiv.symm 0, v) =
            (topTriangle f).app _ (SSet.stdSimplex.obj₀Equiv.symm 2) := by
        have h' : (row 0 ▷ T ≫ prismFamily e).app _ (SSet.stdSimplex.obj₀Equiv.symm 2, v) =
            (fst _ _ ≫ topTriangle f).app _ (SSet.stdSimplex.obj₀Equiv.symm 2, v) := by
          rw [row_zero_prismFamily]
        refine Eq.trans (congrArg ((prismFamily e).app _) (Prod.ext ?_ rfl)) h'
        exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
          (SSet.stdSimplex.ext _ _ fun _ => rfl)
      rw [h, topTriangle_app_two, SSet.evalAt_app_eq_homOfVertex_app]
      exact (vertex_mem_fullSubcomplex_iff _).1
        ((SSet.homOfVertex f).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)).2
    · have h : (comparisonEdge ▷ T ≫ prismFamily e).app _
          (SSet.stdSimplex.obj₀Equiv.symm 1, v) =
            (pairOf e ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k).app _ v := by
        rw [← uncurry_triangle_two, ← row_one_prismFamily]
        refine congrArg ((prismFamily e).app _) (Prod.ext ?_ rfl)
        exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
          (SSet.stdSimplex.ext _ _ fun _ => rfl)
      rw [h]
      exact (vertex_mem_fullSubcomplex_iff _).1
        ((pairOf e ≫ animatedModules.toAlgebra k).app _ v).2
  exact ⟨SSet.Subcomplex.lift _ h, SSet.Subcomplex.lift_ι _ _⟩

/-- The families from a family to its algebra with zero module and from the target with zero
module to the same. -/
theorem exists_unit_comparison (e : T ⟶ trianglesUnder f) :
    ∃ E₁ E₂ : (Δ[1] : SSet.{u + 1}) ⊗ T ⟶ trianglesUnder f,
      HomInitial.endMap 0 T ≫ E₁ = e ∧
        HomInitial.endMap 1 T ≫ E₁ = HomInitial.endMap 1 T ≫ E₂ ∧
        pairOf E₁ ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k =
          snd _ _ ≫ pairOf e ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k ∧
        comparisonEdge ▷ T ≫ prismFamily (HomInitial.endMap 0 T ≫ E₂) =
          SSet.const ((topTriangle f).app _ (SSet.stdSimplex.obj₀Equiv.symm 2)) := by
  obtain ⟨b, hb⟩ := exists_comparisonFamily e
  let G₁ := (α_ prism (Δ[1] : SSet.{u + 1}) T).inv ≫ unitPrism ▷ T ≫ prismFamily e
  let G₂ := (α_ prism (Δ[1] : SSet.{u + 1}) T).inv ≫ comparisonPrism ▷ T ≫ prismFamily e
  let E₁ := ofPrism (f := f) (unitFamily (pairOf e)) G₁
    (by
      rw [row_pullback _ e 0 _ row_zero_unitPrism, comp_whiskerRight_assoc, row_zero_prismFamily,
        whiskerRight_fst_assoc, associator_inv_fst_fst_assoc])
    (by
      rw [row_pullback _ e 1 _ row_one_unitPrism, comp_whiskerRight_assoc, row_one_prismFamily,
        uncurry_unitFamily_squareZeroTriangle])
  let E₂ := ofPrism (f := f) (b ≫ zeroSection k) G₂
    (by
      rw [row_pullback _ e 0 _ row_zero_comparisonPrism, comp_whiskerRight_assoc,
        row_zero_prismFamily, whiskerRight_fst_assoc, associator_inv_fst_fst_assoc])
    (by
      rw [row_pullback _ e 1 _ row_one_comparisonPrism, comp_whiskerRight_assoc, Category.assoc,
        zeroSection_squareZeroTriangle, reassoc_of% hb, uncurry_natural_left,
        uncurry_natural_left, uncurry_curry, whiskerLeft_snd, whiskerLeft_snd_assoc]
      have e' : (α_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) T).inv ≫
          snd (Δ[2] : SSet.{u + 1}) Δ[1] ▷ T = snd _ _ :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [reassoc_of% e'])
  have hUA : unitFamily (pairOf e) ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k =
      snd _ _ ≫ pairOf e ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k := by
    rw [← uncurry_triangle_two, uncurry_unitFamily_squareZeroTriangle, ← uncurry_triangle_two]
    have e' : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (2 : Fin 3))) (𝟙 _) ≫
        (α_ _ (Δ[1] : SSet.{u + 1}) T).inv ≫ collapseLast ▷ T =
          snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2)) (𝟙 _) := by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) rfl
      exact ite_self _
    rw [reassoc_of% e']
  have hend : ∀ (i : Fin 2) (κ : prism.{u + 1} ⊗ Δ[1] ⟶ prism),
      prism.{u + 1} ◁ HomInitial.endMap i T ≫ (α_ prism (Δ[1] : SSet.{u + 1}) T).inv ≫ κ ▷ T =
        (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ κ) ▷ T := fun i κ => by
    have e' : prism.{u + 1} ◁ HomInitial.endMap i T ≫ (α_ prism (Δ[1] : SSet.{u + 1}) T).inv =
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ▷ T :=
      NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl)
    rw [reassoc_of% e', ← comp_whiskerRight]
  refine ⟨E₁, E₂, trianglesUnder_ext ?_ ?_, trianglesUnder_ext ?_ ?_, ?_, ?_⟩
  · rw [pairOf, Category.assoc]
    change _ ≫ pairOf E₁ = _
    rw [pairOf_ofPrism, endMap_zero_unitFamily]
  · rw [prismFamily_comp, prismFamily_ofPrism]
    simp only [G₁]
    rw [reassoc_of% (hend 0 unitPrism), unitPrism_zero, id_whiskerRight, Category.id_comp]
  · rw [pairOf, pairOf, Category.assoc, Category.assoc]
    change _ ≫ pairOf E₁ = _ ≫ pairOf E₂
    rw [pairOf_ofPrism, pairOf_ofPrism, endMap_one_unitFamily, ← Category.assoc,
      ← Category.assoc (HomInitial.endMap 1 T)]
    refine congrArg (· ≫ zeroSection k) ?_
    rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι, Category.assoc, Category.assoc]
    change pairOf e ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k =
      _ ≫ b ≫ animatedAlgebras.ι k
    rw [hb, ← uncurry_triangle_two, ← row_one_prismFamily]
    have e' : HomInitial.endMap 1 T ≫ comparisonEdge.{u} ▷ T =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2)) (𝟙 _) ≫ row 1 ▷ T := by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
      exact Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
        (SSet.stdSimplex.ext _ _ fun _ => rfl)) rfl
    rw [reassoc_of% e']
  · rw [prismFamily_comp, prismFamily_comp, prismFamily_ofPrism, prismFamily_ofPrism]
    simp only [G₁, G₂]
    rw [reassoc_of% (hend 1 unitPrism), reassoc_of% (hend 1 comparisonPrism), unitPrism_one]
  · rw [pairOf_ofPrism, hUA]
  · rw [prismFamily_comp, prismFamily_ofPrism]
    simp only [G₂]
    rw [reassoc_of% (hend 0 comparisonPrism), ← comp_whiskerRight_assoc]
    have e' : comparisonEdge.{u} ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
        comparisonPrism = SSet.const (SSet.stdSimplex.obj₀Equiv.symm (2 : Fin 3)) ≫ row 0 := by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
      refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) (SSet.stdSimplex.ext _ _ fun i => ?_)
      · have key : ∀ a : Fin 2,
            (if (![0, 0, 0, 1] : Fin 4 → Fin 2) (Fin.succAbove 0 (Fin.succAbove 0 a)) = 0 then
              (![0, 1, 2, 2] : Fin 4 → Fin 3) (Fin.succAbove 0 (Fin.succAbove 0 a)) else 2) =
              2 := by decide
        exact key _
      · exact ite_self _
    rw [e', comp_whiskerRight_assoc, row_zero_prismFamily, whiskerRight_fst_assoc,
      SSet.const_comp, SSet.comp_const]

/-- **The comparison of an initial object under the triangle is invertible.** -/
theorem isInvertibleEdge_comparison (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f)
    (he : IsStronglyInitial (SSet.yonedaEquiv e)) :
    ((ihom (Δ[0] : SSet.{u + 1})).obj (algebraPresheaves k)).IsInvertibleEdge
      (SSet.yonedaEquiv (comparisonEdge ≫ prismDiagram e)) := by
  obtain ⟨E₁, E₂, hE₁, hE, hA₁, hO⟩ := exists_unit_comparison e
  let ε : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[0] :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
  have hδ : ∀ (E : (Δ[1] : SSet.{u + 1}) ⊗ Δ[0] ⟶ trianglesUnder f) (i : Fin 2),
      (trianglesUnder f).δ i (SSet.yonedaEquiv (ε ≫ E)) =
        SSet.yonedaEquiv (HomInitial.endMap i.rev (Δ[0] : SSet.{u + 1}) ≫ E) := fun E i => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    refine congrArg SSet.yonedaEquiv (congrArg (· ≫ E) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, lift_fst, Category.comp_id, HomInitial.endMap, lift_fst]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine SSet.stdSimplex.ext _ _ fun j => ?_
    have key : ∀ (i : Fin 2) (a : Fin 1), Fin.succAbove i a = i.rev := by decide
    exact key _ _
  let a : SSet.Edge (SSet.yonedaEquiv e)
      (SSet.yonedaEquiv (HomInitial.endMap 1 (Δ[0] : SSet.{u + 1}) ≫ E₁)) :=
    SSet.Edge.mk (SSet.yonedaEquiv (ε ≫ E₁))
      ((hδ E₁ 1).trans (congrArg SSet.yonedaEquiv hE₁)) (hδ E₁ 0)
  let b : SSet.Edge (SSet.yonedaEquiv (HomInitial.endMap 0 (Δ[0] : SSet.{u + 1}) ≫ E₂))
      (SSet.yonedaEquiv (HomInitial.endMap 1 (Δ[0] : SSet.{u + 1}) ≫ E₁)) :=
    SSet.Edge.mk (SSet.yonedaEquiv (ε ≫ E₂)) (hδ E₂ 1)
      ((hδ E₂ 0).trans (congrArg SSet.yonedaEquiv hE.symm))
  obtain ⟨σ₁, hσ₁₀, hσ₁₁⟩ := exists_boundary_one (SSet.yonedaEquiv e)
    (SSet.yonedaEquiv (HomInitial.endMap 0 (Δ[0] : SSet.{u + 1}) ≫ E₂))
  obtain ⟨c⟩ := (boundary_one_extension_iff σ₁).1 (he 0 σ₁ hσ₁₀)
  rw [hσ₁₀, hσ₁₁] at c
  obtain ⟨σ, hσ₀, hσ⟩ := exists_boundary_two c b a
  obtain ⟨s⟩ := hσ.1 (he 1 σ hσ₀)
  let q : trianglesUnder f ⟶ algebraPresheaves k :=
    underObjects.base _ _ ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k
  let C := SSet.yonedaEquiv.symm c.edge
  let H : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ algebraPresheaves k :=
    comparisonEdge ▷ Δ[1] ≫ prismFamily C
  refine isInvertibleEdge_of_components (SSet.Edge.mk' _) fun v => ?_
  have hv : (SSet.evalAt (algebraPresheaves k) v).app _
      (SSet.Edge.mk' (SSet.yonedaEquiv (comparisonEdge ≫ prismDiagram e))).edge =
      SSet.yonedaEquiv (ε ≫ comparisonEdge ▷ Δ[0] ≫ prismFamily e) := by
    rw [SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp, InfinityCat.comp_evalAt, comp_prismDiagram,
      uncurry_curry]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← Category.assoc]
    refine congrArg (· ≫ _) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp [ε])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [hv]
  have hstart : SSet.stdSimplex.δ (1 : Fin 2) ≫ C = e := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, c.src_eq]
  have hstop : SSet.stdSimplex.δ (0 : Fin 2) ≫ C =
      HomInitial.endMap 0 (Δ[0] : SSet.{u + 1}) ≫ E₂ := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, c.tgt_eq]
  have hslice : ∀ j : Fin 2,
      ((LocalizationExistence.sqEdge zero_le_one (le_refl j)).map H).edge = SSet.yonedaEquiv
        (ε ≫ comparisonEdge ▷ Δ[0] ≫ prismFamily (SSet.stdSimplex.δ j.rev ≫ C)) := fun j => by
    rw [prismFamily_comp, ← whisker_exchange_assoc, SSet.yonedaEquiv_comp]
    refine congrArg ((comparisonEdge ▷ Δ[1] ≫ prismFamily C).app _) (Prod.ext ?_ ?_)
    · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
    · refine SSet.stdSimplex.ext _ _ fun i => ?_
      have key : ∀ (j : Fin 2) (a : Fin 1), j = Fin.succAbove j.rev a := by decide
      refine Eq.trans ?_ (key j _)
      fin_cases i <;> rfl
  have h₁ : (algebraPresheaves k).IsInvertibleEdge
      ((LocalizationExistence.sqEdge zero_le_one (le_refl (1 : Fin 2))).map H).edge := by
    rw [hslice, show (Fin.rev (1 : Fin 2)) = 0 from rfl, hstop, hO, SSet.comp_const,
      SSet.yonedaEquiv_const_one]
    exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq (SSet.Edge.id_edge _)⟩
  have h₀ : (algebraPresheaves k).IsInvertibleEdge
      ((LocalizationExistence.sqEdge (le_refl (0 : Fin 2)) zero_le_one).map H).edge := by
    have h : ((LocalizationExistence.sqEdge (le_refl (0 : Fin 2)) zero_le_one).map H).edge =
        SSet.yonedaEquiv (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (2 : Fin 3))) (𝟙 _) ≫
          row 0 ▷ (Δ[1] : SSet.{u + 1}) ≫ prismFamily C) := by
      refine congrArg ((prismFamily C).app _) (Prod.ext (Prod.ext ?_ ?_) ?_)
      all_goals exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
    rw [h, row_zero_prismFamily, lift_fst_assoc, SSet.const_comp, SSet.yonedaEquiv_const_one]
    exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq (SSet.Edge.id_edge _)⟩
  have hr : q.app _ c.edge =
      ((LocalizationExistence.sqEdge (le_refl (1 : Fin 2)) zero_le_one).map H).edge := by
    rw [← SSet.yonedaEquiv.apply_symm_apply c.edge, ← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (pairOf C ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k) = _
    rw [← uncurry_triangle_two, ← row_one_prismFamily]
    refine congrArg ((prismFamily C).app _) (Prod.ext (Prod.ext ?_ ?_) ?_)
    all_goals exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have hd : (algebraPresheaves k).IsInvertibleEdge
      ((algebraPresheaves k).δ 1 (q.app _ s.simplex)) := by
    rw [← SSet.δ_naturality_apply, s.d₁]
    change (algebraPresheaves k).IsInvertibleEdge (q.app _ (SSet.yonedaEquiv (ε ≫ E₁)))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, show E₁ ≫ q = pairOf E₁ ≫
      animatedModules.toAlgebra k ≫ animatedAlgebras.ι k from (Category.assoc _ _ _).symm, hA₁,
      lift_snd_assoc]
    obtain ⟨z, hz⟩ : ∃ z, SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ pairOf e ≫
        animatedModules.toAlgebra k ≫ animatedAlgebras.ι k = SSet.const z :=
      ⟨SSet.yonedaEquiv (pairOf e ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k), by
        conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply
          (pairOf e ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k)]
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]⟩
    rw [hz, SSet.yonedaEquiv_const_one]
    exact ⟨(SSet.Edge.InvStruct.invStructId _).ofEq (SSet.Edge.id_edge _)⟩
  have h := LocalizationExistence.isInvertibleEdge_of_square_of_triangle H h₀ h₁
    (q.app _ s.simplex) (by rw [← SSet.δ_naturality_apply, s.d₂]; exact hr) hd
  rwa [hslice, show (Fin.rev (0 : Fin 2)) = 1 from rfl, hstart] at h

/-- **A rigid initial object.**  An initial object under the triangle gives a rigid one. -/
theorem exists_rigid_of_isStronglyInitial (e : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f)
    (he : IsStronglyInitial (SSet.yonedaEquiv e)) :
    ∃ d : (Δ[0] : SSet.{u + 1}) ⟶ trianglesUnder f,
      IsRigid d ∧ IsStronglyInitial (SSet.yonedaEquiv d) :=
  exists_rigid_isStronglyInitial e he (isInvertibleEdge_comparison e he)

end DerivedGeometry.Cotangent

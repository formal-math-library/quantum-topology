import Canon.Lemmas.Checks.PointedMorita.Morphisms
import Canon.Lemmas.Checks.PointedMorita.Proofs.CompositeTriangles
import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# Composites of two morphisms in several directions

An algebra over `Δ^{k+1}` of the shape `([2], [0], …, [0])` is a pair of bimodules composable in
the first direction. The pair is composite when the value of the algebra at the long morphism is
the relative tensor product in that direction.

## Main definitions and results

* `longChain`: the long morphism of the shape `([2], [0], …, [0])`.
* `isCofinal_extendLong`: its factorisations through the first direction are cofinal.
* `exists_isColimitCocone_longChain`: a colimit cocone on the two-sided bar construction in the
  first direction makes the value at the long morphism a colimit of its factorisations.
* `isComposite_chain`: such an algebra is composite.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open Checks.OperadicExtension ComparisonTheorems.CompositeAlgebra

namespace Checks.PointedMorita

variable {k : ℕ} {I : Fin (k + 1) → SimplexCategory}

/-- The first component of a morphism from the corolla. -/
abbrev firstPart (ξ : DeltaN.corolla.{u} (k + 1) ⟶ DeltaN.of I) :
    DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ => I 0 :=
  fun _ => ξ 0

/-- The object `(a, [1], …, [1])`. -/
abbrev firstAxis (k : ℕ) (a : SimplexCategory) : DeltaN.{u} (k + 1) :=
  DeltaN.of (Fin.cases a fun _ => ⦋1⦌)

/-- A morphism out of `(a, [1], …, [1])` from its components. -/
abbrev axisHom {a : SimplexCategory} {X : DeltaN.{u} (k + 1)} (f : a ⟶ X.shape 0)
    (g : ∀ j : Fin k, ⦋1⦌ ⟶ X.shape j.succ) : firstAxis k a ⟶ X :=
  fun i => Fin.cases (motive := fun i => (firstAxis.{u} k a).shape i ⟶ X.shape i) f g i

/-- A morphism from the corolla to `(a, [1], …, [1])`. -/
abbrev axisAct {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) : DeltaN.corolla.{u} (k + 1) ⟶ firstAxis k a :=
  fun i => Fin.cases (motive := fun i => ⦋1⦌ ⟶ (firstAxis.{u} k a).shape i) f (fun _ => 𝟙 _) i

variable {ξ : DeltaN.corolla.{u} (k + 1) ⟶ DeltaN.of I}

/-- The factorisations of the first component of `ξ`, extended by trivial factorisations of the
other components. -/
def extendCells (hξ : ∀ j : Fin k, IsCellularMap (ξ j.succ)) :
    DeltaN.ActCell (firstPart ξ) ⥤ DeltaN.ActCell ξ where
  obj a := ⟨⟨firstAxis k (a.mid.shape 0), axisAct (a.act 0), axisHom (a.cell 0) fun j => ξ j.succ⟩,
    fun i => Fin.cases (a.2.1 0) (fun _ => ⟨rfl, rfl⟩) i, fun i => Fin.cases (a.2.2.1 0) hξ i, by
      funext i
      induction i using Fin.cases with
      | zero =>
        change a.act 0 ≫ a.cell 0 = ξ 0
        exact congrFun a.fac 0
      | succ i =>
        change 𝟙 ⦋1⦌ ≫ ξ i.succ = ξ i.succ
        exact Category.id_comp _⟩
  map {a b} g := ⟨axisHom (g.1 0) fun _ => 𝟙 _, by
      funext i
      induction i using Fin.cases with
      | zero =>
        change a.act 0 ≫ g.1 0 = b.act 0
        exact congrFun g.2.1 0
      | succ i =>
        change 𝟙 ⦋1⦌ ≫ 𝟙 ⦋1⦌ = 𝟙 ⦋1⦌
        exact Category.id_comp _, by
      funext i
      induction i using Fin.cases with
      | zero =>
        change g.1 0 ≫ b.cell 0 = a.cell 0
        exact congrFun g.2.2 0
      | succ i =>
        change 𝟙 ⦋1⦌ ≫ ξ i.succ = ξ i.succ
        exact Category.id_comp _⟩
  map_id a := Subtype.ext (funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl)
  map_comp f g := Subtype.ext (funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact (Category.id_comp _).symm)

/-- The first component of a factorisation. -/
def projectCells (ξ : DeltaN.corolla.{u} (k + 1) ⟶ DeltaN.of I) :
    DeltaN.ActCell ξ ⥤ DeltaN.ActCell (firstPart ξ) where
  obj b := ⟨⟨DeltaN.of fun _ => b.mid.shape 0, fun _ => b.act 0, fun _ => b.cell 0⟩,
    fun _ => b.2.1 0, fun _ => b.2.2.1 0, funext fun _ => congrFun b.fac 0⟩
  map g := ⟨fun _ => g.1 0, funext fun _ => congrFun g.2.1 0, funext fun _ => congrFun g.2.2 0⟩

/-- Morphisms of factorisations of the first component of `ξ` and of `ξ`. -/
def extendCellsHomEquiv (hξ : ∀ j : Fin k, IsCellularMap (ξ j.succ))
    (a : DeltaN.ActCell (firstPart ξ)) (b : DeltaN.ActCell ξ) :
    ((extendCells hξ).obj a ⟶ b) ≃ (a ⟶ (projectCells ξ).obj b) where
  toFun g := ⟨fun ⟨0, _⟩ => g.1 0, funext fun ⟨0, _⟩ => congrFun g.2.1 0,
    funext fun ⟨0, _⟩ => congrFun g.2.2 0⟩
  invFun g := ⟨axisHom (g.1 0) fun j => b.act j.succ, by
      funext i
      induction i using Fin.cases with
      | zero =>
        change a.act 0 ≫ g.1 0 = b.act 0
        exact congrFun g.2.1 0
      | succ i =>
        change 𝟙 ⦋1⦌ ≫ b.act i.succ = b.act i.succ
        exact Category.id_comp _, by
      funext i
      induction i using Fin.cases with
      | zero =>
        change g.1 0 ≫ b.cell 0 = a.cell 0
        exact congrFun g.2.2 0
      | succ i =>
        change b.act i.succ ≫ b.cell i.succ = ξ i.succ
        exact congrFun b.fac i.succ⟩
  left_inv g := Subtype.ext (funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      have h : 𝟙 ⦋1⦌ ≫ g.1 i.succ = b.act i.succ := congrFun g.2.1 i.succ
      exact h.symm.trans (Category.id_comp _))
  right_inv g := Subtype.ext (funext fun ⟨0, _⟩ => rfl)

/-- The trivial extensions of factorisations are the initial ones. -/
def extendProjectAdj (hξ : ∀ j : Fin k, IsCellularMap (ξ j.succ)) :
    extendCells hξ ⊣ projectCells ξ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := extendCellsHomEquiv hξ
      homEquiv_naturality_left_symm := fun {a a' b} f g => Subtype.ext (funext fun i => by
        induction i using Fin.cases with
        | zero => rfl
        | succ i => exact (Category.id_comp _).symm)
      homEquiv_naturality_right := fun f g => Subtype.ext (funext fun ⟨0, _⟩ => rfl) }

/-- The trivial extensions of factorisations are cofinal. -/
theorem isCofinal_extendCells (hξ : ∀ j : Fin k, IsCellularMap (ξ j.succ)) :
    InfinityCat.IsCofinal (nerveMap (extendCells hξ).op) :=
  isCofinal_nerveMap_of_adjunction (extendProjectAdj hξ).op

/-! ### The shape `([2], [0], …, [0])` -/

/-- The morphism from the corolla to `([2], [0], …, [0])` that is not cellular. -/
def longChain (k : ℕ) : DeltaN.corolla.{u} (k + 1) ⟶ DeltaN.of (chainIndex 2 (k + 1)) :=
  fun i => Fin.cases (motive := fun i => ⦋1⦌ ⟶ chainIndex 2 (k + 1) i) (longMorphism.{u} 0)
    (fun _ => SimplexCategory.isTerminalZero.from _) i

/-- The components of `longChain` but the first are cellular. -/
theorem isCellularMap_longChain_succ (j : Fin k) : IsCellularMap (longChain.{u} k j.succ) :=
  fun _ => Nat.le_succ_of_le (Nat.le_zero.1 (Nat.le_of_lt_succ (Fin.is_lt _))).le

/-- The factorisations of the long morphism of `[2]` as factorisations of `longChain`. -/
def extendLong (k : ℕ) :
    nerve (DeltaN.ActCell longMorphism.{u})ᵒᵖ ⟶ nerve (DeltaN.ActCell (longChain.{u} k))ᵒᵖ :=
  nerveMap (extendCells (ξ := longChain k) isCellularMap_longChain_succ).op

/-- The factorisations of `longChain` that are trivial but in the first direction are cofinal. -/
theorem isCofinal_extendLong (k : ℕ) : InfinityCat.IsCofinal (extendLong.{u} k) :=
  isCofinal_extendCells _

/-- The two-sided bar construction in the first direction. -/
def chainCells (k : ℕ) : NDelta.{u} 1 ⟶ nerve (DeltaN.ActCell (longChain.{u} k))ᵒᵖ :=
  barCells ≫ extendLong k

/-- A morphism from the corolla to `([2], [0], …, [0])` is cellular or the long one. -/
theorem isCellular_or_eq_longChain
    (ξ : DeltaN.corolla.{u} (k + 1) ⟶ DeltaN.of (chainIndex 2 (k + 1))) :
    DeltaN.IsCellular ξ ∨ ξ = longChain.{u} k := by
  have hs (j : Fin k) (f : ⦋1⦌ ⟶ chainIndex 2 (k + 1) j.succ) : f = longChain.{u} k j.succ :=
    SimplexCategory.isTerminalZero.hom_ext _ _
  obtain h | h := isCellular_or_eq_longMorphism.{u} (firstPart ξ)
  · refine .inl fun i => ?_
    induction i using Fin.cases with
    | zero => exact h 0
    | succ j =>
      rw [hs j (ξ j.succ)]
      exact isCellularMap_longChain_succ j
  · refine .inr (funext fun i => ?_)
    induction i using Fin.cases with
    | zero => exact congrFun h 0
    | succ j => exact hs j _

variable {C K V : SSet.{u}} {p : C ⟶ NDelta.{u} (k + 1)} {q : V ⟶ NFin.{u}} {t : C ⟶ V}
  {M : NDelta.over.{u} (chainIndex 2 (k + 1)) ⟶ C}

/-- **The value of an algebra at the long morphism as a colimit**, for `k + 1` multiplications. -/
theorem exists_isColimitCocone_longChain (hq : IsCoCartesianFibration q)
    (sq : IsPullback t p q (NDelta.cut.{u} (k + 1))) (hM : M ≫ p = NDelta.overProj _)
    {L : K ⟶ NDelta.{u} 1} (hL : InfinityCat.IsCofinal L) {W : K ⊗ Δ[2] ⟶ V}
    {h : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})} {x : (underlying q : SSet.{u}) _⦋0⦌}
    (h₁ : AreNaturallyEquivalentOver q (K ◁ stdSimplex.δ 1 ≫ W)
      (L ▷ Δ[1] ≫ chainCells k ▷ Δ[1] ≫ nerveCocone (DeltaN.ActCell.cocone (longChain k)) ≫ M ≫ t))
    (h₂ : ∀ k : K _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ 2 ≫ W)))
    (h₀ : K ◁ stdSimplex.δ 0 ≫ W = h ≫ (underlying q).ι) (hx : IsColimitCocone h x) :
    ∃ k' y, FactorsThrough p (nerveCocone (DeltaN.ActCell.cocone (longChain k)) ≫ M) k' ∧
      IsColimitCocone k' y := by
  have := (hq.of_isPullback sq).1
  have : Quasicategory (NDelta.{u} (k + 1)) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  have : Quasicategory (deltaUnderlying (k + 1) p : SSet.{u}) := quasicategory_fibre p _
  refine exists_isColimitCocone_of_restrict hq sq hM (L := L ≫ chainCells k) (fun {k' y} hk h => ?_)
    (isColimitCocone_const_of_isCofinal hL) ?_ h₂ h₀ hx
  · have he : ι₁ ≫ extendLong k ▷ Δ[1] ≫ k' = const y := by rw [ι₁_comp_assoc, hk, comp_const]
    have hb : ι₁ ≫ barCells ▷ Δ[1] ≫ extendLong k ▷ Δ[1] ≫ k' = const y := by
      rw [ι₁_comp_assoc, he, comp_const]
    refine ((isCofinal_extendLong k).isColimitCocone_precomp_iff hk).1
      ((isColimitCocone_barCells_iff he).1 ((hL.isColimitCocone_precomp_iff hb).1 ?_))
    rwa [chainCells, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc] at h
  · rwa [comp_whiskerRight, Category.assoc]

/-- **Composite pairs in several directions**: an algebra of the shape `([2], [0], …, [0])` is
composite when its value at the long morphism is a colimit of the factorisations. -/
theorem isComposite_chain (hq : IsCoCartesianFibration q)
    (sq : IsPullback t p q (NDelta.cut.{u} (k + 1))) (hp : IsDeltaMonoidal (k + 1) p)
    (hg : ∀ (i : Fin (k + 1)) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p i r → HasGoodRelativeTensorProducts r)
    (hM : IsDeltaAlg (NDelta.overProj _) p M)
    (h : ∃ k' y, FactorsThrough p (nerveCocone (DeltaN.ActCell.cocone (longChain k)) ≫ M) k' ∧
      IsColimitCocone k' y) : DeltaAlg.IsComposite p _ M := by
  refine ⟨hp, hg, hM, fun ξ => ?_⟩
  obtain ⟨k', y, ⟨G, e₁, e₂, e₀⟩, hy⟩ : ∃ k' y, FactorsThrough p
      (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M) k' ∧ IsColimitCocone k' y := by
    obtain hξ | rfl := isCellular_or_eq_longChain ξ
    · exact exists_isColimitCocone_of_isCellular hq sq hM.1 hξ
    · exact h
  exact ⟨G, k', y, e₁, e₂, e₀, hy⟩

end Checks.PointedMorita

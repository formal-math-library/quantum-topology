import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.PrismDiagram
import Canon.AlgebraicTopology.Quasicategory.CoherentNerve
import Canon.Lemmas.InfinityCat.CompletionLifting
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Moving the tetrahedron and the side of a family to rigid ones

Let `e` be a family over `T` under the triangle of a map `f`, rigid over a simplicial subset `S`,
whose comparison edge from the target of `f` to the algebra of the pair is invertible.  There are
a tetrahedron and a triangle of functors on the cylinder on `T` that start at those of `e`, end at
the rigid ones, are constant over `S`, extend the triangle of `f` and have the degeneracy of the
side.

## Main results

* `DerivedGeometry.Cotangent.exists_sweep`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k] {f : (animatedAlgebraMaps k) _⦋0⦌} {T : SSet.{u + 1}}

/-- The comparison edge of the prism, from the target of the map to the algebra of the pair. -/
def comparisonEdge : (Δ[1] : SSet.{u + 1}) ⟶ prism :=
  SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 0 ≫ topSimplex

theorem δ_one_side : SSet.stdSimplex.δ (1 : Fin 3) ≫ Prism.side.{u + 1} =
    SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4) ≫ topSimplex := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine Prod.ext ?_ ?_
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 2, (![0, 0, 2] : Fin 3 → Fin 3) (Fin.succAbove 1 a) =
        (![0, 1, 2, 2] : Fin 4 → Fin 3) (Fin.succAbove 1 (Fin.succAbove 1 a)) := by decide
    exact key _
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 2, (![0, 1, 1] : Fin 3 → Fin 2) (Fin.succAbove 1 a) =
        (![0, 0, 0, 1] : Fin 4 → Fin 2) (Fin.succAbove 1 (Fin.succAbove 1 a)) := by decide
    exact key _

theorem δ_zero_side : SSet.stdSimplex.δ (0 : Fin 3) ≫ Prism.side.{u + 1} =
    SSet.stdSimplex.δ (1 : Fin 3) ≫ row 1 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine Prod.ext ?_ ?_
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 2, (![0, 0, 2] : Fin 3 → Fin 3) (Fin.succAbove 0 a) =
        Fin.succAbove 1 a := by decide
    exact key _
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 2, (![0, 1, 1] : Fin 3 → Fin 2) (Fin.succAbove 0 a) = 1 := by decide
    exact key _

theorem δ_three_topSimplex : SSet.stdSimplex.δ (3 : Fin 4) ≫ topSimplex.{u + 1} = row 0 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine Prod.ext ?_ ?_
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 3,
        (![0, 1, 2, 2] : Fin 4 → Fin 3) (Fin.succAbove 3 a) = a := by decide
    exact key _
  · refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 3,
        (![0, 0, 0, 1] : Fin 4 → Fin 2) (Fin.succAbove 3 a) = 0 := by decide
    exact key _

theorem δ_three_σ_two : SSet.stdSimplex.δ (3 : Fin 4) ≫ SSet.stdSimplex.σ (2 : Fin 3) =
    𝟙 (Δ[2] : SSet.{u + 1}) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have key : ∀ a : Fin 3, Fin.predAbove (2 : Fin 3) (Fin.succAbove 3 a) = a := by decide
  exact key _

/-- The degeneracy of the top row is constant on the last edge. -/
theorem δ_zero_σ_one : SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have key : ∀ a : Fin 2, Fin.predAbove (1 : Fin 2) (Fin.succAbove 0 a) = 1 := by decide
  exact key _

/-- The bottom edge of the side of a family is constant. -/
theorem exists_const_side (e : T ⟶ trianglesUnder f) : ∃ z,
    SSet.stdSimplex.δ (0 : Fin 3) ≫ Prism.side ≫ prismDiagram e = SSet.const z := by
  refine ⟨SSet.diagramVertex (pairOf e ≫ animatedModules.toAlgebra k ≫ animatedAlgebras.ι k), ?_⟩
  rw [reassoc_of% δ_zero_side, row_one_prismDiagram, δ_one_flipHom_triangle]

variable {Y : SSet.{u + 1}} {B : SSet.{u + 1}} (S : T.Subcomplex)

/-- Families on the ends and the side are equal when they are on each of them. -/
theorem family_ext {s s' : B ⟶ (ihom (cylinderSub S : SSet.{u + 1})).obj Y}
    (h₀ : s ≫ (pre (cylinderEnd S 0)).app Y = s' ≫ (pre (cylinderEnd S 0)).app Y)
    (h₁ : s ≫ (pre (cylinderEnd S 1)).app Y = s' ≫ (pre (cylinderEnd S 1)).app Y)
    (h : s ≫ (pre (cylinderSide S)).app Y = s' ≫ (pre (cylinderSide S)).app Y) : s = s' := by
  refine flipHom_injective (cylinderSub_hom_ext S ?_ ?_ ?_) <;>
    refine flipHom_injective ?_ <;> simpa only [comp_flipHom, flipHom_flipHom]

variable {S}

/-- A diagram on the prism with top row `top`, rigid over `S`, with constant bottom edge of the
side and invertible comparison, has a sweep to the rigid one. -/
theorem exists_sweep_of_diagram (D : prism ⟶ (ihom T).obj (algebraPresheaves k))
    (top : (Δ[2] : SSet.{u + 1}) ⟶ (ihom T).obj (algebraPresheaves k))
    (hrow : row 0 ≫ D = top)
    (hside : ∃ z, SSet.stdSimplex.δ (0 : Fin 3) ≫ Prism.side ≫ D = SSet.const z)
    (htop : ∃ z, SSet.stdSimplex.δ (0 : Fin 3) ≫ top = SSet.const z)
    (hS₃ : topSimplex ≫ D ≫ (pre S.ι).app _ = (SSet.stdSimplex.σ 2 ≫ top) ≫ (pre S.ι).app _)
    (hS₂ : Prism.side ≫ D ≫ (pre S.ι).app _ = top ≫ (pre S.ι).app _)
    (hβ : ((ihom T).obj (algebraPresheaves k)).IsInvertibleEdge
      (SSet.yonedaEquiv (comparisonEdge ≫ D))) :
    ∃ (τ : (Δ[3] : SSet.{u + 1}) ⟶ (ihom (Δ[1] ⊗ T)).obj (algebraPresheaves k))
      (ρ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] ⊗ T)).obj (algebraPresheaves k)),
      (τ ≫ (pre (HomInitial.endMap 0 T)).app _ = topSimplex ≫ D ∧
        ρ ≫ (pre (HomInitial.endMap 0 T)).app _ = Prism.side ≫ D) ∧
      (τ ≫ (pre (HomInitial.endMap 1 T)).app _ = SSet.stdSimplex.σ 2 ≫ top ∧
        ρ ≫ (pre (HomInitial.endMap 1 T)).app _ = top) ∧
      (τ ≫ (pre (Δ[1] ◁ S.ι)).app _ = (SSet.stdSimplex.σ 2 ≫ top) ≫
          (pre (snd Δ[1] (S : SSet.{u + 1}) ≫ S.ι)).app _ ∧
        ρ ≫ (pre (Δ[1] ◁ S.ι)).app _ = top ≫ (pre (snd Δ[1] (S : SSet.{u + 1}) ≫ S.ι)).app _) ∧
      SSet.stdSimplex.δ 3 ≫ τ = top ≫ (pre (snd Δ[1] T)).app _ ∧
      SSet.stdSimplex.δ 1 ≫ ρ = SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 ≫ τ ∧
      SSet.stdSimplex.δ 0 ≫ ρ = SSet.const (τ.app _ (SSet.stdSimplex.obj₀Equiv.symm 3)) ∧
      ((ihom (Δ[1] ⊗ T)).obj (algebraPresheaves k)).IsInvertibleEdge
        (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 0 ≫ τ)) := by
  have hcomp : ∀ {A B C' : SSet.{u + 1}} (i : A ⟶ B) (j : B ⟶ C'),
      (pre j).app (algebraPresheaves k) ≫ (pre i).app _ = (pre (i ≫ j)).app _ := fun i j => by
    rw [pre_map, NatTrans.comp_app]
  obtain ⟨sτ, hτ₀, hτ₁, hτS⟩ := exists_cylinderSub_family S (topSimplex ≫ D)
    (SSet.stdSimplex.σ 2 ≫ top) (by rw [Category.assoc, hS₃])
  obtain ⟨sρ, hρ₀, hρ₁, hρS⟩ := exists_cylinderSub_family S (Prism.side ≫ D) top
    (by rw [Category.assoc, hS₂])
  rw [Category.assoc, reassoc_of% hS₃, hcomp] at hτS
  rw [Category.assoc, reassoc_of% hS₂, hcomp] at hρS
  obtain ⟨top', htop'⟩ : ∃ t, top ≫ (pre (snd Δ[1] T)).app (algebraPresheaves k) = t := ⟨_, rfl⟩
  have hend : ∀ i, (cylinderEnd S i ≫ (cylinderSub S).ι) = HomInitial.endMap i T :=
    fun i => SSet.Subcomplex.lift_ι _ _
  let q := (pre (cylinderSub S).ι).app (algebraPresheaves k)
  have htop₀ : ∀ i, top' ≫ q ≫ (pre (cylinderEnd S i)).app _ = top := fun i => by
    simp only [← htop', q, Category.assoc, hcomp]
    rw [reassoc_of% (hend i), show HomInitial.endMap i T ≫ snd _ _ = 𝟙 T from lift_snd _ _,
      pre_id, NatTrans.id_app]
    exact Category.comp_id _
  have htopS : top' ≫ q ≫ (pre (cylinderSide S)).app _ =
      top ≫ (pre (snd Δ[1] (S : SSet.{u + 1}) ≫ S.ι)).app _ := by
    simp only [← htop', q, Category.assoc, hcomp]
    rw [reassoc_of% (show cylinderSide S ≫ (cylinderSub S).ι = Δ[1] ◁ S.ι from
      SSet.Subcomplex.lift_ι _ _), whiskerLeft_snd]
  have hδ₃ : SSet.stdSimplex.δ 3 ≫ sτ = top' ≫ q := by
    refine family_ext S ?_ ?_ ?_
    · rw [Category.assoc, hτ₀, reassoc_of% δ_three_topSimplex, hrow, Category.assoc, htop₀]
    · rw [Category.assoc, hτ₁, Category.assoc, htop₀, reassoc_of% δ_three_σ_two]
    · rw [Category.assoc, hτS, Category.assoc, htopS, reassoc_of% δ_three_σ_two]
  have hedge : SSet.stdSimplex.δ (1 : Fin 3) ≫ SSet.stdSimplex.δ (1 : Fin 4) ≫
      SSet.stdSimplex.σ (2 : Fin 3) = (SSet.stdSimplex.δ 1 : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]) := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 2, Fin.predAbove (2 : Fin 3) (Fin.succAbove 1 (Fin.succAbove 1 a)) =
        Fin.succAbove 1 a := by decide
    exact key _
  have hδ₁ : SSet.stdSimplex.δ 1 ≫ sρ = SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 ≫ sτ := by
    refine family_ext S ?_ ?_ ?_
    · rw [Category.assoc, hρ₀, Category.assoc, Category.assoc, hτ₀, reassoc_of% δ_one_side]
    · rw [Category.assoc, hρ₁, Category.assoc, Category.assoc, hτ₁, reassoc_of% hedge]
    · rw [Category.assoc, hρS, Category.assoc, Category.assoc, hτS]
      rw [reassoc_of% hedge]
  let y := sτ.app _ (SSet.stdSimplex.obj₀Equiv.symm 3)
  have hy : ∀ {Z : SSet.{u + 1}} (φ : (ihom (cylinderSub S : SSet.{u + 1})).obj
      (algebraPresheaves k) ⟶ Z) (z : Z _⦋0⦌), SSet.stdSimplex.δ 0 ≫ sρ ≫ φ = SSet.const z →
      (sρ ≫ φ).app _ (SSet.stdSimplex.obj₀Equiv.symm 2) = φ.app _ y →
      (SSet.stdSimplex.δ 0 ≫ sρ) ≫ φ = SSet.const y ≫ φ := fun φ z hz hzy => by
    rw [Category.assoc, hz, SSet.const_comp, ← hzy]
    have h : z = (SSet.stdSimplex.δ 0 ≫ sρ ≫ φ).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) := by
      rw [hz, const_app_vertex]
    rw [h]
    rfl
  have hδ₀ : SSet.stdSimplex.δ 0 ≫ sρ = SSet.const y := by
    refine family_ext S ?_ ?_ ?_
    · obtain ⟨z, hz⟩ := hside
      refine hy _ z (by rw [hρ₀]; exact hz) ?_
      rw [hρ₀, show ((pre (cylinderEnd S 0)).app _).app _ y =
        (sτ ≫ (pre (cylinderEnd S 0)).app _).app _ (SSet.stdSimplex.obj₀Equiv.symm 3) from rfl, hτ₀]
      refine congrArg (D.app _) (Prod.ext ?_ ?_) <;>
        exact SSet.stdSimplex.ext _ _ fun i => rfl
    · obtain ⟨z, hz⟩ := htop
      refine hy _ z (by rw [hρ₁]; exact hz) ?_
      rw [hρ₁, show ((pre (cylinderEnd S 1)).app _).app _ y =
        (sτ ≫ (pre (cylinderEnd S 1)).app _).app _ (SSet.stdSimplex.obj₀Equiv.symm 3) from rfl, hτ₁]
      rfl
    · obtain ⟨z, hz⟩ := htop
      refine hy _ (((pre (snd Δ[1] (S : SSet.{u + 1}) ≫ S.ι)).app _).app _ z)
        (by rw [hρS, reassoc_of% hz, SSet.const_comp]) ?_
      rw [hρS, show ((pre (cylinderSide S)).app _).app _ y =
        (sτ ≫ (pre (cylinderSide S)).app _).app _ (SSet.stdSimplex.obj₀Equiv.symm 3) from rfl, hτS]
      rfl
  -- the comparison is invertible on the ends and the side
  have hinv : ((ihom (cylinderSub S : SSet.{u + 1})).obj (algebraPresheaves k)).IsInvertibleEdge
      (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 0 ≫ sτ)) := by
    refine isInvertibleEdge_of_components (SSet.Edge.mk' _) fun q => ?_
    obtain ⟨i, v, rfl⟩ : ∃ i v, (cylinderEnd S i).app _ v = q := by
      obtain ⟨⟨t, v⟩, hq⟩ := q
      exact ⟨SSet.stdSimplex.obj₀Equiv t, v, Subtype.ext (Prod.ext
        (SSet.stdSimplex.ext _ _ fun j => by
          obtain rfl := Subsingleton.elim (α := Fin 1) j 0
          rfl) rfl)⟩
    rw [← SSet.pre_app_comp_evalAt, NatTrans.comp_app_apply]
    refine LocalizationExistence.isInvertibleEdge_app (SSet.evalAt _ v) ?_
    rw [SSet.Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc]
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · rw [hτ₀]
      exact hβ
    · rw [hτ₁]
      refine ⟨(SSet.Edge.InvStruct.invStructId ((top.app _
        (SSet.stdSimplex.obj₀Equiv.symm 2)))).ofEq ?_⟩
      refine Eq.trans (SSet.Edge.id_edge _) ?_
      refine (SSet.σ_naturality_apply top 0 _).symm.trans ?_
      refine congrArg (top.app _) ?_
      refine SSet.stdSimplex.ext _ _ fun j => ?_
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j <;> rfl
  -- and lifts
  let t := SSet.yonedaEquiv top'
  have hface : SSet.stdSimplex.δ 3 ≫ sτ = top' ≫ q := hδ₃
  let T₃ := SSet.yonedaEquiv sτ
  have hq₀ : q.app _ ((((ihom (Δ[1] ⊗ T)).obj (algebraPresheaves k)).δ 0
      (((ihom (Δ[1] ⊗ T)).obj (algebraPresheaves k)).δ 0 t))) =
      ((ihom (cylinderSub S : SSet.{u + 1})).obj (algebraPresheaves k)).δ 1
        (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 0 ≫ sτ)) := by
    rw [SSet.δ_naturality_apply, SSet.δ_naturality_apply, ← SSet.yonedaEquiv_comp,
      ← hface, ← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
      ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv ?_
    simp only [← Category.assoc]
    refine congrArg (· ≫ sτ) ?_
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    have key : ∀ a : Fin 1, Fin.succAbove (3 : Fin 4) (Fin.succAbove (0 : Fin 3)
        (Fin.succAbove (0 : Fin 2) a)) = Fin.succAbove (0 : Fin 4) (Fin.succAbove (0 : Fin 3)
          (Fin.succAbove (1 : Fin 2) a)) := by decide
    exact key _
  obtain ⟨I⟩ := hinv
  obtain ⟨x', el, ⟨J⟩, hel⟩ := (isIsofibration_pre (Y := algebraPresheaves k)
    (cylinderSub S).ι).2.2.2 _ _ (SSet.Edge.mk _ hq₀.symm rfl) ⟨I.ofEq rfl⟩
  obtain ⟨Z, r, hZ₃, hr₁, hr₀, hZe, hZ, hr⟩ := exists_completion_lift q t T₃
    (SSet.yonedaEquiv sρ)
    (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hface, SSet.yonedaEquiv_comp])
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        ← SSet.stdSimplex.yonedaEquiv_δ_comp, hδ₁])
    y (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hδ₀]; exact
      SSet.yonedaEquiv_const_one y)
    el.edge el.src_eq (by
      refine hel.trans ?_
      change SSet.yonedaEquiv _ = _
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp])
  let τ := SSet.yonedaEquiv.symm Z
  let ρ := SSet.yonedaEquiv.symm r
  have hτq : τ ≫ q = sτ := by
    rw [SSet.yonedaEquiv_symm_comp, hZ, Equiv.symm_apply_apply]
  have hρq : ρ ≫ q = sρ := by
    rw [SSet.yonedaEquiv_symm_comp, hr, Equiv.symm_apply_apply]
  have hres : ∀ {B W : SSet.{u + 1}} (j : W ⟶ (cylinderSub S : SSet.{u + 1}))
      (σ : B ⟶ (ihom (Δ[1] ⊗ T)).obj (algebraPresheaves k)),
      σ ≫ (pre (j ≫ (cylinderSub S).ι)).app _ = (σ ≫ q) ≫ (pre j).app _ := fun j σ => by
    rw [pre_map, NatTrans.comp_app, ← Category.assoc]
  refine ⟨τ, ρ, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← hend, hres, hτq, hτ₀]
  · rw [← hend, hres, hρq, hρ₀]
  · rw [← hend, hres, hτq, hτ₁]
  · rw [← hend, hres, hρq, hρ₁]
  · rw [← SSet.Subcomplex.lift_ι (Δ[1] ◁ S.ι) _, hres, hτq]
    exact hτS
  · rw [← SSet.Subcomplex.lift_ι (Δ[1] ◁ S.ι) _, hres, hρq]
    exact hρS
  · refine SSet.yonedaEquiv.injective ?_
    rw [htop', SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hZ₃]
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
      SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hr₁]
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hr₀]
    have h : τ.app _ (SSet.stdSimplex.obj₀Equiv.symm 3) =
        ((ihom (Δ[1] ⊗ T)).obj (algebraPresheaves k)).δ 0 el.edge := by
      rw [← hZe, ← SSet.yonedaEquiv.apply_symm_apply Z, ← SSet.stdSimplex.yonedaEquiv_δ_comp,
        ← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      refine congrArg (τ.app _) (SSet.stdSimplex.ext _ _ fun i => ?_)
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      rfl
    rw [h]
    exact (SSet.yonedaEquiv_const_one _).symm
  · rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, hZe]
    exact ⟨J.ofEq rfl⟩

/-- A family rigid over `S` with invertible comparison has a sweep to the rigid one. -/
theorem exists_sweep (e : T ⟶ trianglesUnder f) (hS : IsRigid (S.ι ≫ e))
    (hβ : ((ihom T).obj (algebraPresheaves k)).IsInvertibleEdge
      (SSet.yonedaEquiv (comparisonEdge ≫ prismDiagram e))) :
    ∃ (τ : (Δ[3] : SSet.{u + 1}) ⟶ (ihom (Δ[1] ⊗ T)).obj (algebraPresheaves k))
      (ρ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] ⊗ T)).obj (algebraPresheaves k)),
      (τ ≫ (pre (HomInitial.endMap 0 T)).app _ = topSimplex ≫ prismDiagram e ∧
        ρ ≫ (pre (HomInitial.endMap 0 T)).app _ = Prism.side ≫ prismDiagram e) ∧
      (τ ≫ (pre (HomInitial.endMap 1 T)).app _ =
          (SSet.stdSimplex.σ 2 ≫ topTriangle f) ≫ constFamilies T ∧
        ρ ≫ (pre (HomInitial.endMap 1 T)).app _ = topTriangle f ≫ constFamilies T) ∧
      (τ ≫ (pre (Δ[1] ◁ S.ι)).app _ =
          (SSet.stdSimplex.σ 2 ≫ topTriangle f) ≫ constFamilies _ ∧
        ρ ≫ (pre (Δ[1] ◁ S.ι)).app _ = topTriangle f ≫ constFamilies _) ∧
      SSet.stdSimplex.δ 3 ≫ τ = topTriangle f ≫ constFamilies _ ∧
      SSet.stdSimplex.δ 1 ≫ ρ = SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 ≫ τ ∧
      SSet.stdSimplex.δ 0 ≫ ρ = SSet.const (τ.app _ (SSet.stdSimplex.obj₀Equiv.symm 3)) ∧
      ((ihom (Δ[1] ⊗ T)).obj (algebraPresheaves k)).IsInvertibleEdge
        (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 0 ≫ τ)) := by
  rw [isRigid_iff_prismDiagram, prismDiagram_comp] at hS
  obtain ⟨hS₃, hS₂⟩ := hS
  have hconst : ∃ z, SSet.stdSimplex.δ (0 : Fin 3) ≫ topTriangle f ≫ constFamilies T =
      SSet.const z := ⟨(constFamilies T).app _ ((mapHom f).app _
        (SSet.stdSimplex.obj₀Equiv.symm 1)), by
    rw [topTriangle, Category.assoc, reassoc_of% δ_zero_σ_one, SSet.const_comp]
    rfl⟩
  have h := exists_sweep_of_diagram (S := S) (prismDiagram e) (topTriangle f ≫ constFamilies T)
    (row_zero_prismDiagram e) (exists_const_side e) hconst
    (by rw [hS₃]; simp only [Category.assoc, constFamilies_pre])
    (by rw [hS₂]; simp only [Category.assoc, constFamilies_pre]) hβ
  simpa only [Category.assoc, constFamilies_pre] using h

end DerivedGeometry.Cotangent

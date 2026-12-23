import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareZeroKernel
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroDerivationSquare
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CylinderFamilyGluing
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.PrismLifting

/-!
# The homotopy from the zero derivation to a family

When `f : A ⟶ B` is coCartesian for `π₀` and unramified on `π₀`, the square on `π₀` lifts: every
family under the triangle `A ⟶ B ⟶ B` receives a homotopy of diagrams on the prism from the zero
derivation, fixed on the top row and, on the bottom row, where the family is the zero derivation.

## Main results

* `DerivedGeometry.Cotangent.exists_zeroHomotopy`: the homotopy.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism
open SSet (σ_naturality_apply)

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k] {f : (animatedAlgebraMaps k) _⦋0⦌} {T : SSet.{u + 1}}

/-- The order of the factors in which the homotopy is lifted, seen from the prism. -/
def prismReorder (T : SSet.{u + 1}) : (Δ[1] : SSet.{u + 1}) ⊗ (prism ⊗ T) ⟶
    (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] ⊗ ((Δ[2] : SSet.{u + 1}) ⊗ T)) :=
  lift (snd _ _ ≫ fst _ _ ≫ snd _ _)
    (lift (fst _ _) (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)))

/-- The order of the factors of the square on `π₀`, seen from the lifting problem. -/
def squareReorder (Z : SSet.{u + 1}) :
    (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] ⊗ Z) ⟶ (Z ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (snd _ _ ≫ snd _ _) (snd _ _ ≫ fst _ _)) (fst _ _)

/-- The side over the source of a map, in the ends and the side over its range. -/
def rangeSide {Z Z' : SSet.{u + 1}} (j : Z' ⟶ Z) :
    (Δ[1] : SSet.{u + 1}) ⊗ Z' ⟶ (cylinderSub (SSet.Subcomplex.range j) : SSet.{u + 1}) :=
  (Δ[1] : SSet.{u + 1}) ◁ SSet.Subcomplex.toRange j ≫ cylinderSide _

theorem rangeSide_ι {Z Z' : SSet.{u + 1}} (j : Z' ⟶ Z) :
    rangeSide j ≫ (cylinderSub (SSet.Subcomplex.range j)).ι = (Δ[1] : SSet.{u + 1}) ◁ j :=
  rfl

/-- Maps on the ends and the side over a range are equal when they are on the ends and over the
source. -/
theorem cylinderSub_range_hom_ext {Z Z' W : SSet.{u + 1}} (j : Z' ⟶ Z)
    {φ ψ : (cylinderSub (SSet.Subcomplex.range j) : SSet.{u + 1}) ⟶ W}
    (h₀ : cylinderEnd _ 0 ≫ φ = cylinderEnd _ 0 ≫ ψ)
    (h₁ : cylinderEnd _ 1 ≫ φ = cylinderEnd _ 1 ≫ ψ)
    (h : rangeSide j ≫ φ = rangeSide j ≫ ψ) : φ = ψ := by
  refine cylinderSub_hom_ext _ h₀ h₁ ?_
  ext d ⟨t, _, y, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d)
    ((t, y) : ((Δ[1] : SSet.{u + 1}) ⊗ Z').obj d)

/-- Maps on the product of the interval with the ends and the side over a range are equal when
they are on the ends and over the source. -/
theorem whiskerLeft_cylinderSub_range_hom_ext {Z Z' W : SSet.{u + 1}} (j : Z' ⟶ Z)
    {φ ψ : (Δ[1] : SSet.{u + 1}) ⊗ (cylinderSub (SSet.Subcomplex.range j) : SSet.{u + 1}) ⟶ W}
    (h₀ : (Δ[1] : SSet.{u + 1}) ◁ cylinderEnd _ 0 ≫ φ = (Δ[1] : SSet.{u + 1}) ◁ cylinderEnd _ 0 ≫ ψ)
    (h₁ : (Δ[1] : SSet.{u + 1}) ◁ cylinderEnd _ 1 ≫ φ = (Δ[1] : SSet.{u + 1}) ◁ cylinderEnd _ 1 ≫ ψ)
    (h : (Δ[1] : SSet.{u + 1}) ◁ rangeSide j ≫ φ = (Δ[1] : SSet.{u + 1}) ◁ rangeSide j ≫ ψ) :
    φ = ψ := by
  refine curry_injective (cylinderSub_range_hom_ext j ?_ ?_ ?_) <;>
    rw [← curry_natural_left, ← curry_natural_left] <;> congr 1

/-- Two cylinders that agree over `j` are the two ends of a homotopy on the ends and the side over
the range of `j`, constant on the side. -/
theorem exists_endsFamily {X Z Z' : SSet.{u + 1}} (j : Z' ⟶ Z) (G₀ G₁ : Z ⊗ Δ[1] ⟶ X)
    (h : j ▷ (Δ[1] : SSet.{u + 1}) ≫ G₁ = j ▷ (Δ[1] : SSet.{u + 1}) ≫ G₀) :
    ∃ g : (Δ[1] : SSet.{u + 1}) ⊗ (cylinderSub (SSet.Subcomplex.range j) : SSet.{u + 1}) ⟶ X,
      (Δ[1] : SSet.{u + 1}) ◁ cylinderEnd _ 0 ≫ g = (β_ _ _).hom ≫ G₀ ∧
      (Δ[1] : SSet.{u + 1}) ◁ cylinderEnd _ 1 ≫ g = (β_ _ _).hom ≫ G₁ ∧
      (Δ[1] : SSet.{u + 1}) ◁ rangeSide j ≫ g =
        (Δ[1] : SSet.{u + 1}) ◁ (snd _ _ ≫ j) ≫ (β_ _ _).hom ≫ G₀ := by
  let S := SSet.Subcomplex.range j
  let g₀ : Z ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := curry ((β_ _ _).hom ≫ G₀)
  let g₁ : Z ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := curry ((β_ _ _).hom ≫ G₁)
  have hjg : j ≫ g₁ = j ≫ g₀ := by
    simp only [g₀, g₁, ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc, h]
  have hSg : S.ι ≫ g₀ = S.ι ≫ g₁ := by
    ext d ⟨_, y, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hjg d) y).symm
  obtain ⟨gl, hgl₀, hgl₁, hglS⟩ := HomInitial.exists_glue_ends S (snd _ _ ≫ S.ι ≫ g₀) g₀ g₁
    (by rw [lift_snd_assoc, Category.id_comp]) (by rw [lift_snd_assoc, Category.id_comp, hSg])
  have he₀ : cylinderEnd S 0 ≫ gl = g₀ := by
    ext d x
    exact hgl₀ d _ rfl
  have he₁ : cylinderEnd S 1 ≫ gl = g₁ := by
    ext d x
    exact hgl₁ d _ rfl
  have heS : cylinderSide S ≫ gl = snd _ _ ≫ S.ι ≫ g₀ := by
    ext d ⟨t, x⟩
    exact hglS d ((cylinderSide S).app d (t, x)) x.2
  refine ⟨uncurry gl, ?_, ?_, ?_⟩
  · rw [← uncurry_natural_left, he₀, uncurry_curry]
  · rw [← uncurry_natural_left, he₁, uncurry_curry]
  · rw [← uncurry_natural_left, rangeSide, Category.assoc, heS, whiskerLeft_snd_assoc,
      SSet.Subcomplex.toRange_ι_assoc, ← Category.assoc, uncurry_natural_left, uncurry_curry]

/-- **The homotopy from the zero derivation.** -/
theorem exists_zeroHomotopy
    (hcc : IsCoCartesianEdge (animatedAlgebras.piZero k)
      (SSet.yonedaEquiv (SSet.homOfVertex f)))
    (hu : (animatedAlgebras.piZeroMap
      (SSet.yonedaEquiv (SSet.homOfVertex f))).FormallyUnramified)
    (e : T ⟶ trianglesUnder f) (v₀ : (Δ[0] : SSet.{u + 1}) ⟶ T) (hv₀ : v₀ ≫ e = zeroVertex f) :
    ∃ K : (Δ[1] : SSet.{u + 1}) ⊗ (prism ⊗ T) ⟶ algebraPresheaves k,
      HomInitial.endMap 0 _ ≫ K = fst _ _ ≫ cornerMap ≫ mapHom f ∧
      HomInitial.endMap 1 _ ≫ K = prismFamily e ∧
      (Δ[1] : SSet.{u + 1}) ◁ (row 0 ▷ T) ≫ K = snd _ _ ≫ fst _ _ ≫ topTriangle f ∧
      (Δ[1] : SSet.{u + 1}) ◁ (row 1 ▷ (Δ[0] : SSet.{u + 1}) ≫ prism ◁ v₀) ≫ K =
        SSet.const ((animatedAlgebras.ι k).app _ (targetAlgebra f)) := by
  obtain ⟨H, hH⟩ := exists_algebraFamily e
  obtain ⟨v, hv, hvG, hvG', hvs⟩ := exists_piZeroSquare hu
    (fun X w hw x y => animatedAlgebras.mul_eq_zero_of_squareZeroProjection X w hw x y) hH
  have : SSet.Quasicategory (animatedAlgebras k) := quasicategory_fullSubcomplex _
  have hinner : SSet.InnerFibration (animatedAlgebras.piZero k) :=
    innerFibration_of_quasicategory_nerve.{u, u + 1}
      (X := animatedAlgebras k) (animatedAlgebras.piZero k)
  let Z : SSet.{u + 1} := (Δ[2] : SSet.{u + 1}) ⊗ T
  let j : (Δ[2] : SSet.{u + 1}) ⊗ (Δ[0] : SSet.{u + 1}) ⟶ Z := (Δ[2] : SSet.{u + 1}) ◁ v₀
  let S : Z.Subcomplex := SSet.Subcomplex.range j
  let G₀ : Z ⊗ Δ[1] ⟶ animatedAlgebras k := verticalCylinder (zeroFamily f T)
  let G₁ : Z ⊗ Δ[1] ⟶ animatedAlgebras k := verticalCylinder H
  obtain ⟨g, hge₀, hge₁, hgeS⟩ := exists_endsFamily j G₀ G₁
    ((whiskerRight_verticalCylinder v₀ H).trans
      ((congrArg verticalCylinder (whiskerLeft_algebraFamily hH v₀ hv₀)).trans
        (whiskerRight_verticalCylinder v₀ _).symm))
  have hstart : SSet.ι₀ ≫ G₁ = SSet.ι₀ ≫ G₀ := by
    rw [(ι_verticalCylinder _).1, (ι_verticalCylinder _).1, row_zero_algebraFamily hH]
  have hgw : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (cylinderSub S : SSet.{u + 1})) ≫
      g = (cylinderSub S).ι ≫ snd _ _ ≫ SSet.ι₀ ≫ G₀ := by
    refine cylinderSub_range_hom_ext j ?_ ?_ ?_
    · exact congrArg (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ ·) hge₀
    · exact (congrArg (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) ≫ ·) hge₁).trans
        hstart
    · exact congrArg (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ·) hgeS
  have hvj : (Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ j) ≫ squareReorder Z ≫ v =
      (Δ[1] : SSet.{u + 1}) ◁ (snd _ _ ≫ j) ≫ (β_ _ _).hom ≫ G₀ ≫ animatedAlgebras.piZero k := by
    rw [show (Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ j) ≫ squareReorder Z ≫ v =
      squareReorder _ ≫ ((j ▷ (Δ[1] : SSet.{u + 1})) ▷ (Δ[1] : SSet.{u + 1})) ≫ v from rfl,
      hvs v₀ hv₀]
    rfl
  have hgv : g ≫ animatedAlgebras.piZero k =
      (Δ[1] : SSet.{u + 1}) ◁ (cylinderSub S).ι ≫ squareReorder Z ≫ v := by
    refine whiskerLeft_cylinderSub_range_hom_ext j ?_ ?_ ?_
    · rw [reassoc_of% hge₀, ← hvG]
      rfl
    · rw [reassoc_of% hge₁, ← hvG']
      rfl
    · rw [reassoc_of% hgeS, ← whiskerLeft_comp_assoc, rangeSide_ι, hvj]
  have hwv : (snd _ _ ≫ SSet.ι₀ ≫ G₀ : (Δ[1] : SSet.{u + 1}) ⊗ Z ⟶ _) ≫ animatedAlgebras.piZero k =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ squareReorder Z ≫ v := by
    rw [← Category.assoc (lift _ _), show lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (𝟙 ((Δ[1] : SSet.{u + 1}) ⊗ Z)) ≫ squareReorder Z = (β_ _ _).hom ≫ SSet.ι₀ from rfl,
      Category.assoc (β_ _ _).hom, hv, Category.assoc, Category.assoc]
    rfl
  have hedge : ∀ (m : ℕ) (b : ((Δ[1] : SSet.{u + 1}) ⊗ Z) _⦋m + 1⦌),
      b ∈ ((Δ[1] : SSet.{u + 1}) ⊗ Z).nonDegenerate (m + 1) → b ∉ (cylinderSub S).obj (op ⦋m + 1⦌) →
      IsCoCartesianEdge (animatedAlgebras.piZero k) (SSet.yonedaEquiv
        (lift (𝟙 Δ[1]) (SSet.const (Y := (cylinderSub S : SSet.{u + 1}))
          ⟨((Δ[1] : SSet.{u + 1}) ⊗ Z).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b,
            mem_cylinderSub_zero S _⟩) ≫ g)) := by
    intro m b _ hb
    obtain ⟨s, z⟩ := b
    have hs : s ∉ (∂Δ[1] : (Δ[1] : SSet.{u + 1}).Subcomplex).obj (op ⦋m + 1⦌) := fun h =>
      hb ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
    have hs₀ : SSet.stdSimplex.asOrderHom s 0 = 0 := by
      have hs' : Function.Surjective (SSet.stdSimplex.asOrderHom s) := by
        by_contra h
        exact hs h
      obtain ⟨i, hi⟩ := hs' 0
      exact le_antisymm (((SSet.stdSimplex.asOrderHom s).monotone (Fin.zero_le i)).trans hi.le)
        (Fin.zero_le _)
    let z₀ : Z _⦋0⦌ := Z.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op z
    have hvert : (⟨((Δ[1] : SSet.{u + 1}) ⊗ Z).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op (s, z),
        mem_cylinderSub_zero S _⟩ : (cylinderSub S : SSet.{u + 1}) _⦋0⦌) =
          (cylinderEnd S 0).app _ z₀ :=
      Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => hs₀) rfl)
    rw [hvert, ← SSet.const_comp, ← Category.id_comp (𝟙 (Δ[1] : SSet.{u + 1})),
      ← lift_whiskerLeft_assoc, hge₀, Category.id_comp]
    have hval : SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const z₀) ≫
        (β_ _ _).hom ≫ G₀) = (SSet.homOfVertex f).app _ (cornerMap.app _
          (((Δ[2] : SSet.{u + 1}).σ 0 z₀.1, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :
            prism _⦋1⦌)) := by
      rw [show lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const z₀) ≫ (β_ _ _).hom ≫ G₀ =
        lift (SSet.const z₀) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ G₀ from rfl, component_eq_app_σ]
      rfl
    obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective z₀.1
    rw [hval, ← hi, cornerMap_vertical]
    by_cases h : i = 0
    · rw [if_pos h]
      exact hcc
    · rw [if_neg h, σ_naturality_apply]
      exact isCoCartesianEdge_σ hinner _
  obtain ⟨l, hl, hl₀, -⟩ := exists_lift_homotopy_zero (p := animatedAlgebras.piZero k)
    (cylinderSub S) (mem_cylinderSub_zero S) g (snd _ _ ≫ SSet.ι₀ ≫ G₀)
    (squareReorder Z ≫ v) hgw hgv hwv hedge
  have hends : ∀ (i : Fin 2) (G : Z ⊗ (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k),
      (Δ[1] : SSet.{u + 1}) ◁ cylinderEnd S i ≫ g = (β_ _ _).hom ≫ G →
      HomInitial.endMap i (prism ⊗ T) ≫ prismReorder T ≫ l ≫ animatedAlgebras.ι k =
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _) ≫ G ≫ animatedAlgebras.ι k := by
    intro i G hG
    rw [← hl, ← Category.assoc] at hG
    rw [show HomInitial.endMap i (prism ⊗ T) ≫ prismReorder T ≫ l ≫ animatedAlgebras.ι k =
      lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _)) ≫
        (((Δ[1] : SSet.{u + 1}) ◁ cylinderEnd S i ≫ (Δ[1] : SSet.{u + 1}) ◁ (cylinderSub S).ι) ≫
          l) ≫ animatedAlgebras.ι k from rfl, hG]
    rfl
  refine ⟨prismReorder T ≫ l ≫ animatedAlgebras.ι k, ?_, ?_, ?_, ?_⟩
  · rw [hends 0 G₀ hge₀, ← zeroFamily_ι]
    rfl
  · rw [hends 1 G₁ hge₁, ← hH]
    rfl
  · rw [show (Δ[1] : SSet.{u + 1}) ◁ (row 0 ▷ T) ≫ prismReorder T ≫ l ≫ animatedAlgebras.ι k =
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l) ≫ animatedAlgebras.ι k
        from rfl, hl₀, topTriangle, mapHom_eq, ← row_zero_cornerMap]
    rfl
  · have h := row_one_cornerMap.{u} =≫ mapHom f
    rw [Category.assoc, const_one_mapHom, mapHom_eq] at h
    rw [show (Δ[1] : SSet.{u + 1}) ◁ (row 1 ▷ (Δ[0] : SSet.{u + 1}) ≫ prism ◁ v₀) ≫
        prismReorder T ≫ l ≫ animatedAlgebras.ι k =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        (Δ[1] : SSet.{u + 1}) ◁ rangeSide j ≫ (Δ[1] : SSet.{u + 1}) ◁ (cylinderSub S).ι ≫
          l ≫ animatedAlgebras.ι k from rfl, reassoc_of% hl, reassoc_of% hgeS]
    exact (congrArg ((snd (Δ[1] : SSet.{u + 1}) _ ≫ fst (Δ[2] : SSet.{u + 1}) _) ≫ ·) h).trans
      (SSet.comp_const _ _)

end DerivedGeometry.Cotangent

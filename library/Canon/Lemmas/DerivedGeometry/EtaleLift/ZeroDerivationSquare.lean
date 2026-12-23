import Canon.DerivedGeometry.Etale
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.PrismDiagram
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroDerivationVertex
import Canon.Lemmas.InfinityCat.CylinderComparison
import Mathlib.RingTheory.Unramified.Basic

/-!
# The square on `π₀` between the zero derivation and a family of derivations

Let `f : A ⟶ B` be unramified on `π₀`.  On `π₀` every family under the triangle `A ⟶ B ⟶ B` is
compared with the zero derivation: maps from `π₀ B` to `π₀ (B' ⊕ M')` that agree on `π₀ A` and
after the projection to `π₀ B'` are equal, as the kernel of that projection squares to zero.

## Main results

* `DerivedGeometry.Cotangent.exists_piZeroSquare`: the square of cylinders on `π₀`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat

noncomputable section

namespace DerivedGeometry.Cotangent

open Prism
open SSet (σ_naturality_apply)

variable {k : Type u} [CommRing k] {f : (animatedAlgebraMaps k) _⦋0⦌} {T : SSet.{u + 1}}

/-- Morphisms out of the target of an unramified one agree when they do on its source and up to a
square-zero kernel. -/
theorem eq_of_unramified {R S P Q : CommAlgCat.{u} k} {a : R ⟶ S} {b : P ⟶ Q}
    (ha : a.hom.toRingHom.FormallyUnramified)
    (hb : ∀ x y, b.hom x = 0 → b.hom y = 0 → x * y = 0) {g g' : S ⟶ P} (h : a ≫ g = a ≫ g')
    (h' : g ≫ b = g' ≫ b) : g = g' := by
  algebraize [a.hom.toRingHom, g.hom.toRingHom.comp a.hom.toRingHom]
  let I : Ideal P := RingHom.ker b.hom.toRingHom
  have hI : I ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    exact fun x hx y hy => Ideal.mem_bot.2 (hb x y hx hy)
  let φ : (S : Type u) →ₐ[R] P := { g.hom.toRingHom with commutes' := fun _ => rfl }
  let φ' : (S : Type u) →ₐ[R] P :=
    { g'.hom.toRingHom with commutes' := fun r => (congrArg (fun m : R ⟶ P => m.hom r) h).symm }
  have e : φ = φ' := Algebra.FormallyUnramified.comp_injective I hI (AlgHom.ext fun s =>
    Ideal.Quotient.eq.2 (show b.hom (g.hom s - g'.hom s) = 0 by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun m : S ⟶ Q => m.hom s) h'))
  exact CommAlgCat.hom_ext (AlgHom.ext fun s => DFunLike.congr_fun e s)

/-- The long edge of a square-zero triangle is degenerate. -/
theorem homOfVertex_squareZeroTriangle_longEdge (X : (animatedModules k) _⦋0⦌) :
    (SSet.homOfVertex ((squareZeroTriangle k).app _ X)).app _
        (SSet.stdSimplex.edge.{u + 1} 2 0 2 (by decide)) =
      (algebraPresheaves k).σ 0
        ((animatedAlgebras.ι k).app _ ((animatedModules.toAlgebra k).app _ X)) := by
  have h := congrArg (fun g => SSet.homOfVertex (g.app (op ⦋0⦌) X)) (squareZeroTriangle_edge k)
  simp only [NatTrans.comp_app_apply, SSet.homOfVertex_pre_app_vertex] at h
  have h' := congrArg (fun g : (Δ[1] : SSet.{u + 1}) ⟶ algebraPresheaves k =>
    g.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 _))) h
  refine Eq.trans ?_ (h'.trans ?_)
  · exact congrArg _ (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
  · rw [show (curry (snd _ _) : algebraPresheaves k ⟶ _) = constFamilies (Δ[1] : SSet.{u + 1}) from
      rfl, homOfVertex_constFamilies]
    refine Eq.trans ?_ (SSet.yonedaEquiv_const_one _)
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]

/-- The vertical cylinder of a diagram on the prism. -/
abbrev verticalCylinder {C : SSet.{u + 1}} (H : prism ⊗ T ⟶ C) :
    ((Δ[2] : SSet.{u + 1}) ⊗ T) ⊗ Δ[1] ⟶ C :=
  (α_ _ _ _).hom ≫ shuffle T ≫ H

theorem whiskerRight_verticalCylinder {C T' : SSet.{u + 1}} (i : T' ⟶ T) (H : prism ⊗ T ⟶ C) :
    ((Δ[2] : SSet.{u + 1}) ◁ i) ▷ (Δ[1] : SSet.{u + 1}) ≫ verticalCylinder H =
      verticalCylinder (prism ◁ i ≫ H) :=
  rfl

theorem ι_verticalCylinder {C : SSet.{u + 1}} (H : prism ⊗ T ⟶ C) :
    SSet.ι₀ ≫ verticalCylinder H = row 0 ▷ T ≫ H ∧
      SSet.ι₁ ≫ verticalCylinder H = row 1 ▷ T ≫ H :=
  ⟨rfl, rfl⟩

variable (f T) in
/-- The constant family of the zero derivation, as animated algebras. -/
abbrev zeroFamily : prism ⊗ T ⟶ animatedAlgebras k :=
  fst _ _ ≫ cornerMap ≫ SSet.homOfVertex f

theorem zeroFamily_ι : zeroFamily f T ≫ animatedAlgebras.ι k = fst _ _ ≫ cornerMap ≫ mapHom f := by
  rw [mapHom_eq, Category.assoc, Category.assoc]

/-- The top rows of a family and of the zero derivation agree. -/
theorem row_zero_algebraFamily {e : T ⟶ trianglesUnder f}
    {H : prism ⊗ T ⟶ animatedAlgebras k} (hH : H ≫ animatedAlgebras.ι k = prismFamily e) :
    row 0 ▷ T ≫ H = row 0 ▷ T ≫ zeroFamily f T := by
  rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
  change (row 0 ▷ T ≫ H) ≫ animatedAlgebras.ι k = (row 0 ▷ T ≫ zeroFamily f T) ≫ animatedAlgebras.ι k
  rw [Category.assoc, Category.assoc, hH, zeroFamily_ι, row_zero_prismFamily,
    whiskerRight_fst_assoc, reassoc_of% row_zero_cornerMap, topTriangle]

/-- At a vertex where a family is the zero derivation its diagram is that of the latter. -/
theorem whiskerLeft_algebraFamily {e : T ⟶ trianglesUnder f}
    {H : prism ⊗ T ⟶ animatedAlgebras k} (hH : H ≫ animatedAlgebras.ι k = prismFamily e)
    (v : (Δ[0] : SSet.{u + 1}) ⟶ T) (hv : v ≫ e = zeroVertex f) :
    prism ◁ v ≫ H = prism ◁ v ≫ zeroFamily f T := by
  rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
  change (prism ◁ v ≫ H) ≫ animatedAlgebras.ι k = (prism ◁ v ≫ zeroFamily f T) ≫ animatedAlgebras.ι k
  rw [Category.assoc, Category.assoc, hH, ← prismFamily_comp, hv, prismFamily_zeroVertex,
    zeroFamily_ι, whiskerLeft_fst_assoc]

/-- The last vertex of the column of a vertex of `Δ[2] ⊗ T`. -/
def lastVertex (z : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌) : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌ :=
  (SSet.stdSimplex.obj₀Equiv.symm 2, z.2)

/-- The edge to the last vertex of the column. -/
def toLastVertex (z : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌) : SSet.Edge z (lastVertex z) :=
  SSet.Edge.mk ((SSet.stdSimplex.edge.{u + 1} 2 (SSet.stdSimplex.obj₀Equiv z.1) 2 (Fin.le_last _),
      T.σ 0 z.2) : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋1⦌)
    (Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (SSet.δ_comp_σ_succ_apply 0 z.2))
    (Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (SSet.δ_comp_σ_self_apply 0 z.2))

theorem exists_lastEdge {z z' : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌} (e : SSet.Edge z z') :
    ∃ e' : SSet.Edge (lastVertex z) (lastVertex z'),
      ∀ φ : (Δ[2] : SSet.{u + 1}) ⊗ T ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}),
        edgeHom.{u + 1, u} φ e ≫ edgeHom.{u + 1, u} φ (toLastVertex z') =
          edgeHom.{u + 1, u} φ (toLastVertex z) ≫ edgeHom.{u + 1, u} φ e' := by
  have h₁ : T.δ 1 e.edge.2 = z.2 :=
    congrArg (fun x : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌ => x.2) e.src_eq
  have h₁' : T.δ 0 e.edge.2 = z'.2 :=
    congrArg (fun x : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌ => x.2) e.tgt_eq
  have h₂ : (SSet.stdSimplex.asOrderHom e.edge.1 0, SSet.stdSimplex.asOrderHom e.edge.1 1) =
      (SSet.stdSimplex.obj₀Equiv z.1, SSet.stdSimplex.obj₀Equiv z'.1) :=
    Prod.ext (congrArg (fun x : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌ =>
      SSet.stdSimplex.obj₀Equiv x.1) e.src_eq) (congrArg (fun x : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌ =>
      SSet.stdSimplex.obj₀Equiv x.1) e.tgt_eq)
  let i := SSet.stdSimplex.obj₀Equiv z.1
  let i' := SSet.stdSimplex.obj₀Equiv z'.1
  have hii : i ≤ i' := (congrArg Prod.fst h₂).ge.trans
    (((SSet.stdSimplex.asOrderHom e.edge.1).monotone (Fin.zero_le 1)).trans
      (congrArg Prod.snd h₂).le)
  let d : SSet.Edge z (lastVertex z') :=
    SSet.Edge.mk ((SSet.stdSimplex.edge.{u + 1} 2 i 2 (Fin.le_last _), e.edge.2) :
        ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋1⦌)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl) h₁)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl) h₁')
  let e' : SSet.Edge (lastVertex z) (lastVertex z') :=
    SSet.Edge.mk ((SSet.stdSimplex.edge.{u + 1} 2 2 2 le_rfl, e.edge.2) :
        ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋1⦌)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl) h₁)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl) h₁')
  have t₁ : SSet.Edge.CompStruct e (toLastVertex z') d := by
    refine SSet.Edge.CompStruct.mk ((SSet.stdSimplex.triangle.{u + 1} i i' 2 hii (Fin.le_last _),
        T.σ 1 e.edge.2) : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋2⦌) ?_ ?_ ?_
    · refine Prod.ext (SSet.stdSimplex.ext _ _ fun j => ?_) (SSet.δ_comp_σ_succ_apply 1 _)
      fin_cases j
      exacts [(congrArg Prod.fst h₂).symm, (congrArg Prod.snd h₂).symm]
    · refine Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl) ?_
      exact (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans
        (congrArg (T.σ 0) h₁')
    · exact Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
        (SSet.δ_comp_σ_self_apply 1 _)
  have t₂ : SSet.Edge.CompStruct (toLastVertex z) e' d := by
    refine SSet.Edge.CompStruct.mk ((SSet.stdSimplex.triangle.{u + 1} i 2 2 (Fin.le_last _) le_rfl,
        T.σ 0 e.edge.2) : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋2⦌) ?_ ?_ ?_
    · refine Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl) ?_
      exact (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans
        (congrArg (T.σ 0) h₁)
    · exact Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
        (SSet.δ_comp_σ_self_apply 0 _)
    · exact Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
        (SSet.δ_comp_σ_succ_apply 0 _)
  exact ⟨e', fun φ => (nerve.homEquiv_comp (t₁.map φ)).trans (nerve.homEquiv_comp (t₂.map φ)).symm⟩

/-- Degenerate simplices of a nerve are isomorphisms. -/
theorem isIso_hom_σ {D : Type (u + 1)} [Category.{u} D] (x : (nerve D : SSet.{u + 1}) _⦋0⦌) :
    IsIso (ComposableArrows.hom ((nerve D : SSet.{u + 1}).σ 0 x)) := by
  have key : ∀ (a b : Fin 1) (m : a ⟶ b), IsIso (x.map m) := fun a b m => by
    obtain rfl := Subsingleton.elim a b
    obtain rfl := Subsingleton.elim m (𝟙 a)
    erw [CategoryTheory.Functor.map_id]
    infer_instance
  exact key _ _ _

/-- The value of a family of triangles at a simplex over one of its vertices. -/
theorem uncurry_app_degenerate {X Y : SSet.{u + 1}} (g : T ⟶ (ihom X).obj Y) (t : T _⦋0⦌)
    (x : X _⦋1⦌) : (uncurry g).app _ ((x, T.σ 0 t) : (X ⊗ T) _⦋1⦌) =
      (SSet.homOfVertex (g.app _ t)).app _ x := by
  have h : SSet.homOfVertex (g.app _ t) = lift (𝟙 X) (SSet.const t) ≫ uncurry g := by
    rw [SSet.homOfVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, lift_whiskerLeft_assoc,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [h]
  exact congrArg (fun s => (uncurry g).app (op ⦋1⦌) ((x, s) : (X ⊗ T) _⦋1⦌))
    (congrArg (fun φ => T.map φ t) (congrArg Quiver.Hom.op
      (Subsingleton.elim (SimplexCategory.σ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))))

/-- The edge of `Δ[1]` under a vertical edge of the prism by the corner map. -/
theorem cornerMap_vertical (i : Fin 3) :
    cornerMap.{u}.app _ (((Δ[2] : SSet.{u + 1}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm i),
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) : prism _⦋1⦌) =
      if i = 0 then SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))
        else (Δ[1] : SSet.{u + 1}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  fin_cases i <;> exact SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl

/-- An isomorphism of algebras is formally unramified. -/
theorem formallyUnramified_of_isIso {R S : CommAlgCat.{u} k} (g : R ⟶ S) [IsIso g] :
    g.hom.toRingHom.FormallyUnramified :=
  RingHom.FormallyUnramified.of_surjective (ConcreteCategory.bijective_of_isIso g).surjective

/-- The components of the zero derivation on `π₀` are `π₀ f` and isomorphisms. -/
theorem componentHom_zeroFamily
    (hu : (animatedAlgebras.piZeroMap
      (SSet.yonedaEquiv (SSet.homOfVertex f))).FormallyUnramified)
    (z : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌) :
    (componentHom.{u + 1, u} (verticalCylinder (zeroFamily f T) ≫ animatedAlgebras.piZero k)
        z).hom.toRingHom.FormallyUnramified ∧
      (SSet.stdSimplex.obj₀Equiv z.1 ≠ 0 → IsIso (componentHom.{u + 1, u}
        (verticalCylinder (zeroFamily f T) ≫ animatedAlgebras.piZero k) z)) := by
  obtain ⟨x, t⟩ := z
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  have hb : ∀ y, cornerMap.{u}.app _ (((Δ[2] : SSet.{u + 1}).σ 0
        (SSet.stdSimplex.obj₀Equiv.symm i), SSet.yonedaEquiv (𝟙 _)) : prism _⦋1⦌) = y →
      (verticalCylinder (zeroFamily f T) ≫ animatedAlgebras.piZero k).app _
          (((Δ[2] : SSet.{u + 1}) ⊗ T).σ 0 (SSet.stdSimplex.obj₀Equiv.symm i, t),
            SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) =
        (animatedAlgebras.piZero k).app _ ((SSet.homOfVertex f).app _ y) := by
    rintro y rfl
    rfl
  have hb' := hb _ (cornerMap_vertical i)
  by_cases hi : i = 0
  · rw [if_pos hi] at hb'
    refine ⟨?_, fun h => absurd ((Equiv.apply_symm_apply _ i).trans hi) h⟩
    exact componentHom_induction.{u + 1, u}
      (P := fun {X Y : CommAlgCat.{u} k} (g : X ⟶ Y) => g.hom.toRingHom.FormallyUnramified)
      _ _ _ hb' hu
  · rw [if_neg hi, σ_naturality_apply (SSet.homOfVertex f),
      σ_naturality_apply (animatedAlgebras.piZero k)] at hb'
    have hiso := componentHom_induction.{u + 1, u}
      (P := fun {X Y : CommAlgCat.{u} k} (g : X ⟶ Y) => IsIso g) _ _ _ hb' (isIso_hom_σ _)
    exact ⟨formallyUnramified_of_isIso _, fun _ => hiso⟩

/-- On `π₀` the edges to the last vertices of the square-zero triangles of a family have square
zero kernels, and are isomorphisms from the first and the last vertices. -/
theorem edgeHom_algebraFamily
    (hker : ∀ (X : (animatedModules k) _⦋0⦌) (w : (animatedAlgebras k) _⦋1⦌),
      (animatedAlgebras.ι k).app _ w = (SSet.homOfVertex ((squareZeroTriangle k).app _ X)).app _
        (SSet.stdSimplex.edge.{u + 1} 2 1 2 (by decide)) →
      ∀ x y, animatedAlgebras.piZeroMap w x = 0 → animatedAlgebras.piZeroMap w y = 0 → x * y = 0)
    {e : T ⟶ trianglesUnder f} {H : prism ⊗ T ⟶ animatedAlgebras k}
    (hH : H ≫ animatedAlgebras.ι k = prismFamily e) (z : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌) :
    (∀ x y, (edgeHom.{u + 1, u} (SSet.ι₁ ≫ verticalCylinder H ≫ animatedAlgebras.piZero k)
          (toLastVertex z)).hom x = 0 →
        (edgeHom.{u + 1, u} (SSet.ι₁ ≫ verticalCylinder H ≫ animatedAlgebras.piZero k)
          (toLastVertex z)).hom y = 0 → x * y = 0) ∧
      (SSet.stdSimplex.obj₀Equiv z.1 ≠ 1 → IsIso (edgeHom.{u + 1, u}
        (SSet.ι₁ ≫ verticalCylinder H ≫ animatedAlgebras.piZero k) (toLastVertex z))) := by
  obtain ⟨x, t⟩ := z
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
  have hrow : ∀ y : (Δ[2] : SSet.{u + 1}) _⦋1⦌,
      (animatedAlgebras.ι k).app _ ((row 1 ▷ T ≫ H).app _ (y, T.σ 0 t)) =
        (SSet.homOfVertex ((squareZeroTriangle k).app _ ((pairOf e).app _ t))).app _ y := by
    intro y
    have h : (row 1 ▷ T ≫ H) ≫ animatedAlgebras.ι k =
        uncurry (pairOf e ≫ squareZeroTriangle k) := by
      rw [Category.assoc, hH, row_one_prismFamily]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
      ((y, T.σ 0 t) : ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋1⦌)).trans ?_
    rw [uncurry_app_degenerate, NatTrans.comp_app_apply]
  let w : (animatedAlgebras k) _⦋1⦌ := (row 1 ▷ T ≫ H).app _
    (SSet.stdSimplex.edge.{u + 1} 2 i 2 (Fin.le_last _), T.σ 0 t)
  have hb : (SSet.ι₁ ≫ verticalCylinder H ≫ animatedAlgebras.piZero k).app _
      (toLastVertex ((SSet.stdSimplex.obj₀Equiv.symm i, t) :
        ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋0⦌)).edge = (animatedAlgebras.piZero k).app _ w :=
    congrArg (fun j => (animatedAlgebras.piZero k).app _ ((row 1 ▷ T ≫ H).app _
      ((SSet.stdSimplex.edge.{u + 1} 2 j 2 (Fin.le_last _), T.σ 0 t) :
        ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋1⦌))) (Equiv.apply_symm_apply _ i)
  by_cases hi : i = 1
  · subst hi
    refine ⟨?_, fun h => absurd (Equiv.apply_symm_apply _ _) h⟩
    exact edgeHom_induction.{u + 1, u} (P := fun {X Y : CommAlgCat.{u} k} (g : X ⟶ Y) =>
      ∀ x y, g.hom x = 0 → g.hom y = 0 → x * y = 0) _ _ _ hb (hker _ w (hrow _))
  · obtain ⟨v, hv⟩ : ∃ v, w = (animatedAlgebras k).σ 0 v := by
      obtain rfl | rfl : i = 0 ∨ i = 2 :=
        (by decide : ∀ j : Fin 3, j ≠ 1 → j = 0 ∨ j = 2) i hi
      · have hinj : Function.Injective ((animatedAlgebras.ι k).app (op ⦋1⦌)) :=
          fun a b h => Subtype.ext h
        refine ⟨(animatedModules.toAlgebra k).app _ ((pairOf e).app _ t), hinj ?_⟩
        refine ((hrow _).trans (homOfVertex_squareZeroTriangle_longEdge _)).trans ?_
        exact (σ_naturality_apply (animatedAlgebras.ι k) 0 _).symm
      · refine ⟨(row 1 ▷ T ≫ H).app _ (SSet.stdSimplex.obj₀Equiv.symm 2, t),
          Eq.trans ?_ (σ_naturality_apply (row 1 ▷ T ≫ H) 0 _)⟩
        exact congrArg ((row 1 ▷ T ≫ H).app (op ⦋1⦌)) (show
          ((SSet.stdSimplex.edge.{u + 1} 2 2 2 (Fin.le_last _), T.σ 0 t) :
              ((Δ[2] : SSet.{u + 1}) ⊗ T) _⦋1⦌) =
            ((Δ[2] : SSet.{u + 1}) ⊗ T).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 2, t) from
          Prod.ext (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl) rfl)
    rw [hv, σ_naturality_apply (animatedAlgebras.piZero k)] at hb
    have hiso := edgeHom_induction.{u + 1, u}
      (P := fun {X Y : CommAlgCat.{u} k} (g : X ⟶ Y) => IsIso g) _ _ _ hb (isIso_hom_σ _)
    refine ⟨fun x y hx _ => ?_, fun _ => hiso⟩
    rw [(map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).injective).1 hx, zero_mul]

/-- **The square on `π₀`.**  For `f` unramified on `π₀` the cylinders on `π₀` of a family and of
the zero derivation bound a square, constant where the family is the zero derivation. -/
theorem exists_piZeroSquare
    (hu : (animatedAlgebras.piZeroMap
      (SSet.yonedaEquiv (SSet.homOfVertex f))).FormallyUnramified)
    (hker : ∀ (X : (animatedModules k) _⦋0⦌) (w : (animatedAlgebras k) _⦋1⦌),
      (animatedAlgebras.ι k).app _ w = (SSet.homOfVertex ((squareZeroTriangle k).app _ X)).app _
        (SSet.stdSimplex.edge.{u + 1} 2 1 2 (by decide)) →
      ∀ x y, animatedAlgebras.piZeroMap w x = 0 → animatedAlgebras.piZeroMap w y = 0 → x * y = 0)
    {e : T ⟶ trianglesUnder f} {H : prism ⊗ T ⟶ animatedAlgebras k}
    (hH : H ≫ animatedAlgebras.ι k = prismFamily e) :
    ∃ v : (((Δ[2] : SSet.{u + 1}) ⊗ T) ⊗ Δ[1]) ⊗ Δ[1] ⟶
        (nerve (CommAlgCat.{u} k) : SSet.{u + 1}),
      SSet.ι₀ ≫ v = fst _ _ ≫ SSet.ι₀ ≫ verticalCylinder (zeroFamily f T) ≫
        animatedAlgebras.piZero k ∧
      SSet.ι₀ ▷ Δ[1] ≫ v = verticalCylinder (zeroFamily f T) ≫ animatedAlgebras.piZero k ∧
      SSet.ι₁ ▷ Δ[1] ≫ v = verticalCylinder H ≫ animatedAlgebras.piZero k ∧
      ∀ t : (Δ[0] : SSet.{u + 1}) ⟶ T, t ≫ e = zeroVertex f →
        (((Δ[2] : SSet.{u + 1}) ◁ t) ▷ Δ[1]) ▷ Δ[1] ≫ v =
          fst _ (Δ[1] : SSet.{u + 1}) ▷ Δ[1] ≫ ((Δ[2] : SSet.{u + 1}) ◁ t) ▷ Δ[1] ≫
            verticalCylinder (zeroFamily f T) ≫ animatedAlgebras.piZero k := by
  let π : animatedAlgebras k ⟶ (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) := animatedAlgebras.piZero k
  let G := verticalCylinder (zeroFamily f T) ≫ π
  let G' := verticalCylinder H ≫ π
  have h₀ : SSet.ι₀ ≫ G' = SSet.ι₀ ≫ G := by
    change (SSet.ι₀ ≫ verticalCylinder H) ≫ π = (SSet.ι₀ ≫ verticalCylinder (zeroFamily f T)) ≫ π
    rw [(ι_verticalCylinder _).1, (ι_verticalCylinder _).1, row_zero_algebraFamily hH]
  have hG := componentHom_zeroFamily (T := T) hu
  have hL := edgeHom_algebraFamily hker hH
  obtain ⟨v, hv₀, hvG, hvG', hvj⟩ := exists_comparisonSquare.{u + 1, u} h₀ lastVertex toLastVertex
    exists_lastEdge (fun z => (hG (lastVertex z)).2 (show SSet.stdSimplex.obj₀Equiv
      (SSet.stdSimplex.obj₀Equiv.{u + 1}.symm (2 : Fin 3)) ≠ 0 by rw [Equiv.apply_symm_apply]; decide))
    (fun z => by
      by_cases hz : SSet.stdSimplex.obj₀Equiv z.1 = 0
      · exact Or.inr ((hL z).2 (by rw [hz]; decide))
      · exact Or.inl ((hG z).2 hz))
    (fun z z' g g' hg hg' => eq_of_unramified (hG z).1 (hL z').1 hg hg')
  refine ⟨v, hv₀, hvG, hvG', fun t ht => ?_⟩
  have hj : ((Δ[2] : SSet.{u + 1}) ◁ t) ▷ Δ[1] ≫ G' = ((Δ[2] : SSet.{u + 1}) ◁ t) ▷ Δ[1] ≫ G := by
    refine (Category.assoc _ (verticalCylinder H) π).symm.trans
      (Eq.trans ?_ (Category.assoc _ (verticalCylinder (zeroFamily f T)) π))
    exact congrArg (· ≫ π) ((whiskerRight_verticalCylinder t H).trans
      ((congrArg verticalCylinder (whiskerLeft_algebraFamily hH t ht)).trans
        (whiskerRight_verticalCylinder t _).symm))
  exact hvj _ hj fun w => ⟨(SSet.stdSimplex.obj₀Equiv.symm 2, w.2),
    (SSet.stdSimplex.edge.{u + 1} 2 (SSet.stdSimplex.obj₀Equiv w.1) 2 (Fin.le_last _),
      (Δ[0] : SSet.{u + 1}).σ 0 w.2), rfl,
    Prod.ext rfl (σ_naturality_apply t 0 w.2)⟩

end DerivedGeometry.Cotangent

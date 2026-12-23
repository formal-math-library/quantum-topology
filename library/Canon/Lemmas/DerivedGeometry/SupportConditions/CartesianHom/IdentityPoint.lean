import Canon.DerivedGeometry.Atlas
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.ClassicalPoints
import Canon.Lemmas.InfinityCat.AltSliceConservative

/-!
# The identity point of the affine of a point

The affine of a point `y` of a prestack is the slice under `y`.  The map of one of its points to
the nerve of a category is the image of an edge from the identity.

## Main definitions

* `DerivedGeometry.identityPoint`

## Main results

* `DerivedGeometry.slicePointEdge_hom`: the map of a point of the affine of a point.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat (IsStronglyInitial altSlice squareEdge squareComp)
open InfinityCat.NerveEdge

noncomputable section

namespace InfinityCat

variable {X : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C] (G : X ⟶ nerve C)

/-- A map to the nerve of a category sends edges out of strongly initial vertices to composable
maps. -/
theorem IsStronglyInitial.hom_map_comp {x y z : X _⦋0⦌} (hx : IsStronglyInitial x) (a : Edge x y)
    (b : Edge y z) (c : Edge x z) : hom (a.map G) ≫ hom (b.map G) = hom (c.map G) := by
  obtain ⟨t⟩ := hx.nonempty_compStruct a b c
  exact hom_comp (t.map G)

end InfinityCat

namespace DerivedGeometry

/-- The total space of a prestack is a quasicategory. -/
theorem Prestack.quasicategory_points {k : Type u} [CommRing k] (Y : Prestack k) :
    SSet.Quasicategory Y.points :=
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  SSet.quasicategory_of_innerFibration Y.proj

variable {Y : SSet.{u + 1}} {C : Type (u + 1)} [Category.{u} C] (G : Y ⟶ nerve C)

/-- Equal maps up to transports at both ends differ by a transport. -/
private theorem eq_eqToHom_comp {W A A' B B' : C} {f : A ⟶ B} {g : A' ⟶ B} {p : W = A}
    {p' : W = A'} {r : B = B'} {r' : B = B'}
    (h : eqToHom p ≫ f ≫ eqToHom r = eqToHom p' ≫ g ≫ eqToHom r') (e : A = A') :
    f = eqToHom e ≫ g := by
  subst p p' r
  simpa using h

/-- The identity point of the affine of `y`. -/
abbrev identityPoint (y : Y _⦋0⦌) : (altSlice (const y : Δ[0] ⟶ Y)) _⦋0⦌ :=
  InfinityCat.altSlice.coconeVertexOf (p := (const y : Δ[0] ⟶ Y)) (const y) y
    (SSet.comp_const _ _) (SSet.comp_const _ _)

/-- The map of a point of the affine of `y` is the image of an edge from the identity. -/
theorem slicePointEdge_hom {y : Y _⦋0⦌} {x : (altSlice (const y : Δ[0] ⟶ Y)) _⦋0⦌}
    (ω : Edge (identityPoint y) x) :
    hom ((slicePointEdge x).map G) =
      eqToHom (congrArg (fun z => obj (G.app _ z)) (SSet.yonedaEquiv_const y).symm) ≫
        hom ((ω.map (altSlice.forget (const y : Δ[0] ⟶ Y))).map G) := by
  let ψ : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶ Y :=
    lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (fst _ _)) (snd _ _) ≫ ω.edge.1.1
  have hb : ((squareEdge 0 0 1 0 (Fin.zero_le _) le_rfl).map ψ).edge = Y.σ 0 y := by
    have := congrFun (congrArg (fun r : (Δ[0] ⊗ Δ[1] : SSet.{u + 1}) ⟶ Y ↦
      (r.app (op ⦋1⦌) : _ → _)) ω.edge.2.1)
        ((Δ[0] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm 0), stdSimplex.edge 1 0 1 (by simp))
    refine Eq.trans ?_ (this.trans (InfinityCat.const_app_edge _ _))
    exact congrArg (ω.edge.1.1.app (op ⦋1⦌)) (Prod.ext (Prod.ext
      (SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _) rfl)
        (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl))
  have hside : ∀ (r : Fin 2) (z : (altSlice (const y : Δ[0] ⟶ Y)) _⦋0⦌)
      (_ : (altSlice (const y : Δ[0] ⟶ Y)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op ω.edge = z),
      ((squareEdge r 0 r 1 le_rfl (Fin.zero_le _)).map ψ).edge = (slicePointEdge z).edge := by
    rintro r z rfl
    refine congrArg (ω.edge.1.1.app _) (Prod.ext (Prod.ext ?_ ?_) ?_)
    · exact SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
    · exact SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl
    · exact SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl
  have ht : ((squareEdge 0 1 1 1 (Fin.zero_le _) le_rfl).map ψ).edge =
      (ω.map (altSlice.forget (const y : Δ[0] ⟶ Y))).edge := by
    have := congrFun (congrArg (fun r : (Δ[0] ⊗ Δ[1] : SSet.{u + 1}) ⟶ Y ↦
      (r.app (op ⦋1⦌) : _ → _)) ω.edge.2.2)
        ((Δ[0] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm 0), stdSimplex.edge 1 0 1 (by simp))
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg (ω.edge.1.1.app (op ⦋1⦌)) (Prod.ext (Prod.ext
        (SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _) rfl)
          (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl))
    · exact congrArg (ω.edge.1.2.app (op ⦋1⦌)) (SSet.stdSimplex.ext _ _ fun a ↦ by fin_cases a <;> rfl)
  have hs₀ : ((squareEdge 0 0 0 1 le_rfl (Fin.zero_le _)).map ψ).edge = Y.σ 0 y := by
    refine (hside 0 (identityPoint y) ?_).trans ?_
    · refine (congrArg (fun φ ↦ (altSlice _).map φ ω.edge) (congrArg Quiver.Hom.op
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦ ?_))))).trans ω.src_eq
      fin_cases a
      rfl
    · change SSet.yonedaEquiv (_ ≫ (fst (Δ[0] : SSet.{u + 1}) Δ[0] ▷ Δ[1]) ≫ SSet.const y) = _
      rw [SSet.comp_const, SSet.comp_const]
      exact InfinityCat.const_app_edge y (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))
  have hs₁ : ((squareEdge 1 0 1 1 le_rfl (Fin.zero_le _)).map ψ).edge =
      (slicePointEdge x).edge := hside 1 x <| by
    refine (congrArg (fun φ ↦ (altSlice _).map φ ω.edge) (congrArg Quiver.Hom.op
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦ ?_))))).trans ω.tgt_eq
    fin_cases a
    rfl
  have ends : ∀ {a b a' b' : Y _⦋0⦌} (e : Edge a b) (e' : Edge a' b'), e.edge = e'.edge →
      a = a' ∧ b = b' := fun e e' h => by
    exact ⟨e.src_eq.symm.trans ((congrArg (Y.δ 1) h).trans e'.src_eq),
      e.tgt_eq.symm.trans ((congrArg (Y.δ 0) h).trans e'.tgt_eq)⟩
  let q (i j i' j' : Fin 2) (hi : i ≤ i') (hj : j ≤ j') :=
    hom (((squareEdge i j i' j' hi hj).map ψ).map G)
  have c : q 0 0 1 0 (Fin.zero_le _) le_rfl ≫ q 1 0 1 1 le_rfl (Fin.zero_le _) =
      q 0 0 0 1 le_rfl (Fin.zero_le _) ≫ q 0 1 1 1 (Fin.zero_le _) le_rfl :=
    (hom_comp (((squareComp.{u + 1} 1 0).map ψ).map G)).trans
      (hom_comp (((squareComp.{u + 1} 0 1).map ψ).map G)).symm
  have deg : ∀ (z z' : Y _⦋0⦌) (e : Edge z z') (h : e.edge = Y.σ 0 y) (hzz : z = z'),
      hom (e.map G) = eqToHom (congrArg (fun w => obj (G.app _ w)) hzz) := fun z z' e h hzz => by
    obtain rfl : z = y := e.src_eq.symm.trans ((congrArg (Y.δ 1) h).trans
      (δ_comp_σ_succ_apply (i := (0 : Fin 1)) y))
    exact InfinityCat.NerveEdge.hom_eq_eqToHom _ (congrArg (G.app _) hzz)
      ((congrArg (G.app _) h).trans (σ_naturality_apply G 0 z))
  obtain ⟨e₁, e₂⟩ := ends _ (Edge.id y) (hb.trans (Edge.id_edge y).symm)
  obtain ⟨e₃, e₄⟩ := ends _ (Edge.id y) (hs₀.trans (Edge.id_edge y).symm)
  obtain ⟨e₅, e₆⟩ := ends _ _ hs₁
  obtain ⟨e₇, e₈⟩ := ends _ _ ht
  change q 0 0 1 0 _ _ ≫ q 1 0 1 1 _ _ = q 0 0 0 1 _ _ ≫ q 0 1 1 1 _ _ at c
  simp only [q] at c
  rw [deg _ _ _ hb (e₁.trans e₂.symm), deg _ _ _ hs₀ (e₃.trans e₄.symm),
    hom_congr (((squareEdge 1 0 1 1 le_rfl (Fin.zero_le _)).map ψ).map G)
      ((slicePointEdge x).map G) (congrArg (G.app _) e₅) (congrArg (G.app _) e₆)
      (congrArg (G.app _) hs₁),
    hom_congr (((squareEdge 0 1 1 1 (Fin.zero_le _) le_rfl).map ψ).map G)
      ((ω.map (altSlice.forget (const y : Δ[0] ⟶ Y))).map G) (congrArg (G.app _) e₇)
      (congrArg (G.app _) e₈) (congrArg (G.app _) ht)] at c
  simp only [eqToHom_trans_assoc] at c
  exact eq_eqToHom_comp c _

end DerivedGeometry

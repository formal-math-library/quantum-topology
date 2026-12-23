/-
Degenerate arrows with two homotopic paths.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowEdges

/-!
# Degenerate arrows with two homotopic paths

In a multi-simplicial space the degenerate arrow on a point with paths to one object on either
side is the identity of that object when the two paths bound a triangle over the constant path.

## Main results

* `FusionFieldTheory.Boundary.squashSquare`: the square on the triangle with one side collapsed.
* `FusionFieldTheory.Boundary.homMk_pathPoint_eq_id`: the identity.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable (pointArrow)

noncomputable section

namespace FusionFieldTheory.Boundary

/-- The square on the triangle which collapses the start of the first interval to the first
vertex and sends its end along the last side. -/
def squashSquare : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => (![![0, 0], ![1, 2]] : Fin 2 → Fin 2 → Fin 3)
        ((SSet.stdSimplex.objEquiv x.1).toOrderHom i) ((SSet.stdSimplex.objEquiv x.2).toOrderHom i),
      fun i j h => by
        have key : ∀ a b : Fin 2, a ≤ b → ∀ c d : Fin 2, c ≤ d →
            (![![0, 0], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) a c ≤ ![![0, 0], ![1, 2]] b d := by
          decide
        exact key _ _ ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h) _ _
          ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality m m' θ := by
    ext x
    rfl

/-- At the start of the first interval the square is the first vertex. -/
theorem lift_const_zero_id_squashSquare :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ squashSquare =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change (((![![0, 0], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) 0 (x i) : Fin 3) : ℕ) =
    ((0 : Fin 3) : ℕ)
  generalize (x i : Fin 2) = a
  revert a
  decide

/-- At the end of the first interval the square is the last side. -/
theorem lift_const_one_id_squashSquare :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ squashSquare =
      SSet.stdSimplex.δ 0 := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change (((![![0, 0], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) 1 (x i) : Fin 3) : ℕ) =
    ((Fin.succAbove 0 (x i : Fin 2) : Fin 3) : ℕ)
  generalize (x i : Fin 2) = a
  revert a
  decide

/-- At the start of the second interval the square is the first side. -/
theorem lift_id_const_zero_squashSquare :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ squashSquare =
      SSet.stdSimplex.δ 2 := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change (((![![0, 0], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) (x i) 0 : Fin 3) : ℕ) =
    ((Fin.succAbove 2 (x i : Fin 2) : Fin 3) : ℕ)
  generalize (x i : Fin 2) = a
  revert a
  decide

/-- At the end of the second interval the square is the long side. -/
theorem lift_id_const_one_squashSquare :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ squashSquare =
      SSet.stdSimplex.δ 1 := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change (((![![0, 0], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) (x i) 1 : Fin 3) : ℕ) =
    ((Fin.succAbove 1 (x i : Fin 2) : Fin 3) : ℕ)
  generalize (x i : Fin 2) = a
  revert a
  decide

/-- A family of paths restricted to an end point of the parameter. -/
theorem vertex_comp_curry {Z : SSet.{u}} (h : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Z) (i : Fin 2) :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ MonoidalClosed.curry h =
      pathSpace.ofHom (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ h) := by
  rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
    Category.assoc]

/-- **Two homotopic paths.** The degenerate arrow on a point with paths `p` and `q` to `x` is
the identity when they are two sides of a triangle whose third side is constant. -/
theorem homMk_pathPoint_eq_id {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x : X.Obj}
    {v : (X.zeroSlice _⦋0⦌) _⦋0⦌} (τ : Δ[2] ⟶ X.zeroSlice _⦋0⦌)
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (hτ₂ : SSet.stdSimplex.δ 2 ≫ τ = p)
    (hτ₀ : SSet.stdSimplex.δ 0 ≫ τ = SSet.const (X.objZero x))
    (hτ₁ : SSet.stdSimplex.δ 1 ≫ τ = q)
    (hp₀ : intervalVertex 0 ≫ p =
      SSet.const (edgeSource X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq₀ : intervalVertex 0 ≫ q =
      SSet.const (edgeTarget X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero x)) :
    hoCat.homMk (x := x) (y := x)
      (pointArrow (mapSpace.pathPoint X.zeroSlice _ p q hp₀ hp₁ hq₀ hq₁)) = 𝟙 (hoCat.mk x) := by
  let Z := X.zeroSlice
  have hp := hp₀.trans (congrArg SSet.const (mapSpace.edgeSource_σ Z v))
  have hv : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ τ =
      SSet.const v := by
    have h := congrArg (fun f => (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[1]) ≫ f)
      hτ₂
    have e : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
        SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ intervalVertex 0 := (SSet.comp_const _ _).symm
    refine Eq.trans ?_ (h.trans ((congrArg (· ≫ p) e).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hp).trans (SSet.comp_const _ _)))))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ τ) ?_
    refine Eq.trans ?_ (SSet.const_comp _ _).symm
    exact congrArg SSet.const (SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
        change (0 : Fin 3) = Fin.succAbove 2 (0 : Fin 2)
        decide))))
  have edge : ∀ (i : Fin 2) (r : Δ[1] ⟶ Z _⦋0⦌),
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ squashSquare ≫ τ = r →
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫
          MonoidalClosed.curry (lift (fst _ _ ≫ p) (squashSquare ≫ τ)) =
        pathSpace.ofHom (lift p r) := fun i r hr => by
    rw [vertex_comp_curry, comp_lift, lift_fst_assoc, Category.id_comp, hr]
  let E : Δ[1] ⟶ mapSpace Z (X.objZero x) (X.objZero x) :=
    hoPullback.mk (SSet.const ((Z.σ 0).app (op ⦋0⦌) v))
      (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (MonoidalClosed.curry (lift (fst _ _ ≫ p) (squashSquare ≫ τ)))
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, lift_fst, lift_fst_assoc, SSet.const_comp]
          refine congrArg SSet.const ((mapSpace.edgeSource_σ Z v).trans ?_)
          exact (eq_of_const_eq ((SSet.const_comp _ p).symm.trans hp)).symm
        · simp only [Category.assoc, lift_snd, reassoc_of% lift_const_zero_id_squashSquare, hv,
            SSet.const_comp]
          exact congrArg SSet.const (mapSpace.edgeTarget_σ Z v))
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, lift_fst, lift_fst_assoc, SSet.comp_const]
          refine Eq.trans ?_ (congrArg (_ ≫ ·) hp₁.symm) |>.trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ p) (SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) _)))
          exact (SSet.comp_const _ _).symm
        · simp only [Category.assoc, lift_snd, reassoc_of% lift_const_one_id_squashSquare, hτ₀,
            SSet.comp_const])
  have hE₀ : intervalVertex 0 ≫ E = mapSpace.pathPoint Z _ p p hp₀ hp₁
      (hp.trans (congrArg SSet.const (mapSpace.edgeTarget_σ Z v).symm)) hp₁ := by
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ (SSet.comp_const _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (edge 0 p ?_))
    rw [reassoc_of% lift_id_const_zero_squashSquare, hτ₂]
  have hE₁ : intervalVertex 1 ≫ E = mapSpace.pathPoint Z _ p q hp₀ hp₁ hq₀ hq₁ := by
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ (SSet.comp_const _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (edge 1 q ?_))
    rw [reassoc_of% lift_id_const_one_squashSquare, hτ₁]
  refine (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)).trans (hoCat.homMk_idHom x)
  refine (SSet.π₀.sound (edgeOfEndpoints E hE₀ hE₁)).symm.trans ?_
  refine (SSet.π₀.sound (edgeOfEndpoints (mapSpace.pathEdge Z p hp₁)
    (mapSpace.vertex_zero_comp_pathEdge Z p hp hp₁)
    (mapSpace.vertex_one_comp_pathEdge Z p hp₁))).trans ?_
  exact congrArg SSet.π₀.mk (X.idHom_eq_idPoint x).symm

end FusionFieldTheory.Boundary

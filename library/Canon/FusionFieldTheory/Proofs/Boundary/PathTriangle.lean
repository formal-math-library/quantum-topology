/-
The arrows of the paths along the sides of a triangle compose.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathNaturality
import Canon.Lemmas.HigherCat.IntervalVertices
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.Strictification

/-!
# Arrows of paths along the sides of a triangle

In a contractible Kan complex two parallel arrows of paths agree. A triangle of points extends
along the Kan replacement of the simplex, so the arrows of the paths along its two short sides
compose to that of the long side.

## Main results

* `HigherCat.HoPoint.comp_eq_of_pathTriangle`: the composite.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace HigherCat

/-- The triangle contracts onto its last vertex. -/
def triangleContraction : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0 then
        (SSet.stdSimplex.objEquiv x.1).toOrderHom i else (2 : Fin 3),
      fun i j h => by
        have key : ∀ a b : Fin 3, a ≤ b → ∀ c d : Fin 2, c ≤ d →
            (if c = 0 then a else 2) ≤ (if d = 0 then b else (2 : Fin 3)) := by decide
        exact key _ _ ((SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone h) _ _
          ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h)⟩)
  naturality m m' θ := by
    ext x
    rfl

/-- The triangle is weakly equivalent to a point. -/
theorem isWeakEquivalence_stdSimplex_two_from :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Δ[2] : SSet.{u})) :=
  isWeakEquivalence_of_contraction (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2)) _
    (homotopyOfEnds triangleContraction (by
        ext m x
        induction m using Opposite.rec with | _ m => ?_
        induction m using SimplexCategory.rec with | _ m => ?_
        ext i
        change ((if (0 : Fin 2) = 0 then x i else (2 : Fin 3) : Fin 3) : ℕ) = ((x i : Fin 3) : ℕ)
        rfl)
      (by
        ext m x
        induction m using Opposite.rec with | _ m => ?_
        induction m using SimplexCategory.rec with | _ m => ?_
        ext i
        change ((if (1 : Fin 2) = 0 then x i else (2 : Fin 3) : Fin 3) : ℕ) = ((2 : Fin 3) : ℕ)
        rfl))

namespace HoPoint

variable {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}

/-- **The paths along a triangle compose.** -/
theorem comp_eq_of_pathTriangle (σ : Δ[2] ⟶ Z _⦋0⦌) {p q r : HoPoint hZ} (f : p ⟶ q) (g : q ⟶ r)
    (k : p ⟶ r)
    (hf : arrow f = (pathArrow (SSet.stdSimplex.δ (2 : Fin 3) ≫ σ)).map (constMap Z))
    (hg : arrow g = (pathArrow (SSet.stdSimplex.δ (0 : Fin 3) ≫ σ)).map (constMap Z))
    (hk : arrow k = (pathArrow (SSet.stdSimplex.δ (1 : Fin 3) ≫ σ)).map (constMap Z)) :
    f ≫ g = k := by
  have : SSet.KanComplex (Z _⦋0⦌) := hZ.1 0
  let K := kanReplacement.obj (Δ[2] : SSet.{u})
  let i : Δ[2] ⟶ K := kanReplacementUnit.app Δ[2]
  let hK : IsSegalSpace (constSimplicialSpace K) := isSegalSpace_const _
  obtain ⟨e, he⟩ := exists_extension_of_anodyneExtensions
    (anodyneExtensions_kanReplacementUnit_app (Δ[2] : SSet.{u})) σ
  have hw : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from K) := by
    refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_kanReplacementUnit_app _) ?_
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (i ≫ _) (SSet.stdSimplex.isTerminalObj₀.from _)]
    exact isWeakEquivalence_stdSimplex_two_from
  have hKan : SSet.KanComplex K := inferInstance
  have hpt : ∀ (x y : (Δ[0] : SSet.{u}) _⦋0⦌)
      (a b : SSet.π₀ (mapSpace (constSimplicialSpace (Δ[0] : SSet.{u})) x y)), a = b :=
    fun x y a b => by
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨c, P, Q, hP₀, hP₁, hQ₀, hQ₁, ha⟩ :=
      mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm a)
    obtain ⟨c', P', Q', hP₀', hP₁', hQ₀', hQ₁', hb⟩ :=
      mapSpace.exists_eq_pathPoint _ (SSet.yonedaEquiv.symm b)
    refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective (ha.trans (Eq.trans ?_ hb.symm)))
    exact mapSpace.pathPoint_ext
      ((SSet.stdSimplex.obj₀Equiv (n := 0)).injective (Subsingleton.elim (α := Fin 1) _ _))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      _ _ _ _ _ _ _ _
  have hthin : ∀ {x y : HoPoint hK} (a b : x ⟶ y), a = b := fun {x y} a b =>
    (mapSpace.bijective_mapπ₀_map (constSpaceMap (SSet.stdSimplex.isTerminalObj₀.from K))
      (fun _ => hKan) (fun _ => kanComplex_stdSimplex_zero.{u}) (fun _ => hw) x.point
      y.point).1 (hpt _ _ _ _)
  have hend : ∀ (a : Fin 3) (j : Fin 2), pathEnd (SSet.stdSimplex.δ a ≫ i) j =
      i.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm ((SimplexCategory.δ a).toOrderHom j)) :=
    fun a j => by
      rw [pathEnd, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
  let x : Fin 3 → HoPoint hK := fun v => ⟨i.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm v)⟩
  obtain ⟨a, ha⟩ := exists_arrow_eq (hZ := hK) (pathArrow (SSet.stdSimplex.δ (2 : Fin 3) ≫ i))
    (p := x 0) (q := x 1) (hend 2 0) (hend 2 1)
  obtain ⟨b, hb⟩ := exists_arrow_eq (hZ := hK) (pathArrow (SSet.stdSimplex.δ (0 : Fin 3) ≫ i))
    (p := x 1) (q := x 2) (hend 0 0) (hend 0 1)
  obtain ⟨c, hc⟩ := exists_arrow_eq (hZ := hK) (pathArrow (SSet.stdSimplex.δ (1 : Fin 3) ≫ i))
    (p := x 0) (q := x 2) (hend 1 0) (hend 1 1)
  have h := (isComposite_arrow a b).map (constSpaceMap e ≫ constMap Z)
  rw [hthin (a ≫ b) c, ha, hb, hc] at h
  simp only [← HoArrow.map_map, pathArrow_map, Category.assoc] at h
  rw [show i ≫ e = σ from he, ← hf, ← hg, ← hk] at h
  exact (isComposite_arrow_iff _ _ _).1 h

end HoPoint

end HigherCat

end

import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Values of coherent transformations and of strict maps

A homotopy coherent transformation is a strict map into the cobar construction of its target, and
its value at a vertex is the value at the index of the image of that vertex. Up to a path it is
therefore any vertex whose constant family lies in the component of the image.

## Main definitions and results

* `HigherFusion.Condensation.toStrict`, `ofStrict`: coherent transformations as strict maps.
* `HigherFusion.Condensation.π₀_mk_evalAt_eq_iff`: their values up to paths.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)
open HigherCat

namespace HigherFusion.Condensation

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}

/-- The projection from the product with the point. -/
def pointProjection (F : D ⥤ SSet.{u}) : F ⋙ tensorRight (Δ[0] : SSet.{u}) ⟶ F where
  app d := fst (F.obj d) Δ[0]
  naturality _ _ _ := by simp

/-- The section of the projection from the product with the point. -/
def pointSection (F : D ⥤ SSet.{u}) : F ⟶ F ⋙ tensorRight (Δ[0] : SSet.{u}) where
  app d := lift (𝟙 (F.obj d)) (SSet.stdSimplex.isTerminalObj₀.from _)
  naturality _ _ a := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A coherent transformation as a strict map into the cobar construction of the target. -/
def toStrict (φ : (coherentNat F G) _⦋0⦌) : F ⟶ Canon.InjectiveReplacement.obj G :=
  pointSection F ≫ Bridge.coherentEquiv F G _ φ

/-- A strict map into the cobar construction as a coherent transformation. -/
def ofStrict (ψ : F ⟶ Canon.InjectiveReplacement.obj G) : (coherentNat F G) _⦋0⦌ :=
  (Bridge.coherentEquiv F G _).symm (pointProjection F ≫ ψ)

/-- The strict map of the transformation of a strict map is that map. -/
theorem toStrict_ofStrict (ψ : F ⟶ Canon.InjectiveReplacement.obj G) :
    toStrict (ofStrict ψ) = ψ := by
  unfold toStrict ofStrict
  rw [Equiv.apply_symm_apply, ← Category.assoc]
  have : pointSection F ≫ pointProjection F = 𝟙 F := by
    ext d : 2
    simp [pointProjection, pointSection]
  rw [this, Category.id_comp]

/-- The value of a coherent transformation at a vertex is the value at the index of the image of
the vertex under the strict map. -/
theorem evalAt_eq_counit (φ : (coherentNat F G) _⦋0⦌) (d : D) (p : F.obj d _⦋0⦌) :
    (coherentNat.evalAt d p).app (op ⦋0⦌) φ =
      (Canon.InjectiveReplacement.counit G d).app (op ⦋0⦌)
        (((toStrict φ).app d).app (op ⦋0⦌) p) := by
  change (φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌) _ =
    (φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌) _
  refine congrArg ((φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌)) (Prod.ext ?_ (Prod.ext
    (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))))
  have h : ∀ θ : op ⦋0⦌ ⟶ op ⦋0⦌, (F.obj d).map θ p = p := fun θ => by
    rw [Subsingleton.elim (α := op ⦋0⦌ ⟶ op ⦋0⦌) θ (𝟙 _), Functor.map_id_apply]
  exact (h _).trans ((congrArg (fun t : F.obj d ⟶ F.obj d => t.app (op ⦋0⦌) p)
      (F.map_id d)).symm.trans
    (congrArg ((F.map (𝟙 d)).app (op ⦋0⦌)) (h _).symm))

/-- Vertices of a cobar construction lie in the component of a constant family exactly when their
values at the index lie in the component of its constant. -/
theorem π₀_mk_counit_eq_iff (G : D ⥤ SSet.{u}) (d : D)
    (z : ((Canon.InjectiveReplacement.obj G).obj d) _⦋0⦌) (x : (G.obj d) _⦋0⦌) :
    SSet.π₀.mk ((Canon.InjectiveReplacement.counit G d).app (op ⦋0⦌) z) = SSet.π₀.mk x ↔
      SSet.π₀.mk z = SSet.π₀.mk (((Canon.InjectiveReplacement.unit G).app d).app (op ⦋0⦌) x) := by
  have hb := ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G d)).bijective_mapπ₀
  have hc : ∀ a : (G.obj d) _⦋0⦌, (Canon.InjectiveReplacement.counit G d).app (op ⦋0⦌)
      (((Canon.InjectiveReplacement.unit G).app d).app (op ⦋0⦌) a) = a := fun a =>
    congrArg (fun g => g.app (op ⦋0⦌) a) (Canon.InjectiveReplacement.unit_counit G d)
  obtain ⟨a, ha⟩ := hb.2 (SSet.π₀.mk z)
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  rw [SSet.mapπ₀_mk] at ha
  have ha' := congrArg (SSet.mapπ₀ (Canon.InjectiveReplacement.counit G d)) ha
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hc] at ha'
  rw [← ha', ← ha]
  exact ⟨fun h => by rw [← SSet.mapπ₀_mk, h, SSet.mapπ₀_mk],
    fun h => hb.1 (by rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, h])⟩

/-- The value of a coherent transformation at a vertex lies in the component of a vertex exactly
when the image under the strict map lies in the component of its constant family. -/
theorem π₀_mk_evalAt_eq_iff (φ : (coherentNat F G) _⦋0⦌) (d : D) (p : F.obj d _⦋0⦌)
    (x : (G.obj d) _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt d p).app (op ⦋0⦌) φ) = SSet.π₀.mk x ↔
      SSet.π₀.mk (((toStrict φ).app d).app (op ⦋0⦌) p) =
        SSet.π₀.mk (((Canon.InjectiveReplacement.unit G).app d).app (op ⦋0⦌) x) := by
  rw [evalAt_eq_counit]
  exact π₀_mk_counit_eq_iff G d _ x

end HigherFusion.Condensation

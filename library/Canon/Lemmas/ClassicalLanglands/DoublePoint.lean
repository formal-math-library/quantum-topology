import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.Rat
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The rational point of the double point

The spectrum of the dual numbers over `ℚ` has one rational point.  Its graph is a closed
subscheme whose ideal is non-zero and of square zero, the smallest example of a graph with
infinitesimal neighbourhoods of its own.

## Main results

* `ClassicalLanglands.DoublePoint.ker_graph_sq`
* `ClassicalLanglands.DoublePoint.ker_graph_ne_bot`
* `ClassicalLanglands.DoublePoint.base_hom_ext`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ClassicalLanglands.DoublePoint

/-- The rational point as a scheme over itself. -/
abbrev base : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))

/-- The spectrum of the dual numbers over the rational point. -/
abbrev doublePoint : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ))))

/-- The map of the dual numbers to `ℚ` that forgets `ε`. -/
abbrev augmentation : CommRingCat.of (DualNumber ℚ) ⟶ CommRingCat.of ℚ :=
  CommRingCat.ofHom (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom

/-- The rational point of the double point. -/
def point : base ⟶ doublePoint :=
  Over.homMk (Spec.map augmentation) (by
    change Spec.map augmentation ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (algebraMap ℚ (DualNumber ℚ)) ≫ augmentation =
        𝟙 (CommRingCat.of ℚ) := by
      ext
      simp
    rw [h, Spec.map_id])

/-- The graph of the rational point. -/
abbrev graph : base.left ⟶ pullback doublePoint.hom base.hom :=
  pullback.lift point.left (𝟙 base.left) ((Over.w point).trans (Category.id_comp _).symm)

instance : IsIso (pullback.fst doublePoint.hom base.hom) :=
  inferInstanceAs (IsIso (pullback.fst doublePoint.hom (𝟙 (Spec (CommRingCat.of ℚ)))))

instance : IsAffine (pullback doublePoint.hom base.hom) :=
  have : IsAffine doublePoint.left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (DualNumber ℚ))))
  .of_isIso (pullback.fst doublePoint.hom base.hom)

/-- The functions on the ambient scheme are the dual numbers. -/
def functionsIso : Γ(pullback doublePoint.hom base.hom, ⊤) ≅ CommRingCat.of (DualNumber ℚ) :=
  (Scheme.Γ.mapIso (asIso (pullback.fst doublePoint.hom base.hom)).op).symm ≪≫
    Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℚ))

theorem functionsIso_inv_appTop_graph :
    functionsIso.inv ≫ graph.appTop =
      augmentation ≫ (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv := by
  change ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℚ))).inv ≫
    (pullback.fst doublePoint.hom base.hom).appTop) ≫ graph.appTop = _
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, pullback.lift_fst]
  change _ ≫ (Spec.map augmentation).appTop = _
  rw [Scheme.ΓSpecIso_inv_naturality]

theorem mem_ker_appTop_graph (a : Γ(pullback doublePoint.hom base.hom, ⊤)) :
    a ∈ RingHom.ker graph.appTop.hom ↔ TrivSqZeroExt.fst (functionsIso.hom a) = 0 := by
  have h : graph.appTop a =
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv (augmentation (functionsIso.hom a)) := by
    rw [← ConcreteCategory.comp_apply augmentation, ← functionsIso_inv_appTop_graph,
      ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply functionsIso.hom,
      Iso.hom_inv_id, CommRingCat.id_apply]
  rw [RingHom.mem_ker]
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have := (ConcreteCategory.isIso_iff_bijective _).1
      (inferInstance : IsIso (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv)
    exact this.1 ((h.symm.trans ha).trans (map_zero _).symm)
  · exact h.trans ((congrArg _ ha).trans (map_zero _))

instance : QuasiCompact graph :=
  have : IsAffine base.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of ℚ)))
  inferInstance

theorem ideal_ker_graph :
    graph.ker.ideal ⟨⊤, isAffineOpen_top _⟩ = RingHom.ker graph.appTop.hom :=
  Scheme.Hom.ker_apply graph _

/-- The ideal of the graph has square zero. -/
theorem ker_graph_sq : graph.ker ^ 2 = ⊥ := by
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, ideal_ker_graph, sq]
  refine le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => ?_)
  rw [mem_ker_appTop_graph] at ha hb
  rw [Ideal.mem_bot]
  apply ((ConcreteCategory.isIso_iff_bijective functionsIso.hom).1 inferInstance).1
  rw [map_mul, map_zero]
  exact TrivSqZeroExt.ext (by simp [ha]) (by simp [ha, hb])

/-- The graph is not the whole of the double point. -/
theorem ker_graph_ne_bot : graph.ker ≠ ⊥ := fun h => by
  have hε : functionsIso.inv DualNumber.eps ∈ RingHom.ker graph.appTop.hom := by
    rw [mem_ker_appTop_graph, ← ConcreteCategory.comp_apply, Iso.inv_hom_id]
    exact DualNumber.fst_eps
  rw [← ideal_ker_graph, h] at hε
  have hz : functionsIso.inv DualNumber.eps = 0 := hε
  have hzero : (DualNumber.eps : DualNumber ℚ) = 0 :=
    ((ConcreteCategory.isIso_iff_bijective functionsIso.inv).1 inferInstance).1
      (hz.trans (map_zero _).symm)
  simpa using congrArg TrivSqZeroExt.snd hzero

/-- A scheme has at most one map to the rational point. -/
theorem base_hom_ext {Y : Scheme} (f g : Y ⟶ base.left) : f = g :=
  ext_to_Spec
    (CommRingCat.hom_ext (Subsingleton.elim _ _))

end ClassicalLanglands.DoublePoint

end

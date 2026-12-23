import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.ComparisonTheorems.LocalObject.LocalFibrant
import Canon.Lemmas.SimplicialPresheaf.Cotensor

/-!
# Mapping spaces out of Segal's maps

Segal's map `φ_{a,b}` goes from the union of `Δ[a]` and `Δ[b]` with one common vertex to `Δ[a + b]`,
as levelwise discrete functors on `Δᵒᵖ`. Restriction along it, for the maps to a functor `X`, is the
Segal map `X_{a+b} ⟶ X_a ×_{X_0} X_b`.
-/

open CategoryTheory Limits Opposite Simplicial
open CategoryTheory.SimplicialPresheaf SSet.MappingSpace

noncomputable section

universe u

namespace ComparisonTheorems.LocalObject

/-- Evaluation at the representable functors is natural. -/
theorem evalRepr_naturality {J : Type u} [SmallCategory J] {i j : J} (f : i ⟶ j)
    (Z : J ⥤ SSet.{u}) :
    mappingSpacePrecomp (discreteCoyonedaMap f) Z ≫ evalRepr j Z = evalRepr i Z ≫ Z.map f := by
  rw [comp_evalRepr, ← Category.id_comp (mappingSpacePrecomp _ Z), curryEquiv_precomp,
    cotensorYonedaEquiv_map]
  rfl

variable (X : SimplexCategoryᵒᵖ ⥤ SSet.{0}) {a b : SimplexCategory}

/-- The functor represented by an ordinal is the levelwise discrete standard simplex. -/
def discreteIso (a : SimplexCategory) :
    discreteCoyoneda (op a) ≅ discrete.obj (SSet.stdSimplex.obj a) :=
  Functor.isoWhiskerRight
    (NatIso.ofComponents fun b => ((opEquiv (op a) b).trans Equiv.ulift.symm).toIso) _

/-- The mapping space out of the levelwise discrete `Δ[a]` is the value at `a`. -/
def evalStd (a : SimplexCategory) :
    mappingSpace (discrete.obj (SSet.stdSimplex.obj a)) X ≅ X.obj (op a) where
  hom := mappingSpacePrecomp (discreteIso a).hom X ≫ evalRepr (op a) X
  inv := inv (evalRepr (op a) X) ≫ mappingSpacePrecomp (discreteIso a).inv X
  hom_inv_id := by
    rw [Category.assoc, IsIso.hom_inv_id_assoc, ← SSet.KanHomotopy.mappingSpacePrecomp_comp,
      Iso.inv_hom_id, SSet.KanHomotopy.mappingSpacePrecomp_id]
  inv_hom_id := by
    rw [Category.assoc, ← Category.assoc (mappingSpacePrecomp _ _),
      ← SSet.KanHomotopy.mappingSpacePrecomp_comp, Iso.hom_inv_id,
      SSet.KanHomotopy.mappingSpacePrecomp_id, Category.id_comp, IsIso.inv_hom_id]

/-- The identification of the mapping space out of the levelwise discrete `Δ[a]` is natural. -/
theorem evalStd_naturality (f : a ⟶ b) :
    mappingSpacePrecomp (discrete.map (SSet.stdSimplex.map f)) X ≫ (evalStd X a).hom =
      (evalStd X b).hom ≫ X.map f.op := by
  have h : discreteCoyonedaMap f.op ≫ (discreteIso b).hom =
      (discreteIso a).hom ≫ discrete.map (SSet.stdSimplex.map f) := rfl
  rw [evalStd, evalStd, Category.assoc, ← evalRepr_naturality, ← Category.assoc, ← Category.assoc,
    ← SSet.KanHomotopy.mappingSpacePrecomp_comp, ← SSet.KanHomotopy.mappingSpacePrecomp_comp, h]

/-- Restriction along Segal's map `φ_{a,b}` is a weak equivalence exactly when the Segal map is. -/
theorem weakEquivalences_precomp_deltaSegalLocalizer_iff (a b : ℕ) :
    SSet.weakEquivalences (mappingSpacePrecomp (deltaSegalLocalizer a b) X) ↔
      SSet.weakEquivalences (deltaSegalMap X a b) := by
  have sq := (isPullback_precomp (IsPushout.of_hasPushout
    (discrete.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a))))
    (discrete.map (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0)))) X).of_iso
      (Iso.refl _) (evalStd X ⦋a⦌) (evalStd X ⦋b⦌) (evalStd X ⦋0⦌)
      (fst' := mappingSpacePrecomp (pushout.inl _ _) X ≫ (evalStd X ⦋a⦌).hom)
      (snd' := mappingSpacePrecomp (pushout.inr _ _) X ≫ (evalStd X ⦋b⦌).hom)
      (Category.id_comp _).symm (Category.id_comp _).symm (evalStd_naturality X _)
      (evalStd_naturality X _)
  have h : mappingSpacePrecomp (deltaSegalLocalizer a b) X ≫ sq.isoPullback.hom =
      (evalStd X ⦋a + b⦌).hom ≫ deltaSegalMap X a b := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, sq.isoPullback_hom_fst, deltaSegalMap, pullback.lift_fst,
        ← evalStd_naturality, ← Category.assoc, ← SSet.KanHomotopy.mappingSpacePrecomp_comp,
        deltaSegalLocalizer, pushout.inl_desc]
    · rw [Category.assoc, Category.assoc, sq.isoPullback_hom_snd, deltaSegalMap, pullback.lift_snd,
        ← evalStd_naturality, ← Category.assoc, ← SSet.KanHomotopy.mappingSpacePrecomp_comp,
        deltaSegalLocalizer, pushout.inr_desc]
  have hi {A B : SSet.{0}} (i : A ≅ B) : SSet.weakEquivalences i.hom :=
    SSet.KanHomotopy.weakEquivalences_isIso i.hom
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rw [← (Iso.inv_comp_eq _).2 h]
    exact SSet.KanHomotopy.weakEquivalences_comp (hi (evalStd X _).symm)
      (SSet.KanHomotopy.weakEquivalences_comp w (hi _))
  · rw [(Iso.eq_comp_inv _).2 h, Category.assoc]
    exact SSet.KanHomotopy.weakEquivalences_comp (hi _)
      (SSet.KanHomotopy.weakEquivalences_comp w (hi sq.isoPullback.symm))

end ComparisonTheorems.LocalObject

import Canon.Lemmas.Algebra.Homology.Totalisation
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Additive functors preserving coproducts and totalisations

An additive functor that preserves countable coproducts commutes with total complexes, hence with
the totalisations of complex-valued functors.

## Main results

* `HomologicalComplex₂.mapTotalIso`
* `HomologicalComplex₂.totalisationMapIso`
-/

noncomputable section

open CategoryTheory Limits

universe v u v' u' v'' u''

namespace HomologicalComplex₂

variable {B : Type u} [Category.{v} B] [Preadditive B] {B' : Type u'} [Category.{v'} B']
  [Preadditive B'] (G : B ⥤ B') [G.Additive]

/-- The bicomplex with `G` applied to every entry. -/
abbrev mapEntries (K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ)) :
    HomologicalComplex₂ B' (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  ((G.mapHomologicalComplex (ComplexShape.up ℤ)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

variable (K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [K.HasTotal (ComplexShape.up ℤ)] [(mapEntries G K).HasTotal (ComplexShape.up ℤ)]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from the total complex of the entries to `G` of the total complex. -/
def totalMapComparison :
    (mapEntries G K).total (ComplexShape.up ℤ) ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.total (ComplexShape.up ℤ)) where
  f n := (mapEntries G K).totalDesc fun p q h => G.map (K.ιTotal (ComplexShape.up ℤ) p q n h)
  comm' n m hnm := by
    change n + 1 = m at hnm
    refine total.hom_ext _ fun p q h => ?_
    change p + q = n at h
    rw [ι_totalDesc_assoc, total_d, Preadditive.add_comp, Preadditive.comp_add,
      ι_D₁_assoc, ι_D₂_assoc,
      d₁_eq _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q m (by
        change p + 1 + q = m; omega),
      d₂_eq _ _ p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) m (by
        change p + (q + 1) = m; omega)]
    simp only [Linear.units_smul_comp, Category.assoc, ι_totalDesc, Functor.mapHomologicalComplex_obj_d,
      total_d, Functor.map_add, Preadditive.comp_add, ← G.map_comp, ι_D₁, ι_D₂,
      Functor.mapHomologicalComplex_map_f]
    rw [d₁_eq _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q m (by
        change p + 1 + q = m; omega),
      d₂_eq _ _ p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) m (by
        change p + (q + 1) = m; omega)]
    simp [Units.smul_def]
    rfl

@[reassoc]
lemma ι_totalMapComparison_f (p q n : ℤ)
    (h : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = n) :
    (mapEntries G K).ιTotal (ComplexShape.up ℤ) p q n h ≫ (totalMapComparison G K).f n =
      G.map (K.ιTotal (ComplexShape.up ℤ) p q n h) :=
  (mapEntries G K).ι_totalDesc (A := G.obj ((K.total (ComplexShape.up ℤ)).X n))
    (fun p q h => G.map (K.ιTotal (ComplexShape.up ℤ) p q n h)) p q h

lemma totalMapComparison_naturality
    {L : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ)}
    [L.HasTotal (ComplexShape.up ℤ)] [(mapEntries G L).HasTotal (ComplexShape.up ℤ)] (φ : K ⟶ L) :
    total.map (((G.mapHomologicalComplex (ComplexShape.up ℤ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ) (ComplexShape.up ℤ) ≫ totalMapComparison G L =
    totalMapComparison G K ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (total.map φ (ComplexShape.up ℤ)) := by
  ext n : 1
  refine total.hom_ext _ fun p q h => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ιTotal_map_assoc,
    ι_totalMapComparison_f, ι_totalMapComparison_f_assoc, Functor.mapHomologicalComplex_map_f]
  erw [← G.map_comp, ← G.map_comp, ιTotal_map]

variable [∀ J : Type, PreservesColimitsOfShape (Discrete J) G]

instance isIso_totalMapComparison : IsIso (totalMapComparison G K) := by
  have : ∀ n, IsIso ((totalMapComparison G K).f n) := fun n => by
    let s := {pq : ℤ × ℤ // ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) pq = n}
    have h₁ : IsColimit (Cofan.mk (G.obj ((K.total (ComplexShape.up ℤ)).X n))
        fun i : s => G.map (K.ιTotal (ComplexShape.up ℤ) i.1.1 i.1.2 n i.2)) :=
      isColimitCofanMkObjOfIsColimit G _ _ (K.toGradedObject.isColimitCofanMapObj _ n)
    have h₂ := (mapEntries G K).toGradedObject.isColimitCofanMapObj
      (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) n
    have e : (totalMapComparison G K).f n = (h₂.coconePointUniqueUpToIso h₁).hom := by
      refine total.hom_ext _ fun p q h => ?_
      rw [ι_totalMapComparison_f]
      exact (h₂.comp_coconePointUniqueUpToIso_hom h₁ ⟨⟨(p, q), h⟩⟩).symm
    rw [e]
    exact Iso.isIso_hom _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- `G` commutes with total complexes. -/
def mapTotalIso :
    (mapEntries G K).total (ComplexShape.up ℤ) ≅
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K.total (ComplexShape.up ℤ)) :=
  asIso (totalMapComparison G K)

section Totalisation

variable {A : Type u''} [Category.{v''} A] [Preadditive A]
  [∀ L : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    L.HasTotal (ComplexShape.up ℤ)]
  [∀ L : HomologicalComplex₂ B' (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    L.HasTotal (ComplexShape.up ℤ)]
  (Φ : A ⥤ CochainComplex B ℤ) [Φ.PreservesZeroMorphisms]

set_option backward.isDefEq.respectTransparency false in
/-- `G` commutes with totalisations. -/
def totalisationMapIso :
    totalisation (Φ ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ)) ≅
      totalisation Φ ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents (fun K => mapTotalIso G ((Φ.mapHomologicalComplex _).obj K))
    fun f => totalMapComparison_naturality G _ ((Φ.mapHomologicalComplex _).map f)

end Totalisation

end HomologicalComplex₂

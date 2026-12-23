import Canon.Lemmas.ComplementaryLemmas.RelativeExt.CohomologicalFunctor
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear

/-!
# Right derived functors of complexes as a cohomological functor

A short exact sequence of bounded below complexes has a connecting morphism between the right
derived functors of its terms, natural in the sequence. So an exact functor to complexes in degrees
at least zero, followed by the right derived functors of a functor, is a cohomological functor.

## Main definitions

* `ComplementaryLemmas.CohomologicalFunctor.hyperderivedδ`: the connecting morphism.
* `ComplementaryLemmas.CohomologicalFunctor.hyper`: the cohomological functor.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

namespace ComplementaryLemmas.CohomologicalFunctor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

section Triangle

variable [HasDerivedCategory C]

variable {S S' : ShortComplex (CochainComplex.Plus C)}
  (hS : (S.map (CochainComplex.Plus.ι C)).ShortExact)
  (hS' : (S'.map (CochainComplex.Plus.ι C)).ShortExact)

/-- The connecting morphism of a short exact sequence of bounded below complexes. -/
def plusδ : Plus.Q.obj S.X₃ ⟶ (Plus.Q.obj S.X₁)⟦(1 : ℤ)⟧ :=
  Plus.ι.preimage (triangleOfSESδ hS ≫ (Plus.ι.commShiftIso (1 : ℤ)).inv.app (Plus.Q.obj S.X₁))

/-- The connecting morphism is the one in the derived category. -/
theorem ι_map_plusδ : Plus.ι.map (plusδ hS) ≫ (Plus.ι.commShiftIso (1 : ℤ)).hom.app _ =
    triangleOfSESδ hS :=
  (congrArg (· ≫ _) (Plus.ι.map_preimage _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (triangleOfSESδ hS ≫ ·)
      ((Plus.ι.commShiftIso (1 : ℤ)).inv_hom_id_app (Plus.Q.obj S.X₁))).trans (Category.comp_id _)))

/-- The connecting morphism is natural. -/
theorem plusδ_naturality (u : S ⟶ S') :
    plusδ hS ≫ (Plus.Q.map u.τ₁)⟦1⟧' = Plus.Q.map u.τ₃ ≫ plusδ hS' := by
  apply Plus.ι.map_injective
  rw [← cancel_mono ((Plus.ι.commShiftIso (1 : ℤ)).hom.app (Plus.Q.obj S'.X₁)), Functor.map_comp,
    Functor.map_comp, Category.assoc, Category.assoc, ι_map_plusδ hS',
    Plus.ι.commShiftIso_hom_naturality, ← Category.assoc, ι_map_plusδ hS]
  exact triangleOfSESδ_naturality hS hS' ((CochainComplex.Plus.ι C).mapShortComplex.map u)

/-- The triangle of a short exact sequence of bounded below complexes. -/
def plusTriangle : Triangle (Plus C) :=
  .mk (Plus.Q.map S.f) (Plus.Q.map S.g) (plusδ hS)

/-- The triangle of a short exact sequence is distinguished. -/
theorem plusTriangle_distinguished : plusTriangle hS ∈ distTriang (Plus C) := by
  rw [← Plus.ι.map_distinguished_iff]
  refine isomorphic_distinguished _ (triangleOfSES_distinguished hS) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine Eq.trans ?_ (Category.id_comp _).symm
    exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      ((Category.comp_id _).trans (ι_map_plusδ hS))

/-- The triangle of a short exact sequence is natural. -/
def plusTriangleMap (u : S ⟶ S') : plusTriangle hS ⟶ plusTriangle hS' where
  hom₁ := Plus.Q.map u.τ₁
  hom₂ := Plus.Q.map u.τ₂
  hom₃ := Plus.Q.map u.τ₃
  comm₁ := (Plus.Q.map_comp _ _).symm.trans ((congrArg _ u.comm₁₂.symm).trans (Plus.Q.map_comp _ _))
  comm₂ := (Plus.Q.map_comp _ _).symm.trans ((congrArg _ u.comm₂₃.symm).trans (Plus.Q.map_comp _ _))
  comm₃ := plusδ_naturality hS hS' u

end Triangle

section Derived

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The right derived functor in degree `n` of a bounded below complex. -/
abbrev hyperderived (n : ℤ) : CochainComplex.Plus C ⥤ D :=
  Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor D n

variable {S S' : ShortComplex (CochainComplex.Plus C)}
  (hS : (S.map (CochainComplex.Plus.ι C)).ShortExact)
  (hS' : (S'.map (CochainComplex.Plus.ι C)).ShortExact)

/-- The triangle in the derived category that a right derived functor makes from a short exact
sequence of complexes. -/
def hyperderivedTriangle : Triangle (DerivedCategory D) :=
  letI := commShiftRightDerivedFunctorPlus F
  Plus.ι.mapTriangle.obj (F.rightDerivedFunctorPlus.mapTriangle.obj (plusTriangle hS))

/-- The triangle of a right derived functor is distinguished. -/
theorem hyperderivedTriangle_distinguished :
    hyperderivedTriangle F hS ∈ distTriang (DerivedCategory D) :=
  letI := commShiftRightDerivedFunctorPlus F
  Plus.ι.map_distinguished _
    (F.rightDerivedFunctorPlus.map_distinguished _ (plusTriangle_distinguished hS))

/-- The connecting morphism of a short exact sequence of complexes. -/
def hyperderivedδ (n m : ℤ) (h : n + 1 = m) :
    (hyperderived F n).obj S.X₃ ⟶ (hyperderived F m).obj S.X₁ :=
  HomologySequence.δ (hyperderivedTriangle F hS) n m h

/-- The connecting morphism is natural. -/
theorem hyperderivedδ_naturality (u : S ⟶ S') (n m : ℤ) (h : n + 1 = m) :
    hyperderivedδ F hS n m h ≫ (hyperderived F m).map u.τ₁ =
      (hyperderived F n).map u.τ₃ ≫ hyperderivedδ F hS' n m h :=
  letI := commShiftRightDerivedFunctorPlus F
  ((homologyFunctor D 0).homologySequenceδ_naturality _ _
    (Plus.ι.mapTriangle.map (F.rightDerivedFunctorPlus.mapTriangle.map
      (plusTriangleMap hS hS' u))) n m h).symm

instance : (Plus.Q (C := C)).Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _
    ((HomotopyCategory.quotient C (.up ℤ) ⋙ Qh).map_add (f := f.hom) (g := g.hom))

instance {R : Type*} [Ring R] [Linear R C] : (Plus.Q (C := C)).Linear R where
  map_smul f r := ObjectProperty.hom_ext _
    ((HomotopyCategory.quotient C (.up ℤ) ⋙ Qh).map_smul r f.hom)

instance (n : ℤ) : (hyperderived F n).Additive := inferInstance

instance {R : Type*} [Ring R] [Linear R C] [Linear R D] [F.Linear R] (n : ℤ) :
    (hyperderived F n).Linear R := inferInstance

/-- Complexes in degrees at least zero have no derived functors in negative degrees. -/
theorem isZero_hyperderived (K : CochainComplex.Plus C) [K.obj.IsStrictlyGE 0] {n : ℤ}
    (hn : n < 0) : IsZero ((hyperderived F n).obj K) := by
  have : (Plus.Q.obj K).IsGE 0 :=
    (Plus.isGE_ι_obj_iff _ _).1 (inferInstanceAs ((DerivedCategory.Q.obj K.obj).IsGE 0))
  exact Plus.isZero_homology_of_isGE _ 0 n hn

variable {A : Type*} [Category* A] [Abelian A] (T : A ⥤ CochainComplex.Plus C)
  [T.PreservesZeroMorphisms]

/-- The derived functors of the complexes that an exact functor makes. -/
def hyper (hT : ∀ {S : ShortComplex A}, S.ShortExact →
      ((S.map T).map (CochainComplex.Plus.ι C)).ShortExact)
    (h₀ : ∀ M, (T.obj M).obj.IsStrictlyGE 0) : CohomologicalFunctor A D :=
  have h {S : ShortComplex A} (hS : S.ShortExact) := hyperderivedTriangle_distinguished F (hT hS)
  { functor n := T ⋙ hyperderived F n
    δ hS n := hyperderivedδ F (hT hS) n (n + 1 : ℕ) rfl
    δ_naturality hS hS' u n :=
      hyperderivedδ_naturality F (hT hS) (hT hS') (T.mapShortComplex.map u) n (n + 1 : ℕ) rfl
    map_δ hS n := HomologySequence.comp_δ _ (h hS) n (n + 1 : ℕ) rfl
    δ_map hS n := HomologySequence.δ_comp _ (h hS) n (n + 1 : ℕ) rfl
    mono_map {S} hS :=
      have := h₀ S.X₃
      (HomologySequence.exact₁ _ (h hS) (-1) 0 rfl).mono_g
        ((isZero_hyperderived F (T.obj S.X₃) (by omega)).eq_of_src _ _)
    exact₂ hS n := HomologySequence.exact₂ _ (h hS) n
    exact₃ hS n := HomologySequence.exact₃ _ (h hS) n (n + 1 : ℕ) rfl
    exact₁ hS n := HomologySequence.exact₁ _ (h hS) n (n + 1 : ℕ) rfl }

end Derived

end ComplementaryLemmas.CohomologicalFunctor

end

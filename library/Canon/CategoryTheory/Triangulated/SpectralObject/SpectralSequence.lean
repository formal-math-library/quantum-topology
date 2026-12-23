import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.SpectralObject

universe v v' u u'

open CategoryTheory Limits Pretriangulated ComposableArrows

namespace CategoryTheory

namespace Abelian.SpectralObject

/-- The homological recipe for the spectral sequence of any `ℤ`-indexed spectral object from
page `1` (Lurie's indexing): `E_r^{p,q}` sits in cohomological degree `-(p+q)` on
`p-r ≤ p-1 ≤ p ≤ p+r-1`, and `d_r` has bidegree `(-r, r-1)`.
See more: Lurie, Higher Algebra, Construction 1.2.2.6.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object-2. -/
def coreE₁Homological :
    SpectralSequenceDataCore ℤ (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 where
  deg pq := -(pq.1 + pq.2)
  i₀ r pq _ := pq.1 - r
  i₁ pq := pq.1 - 1
  i₂ pq := pq.1
  i₃ r pq _ := pq.1 + r - 1
  le₀₁ r pq hr := by lia
  le₁₂ pq := by lia
  le₂₃ r pq hr := by lia
  hc := by rintro r pq _ rfl _; dsimp only [Prod.fst_add, Prod.snd_add]; lia
  hc₀₂ := by rintro r pq _ rfl _; dsimp only [Prod.fst_add]; lia
  hc₁₃ := by rintro r pq _ rfl _; dsimp only [Prod.fst_add]; lia
  antitone_i₀ r r' pq hr hrr' := by lia
  monotone_i₃ r r' pq hr hrr' := by lia
  i₀_prev := by rintro r r' pq _ rfl _ _; dsimp only [Prod.fst_add]; lia
  i₃_next := by rintro r r' pq _ rfl _ _; dsimp only [Prod.fst_add]; lia

end Abelian.SpectralObject

/-- Every spectral object of an abelian category indexed by `ℤ` has a spectral sequence for the
recipe `coreE₁Homological`: every position has an incoming and an outgoing `d_r`.
See more: Lurie, Higher Algebra, Construction 1.2.2.6.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object-2. -/
instance {A : Type u'} [Category.{v'} A] [Abelian A] (E : Abelian.SpectralObject A ℤ) :
    E.HasSpectralSequence Abelian.SpectralObject.coreE₁Homological where
  isZero_H_obj_mk₁_i₀_le r r' pq hpq n hn hrr' hr := (hpq _ rfl).elim
  isZero_H_obj_mk₁_i₃_le r r' pq hpq n hn hrr' hr := (hpq (pq - (-r, r - 1))
    (by simp only [ComplexShape.up'_Rel, sub_add_cancel])).elim

namespace Triangulated.SpectralObject

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {ι : Type*} [Category* ι]
  {A : Type u'} [Category.{v'} A] [Abelian A]

/-- The abelian spectral object `Hⁿ(i → j) = π(X(i → j)[n])` obtained by applying a homological
functor `π` with a shift sequence to a spectral object `X` of a triangulated category; the
connecting maps are those of the long exact homology sequences of the triangles of `X`. Any
indexing category `ι`, any spectral object `X` and any homological `π` are allowed.
See more: Lurie, Higher Algebra, Construction 1.2.2.6.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object-2. -/
@[simps]
noncomputable def mapHomologicalFunctor (X : SpectralObject C ι) (π : C ⥤ A) [π.IsHomological]
    [π.ShiftSequence ℤ] : Abelian.SpectralObject A ι where
  H n := X.ω₁ ⋙ π.shift n
  δ' n₀ n₁ h :=
    { app D := π.homologySequenceδ (X.ω₂.obj D) n₀ n₁ h
      naturality _ _ φ := π.homologySequenceδ_naturality _ _ (X.ω₂.map φ) n₀ n₁ h }
  exact₁' n₀ n₁ h D := exact₂_mk _ _
    (π.homologySequence_exact₁ _ (X.ω₂_obj_distinguished D) n₀ n₁ h)
  exact₂' n D := exact₂_mk _ _ (π.homologySequence_exact₂ _ (X.ω₂_obj_distinguished D) n)
  exact₃' n₀ n₁ h D := exact₂_mk _ _
    (π.homologySequence_exact₃ _ (X.ω₂_obj_distinguished D) n₀ n₁ h)

/-- The spectral sequence `{E_r^{p,q}, d_r}_{r ≥ 1}` in `A` of a `ℤ`-indexed spectral object `X` of
a pretriangulated category `C` (e.g. the gap object of a filtered object, HA Lemma 1.2.2.4) for a
homological functor `π : C ⥤ A` with a shift sequence (`π_n = π.shift (-n)`):
`E_r^{p,q} = im(π_{p+q} X(p-r, p) → π_{p+q} X(p-1, p+r-1))`, `d_r` of bidegree `(-r, r-1)`.
See more: Lurie, Higher Algebra, Construction 1.2.2.6.
Catalogue: ht-con-spectral-sequence-of-a-filtered-object-2. -/
noncomputable def spectralSequence (X : SpectralObject C ℤ) (π : C ⥤ A) [π.IsHomological]
    [π.ShiftSequence ℤ] : SpectralSequence A (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 :=
  (X.mapHomologicalFunctor π).spectralSequence
    Abelian.SpectralObject.coreE₁Homological

end Triangulated.SpectralObject

end CategoryTheory

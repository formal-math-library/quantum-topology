import Canon.ClassicalLanglands.QuasiCoherentFamily
import Canon.Lemmas.ClassicalLanglands.Connection.ConnectionModuliExists
import Canon.Lemmas.ClassicalLanglands.Connection.ForgetfulHom
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# The map forgetting the connection is affine and flat

Any two universal families of line bundles with connection on an abelian variety are identified
by an isomorphism of their bases over the dual.  So on every fine moduli scheme the map forgetting
the connection is affine and flat, as it is on the one constructed as a torsor under one-forms.

See more: Laumon, *Transformation de Fourier généralisée*, 2.1.

## Main statements

* `ClassicalLanglands.ConnectionLineBundle.IsForgetfulMap.isAffineHom`.
* `ClassicalLanglands.ConnectionLineBundle.IsForgetfulMap.flat`.
* `AlgebraicGeometry.Scheme.quasicompactSeparated_of_isAffineHom`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
  DerivedGeometry

namespace AlgebraicGeometry.Scheme

/-- A scheme affine over a quasi-compact separated one is quasi-compact and separated. -/
theorem quasicompactSeparated_of_isAffineHom {T : Scheme.{u}} {X Y : Over T} (f : X ⟶ Y)
    [IsAffineHom f.left] (hY : quasicompactSeparated T Y) : quasicompactSeparated T X := by
  obtain ⟨_, _⟩ := hY
  unfold quasicompactSeparated
  rw [← Over.w f]
  exact ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry.Scheme

namespace ClassicalLanglands.ConnectionLineBundle

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B S S' : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  [IsAbelianVariety B] {Pd : RigidifiedLineBundle η[A] B} {P : ConnectionLineBundle A S}
  {P' : ConnectionLineBundle A S'} {π : S ⟶ B} {π' : S' ⟶ B}

omit [IsAlgClosed k] [CharZero k] [IsAbelianVariety B] in
/-- Two universal families are identified by an isomorphism over the dual. -/
theorem IsForgetfulMap.exists_iso_over (hd : IsDualAbelianVariety A B Pd) (ht : Pd.IsTensorLaw)
    (hP : P.IsUniversal) (hP' : P'.IsUniversal) (hπ : P.IsForgetfulMap Pd π)
    (hπ' : P'.IsForgetfulMap Pd π') : ∃ e : S ≅ S', e.hom ≫ π' = π := by
  obtain ⟨g, ⟨a⟩, -⟩ := hP S' P'
  obtain ⟨g', ⟨a'⟩, -⟩ := hP' S P
  refine ⟨⟨g', g, (hP S P).unique (nonempty_hom_comp a a') (nonempty_hom_self P),
    (hP' S' P').unique (nonempty_hom_comp a' a) (nonempty_hom_self P')⟩, ?_⟩
  obtain ⟨i⟩ := hπ' S g' P ⟨a'⟩
  obtain ⟨j⟩ := hπ S (𝟙 S) P (nonempty_hom_self P)
  exact (hd.eq_of_iso ht (i.symm ≪≫ j)).trans (Category.id_comp π)

/-- **The map forgetting the connection is affine.** -/
theorem IsForgetfulMap.isAffineHom {g : ℕ} (hg : topologicalKrullDim A.left = g)
    (hd : IsDualAbelianVariety A B Pd) (ht : Pd.IsTensorLaw) (hP : P.IsUniversal)
    (hπ : P.IsForgetfulMap Pd π) : IsAffineHom π.left := by
  obtain ⟨_, _, _, π', hP', -, -, -, -, -, -, -, h', -, hπ', -⟩ :=
    exists_connectionModuli hg hd ht
  obtain ⟨e, rfl⟩ := hπ.exists_iso_over hd ht hP hP' hπ'
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : IsAffineHom π'.left := h'
  rw [Over.comp_left]
  infer_instance

/-- **The map forgetting the connection is flat.** -/
theorem IsForgetfulMap.flat {g : ℕ} (hg : topologicalKrullDim A.left = g)
    (hd : IsDualAbelianVariety A B Pd) (ht : Pd.IsTensorLaw) (hP : P.IsUniversal)
    (hπ : P.IsForgetfulMap Pd π) : Flat π.left := by
  obtain ⟨_, _, _, π', hP', -, -, -, -, -, h', -, -, -, hπ', -⟩ :=
    exists_connectionModuli hg hd ht
  obtain ⟨e, rfl⟩ := hπ.exists_iso_over hd ht hP hP' hπ'
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : Flat π'.left := h'
  rw [Over.comp_left]
  infer_instance

end ClassicalLanglands.ConnectionLineBundle

end

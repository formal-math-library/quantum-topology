import Canon.Lemmas.FieldTheoryResults.BlobGluing.FieldHomotopy
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.Monoidal

/-!
# Tensor products of quasi-isomorphisms over a field

A quasi-isomorphism of complexes of vector spaces stays one after tensoring with any complex,
as complexes of vector spaces are homotopy equivalent to their homology.
-/

universe u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace ComplementaryLemmas

/-- A quasi-isomorphism of complexes without differential is an isomorphism. -/
theorem isIso_of_quasiIso {C ι : Type*} [Category* C] [Abelian C] {c : ComplexShape ι}
    {K L : HomologicalComplex C c} (hK : ∀ i j, K.d i j = 0) (hL : ∀ i j, L.d i j = 0)
    (f : K ⟶ L) [QuasiIso f] : IsIso f := by
  have (i : ι) : IsIso (f.f i) := by
    have := K.isIso_iCycles i (c.next i) rfl (hK _ _)
    have := L.isIso_iCycles i (c.next i) rfl (hL _ _)
    have := K.isIso_homologyπ (c.prev i) i rfl (hK _ _)
    have := L.isIso_homologyπ (c.prev i) i rfl (hL _ _)
    have h₁ : IsIso (cyclesMap f i) := by
      rw [← isIso_comp_right_iff _ (L.homologyπ i), ← homologyπ_naturality]
      infer_instance
    rw [← isIso_comp_left_iff (K.iCycles i), ← cyclesMap_i]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components f

variable {k : Type u} [Field k]

/-- The functor of tensoring with a complex on the right. -/
def tensorWith (X : CochainComplex (ModuleCat.{u} k) ℤ) :
    CochainComplex (ModuleCat.{u} k) ℤ ⥤ CochainComplex (ModuleCat.{u} k) ℤ :=
  (curriedTensor (ModuleCat.{u} k)).map₂CochainComplex.flip.obj X

variable {V W : CochainComplex (ModuleCat.{u} k) ℤ} (X : CochainComplex (ModuleCat.{u} k) ℤ)

/-- Tensoring with a complex preserves homotopies. -/
def tensorHomotopy {f g : V ⟶ W} (h : Homotopy f g) :
    Homotopy ((tensorWith X).map f) ((tensorWith X).map g) :=
  mapBifunctorMapHomotopy₁ h (𝟙 X) (curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℤ)

/-- Tensoring with a complex preserves homotopy equivalences. -/
def tensorHomotopyEquiv (e : HomotopyEquiv V W) :
    HomotopyEquiv ((tensorWith X).obj V) ((tensorWith X).obj W) where
  hom := (tensorWith X).map e.hom
  inv := (tensorWith X).map e.inv
  homotopyHomInvId := (Homotopy.ofEq ((tensorWith X).map_comp _ _).symm).trans
    ((tensorHomotopy X e.homotopyHomInvId).trans (Homotopy.ofEq ((tensorWith X).map_id _)))
  homotopyInvHomId := (Homotopy.ofEq ((tensorWith X).map_comp _ _).symm).trans
    ((tensorHomotopy X e.homotopyInvHomId).trans (Homotopy.ofEq ((tensorWith X).map_id _)))

/-- Over a field the tensor product of a quasi-isomorphism with a complex is a quasi-isomorphism. -/
theorem quasiIso_tensorHom (φ : V ⟶ W) [QuasiIso φ] : QuasiIso (tensorHom φ (𝟙 X)) := by
  obtain ⟨a⟩ := FieldTheoryResults.BlobGluing.exists_homotopyEquiv_homology V
  obtain ⟨b⟩ := FieldTheoryResults.BlobGluing.exists_homotopyEquiv_homology W
  have h : IsIso (a.inv ≫ φ ≫ b.hom) := isIso_of_quasiIso (fun _ _ => rfl) (fun _ _ => rfl) _
  have ha : QuasiIso ((tensorWith X).map a.inv) := (tensorHomotopyEquiv X a).quasiIso_inv
  have hb : QuasiIso ((tensorWith X).map b.hom) := (tensorHomotopyEquiv X b).quasiIso_hom
  have hc : QuasiIso ((tensorWith X).map a.inv ≫ (tensorWith X).map φ ≫
      (tensorWith X).map b.hom) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    infer_instance
  rw [quasiIso_iff_comp_left, quasiIso_iff_comp_right] at hc
  exact hc

end ComplementaryLemmas

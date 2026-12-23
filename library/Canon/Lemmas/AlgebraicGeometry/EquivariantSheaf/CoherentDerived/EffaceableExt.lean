import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Effaceable extensions

An extension of positive degree in an abelian category is killed by some epimorphism to its first
object.  If this holds for the extensions in `D` between objects of `C`, with an epimorphism of
`C`, then a fully faithful exact functor `C ⥤ D` is bijective on all extensions.

## Main results

* `FurtherTheory.exists_epi_comp_eq_zero`: extensions are effaceable.
* `FurtherTheory.mapExtAddHom_bijective_of_effaceable`: the criterion.
-/

universe w w' v v' u u'

noncomputable section

open CategoryTheory Limits Abelian

namespace FurtherTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A quasi-isomorphism from a complex without terms in positive degrees to an object in degree
zero is an epimorphism in that degree. -/
theorem epi_f_zero_of_quasiIso {K : CochainComplex C ℤ} [K.IsStrictlyLE 0] {M : C}
    (s : K ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M) [QuasiIso s] :
    Epi (s.f 0) := by
  let S := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M
  have h₁ : IsIso (S.homologyπ 0) :=
    S.isIso_homologyπ (-1) 0 (by simp)
      ((HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)).eq_of_src _ _)
  have h₂ : IsIso (S.iCycles 0) :=
    S.isIso_iCycles 0 1 (by simp)
      ((HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)).eq_of_tgt _ _)
  have h₃ : Epi (HomologicalComplex.cyclesMap s 0 ≫ S.homologyπ 0) := by
    rw [← HomologicalComplex.homologyπ_naturality]
    infer_instance
  have h₄ : Epi (HomologicalComplex.cyclesMap s 0) := by
    rw [← Category.comp_id (HomologicalComplex.cyclesMap s 0),
      ← IsIso.hom_inv_id (S.homologyπ 0), ← Category.assoc]
    infer_instance
  have h₅ : Epi (K.iCycles 0 ≫ s.f 0) := by
    rw [← HomologicalComplex.cyclesMap_i]
    infer_instance
  exact epi_of_epi (K.iCycles 0) (s.f 0)

/-- The short exact sequence of an epimorphism. -/
theorem shortExact_kernel {L M : C} (p : L ⟶ M) [Epi p] :
    (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p) }

variable [HasExt.{w} C]

attribute [local instance] HasDerivedCategory.standard in
/-- An extension of positive degree is killed by an epimorphism. -/
theorem exists_epi_comp_eq_zero {M N : C} {n : ℕ} (e : Ext M N (n + 1)) :
    ∃ (L : C) (p : L ⟶ M), Epi p ∧ (Ext.mk₀ p).comp e (zero_add _) = 0 := by
  let S := HomologicalComplex.single C (ComplexShape.up ℤ) 0
  let f : DerivedCategory.Q.obj (S.obj M) ⟶
      DerivedCategory.Q.obj ((S.obj N)⟦((n + 1 : ℕ) : ℤ)⟧) :=
    e.hom ≫ (DerivedCategory.Q.commShiftIso ((n + 1 : ℕ) : ℤ)).inv.app (S.obj N)
  have : CochainComplex.IsStrictlyLE (S.obj M) 0 :=
    inferInstanceAs (((CochainComplex.singleFunctor C 0).obj M).IsStrictlyLE 0)
  obtain ⟨K, _, s, hs, g, hf⟩ := DerivedCategory.right_fac_of_isStrictlyLE f 0
  have : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso C s).1 hs
  have := epi_f_zero_of_quasiIso s
  let p : K.X 0 ⟶ M := s.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom
  let i : S.obj (K.X 0) ⟶ K := HomologicalComplex.mkHomFromSingle (𝟙 _) fun j hj =>
    (K.isZero_of_isStrictlyLE 0 j (by simp at hj; omega)).eq_of_tgt _ _
  have hp : i ≫ s = S.map p := by
    refine HomologicalComplex.from_single_hom_ext ?_
    simp [i, p, S, HomologicalComplex.single_map_f_self]
  have hg : i ≫ g = 0 := HomologicalComplex.from_single_hom_ext
    ((HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N (0 + ((n + 1 : ℕ) : ℤ))
      (by omega)).eq_of_tgt _ _)
  have h0 : DerivedCategory.Q.map (S.map p) ≫ f = 0 := by
    rw [← hp, hf, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, hg,
      Functor.map_zero]
  refine ⟨K.X 0, p, epi_comp _ _, ?_⟩
  ext
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Ext.zero_hom]
  exact (Preadditive.IsIso.comp_right_eq_zero _
    ((DerivedCategory.Q.commShiftIso ((n + 1 : ℕ) : ℤ)).inv.app (S.obj N))).1
    ((Category.assoc _ _ _).trans h0)

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **A fully faithful exact functor is bijective on extensions** if the extensions of positive
degree between its values are killed by the values of epimorphisms. -/
theorem mapExtAddHom_bijective_of_effaceable [F.Full] [F.Faithful]
    (h : ∀ (M N : C) (n : ℕ) (e : Ext (F.obj M) (F.obj N) (n + 1)),
      ∃ (L : C) (p : L ⟶ M), Epi p ∧ (Ext.mk₀ (F.map p)).comp e (zero_add _) = 0)
    (M N : C) (n : ℕ) : Function.Bijective (F.mapExtAddHom M N n) := by
  induction n generalizing M with
  | zero =>
    rw [Functor.mapExtAddHom_coe, Ext.mapExactFunctor₀]
    exact (Ext.homEquiv₀.symm.bijective.comp
      (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.bijective).comp
      Ext.homEquiv₀.bijective
  | succ n ih =>
    have comm {S : ShortComplex C} (hS : S.ShortExact) (x : Ext S.X₁ N n) :
        F.mapExtAddHom S.X₃ N (n + 1) (hS.extClass.comp x (add_comm 1 n)) =
          (hS.map_of_exact F).extClass.comp (F.mapExtAddHom S.X₁ N n x) (add_comm 1 n) :=
      (Ext.mapExactFunctor_comp F hS.extClass x (add_comm 1 n)).trans
        (congrArg (fun y => y.comp (x.mapExactFunctor F) (add_comm 1 n))
          (Ext.mapExactFunctor_extClass F hS))
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun z => ?_⟩
    · obtain ⟨L, p, hp, h0⟩ := exists_epi_comp_eq_zero z
      have hS := shortExact_kernel p
      obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₃ hS N z h0 (add_comm 1 n)
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ (hS.map_of_exact F) (F.obj N)
        (F.mapExtAddHom _ N n x) (add_comm 1 n) ((comm hS x).symm.trans hz)
      obtain ⟨y', rfl⟩ := (ih L).2 y
      have hxy : x = (Ext.mk₀ (kernel.ι p)).comp y' (zero_add n) := by
        refine (ih _).1 (hy.symm.trans ?_)
        refine ((Ext.mapExactFunctor_comp F (Ext.mk₀ (kernel.ι p)) y' (zero_add n)).trans ?_).symm
        exact congrArg (fun e => e.comp (y'.mapExactFunctor F) (zero_add n))
          (Ext.mapExactFunctor_mk₀ F (kernel.ι p))
      rw [hxy]
      exact hS.extClass_comp_assoc y'
    · obtain ⟨L, p, hp, h0⟩ := h M N n z
      have hS := shortExact_kernel p
      obtain ⟨x', hx⟩ := Ext.contravariant_sequence_exact₃ (hS.map_of_exact F) (F.obj N) z h0
        (add_comm 1 n)
      obtain ⟨x, rfl⟩ := (ih _).2 x'
      exact ⟨hS.extClass.comp x (add_comm 1 n), (comm hS x).trans hx⟩

end FurtherTheory

end

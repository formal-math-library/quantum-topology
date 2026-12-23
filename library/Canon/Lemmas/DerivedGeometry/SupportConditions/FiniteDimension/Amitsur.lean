/-
Amitsur exactness for cochains of functors on finite sets.
-/
import Canon.Lemmas.DerivedGeometry.FlatDescent.DescentComplex
import Canon.Lemmas.Homology.FiniteSetCochains
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Amitsur exactness on finite sets

Let `G` be a faithfully flat algebra over `P` and `F` a functor of finite sets to `P`-modules
which, with one more point added, is its base change to `G`. The cochains of `F` are then exact in
positive degrees, and an augmentation that becomes the value at the added point is the zeroth
cohomology.

## Main results

* `FintypeCat.isZero_homology_cochains_of_faithfullyFlat`
* `FintypeCat.mono_and_exact_of_faithfullyFlat`
* `FintypeCat.lTensor_exact_cochains` and `FintypeCat.lTensor_exact_augmentation`, their forms
  after the base change, which need no faithfulness.
-/

open CategoryTheory Limits MonoidalCategory Simplicial

universe u

namespace FintypeCat

variable {P G : Type u} [CommRing P] [CommRing G] [Algebra P G]
  {F : FintypeCat.{0} ⥤ ModuleCat.{u} P}

/-- The bijection that puts the added point first. -/
private def pointFirst (n : ℕ) :
    (appendRight (of PUnit)).obj (of (Fin (n + 1))) ≅ of (Fin (n + 2)) :=
  FintypeCat.equivEquivIso
    { toFun := Sum.elim Fin.succ (fun _ => 0)
      invFun := Fin.cases (Sum.inr PUnit.unit) Sum.inl
      left_inv := fun x => by rcases x with x | ⟨⟨⟩⟩ <;> rfl
      right_inv := fun i => by
        induction i using Fin.cases with
        | zero => rfl
        | succ i => rfl }

private lemma pointFirst_naturality (n : ℕ) (i : Fin (n + 2)) :
    (appendRight (of PUnit)).map (homMk (Fin.succAbove i) : of (Fin (n + 1)) ⟶ of (Fin (n + 2))) ≫
      (pointFirst (n + 1)).hom =
      (pointFirst n).hom ≫
        (homMk (Fin.succAbove i.succ) : of (Fin (n + 2)) ⟶ of (Fin (n + 3))) := by
  refine FintypeCat.hom_ext _ _ fun x => ?_
  rcases x with x | ⟨⟨⟩⟩
  · change Fin.succ (i.succAbove x) = i.succ.succAbove (Fin.succ x)
    rw [Fin.succ_succAbove_succ]
  · change (0 : Fin (n + 1 + 2)) = i.succ.succAbove (0 : Fin (n + 1 + 1))
    rw [Fin.succ_succAbove_zero]

variable (e : ofSimplex ⋙ appendRight (of PUnit) ⋙ F ≅
  ofSimplex ⋙ F ⋙ tensorLeft (ModuleCat.of P G))

/-- The base change isomorphisms in the form of a descent datum. -/
private noncomputable def descentIso (n : ℕ) :
    TensorProduct P G ((ofSimplex ⋙ F).obj ⦋n⦌) ≃ₗ[P] ((ofSimplex ⋙ F).obj ⦋n + 1⦌) :=
  ((e.app ⦋n⦌).symm ≪≫ F.mapIso (pointFirst n)).toLinearEquiv

private lemma isDescentDatum_descentIso :
    AlgebraicTopology.AlternatingCofaceMapComplex.IsDescentDatum
      (X := (ofSimplex ⋙ F : CosimplicialObject (ModuleCat.{u} P))) (descentIso e) := by
  intro n i y
  have h : (ofSimplex ⋙ F ⋙ tensorLeft (ModuleCat.of P G)).map (SimplexCategory.δ i) ≫
      e.inv.app ⦋n + 1⦌ ≫ F.map (pointFirst (n + 1)).hom =
      (e.inv.app ⦋n⦌ ≫ F.map (pointFirst n).hom) ≫
        F.map (ofSimplex.map (SimplexCategory.δ i.succ)) := by
    refine (NatTrans.naturality_assoc e.inv (SimplexCategory.δ i) _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (e.inv.app ⦋n⦌ ≫ ·) ((F.map_comp _ _).symm.trans
      ((congrArg F.map (pointFirst_naturality n i)).trans (F.map_comp _ _)))
  exact congr($h y)

include e in
/-- Cochains which become those of an added point after a base change are exact in positive
degrees after that base change. -/
theorem lTensor_exact_cochains (n : ℕ) :
    Function.Exact (((cochains.obj F).d n (n + 1)).hom.lTensor G)
      (((cochains.obj F).d (n + 1) (n + 2)).hom.lTensor G) := by
  rw [cochains_obj_d, cochains_obj_d]
  exact (isDescentDatum_descentIso e).lTensor_exact n

include e in
/-- An augmentation which becomes the value at the added point after a flat base change is, after
that base change, the zeroth cohomology. -/
theorem lTensor_exact_augmentation [Module.Flat P G] {N : ModuleCat.{u} P}
    (ε : N ⟶ F.obj (of (Fin 1))) (hd : ε ≫ (cochains.obj F).d 0 1 = 0)
    (j : (tensorLeft (ModuleCat.of P G)).obj N ≅ F.obj (of PUnit))
    (hj : ModuleCat.of P G ◁ ε ≫ e.inv.app ⦋0⦌ = j.hom ≫ F.map (inrHom (of (Fin 1)) (of PUnit))) :
    Function.Injective (ε.hom.lTensor G) ∧
      Function.Exact (ε.hom.lTensor G) (((cochains.obj F).d 0 1).hom.lTensor G) := by
  let k : of PUnit ≅ of (Fin 1) := FintypeCat.equivEquivIso (Equiv.ofUnique PUnit (Fin 1))
  let s₀ : of (Fin 2) ⟶ of (Fin 1) := ofSimplex.map (SimplexCategory.σ 0)
  have hk : inrHom (of (Fin 1)) (of PUnit) ≫ (pointFirst 0).hom ≫ s₀ = k.hom := by
    exact FintypeCat.hom_ext _ _ fun x => Subsingleton.elim (α := Fin 1) _ _
  have h : (ModuleCat.of P G ◁ ε ≫ e.inv.app ⦋0⦌) ≫ F.map (pointFirst 0).hom ≫ F.map s₀ =
      j.hom ≫ F.map k.hom := by
    refine (congrArg (· ≫ F.map (pointFirst 0).hom ≫ F.map s₀) hj).trans
      ((Category.assoc _ _ _).trans (congrArg (j.hom ≫ ·) ?_))
    exact (congrArg (F.map _ ≫ ·) (F.map_comp _ _).symm).trans
      ((F.map_comp _ _).symm.trans (congrArg F.map hk))
  have hd' : (AlgebraicTopology.AlternatingCofaceMapComplex.objD (ofSimplex ⋙ F) 0).hom ∘ₗ
      ε.hom = 0 := by
    have hz := congr(ModuleCat.Hom.hom $hd)
    rwa [cochains_obj_d] at hz
  rw [cochains_obj_d]
  exact (isDescentDatum_descentIso e).lTensor_exact_of_bijective ε.hom hd'
    (by
      refine Eq.mp ?_ (j ≪≫ F.mapIso k).toLinearEquiv.bijective
      exact congrArg Function.Bijective (funext fun y => congr($h y).symm))

variable [Module.FaithfullyFlat P G]

include e in
/-- Cochains which become those of an added point after a faithfully flat base change have no
cohomology in positive degree. -/
theorem isZero_homology_cochains_of_faithfullyFlat {n : ℕ} (hn : 1 ≤ n) :
    IsZero ((cochains.obj F).homology n) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (cochains.obj F).exactAt_iff' n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact (Module.FaithfullyFlat.lTensor_exact_iff_exact P G _ _).1 (lTensor_exact_cochains e n)

include e in
/-- An augmentation which becomes the value at the added point after a faithfully flat base
change is the zeroth cohomology. -/
theorem mono_and_exact_of_faithfullyFlat {N : ModuleCat.{u} P}
    (ε : N ⟶ F.obj (of (Fin 1))) (hd : ε ≫ (cochains.obj F).d 0 1 = 0)
    (j : (tensorLeft (ModuleCat.of P G)).obj N ≅ F.obj (of PUnit))
    (hj : ModuleCat.of P G ◁ ε ≫ e.inv.app ⦋0⦌ = j.hom ≫ F.map (inrHom (of (Fin 1)) (of PUnit))) :
    Mono ε ∧ (ShortComplex.mk (X₂ := F.obj (of (Fin 1))) ε
      ((cochains.obj F).d 0 1 : F.obj (of (Fin 1)) ⟶ F.obj (of (Fin 2))) hd).Exact := by
  obtain ⟨h₁, h₂⟩ := lTensor_exact_augmentation e ε hd j hj
  refine ⟨(ModuleCat.mono_iff_injective ε).2
    ((Module.FaithfullyFlat.lTensor_injective_iff_injective P G ε.hom).1 h₁), ?_⟩
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact (Module.FaithfullyFlat.lTensor_exact_iff_exact P G _ _).1 h₂

end FintypeCat

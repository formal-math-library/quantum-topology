/-
Local frames of vector bundles, on sections.
-/
import Canon.AlgebraicGeometry.Modules.VectorBundle
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.Topology.Sheaves.Sheaf

/-!
# Local frames of vector bundles

A vector bundle has, around every point, an open `U` and finitely many sections over it which
give a basis of the sections over every open subset of `U`.

## Main results

* `CurveBridge.exists_frame_of_isLocallyFreeData`, `CurveBridge.exists_frame_of_isVectorBundle`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}}

/-- Linear combinations of restrictions of sections over `U`, on an open subset. -/
def frameMap (M : X.Modules) {ι : Type*} [Fintype ι] {U : X.Opens} (e : ι → Γ(M, U))
    {V : X.Opens} (h : V ≤ U) (a : ι → Γ(X, V)) : Γ(M, V) :=
  ∑ i, a i • M.presheaf.map (homOfLE h).op (e i)

/-- A family of sections over `U` is a frame when it gives a basis of the sections over every open
subset of `U`. -/
def IsFrame (M : X.Modules) {ι : Type*} [Fintype ι] {U : X.Opens} (e : ι → Γ(M, U)) : Prop :=
  ∀ (V : X.Opens) (h : V ≤ U), Function.Bijective (frameMap M e h)

section Free

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Every section of the target of an isomorphism out of a finite free sheaf is a unique sum of
images of sections of the free factors. -/
theorem bijective_sum_app_of_isIso {M : SheafOfModules.{u} R} {I : Type u} [Fintype I]
    (φ : SheafOfModules.free I ⟶ M) [IsIso φ] (V : C) :
    Function.Bijective fun a : I → (SheafOfModules.unit R).val.obj (op V) ↦
      ∑ i, ((SheafOfModules.ιFree i ≫ φ).val.app (op V)).hom (a i) := by
  classical
  let δ (j : I) : SheafOfModules.free (R := R) I ⟶ SheafOfModules.unit R :=
    Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan I)
      fun i ↦ if i = j then 𝟙 _ else 0
  have hδ (i j : I) : SheafOfModules.ιFree i ≫ δ j = if i = j then 𝟙 _ else 0 :=
    Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan I) _ i
  have hid : ∑ j, δ j ≫ SheafOfModules.ιFree j = 𝟙 (SheafOfModules.free (R := R) I) :=
    Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) _ _ fun i ↦ by
      change SheafOfModules.ιFree i ≫ (_ : SheafOfModules.free (R := R) I ⟶ _) =
        SheafOfModules.ιFree i ≫ 𝟙 _
      simp only [Preadditive.comp_sum, ← Category.assoc, hδ]
      simp [ite_comp]
  let A {N P : SheafOfModules.{u} R} (g : N ⟶ P) : N.val.obj (op V) →+ P.val.obj (op V) :=
    (g.val.app (op V)).hom.toAddMonoidHom
  have hcomp {N P Q : SheafOfModules.{u} R} (g : N ⟶ P) (h : P ⟶ Q) (s : N.val.obj (op V)) :
      A (g ≫ h) s = A h (A g s) := rfl
  have hcoord (a : I → (SheafOfModules.unit R).val.obj (op V)) (j : I) :
      A (inv φ ≫ δ j) (∑ i, A (SheafOfModules.ιFree i ≫ φ) (a i)) = a j := by
    simp only [map_sum, ← hcomp]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc, hδ]
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [if_neg hi]; rfl) (by simp), if_pos rfl]
    rfl
  refine ⟨fun a b h ↦ funext fun j ↦ ?_, fun s ↦ ⟨fun i ↦ A (inv φ ≫ δ i) s, ?_⟩⟩
  · rw [← hcoord a j, ← hcoord b j]
    exact congrArg (A (inv φ ≫ δ j)) h
  · have h2 : ∑ i, (inv φ ≫ δ i) ≫ SheafOfModules.ιFree i ≫ φ = 𝟙 M := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      rw [show ∑ i, δ i ≫ SheafOfModules.ιFree i ≫ φ = φ by
        simp only [← Category.assoc, ← Preadditive.sum_comp, hid, Category.id_comp]]
      exact IsIso.inv_hom_id φ
    let ev : (M ⟶ M) →+ M.val.obj (op V) := AddMonoidHom.mk' (fun g ↦ A g s) fun _ _ ↦ rfl
    change ∑ i, ev ((inv φ ≫ δ i) ≫ SheafOfModules.ιFree i ≫ φ) = s
    rw [← map_sum, h2]
    rfl

end Free

/-- The factor of a generator sends `1` to the restriction of the generator. -/
private theorem ιFree_π_app_one {M : X.Modules} (q : SheafOfModules.LocalGeneratorsData.{u} M)
    (i : q.I) (j : (q.generators i).I) {V : X.Opens} (h : V ≤ q.X i) :
    ((SheafOfModules.ιFree j ≫ (q.generators i).π).val.app (op (Over.mk (homOfLE h)))).hom
        (1 : Γ(X, V)) =
      M.presheaf.map (homOfLE h).op (((q.generators i).s j).val (op (Over.mk (𝟙 (q.X i))))) := by
  refine (congrArg
    (fun t : (SheafOfModules.over M (q.X i)).sections ↦ t.val (op (Over.mk (homOfLE h))))
    (congrFun ((SheafOfModules.freeHomEquiv _).apply_symm_apply (q.generators i).s) j)).trans ?_
  exact (((q.generators i).s j).property
    (Over.homMk (homOfLE h) : Over.mk (homOfLE h) ⟶ Over.mk (𝟙 (q.X i))).op).symm

/-- The generators of a local trivialisation form a frame on their open. -/
theorem exists_frame_of_isLocallyFreeData {M : X.Modules}
    (q : SheafOfModules.LocalGeneratorsData.{u} M) (hq : q.IsLocallyFreeData) (i : q.I)
    [Fintype (q.generators i).I] :
    ∃ e : (q.generators i).I → Γ(M, q.X i), IsFrame M e := by
  have := hq.isIso i
  let S := (q.generators i).s
  let top : Over (q.X i) := Over.mk (𝟙 (q.X i))
  let e₀ : (q.generators i).I → Γ(M, q.X i) := fun j ↦ (S j).val (op top)
  have hframe : IsFrame M e₀ := fun V h ↦ by
    convert! bijective_sum_app_of_isIso (q.generators i).π (Over.mk (homOfLE h)) using 1
    funext a
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let W : Over (q.X i) := Over.mk (homOfLE h)
    have h1 := ιFree_π_app_one q i j h
    exact (congrArg (fun s : Γ(M, V) ↦ a j • s) h1.symm).trans ((LinearMap.map_smul
      ((SheafOfModules.ιFree j ≫ (q.generators i).π).val.app (op W)).hom (a j)
        (1 : Γ(X, V))).symm.trans (congrArg _ (mul_one (a j))))
  exact ⟨e₀, hframe⟩

/-- A vector bundle has a frame around every point. -/
theorem exists_frame_of_isVectorBundle {M : X.Modules} (hM : M.IsVectorBundle) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (e : Fin n → Γ(M, U)), IsFrame M e := by
  obtain ⟨q, hq, hfin⟩ := hM
  obtain ⟨i, hi⟩ : ∃ i, x ∈ q.X i := by
    obtain ⟨W, g, ⟨i, ⟨k⟩⟩, hW⟩ := q.coversTop (⊤ : X.Opens) x trivial
    exact ⟨i, k.le hW⟩
  have := (hfin.isFiniteType i).finite
  have := Fintype.ofFinite (q.generators i).I
  obtain ⟨e₀, hframe⟩ := exists_frame_of_isLocallyFreeData q hq i
  let ε := Fintype.equivFin (q.generators i).I
  refine ⟨q.X i, hi, _, fun j ↦ e₀ (ε.symm j), fun V h ↦ ?_⟩
  convert! (hframe V h).comp (Equiv.arrowCongr ε.symm (Equiv.refl _)).bijective using 1
  funext a
  simp only [frameMap, Function.comp_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq,
    Equiv.symm_symm]
  exact Fintype.sum_equiv ε.symm _ _ fun j ↦ by rw [ε.apply_symm_apply]

end ClassicalLanglands.CurveBridge

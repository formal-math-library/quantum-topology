import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Modules over the endomorphisms of a compact projective object

Let `O` be a compact object in degree zero of a triangulated category with a t-structure, without
maps to objects in negative degrees, and detecting the objects in degree zero.  Then the objects in
degree zero are the modules over the endomorphisms of `O`.

## Main results

* `CategoryTheory.Triangulated.exists_comp_eq_of_linearMap`,
  `CategoryTheory.Triangulated.eq_of_forall_comp_eq`: maps are linear maps.
* `CategoryTheory.Triangulated.exists_linearEquiv_of_module`: every module occurs.
-/

universe w v u

open CategoryTheory Limits Pretriangulated Triangulated
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] {O : C} (J : Type w)

/-- Maps to a sum of copies of a compact object are combinations of the inclusions. -/
theorem span_range_ι (hc : factorsFiniteSums.{w} C O) :
    Submodule.span (End O)ᵐᵒᵖ (Set.range (Sigma.ι fun _ : J => O)) = ⊤ := by
  refine top_unique fun y _ => ?_
  obtain ⟨s, hs⟩ := hc (fun _ : J => O) y
  rw [← hs, sigmaRestrict, Preadditive.comp_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← Category.assoc]
  exact Submodule.smul_mem _ (MulOpposite.op (End.of (y ≫ sigmaProj _ j)))
    (Submodule.subset_span ⟨j, rfl⟩)

/-- The inclusions into a sum of copies of an object are independent. -/
theorem linearIndependent_ι : LinearIndependent (End O)ᵐᵒᵖ (Sigma.ι fun _ : J => O) := by
  refine linearIndependent_iff'.2 fun s g hg j hj => ?_
  have h : (∑ i ∈ s, g i • Sigma.ι (fun _ : J => O) i) ≫ sigmaProj _ j = (g j).unop := by
    rw [Preadditive.sum_comp, Finset.sum_eq_single_of_mem j hj fun i _ hij => ?_]
    · rw [End.smul_left, Category.assoc, ι_sigmaProj_self, Category.comp_id]
    · rw [End.smul_left, Category.assoc, ι_sigmaProj_of_ne _ hij, comp_zero]
  rw [hg, zero_comp] at h
  exact MulOpposite.unop_injective h.symm

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] {t : TStructure C}

omit [HasCoproducts.{w} C] in
/-- The truncation of an object in nonpositive degrees has the same maps from a projective
object. -/
theorem exists_truncation (h : ∀ Z, t.IsLE Z (-1) → ∀ f : O ⟶ Z, f = 0) (Z : C) [t.IsLE Z 0] :
    ∃ (N : C) (u : Z ⟶ N), t.IsLE N 0 ∧ t.IsGE N 0 ∧
      Function.Bijective fun y : O ⟶ Z => y ≫ u := by
  have hT := t.triangleLTGE_distinguished 0 Z
  let L := (t.truncLT 0).obj Z
  have hL : t.IsLE L (-1) := t.isLE_truncLT_obj Z 0 (-1)
  have : t.IsLE (L⟦(1 : ℤ)⟧) (-2) := t.isLE_shift L (-1) 1 (-2)
  have hL' : t.IsLE (L⟦(1 : ℤ)⟧) (-1) := t.isLE_of_le _ (-2) (-1)
  refine ⟨(t.truncGE 0).obj Z, (t.truncGEπ 0).app Z, t.isLE₂ _ (rot_of_distTriang _ hT) 0 ‹_›
    (t.isLE_of_le (L⟦(1 : ℤ)⟧) (-1) 0), inferInstance, fun y z hyz => ?_, fun y => ?_⟩
  · obtain ⟨f, hf⟩ : ∃ f : O ⟶ L, y - z = f ≫ (t.truncLTι 0).app Z :=
      Triangle.coyoneda_exact₂ _ hT (y - z) ((Preadditive.sub_comp _ _ _).trans
        (sub_eq_zero.2 hyz))
    rw [← sub_eq_zero, hf, h L hL f, zero_comp]
  · exact (Triangle.coyoneda_exact₃ _ hT y (h _ hL' _)).imp fun _ => Eq.symm

variable (hO : t.IsLE O 0)

include hO

/-- Sums of copies of an object are in the same degrees. -/
theorem isLE_sigma : t.IsLE (∐ fun _ : J => O) 0 :=
  (t.isLE_iff_orthogonal 0 1 rfl _).2 fun _ f hY => Sigma.hom_ext _ _ fun j => by
    rw [comp_zero]
    exact t.zero _ 0 1

variable (h : ∀ Z, t.IsLE Z (-1) → ∀ f : O ⟶ Z, f = 0)

include h

variable {J} in
/-- Maps from a projective object lift to the cones of maps from sums of copies of it. -/
theorem exists_cone {B : C} [t.IsLE B 0] (x : J → (O ⟶ B)) :
    ∃ (Z : C) (π : B ⟶ Z) (δ : Z ⟶ (∐ fun _ : J => O)⟦(1 : ℤ)⟧),
      Triangle.mk (Sigma.desc x) π δ ∈ distTriang C ∧ t.IsLE Z 0 ∧
        ∀ f : O ⟶ Z, ∃ y : O ⟶ B, y ≫ π = f := by
  have hP := isLE_sigma J hO
  obtain ⟨Z, π, δ, hT⟩ := distinguished_cocone_triangle (Sigma.desc x)
  have hP' : t.IsLE ((∐ fun _ : J => O)⟦(1 : ℤ)⟧) (-1) := t.isLE_shift _ 0 1 (-1)
  refine ⟨Z, π, δ, hT, t.isLE₂ _ (rot_of_distTriang _ hT) 0 ‹_›
    (t.isLE_of_le ((∐ fun _ : J => O)⟦(1 : ℤ)⟧) (-1) 0), fun f => ?_⟩
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₃ _ hT f (h _ hP' _)
  exact ⟨y, hy.symm⟩

variable [LocallySmall.{w} C]

/-- **Every module** over the endomorphisms of `O` is that of an object in degree zero. -/
theorem exists_linearEquiv_of_module (hc : factorsFiniteSums.{w} C O) (M : Type*) [Small.{w} M]
    [AddCommGroup M] [Module (End O)ᵐᵒᵖ M] :
    ∃ N : C, t.IsLE N 0 ∧ t.IsGE N 0 ∧ Nonempty ((O ⟶ N) ≃ₗ[(End O)ᵐᵒᵖ] M) := by
  -- the free module on the elements of `M`
  let e := equivShrink.{w} M
  let P := ∐ fun _ : Shrink.{w} M => O
  have hP : t.IsLE P 0 := isLE_sigma _ hO
  let b := Module.Basis.mk (linearIndependent_ι (Shrink.{w} M)) (span_range_ι _ hc).ge
  let Ψ : (O ⟶ P) →ₗ[(End O)ᵐᵒᵖ] M := b.constr ℕ e.symm
  have hΨ : Function.Surjective Ψ := fun m => ⟨b (e m), by simp [Ψ]⟩
  -- the cone of its relations
  let f := equivShrink.{w} (LinearMap.ker Ψ)
  let x (k) : O ⟶ P := (f.symm k).1
  obtain ⟨Z, π, δ, hT, hZ, hπ⟩ := exists_cone hO h x
  let Q : (O ⟶ P) →ₗ[(End O)ᵐᵒᵖ] (O ⟶ Z) := ((preadditiveCoyonedaObj O).map π).hom
  have w : Sigma.desc x ≫ π = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hx : Ψ ∘ₗ ((preadditiveCoyonedaObj O).map (Sigma.desc x)).hom = 0 :=
    LinearMap.ext_on_range (span_range_ι _ hc) fun k =>
      (congrArg Ψ (Sigma.ι_desc x k)).trans (f.symm k).2
  have hker : LinearMap.ker Q = LinearMap.ker Ψ := by
    refine le_antisymm (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨z, hz⟩ : ∃ z, y = z ≫ Sigma.desc x := Triangle.coyoneda_exact₂ _ hT y hy
      rw [hz]
      exact LinearMap.congr_fun hx z
    · have hy' : Sigma.ι _ (f ⟨y, hy⟩) ≫ Sigma.desc x = y := (Sigma.ι_desc _ _).trans
        (congrArg Subtype.val (f.symm_apply_apply ⟨y, hy⟩))
      change y ≫ π = 0
      rw [← hy', Category.assoc, w, comp_zero]
  obtain ⟨N, u, hN, hN', hu⟩ := exists_truncation h Z
  exact ⟨N, hN, hN', ⟨(LinearEquiv.ofBijective ((preadditiveCoyonedaObj O).map u).hom hu).symm.trans
    ((LinearMap.quotKerEquivOfSurjective Q hπ).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective Ψ hΨ)))⟩⟩

variable (h' : ∀ Z, t.IsLE Z 0 → (∀ f : O ⟶ Z, f = 0) → t.IsLE Z (-1))

include h'

/-- Every object in nonpositive degrees is covered by copies of `O`. -/
theorem exists_cover_of_isLE (V : C) [t.IsLE V 0] :
    ∃ (J : Type w) (x : J → (O ⟶ V)) (F : C) (i : F ⟶ ∐ fun _ : J => O) (δ : V ⟶ F⟦(1 : ℤ)⟧),
      Function.Surjective x ∧ Triangle.mk i (Sigma.desc x) δ ∈ distTriang C ∧ t.IsLE F 0 := by
  let e := equivShrink.{w} (O ⟶ V)
  obtain ⟨Z, π, δ, hT, hZ, hπ⟩ := exists_cone hO h (B := V) e.symm
  have w : Sigma.desc e.symm ≫ π = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hZ' : t.IsLE Z (-1) := h' Z hZ fun f => by
    obtain ⟨y, rfl⟩ := hπ f
    obtain ⟨j, rfl⟩ := e.symm.surjective y
    rw [← Sigma.ι_desc e.symm j, Category.assoc, w, comp_zero]
  exact ⟨_, e.symm, Z⟦(-1 : ℤ)⟧, _, _, e.symm.surjective, inv_rot_of_distTriang _ hT,
    t.isLE_shift Z (-1) (-1) 0⟩

/-- Maps between objects in degree zero are determined on `O`. -/
theorem eq_of_forall_comp_eq {V N : C} [t.IsLE V 0] [t.IsGE N 0] {f g : V ⟶ N}
    (hfg : ∀ x : O ⟶ V, x ≫ f = x ≫ g) : f = g := by
  obtain ⟨J, x, F, i, δ, hx, hT, hF⟩ := exists_cover_of_isLE.{w} hO h h' V
  have hF' : t.IsLE (F⟦(1 : ℤ)⟧) (-1) := t.isLE_shift F 0 1 (-1)
  have w : Sigma.desc x ≫ (f - g) = 0 := Sigma.hom_ext _ _ fun j => by simp [hfg]
  obtain ⟨r, hr⟩ : ∃ r : F⟦(1 : ℤ)⟧ ⟶ N, f - g = δ ≫ r := Triangle.yoneda_exact₃ _ hT _ w
  rw [← sub_eq_zero, hr, t.zero r (-1) 0, comp_zero]

/-- **Linear maps are maps**, between objects in degree zero. -/
theorem exists_comp_eq_of_linearMap (hc : factorsFiniteSums.{w} C O) {V N : C} [t.IsLE V 0]
    [t.IsGE N 0] (φ : (O ⟶ V) →ₗ[(End O)ᵐᵒᵖ] (O ⟶ N)) : ∃ f : V ⟶ N, ∀ x, x ≫ f = φ x := by
  obtain ⟨J, x, F, i, δ, hx, hT, hF⟩ := exists_cover_of_isLE.{w} hO h h' V
  let b : (∐ fun _ : J => O) ⟶ N := Sigma.desc fun j => φ (x j)
  have w : i ≫ Sigma.desc x = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hφ : ((preadditiveCoyonedaObj O).map b).hom =
      φ ∘ₗ ((preadditiveCoyonedaObj O).map (Sigma.desc x)).hom :=
    LinearMap.ext_on_range (span_range_ι J hc) fun j =>
      (Sigma.ι_desc _ _).trans (congrArg φ (Sigma.ι_desc _ _)).symm
  have hb : i ≫ b = 0 := eq_of_forall_comp_eq.{w} hO h h' fun y => by
    have hy : (y ≫ i) ≫ b = φ ((y ≫ i) ≫ Sigma.desc x) := LinearMap.congr_fun hφ (y ≫ i)
    rw [← Category.assoc, hy, Category.assoc, w, comp_zero, comp_zero, map_zero]
  obtain ⟨f, hf⟩ : ∃ f : V ⟶ N, b = Sigma.desc x ≫ f := Triangle.yoneda_exact₂ _ hT b hb
  refine ⟨f, fun y => ?_⟩
  obtain ⟨j, rfl⟩ := hx y
  calc x j ≫ f = Sigma.ι _ j ≫ b := by rw [hf, Sigma.ι_desc_assoc]
    _ = φ (x j) := Sigma.ι_desc _ _

end CategoryTheory.Triangulated

end

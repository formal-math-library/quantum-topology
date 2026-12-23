import Canon.Lemmas.ComplementaryLemmas.LineStack.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The projection formula for invertible modules
-/

noncomputable section

universe w v u

open CategoryTheory Opposite Bicategory MonoidalCategory

namespace ComplementaryLemmas

section Scalars

variable {R : Type u} [CommRing R] {P N N' : ModuleCat.{u} R}

/-- The map `n ↦ m ⊗ n`. -/
def tmulLeft (m : P) : N ⟶ P ⊗ N := ModuleCat.ofHom (TensorProduct.mk R P N m)

theorem tmulLeft_add (m m' : P) : (tmulLeft (m + m') : N ⟶ _) = tmulLeft m + tmulLeft m' :=
  ModuleCat.hom_ext (map_add (TensorProduct.mk R P N) m m')

theorem tmulLeft_smul (r : R) (m : P) : (tmulLeft (r • m) : N ⟶ _) = r • tmulLeft m :=
  ModuleCat.hom_ext (map_smul (TensorProduct.mk R P N) r m)

theorem tmulLeft_sum {ι : Type*} (s : Finset ι) (m : ι → P) :
    (tmulLeft (∑ i ∈ s, m i) : N ⟶ _) = ∑ i ∈ s, tmulLeft (m i) :=
  map_sum (AddMonoidHom.mk' tmulLeft tmulLeft_add) m s

theorem tmulLeft_ext {φ ψ : P ⊗ N ⟶ N'} (h : ∀ m, tmulLeft m ≫ φ = tmulLeft m ≫ ψ) : φ = ψ :=
  ModuleCat.MonoidalCategory.tensor_ext fun m n => ConcreteCategory.congr_hom (h m) n

end Scalars

namespace LineStack

variable {C : Type w} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}} (L : LineStack F 𝒪) {Y T : C} (f : Y ⟶ T) (x : F.obj ⟨op T⟩)

variable {f x} in
/-- Maps from the product with a pullback are determined by the pullbacks of sections. -/
theorem tensor_ext {N N' : ModuleCat.{u} (𝒪.obj (op Y))} {φ ψ : L.S (pull f x) ⊗ N ⟶ N'}
    (h : ∀ m, tmulLeft (L.res f x m) ≫ φ = tmulLeft (L.res f x m) ≫ ψ) : φ = ψ := by
  let c (φ : L.S (pull f x) ⊗ N ⟶ N') : L.S (pull f x) →ₗ[𝒪.obj (op Y)] N →ₗ[𝒪.obj (op Y)] N' :=
    TensorProduct.curry φ.hom
  have e : ModuleCat.ofHom (c φ) = ModuleCat.ofHom (c ψ) :=
    L.sec_ext fun m => ModuleCat.hom_ext_iff.1 (h m)
  exact ModuleCat.hom_ext (TensorProduct.ext (ModuleCat.hom_ext_iff.1 e))

theorem res_sum {ι : Type*} (s : Finset ι) (m : ι → L.S x) :
    L.res f x (∑ i ∈ s, m i) = ∑ i ∈ s, L.res f x (m i) :=
  map_sum (AddMonoidHom.mk' (L.res f x) (L.res_add f x)) m s

variable (G : ModuleCat.{u} (𝒪.obj (op T)) ⥤ ModuleCat.{u} (𝒪.obj (op Y)))

/-- The projection formula `f^* P ⊗ G(N) ≅ G(P ⊗ N)` for linear functors `G`. -/
theorem exists_projection (ha : ∀ {M N} (φ ψ : M ⟶ N), G.map (φ + ψ) = G.map φ + G.map ψ)
    (hG : ∀ {M N} (a : 𝒪.obj (op T)) (φ : M ⟶ N), G.map (a • φ) = (𝒪.map f.op).hom a • G.map φ)
    (N : ModuleCat.{u} (𝒪.obj (op T))) : ∃ θ : L.S (pull f x) ⊗ G.obj N ≅ G.obj (L.S x ⊗ N),
      ∀ m, tmulLeft (L.res f x m) ≫ θ.hom = G.map (tmulLeft m) := by
  have := L.invertible x
  have : G.Additive := ⟨ha _ _⟩
  obtain ⟨h, hh⟩ := L.exists_ext f x (ModuleCat.of _ (G.obj N →ₗ[𝒪.obj (op Y)] G.obj (L.S x ⊗ N)))
    (AddMonoidHom.mk' (fun m => (G.map (tmulLeft m)).hom) fun m m' => by
      rw [tmulLeft_add, G.map_add]; rfl) fun r m => by
      change (G.map (tmulLeft (r • m))).hom = _
      rw [tmulLeft_smul, hG]
      rfl
  obtain ⟨n, p, l, -, -, hpl⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective (𝒪.obj (op T)) (L.S x)
  let q (i : Fin n) : L.S x := p fun j => if i = j then 1 else 0
  have hq (m : L.S x) : ∑ i, l m i • q i = m :=
    (LinearMap.pi_apply_eq_sum_univ p (l m)).symm.trans (LinearMap.congr_fun hpl m)
  let c (i : Fin n) : L.S x ⊗ N ⟶ N := ModuleCat.ofHom
    (TensorProduct.lift (LinearMap.lsmul _ N ∘ₗ LinearMap.proj i ∘ₗ l))
  have hc (i : Fin n) (m : L.S x) : tmulLeft m ≫ c i = l m i • 𝟙 N := rfl
  let θ : L.S (pull f x) ⊗ G.obj N ⟶ G.obj (L.S x ⊗ N) := ModuleCat.ofHom (TensorProduct.lift h.hom)
  have hθ (m : L.S x) : tmulLeft (L.res f x m) ≫ θ = G.map (tmulLeft m) := ModuleCat.hom_ext (hh m)
  refine ⟨⟨θ, ∑ i, G.map (c i) ≫ tmulLeft (L.res f x (q i)), L.tensor_ext fun m => ?_, ?_⟩, hθ⟩
  · rw [reassoc_of% hθ m, Preadditive.comp_sum]
    simp_rw [← G.map_comp_assoc, hc, hG, G.map_id, Linear.smul_comp, Category.id_comp,
      ← tmulLeft_smul, ← L.res_smul, ← tmulLeft_sum, ← L.res_sum, hq, Category.comp_id]
  · rw [Preadditive.sum_comp]
    simp_rw [Category.assoc, hθ, ← G.map_comp, ← G.map_sum]
    rw [← G.map_id]
    refine congrArg G.map (tmulLeft_ext fun m => ?_)
    rw [Preadditive.comp_sum]
    simp_rw [← Category.assoc, hc, Linear.smul_comp, Category.id_comp, ← tmulLeft_smul,
      ← tmulLeft_sum, hq, Category.comp_id]

end LineStack

end ComplementaryLemmas

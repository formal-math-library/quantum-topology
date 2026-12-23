/-
Balanced transformations determined at one object that generates the second factor.
-/
import Canon.Lemmas.PrTensor.BalancedCentering
import Canon.TensorCat.Balanced

/-!
# Balanced transformations along a section of the action

Let `W` act on `M` from the right and on `N` from the left, and let `e` be an object of `N`
with a functor `ι : N ⥤ W` such that `ι n ⊙ₗ e ≅ n` naturally (`ActionSection`). A
transformation `θ` between the values of two balanced functors at the objects `(m, e)`
extends to all `(m, n)` (`ActionSection.extend`). The extension commutes with the balancings
at `(m, w, n)` as soon as it does at `(m, w ⊗ ι n, e)` (`ActionSection.IsCompatibleAt`), and
the class of the latter places is closed under isomorphisms and under tensor products.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

/-- An object `e` of a module category `N` over `W` with a functor `ι : N ⥤ W` and isomorphisms
`ι n ⊙ₗ e ≅ n` natural in `n`. -/
structure ActionSection (W : Type u) [Category.{v} W] [MonoidalCategory W] (N : Type u)
    [Category.{v} N] [MonoidalLeftAction W N] where
  /-- The generating object. -/
  e : N
  /-- The section. -/
  ι : N ⥤ W
  /-- The isomorphism `ι n ⊙ₗ e ≅ n`. -/
  iso (n : N) : ι.obj n ⊙ₗ e ≅ n
  /-- The isomorphisms are natural. -/
  iso_naturality {n n' : N} (f : n ⟶ n') :
    (ι.map f ⊵ₗ e) ≫ (iso n').hom = (iso n).hom ≫ f

variable {k : Type w} [Field k] {W : Type u} [Category.{v} W] [MonoidalCategory W]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

namespace ActionSection

variable (σ : ActionSection W N) {G G' : TensorCat.BalancedFunctor k W M N L}
  (θ : G.functor.flip.obj σ.e ⟶ G'.functor.flip.obj σ.e)

/-- The extension of a transformation at the objects `(m, e)` to all `(m, n)`: transported
along `G (m, n) ≅ G (m, ι n ⊙ₗ e) ≅ G (m ⊙ᵣ ι n, e)`. -/
def extendApp (m : M) (n : N) : (G.functor.obj m).obj n ⟶ (G'.functor.obj m).obj n :=
  (G.functor.obj m).map (σ.iso n).inv ≫ (G.balancing m (σ.ι.obj n) σ.e).inv ≫
    θ.app (m ⊙ᵣ σ.ι.obj n) ≫ (G'.balancing m (σ.ι.obj n) σ.e).hom ≫
      (G'.functor.obj m).map (σ.iso n).hom

/-- The extension is natural in the second variable. -/
theorem extendApp_naturality_right (m : M) {n n' : N} (h : n ⟶ n') :
    (G.functor.obj m).map h ≫ σ.extendApp θ m n' =
      σ.extendApp θ m n ≫ (G'.functor.obj m).map h := by
  have h₁ : h ≫ (σ.iso n').inv = (σ.iso n).inv ≫ (σ.ι.map h ⊵ₗ σ.e) := by
    rw [Iso.eq_inv_comp, ← reassoc_of% σ.iso_naturality h, Iso.hom_inv_id, Category.comp_id]
  have h₂ : (G.functor.obj m).map (σ.ι.map h ⊵ₗ σ.e) ≫
      (G.balancing m (σ.ι.obj n') σ.e).inv =
        (G.balancing m (σ.ι.obj n) σ.e).inv ≫
          (G.functor.map (m ⊴ᵣ σ.ι.map h)).app σ.e := by
    rw [Iso.comp_inv_eq, Category.assoc, PrTensorLemmas.balancing_hom_naturality_middle,
      Iso.inv_hom_id_assoc]
  have h₃ : (G.functor.map (m ⊴ᵣ σ.ι.map h)).app σ.e ≫ θ.app (m ⊙ᵣ σ.ι.obj n') =
      θ.app (m ⊙ᵣ σ.ι.obj n) ≫ (G'.functor.map (m ⊴ᵣ σ.ι.map h)).app σ.e :=
    θ.naturality (m ⊴ᵣ σ.ι.map h)
  simp only [extendApp, Category.assoc]
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, reassoc_of% h₂, reassoc_of% h₃,
    reassoc_of% (PrTensorLemmas.balancing_hom_naturality_middle G' m (σ.ι.map h) σ.e)]
  simp only [← Functor.map_comp, σ.iso_naturality h]

/-- The extension is natural in the first variable. -/
theorem extendApp_naturality_left {m m' : M} (f : m ⟶ m') (n : N) :
    (G.functor.map f).app n ≫ σ.extendApp θ m' n =
      σ.extendApp θ m n ≫ (G'.functor.map f).app n := by
  have h₁ : (G.functor.map f).app (σ.ι.obj n ⊙ₗ σ.e) ≫
      (G.balancing m' (σ.ι.obj n) σ.e).inv =
        (G.balancing m (σ.ι.obj n) σ.e).inv ≫
          (G.functor.map (f ⊵ᵣ σ.ι.obj n)).app σ.e := by
    rw [Iso.comp_inv_eq, Category.assoc, PrTensorLemmas.balancing_hom_naturality_left,
      Iso.inv_hom_id_assoc]
  have h₂ : (G.functor.map (f ⊵ᵣ σ.ι.obj n)).app σ.e ≫ θ.app (m' ⊙ᵣ σ.ι.obj n) =
      θ.app (m ⊙ᵣ σ.ι.obj n) ≫ (G'.functor.map (f ⊵ᵣ σ.ι.obj n)).app σ.e :=
    θ.naturality (f ⊵ᵣ σ.ι.obj n)
  simp only [extendApp, Category.assoc]
  rw [← NatTrans.naturality_assoc, reassoc_of% h₁, reassoc_of% h₂,
    reassoc_of% (PrTensorLemmas.balancing_hom_naturality_left G' f (σ.ι.obj n) σ.e)]
  simp only [← NatTrans.naturality]

/-- The extension as a natural transformation of functors of two variables. -/
@[simps]
def extend : G.functor ⟶ G'.functor where
  app m :=
    { app := fun n => σ.extendApp θ m n
      naturality := fun _ _ h => σ.extendApp_naturality_right θ m h }
  naturality _ _ f := NatTrans.ext (funext fun n => σ.extendApp_naturality_left θ f n)

/-- The extension commutes with the balancings at the place `(m, w, n)`. -/
def IsBalancedAt (m : M) (w : W) (n : N) : Prop :=
  (G.balancing m w n).hom ≫ σ.extendApp θ m (w ⊙ₗ n) =
    σ.extendApp θ (m ⊙ᵣ w) n ≫ (G'.balancing m w n).hom

/-- The extension is compatible with `θ` at the place `(m, v, e)`. -/
def IsCompatibleAt (m : M) (v : W) : Prop :=
  (G.balancing m v σ.e).hom ≫ σ.extendApp θ m (v ⊙ₗ σ.e) =
    θ.app (m ⊙ᵣ v) ≫ (G'.balancing m v σ.e).hom

variable {σ θ}

/-- The extension is compatible at the values of the section. -/
theorem isCompatibleAt_ι (m : M) (n : N) : σ.IsCompatibleAt θ m (σ.ι.obj n) := by
  have h := σ.extendApp_naturality_right θ m (σ.iso n).hom
  unfold IsCompatibleAt
  rw [← cancel_mono ((G'.functor.obj m).map (σ.iso n).hom)]
  simp only [Category.assoc, ← h]
  simp [extendApp]

/-- Compatibility is invariant under isomorphisms in the acting category. -/
theorem IsCompatibleAt.of_iso {m : M} {v v' : W} (i : v ≅ v')
    (h : σ.IsCompatibleAt θ m v) : σ.IsCompatibleAt θ m v' := by
  unfold IsCompatibleAt at h ⊢
  rw [← cancel_epi ((G.functor.map (m ⊴ᵣ i.hom)).app σ.e),
    reassoc_of% (PrTensorLemmas.balancing_hom_naturality_middle G m i.hom σ.e),
    σ.extendApp_naturality_right θ m, reassoc_of% h,
    ← PrTensorLemmas.balancing_hom_naturality_middle G' m i.hom σ.e]
  have h₂ : (G.functor.map (m ⊴ᵣ i.hom)).app σ.e ≫ θ.app (m ⊙ᵣ v') =
      θ.app (m ⊙ᵣ v) ≫ (G'.functor.map (m ⊴ᵣ i.hom)).app σ.e :=
    θ.naturality (m ⊴ᵣ i.hom)
  rw [reassoc_of% h₂]

/-- Compatibility is invariant under isomorphisms in the first factor. -/
theorem IsCompatibleAt.of_iso_left {m m' : M} {v : W} (i : m ≅ m')
    (h : σ.IsCompatibleAt θ m v) : σ.IsCompatibleAt θ m' v := by
  unfold IsCompatibleAt at h ⊢
  have : IsIso (i.hom ⊵ᵣ v) := inferInstance
  rw [← cancel_epi ((G.functor.map (i.hom ⊵ᵣ v)).app σ.e),
    reassoc_of% (PrTensorLemmas.balancing_hom_naturality_left G i.hom v σ.e),
    σ.extendApp_naturality_left θ i.hom, reassoc_of% h,
    ← PrTensorLemmas.balancing_hom_naturality_left G' i.hom v σ.e]
  have h₂ : (G.functor.map (i.hom ⊵ᵣ v)).app σ.e ≫ θ.app (m' ⊙ᵣ v) =
      θ.app (m ⊙ᵣ v) ≫ (G'.functor.map (i.hom ⊵ᵣ v)).app σ.e :=
    θ.naturality (i.hom ⊵ᵣ v)
  rw [reassoc_of% h₂]

/-- Balancedness is invariant under isomorphisms in the second factor. -/
theorem IsBalancedAt.of_iso {m : M} {w : W} {n n' : N} (i : n ≅ n')
    (h : σ.IsBalancedAt θ m w n) : σ.IsBalancedAt θ m w n' := by
  unfold IsBalancedAt at h ⊢
  rw [← cancel_epi ((G.functor.obj (m ⊙ᵣ w)).map i.hom),
    reassoc_of% (PrTensorLemmas.balancing_hom_naturality_right G m w i.hom),
    σ.extendApp_naturality_right θ m, reassoc_of% h,
    reassoc_of% (σ.extendApp_naturality_right θ (m ⊙ᵣ w) i.hom)]
  rw [← PrTensorLemmas.balancing_hom_naturality_right G' m w i.hom]

section Tensor

variable {m : M} {w v : W}

/-- The compatibility at a tensor product, with the pentagons of both balancings removed. -/
theorem isCompatibleAt_tensor_iff :
    σ.IsCompatibleAt θ m (w ⊗ v) ↔
      (G.balancing (m ⊙ᵣ w) v σ.e).hom ≫ (G.balancing m w (v ⊙ₗ σ.e)).hom ≫
          σ.extendApp θ m (w ⊙ₗ v ⊙ₗ σ.e) =
        θ.app ((m ⊙ᵣ w) ⊙ᵣ v) ≫ (G'.balancing (m ⊙ᵣ w) v σ.e).hom ≫
          (G'.balancing m w (v ⊙ₗ σ.e)).hom := by
  have h₂ : (G.functor.map (αᵣ m w v).hom).app σ.e ≫ θ.app ((m ⊙ᵣ w) ⊙ᵣ v) =
      θ.app (m ⊙ᵣ (w ⊗ v)) ≫ (G'.functor.map (αᵣ m w v).hom).app σ.e :=
    θ.naturality (αᵣ m w v).hom
  unfold IsCompatibleAt
  conv_rhs =>
    rw [← cancel_epi ((G.functor.map (αᵣ m w v).hom).app σ.e), reassoc_of% G.pentagon,
      σ.extendApp_naturality_right θ m, reassoc_of% h₂, G'.pentagon]
    simp only [← Category.assoc]
    rw [cancel_mono]

/-- From compatibility at `(m ⊙ᵣ w, v)` and balancedness at `(m, w, v ⊙ₗ e)`, compatibility at
`(m, w ⊗ v)`. -/
theorem IsCompatibleAt.tensor (h₁ : σ.IsCompatibleAt θ (m ⊙ᵣ w) v)
    (h₂ : σ.IsBalancedAt θ m w (v ⊙ₗ σ.e)) : σ.IsCompatibleAt θ m (w ⊗ v) := by
  rw [isCompatibleAt_tensor_iff, h₂, reassoc_of% h₁]

/-- From compatibility at `(m, w ⊗ v)` and balancedness at `(m, w, v ⊙ₗ e)`, compatibility at
`(m ⊙ᵣ w, v)`. -/
theorem IsCompatibleAt.of_tensor (h₁ : σ.IsCompatibleAt θ m (w ⊗ v))
    (h₂ : σ.IsBalancedAt θ m w (v ⊙ₗ σ.e)) : σ.IsCompatibleAt θ (m ⊙ᵣ w) v := by
  rw [isCompatibleAt_tensor_iff, h₂, ← Category.assoc, ← Category.assoc, cancel_mono] at h₁
  exact h₁

/-- From compatibility at `(m, w ⊗ v)` and at `(m ⊙ᵣ w, v)`, balancedness at
`(m, w, v ⊙ₗ e)`. -/
theorem IsCompatibleAt.isBalancedAt (h₁ : σ.IsCompatibleAt θ m (w ⊗ v))
    (h₂ : σ.IsCompatibleAt θ (m ⊙ᵣ w) v) : σ.IsBalancedAt θ m w (v ⊙ₗ σ.e) := by
  rw [isCompatibleAt_tensor_iff, ← reassoc_of% h₂, cancel_epi] at h₁
  exact h₁

end Tensor

/-- The extension commutes with the balancings at `(m, w, n)` when it is compatible at
`(m, w ⊗ ι n)`. -/
theorem isBalancedAt_of_isCompatibleAt {m : M} {w : W} {n : N}
    (h : σ.IsCompatibleAt θ m (w ⊗ σ.ι.obj n)) : σ.IsBalancedAt θ m w n :=
  (h.isBalancedAt (isCompatibleAt_ι _ n)).of_iso (σ.iso n)

end ActionSection

end BraidedDualizability.BrDual

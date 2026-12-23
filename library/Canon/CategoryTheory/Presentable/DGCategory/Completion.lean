import Canon.CategoryTheory.Linear.DifferentialGraded.Simpson
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.Tactic.Module

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace CategoryTheory.DGCategory

variable {k : Type w} [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [DGCategory k C]

/-- An object of `ℰ'~`: `U ∈ ℰ'` with `η ∈ Hom¹(U, U)` and `d(η) + η² = 0` (Maurer–Cartan).
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
structure TwistedObject where
  /-- The underlying object of `ℰ'`. -/
  U : C
  /-- The twisting element. -/
  η : U ⟶ U
  /-- The twisting element has degree `1`. -/
  η_mem : η ∈ homDeg U U 1
  /-- The Maurer–Cartan equation `d(η) + η² = 0`. -/
  maurerCartan : d U U η + η ≫ η = 0

namespace TwistedObject

variable {C}

/-- `U ∈ ℰ'` inside `ℰ'~`, with `η = 0`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
def of (U : C) : TwistedObject C := ⟨U, 0, Submodule.zero_mem _, by simp⟩

/-- The twisted differential `d~ f = d f + f ≫ ξ - η ≫ parity f` on `Hom((U, η), (V, ξ))`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
noncomputable def twistedD (A B : TwistedObject C) : (A.U ⟶ B.U) →ₗ[k] (A.U ⟶ B.U) :=
  d A.U B.U + Linear.rightComp k A.U B.η - Linear.leftComp k B.U A.η ∘ₗ parity A.U B.U

/-- `ℰ'~` as a category: the morphisms and composition of `ℰ'`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
instance : Category.{v} (TwistedObject C) where
  Hom A B := A.U ⟶ B.U
  id A := 𝟙 A.U
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- The additive structure of `ℰ'~`, that of `ℰ'`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
instance : Preadditive (TwistedObject C) where
  homGroup A B := inferInstanceAs (AddCommGroup (A.U ⟶ B.U))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := C) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := C) _ _ _ f g g'

/-- The `k`-linear structure of `ℰ'~`, that of `ℰ'`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
instance : Linear k (TwistedObject C) where
  homModule A B := inferInstanceAs (Module k (A.U ⟶ B.U))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := C) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := C) _ _ _ f r g

/-- `ℰ'~` is a d.g.c.: grading of `ℰ'`, differential `d~`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
noncomputable instance instDGCategory : DGCategory k (TwistedObject C) :=
  have hpar {X Y : C} {i : ℕ} {f : X ⟶ Y} (hf : f ∈ homDeg X Y i) :
      parity X Y f = (-1 : k) ^ i • f := by
    have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (homDeg X Y)) (isInternal X Y)).symm
        f = DirectSum.lof k ℕ (fun i => homDeg X Y i) i ⟨f, hf⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact (by simp : DirectSum.coeLinearMap (homDeg X Y)
        (DirectSum.lof k ℕ (fun i => homDeg X Y i) i ⟨f, hf⟩) = f).symm
    simp [gradedScale, h]
  have hD {A B : TwistedObject C} {i : ℕ} {f : A.U ⟶ B.U} (hf : f ∈ homDeg A.U B.U i) :
      twistedD A B f = d A.U B.U f + f ≫ B.η - (-1 : k) ^ i • (A.η ≫ f) := by
    simp [twistedD, hpar hf]
  have hmem {A B : TwistedObject C} {i : ℕ} {f : A.U ⟶ B.U} (hf : f ∈ homDeg A.U B.U i) :
      twistedD A B f ∈ homDeg A.U B.U (i + 1) := by
    rw [hD hf]
    refine sub_mem (add_mem (d_mem hf) (comp_mem hf B.η_mem)) (Submodule.smul_mem _ _ ?_)
    rw [add_comm]; exact comp_mem A.η_mem hf
  have hsup {X Y : C} (f : X ⟶ Y) : f ∈ ⨆ i, homDeg X Y i := by
    rw [(isInternal X Y).submodule_iSup_eq_top]; trivial
  { homDeg := fun A B i => homDeg A.U B.U i
    isInternal := fun A B => isInternal A.U B.U
    id_mem := fun A => id_mem A.U
    comp_mem := fun hf hg => comp_mem hf hg
    d := twistedD
    d_mem := fun hf => hmem hf
    d_d := fun {A B} f => by
      refine Submodule.iSup_induction _ (motive := fun f : A.U ⟶ B.U =>
        twistedD A B (twistedD A B f) = 0) (hsup f) (fun i g hg => ?_) (by simp)
        (fun x y hx hy => by simp [hx, hy])
      have hξ : d B.U B.U B.η = -(B.η ≫ B.η) := eq_neg_of_add_eq_zero_left B.maurerCartan
      have hη : d A.U A.U A.η = -(A.η ≫ A.η) := eq_neg_of_add_eq_zero_left A.maurerCartan
      rw [hD (hmem hg), hD hg]
      simp only [map_add, map_sub, map_smul, d_d, d_comp g B.η_mem, d_comp A.η hg, hξ, hη,
        Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add, Preadditive.comp_sub,
        Preadditive.neg_comp, Preadditive.comp_neg, Linear.smul_comp, Linear.comp_smul,
        Category.assoc, pow_succ]
      rcases neg_one_pow_eq_or k i with h | h <;> rw [h] <;> module
    d_id := fun A => by
      change twistedD A A (𝟙 A.U) = 0
      rw [hD (id_mem A.U)]; simp [d_id]
    d_comp := fun {A B E} {i} f {g} hg => by
      refine Submodule.iSup_induction _ (motive := fun f : A.U ⟶ B.U =>
        twistedD A E (f ≫ g) = f ≫ twistedD B E g + (-1 : k) ^ i • (twistedD A B f ≫ g))
        (hsup f) (fun j f hf => ?_) (by simp) (fun x y hx hy => ?_)
      · rw [hD (comp_mem hf hg), hD hg, hD hf, d_comp f hg, pow_add]
        simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add,
          Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.assoc]
        module
      · simp only [Preadditive.add_comp, map_add, smul_add]
        rw [hx, hy]; abel }

end TwistedObject

/-- The objects of `𝒱 ⊂ ℰ'~`: the successive extensions of objects of `ℰ'` (`η = 0`), closed
under extension in `ℰ'~` and under closed degree-`0` isomorphism.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
inductive IsSuccessiveExtension : TwistedObject C → Prop
  /-- Every object `(U, 0)` of `ℰ'` is in the class. -/
  | of (U : C) : IsSuccessiveExtension (TwistedObject.of U)
  /-- The middle term of an extension in `ℰ'~` of two members is in the class. -/
  | extension {M N : TwistedObject C} (E : Extension M N) :
      IsSuccessiveExtension M → IsSuccessiveExtension N → IsSuccessiveExtension E.U
  /-- The class is closed under closed degree-`0` isomorphism in `ℰ'~`. -/
  | isomorphic {A B : TwistedObject C} :
      Isomorphic A B → IsSuccessiveExtension A → IsSuccessiveExtension B

/-- The *completion* `𝒱` of `ℰ'`: the full sub-d.g.c. of `ℰ'~` on `IsSuccessiveExtension`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
structure Completion where
  /-- The underlying object of `ℰ'~`. -/
  obj : TwistedObject C
  /-- The underlying object is a successive extension of objects of `ℰ'`. -/
  isSuccessiveExtension : IsSuccessiveExtension C obj

namespace Completion

variable {C}

/-- `𝒱` as a full subcategory of `ℰ'~`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
instance : Category.{v} (Completion C) where
  Hom A B := A.obj ⟶ B.obj
  id A := 𝟙 A.obj
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- The additive structure of `𝒱`, that of `ℰ'~`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
instance : Preadditive (Completion C) where
  homGroup A B := inferInstanceAs (AddCommGroup (A.obj ⟶ B.obj))
  add_comp _ _ _ f f' g := Preadditive.add_comp (C := TwistedObject C) _ _ _ f f' g
  comp_add _ _ _ f g g' := Preadditive.comp_add (C := TwistedObject C) _ _ _ f g g'

/-- The `k`-linear structure of `𝒱`, that of `ℰ'~`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
instance : Linear k (Completion C) where
  homModule A B := inferInstanceAs (Module k (A.obj ⟶ B.obj))
  smul_comp _ _ _ r f g := Linear.smul_comp (C := TwistedObject C) _ _ _ r f g
  comp_smul _ _ _ f r g := Linear.comp_smul (C := TwistedObject C) _ _ _ f r g

/-- `𝒱` is a full sub-d.g.c. of `ℰ'~`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-completion-differential-graded-category. -/
noncomputable instance instDGCategory : DGCategory k (Completion C) where
  homDeg A B i := homDeg A.obj B.obj i
  isInternal A B := isInternal A.obj B.obj
  id_mem A := id_mem A.obj
  comp_mem hf hg := comp_mem (C := TwistedObject C) hf hg
  d A B := d A.obj B.obj
  d_mem hf := d_mem (C := TwistedObject C) hf
  d_d {A B} f := d_d (C := TwistedObject C) (show A.obj ⟶ B.obj from f)
  d_id A := d_id A.obj
  d_comp {A B _} {_} f {_} hg := d_comp (C := TwistedObject C) (show A.obj ⟶ B.obj from f) hg

end Completion

end CategoryTheory.DGCategory

section Comodule

variable {k A T : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A] [Coalgebra k A]
  [AddCommMonoid T] [Module k T]

/-- The *completion* `T^ = Hom_Z(k[Z], T)` of a representation `T` of `Z` (a right comodule over
`A = k[Z]`): the linear `φ : A ⟶ T` with `π ∘ φ = (φ ⊗ id) ∘ Δ`; for reductive `Z` it is
`∏_α T_α` where `T = ⊕_α T_α`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, Remark 11.8.4, eq. (11.32).
Catalogue: rt-con-completion-t-representation-centralizer-z. -/
def RightComodule.completion (P : RightComodule k A T) : Submodule k (A →ₗ[k] T) where
  carrier := {φ | P.coact ∘ₗ φ = φ.rTensor A ∘ₗ Coalgebra.comul}
  add_mem' {φ ψ} hφ hψ := by
    simp only [Set.mem_ofPred_eq] at hφ hψ ⊢
    rw [LinearMap.comp_add, LinearMap.rTensor_add, LinearMap.add_comp, hφ, hψ]
  zero_mem' := by simp [LinearMap.rTensor_zero]
  smul_mem' c φ hφ := by
    simp only [Set.mem_ofPred_eq] at hφ ⊢
    rw [LinearMap.comp_smul, LinearMap.rTensor_smul, LinearMap.smul_comp, hφ]

/-- The (plain) *invariants* `inv_G(T) = {t | π t = t ⊗ 1}` of a representation of `G` (a right
comodule over `A = O(G)`).
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §0.5.4, unnumbered.
Catalogue: rt-not-invariants-functor-inv-g-categorified-enhancement-invg. -/
def RightComodule.invariants {A : Type*} [Semiring A] [Bialgebra k A] (P : RightComodule k A T) :
    Submodule k T :=
  LinearMap.eqLocus P.coact ((TensorProduct.mk k T A).flip 1)

end Comodule

namespace SSet

/-- `F-mod` for an endofunctor `F` of an ∞-category `C`: the equalizer of `ev₀` and `F ∘ ev₁`
on `Fun(Δ¹, C)`, the pairs `(x, α : F x → x)`.
See more: Gaitsgory et al., GLC III: Compatibility with parabolic induction, §15.6.9–15.6.10,
unnumbered.
Catalogue: rt-con-modules-finite-composite-filtration-pieces-monad-governing-i. -/
noncomputable def endofunctorAlgebra {C : SSet.{u}} (F : C ⟶ C) : SSet.{u} :=
  equalizer (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C ≫ F)

/-- The forgetful functor `F-mod ⟶ C`, `(x, α) ↦ x`.
See more: Gaitsgory et al., GLC III: Compatibility with parabolic induction, §15.6.9–15.6.10,
unnumbered.
Catalogue: rt-con-modules-finite-composite-filtration-pieces-monad-governing-i. -/
noncomputable def endofunctorAlgebra.forget {C : SSet.{u}} (F : C ⟶ C) :
    endofunctorAlgebra F ⟶ C :=
  equalizer.ι _ _ ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C

end SSet

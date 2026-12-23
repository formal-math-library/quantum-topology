/-
A handle in the category of a modular object is a sum over the simple objects.
-/
import Canon.Lemmas.DelignePseudomonoid.OfBraided
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.ProductTrace
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.RibbonOfSpherical
import Canon.TensorCat.Modular
import Canon.TensorCat.TensorWord

/-!
# A handle as a sum over simple objects

Let `K` be cells of a braided category with duals and an automorphism `θ` of the identity, and
`m ⊣ Δ`.  The twisted evaluation of `p` gives maps `(X ⊗ p) ⊠ pᘁ ⟶ Δ X`; over the simple objects
`p` of a multifusion category they make `Δ X` a direct sum, so a handle `m (Δ X)` is the sum of
the `X ⊗ (p ⊗ pᘁ)`.

## Main definitions and results

* `SignatureTheory.comulIn`, `SignatureTheory.handleIn`: the two families of maps.
* `SignatureTheory.exists_comulProj`, `SignatureTheory.exists_handleProj`: both are inclusions
  of direct summands.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.SignatureTheory

open FinSemisimpleLinCat DeligneSymMonBicat TensorCat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [RightRigidCategory A.carrier] (K : V.BraidedCells A) (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {Δ : A ⟶ V.monoidal.tensorObj A A} (adjm : K.m.functor ⊣ Δ.functor)

/-- The map `(X ⊗ p) ⊠ pᘁ ⟶ Δ X` of the twisted evaluation of `p`. -/
def comulIn (X p : A.carrier) : V.box.pure (X ⊗ p) (pᘁ : A.carrier) ⟶ Δ.functor.obj X :=
  adjm.homEquiv _ _ ((K.μ (X ⊗ p) pᘁ).inv ≫ (α_ X p pᘁ).hom ≫ X ◁ rightEval θ p ≫ (ρ_ X).hom)

/-- The map `X ⊗ (p ⊗ pᘁ) ⟶ m (Δ X)` of the summand of `p`. -/
def handleIn (X p : A.carrier) :
    X ⊗ (p ⊗ (pᘁ : A.carrier)) ⟶ K.m.functor.obj (Δ.functor.obj X) :=
  (α_ X p pᘁ).inv ≫ (K.μ (X ⊗ p) pᘁ).hom ≫ K.m.functor.map (comulIn K θ adjm X p)

/-- A summand of `Δ X` followed by the counit is the twisted evaluation. -/
theorem map_comulIn_counit (X p : A.carrier) :
    K.m.functor.map (comulIn K θ adjm X p) ≫ adjm.counit.app X =
      (K.μ (X ⊗ p) pᘁ).inv ≫ (α_ X p pᘁ).hom ≫ X ◁ rightEval θ p ≫ (ρ_ X).hom :=
  (adjm.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)

/-- A summand of a handle followed by the counit closes the pair. -/
theorem handleIn_counit (X p : A.carrier) :
    handleIn K θ adjm X p ≫ adjm.counit.app X = X ◁ rightEval θ p ≫ (ρ_ X).hom := by
  rw [handleIn, Category.assoc, Category.assoc, map_comulIn_counit]
  simp

/-- The summands of `Δ X` are natural in `X`. -/
theorem comulIn_natural {X Y : A.carrier} (f : X ⟶ Y) (p : A.carrier) :
    V.box.pureHom (f ▷ p) (𝟙 (pᘁ : A.carrier)) ≫ comulIn K θ adjm Y p =
      comulIn K θ adjm X p ≫ Δ.functor.map f := by
  rw [comulIn, comulIn, ← adjm.homEquiv_naturality_left, ← adjm.homEquiv_naturality_right]
  refine congrArg (adjm.homEquiv _ _) ?_
  show K.mulMap (f ▷ p) (𝟙 (pᘁ : A.carrier)) ≫ _ = _
  simp only [K.mulMap_eq, tensorHom_id, Category.assoc, Iso.hom_inv_id_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- The summands of a handle are natural in `X`. -/
theorem handleIn_natural {X Y : A.carrier} (f : X ⟶ Y) (p : A.carrier) :
    f ▷ (p ⊗ (pᘁ : A.carrier)) ≫ handleIn K θ adjm Y p =
      handleIn K θ adjm X p ≫ K.m.functor.map (Δ.functor.map f) := by
  simp only [handleIn, Category.assoc]
  rw [← K.m.functor.map_comp, ← comulIn_natural, K.m.functor.map_comp,
    associator_inv_naturality_left_assoc]
  show _ = _ ≫ _ ≫ K.mulMap (f ▷ p) (𝟙 _) ≫ _
  simp [K.mulMap_eq]

/-- A morphism `a ⊠ pᘁ ⟶ Δ X` comes through the summand of `p` in exactly one way. -/
theorem bijective_comulIn (a X p : A.carrier) :
    Function.Bijective fun f : a ⟶ X ⊗ p =>
      V.box.pureHom f (𝟙 (pᘁ : A.carrier)) ≫ comulIn K θ adjm X p := by
  let _ := twistedPairing θ p
  let E : (a ⟶ X ⊗ p) ≃ (V.box.pure a (pᘁ : A.carrier) ⟶ Δ.functor.obj X) :=
    ((tensorRightHomEquiv a (pᘁ : A.carrier) p X).symm.trans
      ((K.μ a pᘁ).homCongr (Iso.refl X))).trans (adjm.homEquiv _ _)
  convert E.bijective using 1
  funext f
  rw [comulIn, ← adjm.homEquiv_naturality_left]
  refine congrArg (adjm.homEquiv _ _) ?_
  show K.mulMap f (𝟙 (pᘁ : A.carrier)) ≫ _ = _
  simp [K.mulMap_eq, tensorRightHomEquiv, Iso.homCongr, rightEval,
    Pivotal.twistedSwap_evaluation, Pivotal.swapEvaluation]

variable [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier] [IsAlgClosed k]
  [IsMultifusion k A.carrier]

omit [MonoidalLinear k A.carrier] [IsAlgClosed k] in
include θ in
/-- The duals of the simple objects generate. -/
theorem generatesSummands_dual :
    GeneratesSummands fun p : TensorCat.SimpleClass A.carrier => ((p.out)ᘁ : A.carrier) :=
  fun x => by
  have := IsLocallyFinite.hasKernels k A.carrier
  obtain ⟨d⟩ := nonempty_decomposition_out k (C := A.carrier) (xᘁ : A.carrier)
  let e : ((xᘁ : A.carrier)ᘁ : A.carrier) ≅ x :=
    rightDualIso (inferInstance : ExactPairing (xᘁ : A.carrier) ((xᘁ : A.carrier)ᘁ : A.carrier))
      (twistedPairing θ x)
  refine ⟨d.n, d.idx, fun i => e.inv ≫ (d.ι i)ᘁ, fun i => (d.π i)ᘁ ≫ e.hom, ?_⟩
  calc ∑ i, (e.inv ≫ (d.ι i)ᘁ) ≫ (d.π i)ᘁ ≫ e.hom
      = e.inv ≫ (∑ i, d.π i ≫ d.ι i)ᘁ ≫ e.hom := by
        simp only [rightAdjointMate_sum, comp_rightAdjointMate, Preadditive.sum_comp,
          Preadditive.comp_sum, Category.assoc]
    _ = 𝟙 x := by rw [d.total, rightAdjointMate_id, Category.id_comp, Iso.inv_hom_id]

variable [Fintype (TensorCat.SimpleClass A.carrier)]

/-- **`Δ X` is the direct sum of its summands.** -/
theorem exists_comulProj (X : A.carrier) :
    ∃ π : ∀ p : TensorCat.SimpleClass A.carrier,
        Δ.functor.obj X ⟶ V.box.pure (X ⊗ p.out) ((p.out)ᘁ : A.carrier),
      (∀ p, comulIn K θ adjm X p.out ≫ π p = 𝟙 _) ∧
      (∀ p q, q ≠ p → comulIn K θ adjm X q.out ≫ π p = 0) ∧
      ∑ p, π p ≫ comulIn K θ adjm X p.out = 𝟙 _ := by
  classical
  have := IsLocallyFinite.hasKernels k A.carrier
  have hgen : GeneratesSummands fun p : TensorCat.SimpleClass A.carrier => p.out := fun x => by
    obtain ⟨d⟩ := nonempty_decomposition_out k (C := A.carrier) x
    exact ⟨d.n, d.idx, d.π, d.ι, d.total⟩
  obtain ⟨n, j, P, S, hps⟩ := V.box.generates_pure_of hgen (generatesSummands_dual θ)
    (Δ.functor.obj X)
  choose f hf using fun i => (bijective_comulIn K θ adjm (j i).1.out X (j i).2.out).2 (S i)
  let F : ∀ i (p : TensorCat.SimpleClass A.carrier),
      V.box.pure (j i).1.out (((j i).2.out)ᘁ : A.carrier) ⟶
      V.box.pure (X ⊗ p.out) ((p.out)ᘁ : A.carrier) := fun i p =>
    if h : (j i).2 = p then V.box.pureHom (f i) (𝟙 _) ≫ eqToHom (by rw [h]) else 0
  let π : ∀ p : TensorCat.SimpleClass A.carrier,
      Δ.functor.obj X ⟶ V.box.pure (X ⊗ p.out) ((p.out)ᘁ : A.carrier) :=
    fun p => ∑ i, P i ≫ F i p
  have htot : ∑ p, π p ≫ comulIn K θ adjm X p.out = 𝟙 _ := by
    simp only [π, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hps
    rw [Finset.sum_eq_single (j i).2 (fun p _ hp => by simp [F, Ne.symm hp]) (by simp)]
    simp only [F, dif_pos, eqToHom_refl, Category.comp_id]
    exact congrArg (P i ≫ ·) (hf i)
  have horth : ∀ p q, q ≠ p → comulIn K θ adjm X q.out ≫ π p = 0 := fun p q h => by
    generalize comulIn K θ adjm X q.out ≫ π p = φ
    induction φ using V.box.pure_induction with
    | zero => rfl
    | pure a b =>
      rw [(Pivotal.homOrthogonal_dual (X := fun p : TensorCat.SimpleClass A.carrier => p.out)
        (X' := fun p => ((p.out)ᘁ : A.carrier)) TensorCat.SimpleClass.homOrthogonal_out).eq_zero
          h b]
      obtain ⟨e, he⟩ := (V.box.isDeligneProduct A A).exists_homEquiv (X ⊗ q.out) (X ⊗ p.out)
        (((q.out)ᘁ : A.carrier)) ((p.out)ᘁ : A.carrier)
      exact (he a 0).symm.trans (by rw [TensorProduct.tmul_zero, map_zero])
    | add φ ψ hφ hψ => rw [hφ, hψ, add_zero]
  refine ⟨π, fun p => ?_, horth, htot⟩
  have hs : ∀ g : ((p.out)ᘁ : A.carrier) ⟶ ((p.out)ᘁ : A.carrier), ∃ c : k, g = c • 𝟙 _ :=
    Pivotal.scalarEnd_dual p.out _
      fun g => IsLocallyFinite.exists_eq_smul_id_of_simple k p.out inferInstance g
  obtain ⟨G, hG⟩ : ∃ G, comulIn K θ adjm X p.out ≫ π p = V.box.pureHom G (𝟙 _) := by
    generalize comulIn K θ adjm X p.out ≫ π p = φ
    induction φ using V.box.pure_induction with
    | zero => exact ⟨0, (V.box.pureHom_zero_left _).symm⟩
    | pure a b =>
      obtain ⟨c, rfl⟩ := hs b
      exact ⟨c • a, (V.pureHom_smul_swap c a (𝟙 _)).symm⟩
    | add φ ψ hφ hψ =>
      obtain ⟨a, rfl⟩ := hφ
      obtain ⟨b, rfl⟩ := hψ
      exact ⟨a + b, (V.box.pureHom_add_left a b _).symm⟩
  have h1 : comulIn K θ adjm X p.out =
      (comulIn K θ adjm X p.out ≫ π p) ≫ comulIn K θ adjm X p.out := by
    conv_lhs => rw [← Category.comp_id (comulIn K θ adjm X p.out), ← htot, Preadditive.comp_sum]
    rw [Finset.sum_eq_single p (fun q _ hq => by
      rw [← Category.assoc, horth q p hq.symm, Limits.zero_comp]) (by simp), Category.assoc]
  have hG1 : G = 𝟙 (X ⊗ p.out) := (bijective_comulIn K θ adjm (X ⊗ p.out) X p.out).1 (by
    show V.box.pureHom G (𝟙 _) ≫ _ = V.box.pureHom (𝟙 _) (𝟙 _) ≫ _
    rw [← hG, ← h1, V.box.pureHom_id, Category.id_comp])
  rw [hG, hG1, V.box.pureHom_id]

/-- **A handle is the direct sum of its summands.** -/
theorem exists_handleProj (X : A.carrier) :
    ∃ π : ∀ p : TensorCat.SimpleClass A.carrier,
        K.m.functor.obj (Δ.functor.obj X) ⟶ X ⊗ (p.out ⊗ ((p.out)ᘁ : A.carrier)),
      (∀ p, handleIn K θ adjm X p.out ≫ π p = 𝟙 _) ∧
      (∀ p q, q ≠ p → handleIn K θ adjm X q.out ≫ π p = 0) ∧
      ∑ p, π p ≫ handleIn K θ adjm X p.out = 𝟙 _ := by
  obtain ⟨π, hid, hne, htot⟩ := exists_comulProj K θ adjm X
  refine ⟨fun p => K.m.functor.map (π p) ≫ (K.μ _ _).inv ≫ (α_ _ _ _).hom, fun p => ?_,
    fun p q h => ?_, ?_⟩
  · simp only [handleIn, Category.assoc]
    rw [← K.m.functor.map_comp_assoc, hid, CategoryTheory.Functor.map_id, Category.id_comp]
    simp
  · simp only [handleIn, Category.assoc]
    rw [← K.m.functor.map_comp_assoc, hne p q h, Functor.map_zero]
    simp
  · simp only [handleIn, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    rw [← K.m.functor.map_id, ← htot, Functor.map_sum]
    simp only [Functor.map_comp]

end BordismPresentation.SignatureTheory

import Canon.CategoryTheory.Monoidal.AlgebraObject.Commutative
import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.Combinatorics.LabeledGraph.Abstract
import Mathlib.CategoryTheory.Monoidal.Bimod

noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A]

namespace Mod

/-- The action `μ_{V*} : A ⊗ V* → V*` on the dual of `(V, μ_V) ∈ Rep A`: the transpose of
`A ⊗ V* ⊗ V → V* ⊗ A ⊗ V → V* ⊗ V → 𝟙` (`R_{A,V*}`, then `μ_V`, then `ev_V`), so that
`⟨a · φ, v⟩ = ⟨φ, a · v⟩` with `a` passing `V*` by the braiding.
KO's `V*` is Mathlib's right dual `Vᘁ` (`ε_ : Vᘁ ⊗ V → 𝟙` is KO's `ev_V`); KO's `R_{X,Y}` is
`(β_ X Y).hom`. The choice of crossing is a reconstruction of Figure 9. With the crossing
`R_{A,V*}`, the map `R_{A,V*}` of KO Lemma 1.16(2) is `A`-linear
`F(V*) → F(V)*` (see `free_braiding_comp_dualSmul`); that `R_{V*,A}⁻¹` fails this is not
formalised.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Figure 9 (within proof of Theorem 1.15).
Catalogue: qt-def-dual-object-of-a-module-over-an-algebra-object. -/
def dualSmul (M : Mod C A) : A ⊗ M.Xᘁ ⟶ M.Xᘁ :=
  tensorRightHomEquiv (A ⊗ M.Xᘁ) M.X M.Xᘁ (𝟙_ C)
      ((β_ A M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom ≫
        M.Xᘁ ◁ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) ≫ ε_ M.X M.Xᘁ) ≫
    (λ_ M.Xᘁ).hom

/-- The dual object `(V*, μ_{V*}) ∈ Rep A` of `(V, μ_V) ∈ Rep A`, for commutative `A`
(`μ ∘ R_{A,A} = μ`): `V*` is the right dual of `V` in `C`, acted on by `dualSmul`.
KO's regime of Theorem 1.15 (`A` a rigid `C`-algebra, `θ_A = id`) is not carried here: the
construction uses neither; the statements of Theorem 1.15 carry it.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Figure 9 (within proof of Theorem 1.15).
Catalogue: qt-def-dual-object-of-a-module-over-an-algebra-object. -/
def dual [IsCommMonObj A] (M : Mod C A) : Mod C A where
  X := M.Xᘁ
  mod :=
  { smul := dualSmul M
    one_smul := by
      show η[A] ▷ M.Xᘁ ≫ dualSmul M = (λ_ M.Xᘁ).hom
      have hp : dualSmul M ▷ M.X ≫ ε_ M.X M.Xᘁ = (β_ A M.Xᘁ).hom ▷ M.X ≫
          (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) ≫
            ε_ M.X M.Xᘁ := by
        apply (tensorRightHomEquiv _ M.X M.Xᘁ (𝟙_ C)).injective
        rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, dualSmul, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      have h1 : η[A] ▷ M.X ≫ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) =
          (λ_ M.X).hom := by
        simp only [ModObj.one_smul_self]
      have ext : ∀ {Y : C} {f g : Y ⟶ M.Xᘁ},
          f ▷ M.X ≫ ε_ M.X M.Xᘁ = g ▷ M.X ≫ ε_ M.X M.Xᘁ → f = g := fun h => by
        have h' := congrArg (tensorRightHomEquiv _ M.X M.Xᘁ (𝟙_ C)) h
        rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
          tensorRightHomEquiv_whiskerRight_comp_evaluation] at h'
        exact (cancel_mono _).1 h'
      apply ext
      rw [comp_whiskerRight_assoc, hp, ← comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left,
        comp_whiskerRight_assoc, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
        ← whiskerLeft_comp_assoc, h1]
      monoidal
    mul_smul := by
      show μ[A] ▷ M.Xᘁ ≫ dualSmul M = (α_ A A M.Xᘁ).hom ≫ A ◁ dualSmul M ≫ dualSmul M
      set s : A ⊗ M.X ⟶ M.X := ModObj.smul (M := A) (X := M.X)
      have hp : dualSmul M ▷ M.X ≫ ε_ M.X M.Xᘁ =
          (β_ A M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ s ≫ ε_ M.X M.Xᘁ := by
        apply (tensorRightHomEquiv _ M.X M.Xᘁ (𝟙_ C)).injective
        rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, dualSmul, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      have hs : μ[A] ▷ M.X ≫ s = (α_ A A M.X).hom ≫ A ◁ s ≫ s := ModObj.mul_smul (M := A) M.X
      have hyb : ∀ X Y Z : C, (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (β_ Y Z).hom ▷ X ≫
          (α_ Z Y X).hom = (β_ (X ⊗ Y) Z).hom ≫ Z ◁ (β_ X Y).hom := by
        intro X Y Z
        rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
          ← cancel_epi (α_ X Y Z).inv]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact BraidedCategory.yang_baxter X Y Z
      have ext : ∀ {Y : C} {f g : Y ⟶ M.Xᘁ},
          f ▷ M.X ≫ ε_ M.X M.Xᘁ = g ▷ M.X ≫ ε_ M.X M.Xᘁ → f = g := fun h => by
        have h' := congrArg (tensorRightHomEquiv _ M.X M.Xᘁ (𝟙_ C)) h
        rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
          tensorRightHomEquiv_whiskerRight_comp_evaluation] at h'
        exact (cancel_mono _).1 h'
      apply ext
      rw [comp_whiskerRight_assoc, hp, comp_whiskerRight_assoc, comp_whiskerRight_assoc, hp]
      have hl : (μ[A] ▷ M.Xᘁ) ▷ M.X ≫ (β_ A M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom ≫
          M.Xᘁ ◁ s = (β_ (A ⊗ A) M.Xᘁ).hom ▷ M.X ≫ (M.Xᘁ ◁ (β_ A A).hom) ▷ M.X ≫
            (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫ M.Xᘁ ◁ (α_ A A M.X).hom ≫ M.Xᘁ ◁ (A ◁ s) ≫
              M.Xᘁ ◁ s := by
        rw [← IsCommMonObj.mul_comm A, comp_whiskerRight, comp_whiskerRight, Category.assoc,
          ← comp_whiskerRight_assoc (μ[A] ▷ M.Xᘁ), BraidedCategory.braiding_naturality_left,
          comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp, hs,
          ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
          comp_whiskerRight_assoc]
        simp only [whiskerLeft_comp]
      have hr : (α_ A A M.Xᘁ).hom ▷ M.X ≫ (A ◁ dualSmul M) ▷ M.X ≫ (β_ A M.Xᘁ).hom ▷ M.X ≫
          (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ s ≫ ε_ M.X M.Xᘁ =
          (α_ A A M.Xᘁ).hom ▷ M.X ≫ (β_ A (A ⊗ M.Xᘁ)).hom ▷ M.X ≫ (α_ (A ⊗ M.Xᘁ) A M.X).hom ≫
            (β_ A M.Xᘁ).hom ▷ (A ⊗ M.X) ≫ (α_ M.Xᘁ A (A ⊗ M.X)).hom ≫ M.Xᘁ ◁ A ◁ s ≫
              M.Xᘁ ◁ s ≫ ε_ M.X M.Xᘁ := by
        rw [← comp_whiskerRight_assoc (A ◁ dualSmul M), BraidedCategory.braiding_naturality_right,
          comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
          hp, whisker_exchange_assoc, associator_naturality_right_assoc]
      have hc : (α_ A A M.Xᘁ).hom ▷ M.X ≫ (β_ A (A ⊗ M.Xᘁ)).hom ▷ M.X ≫
          (α_ (A ⊗ M.Xᘁ) A M.X).hom ≫ (β_ A M.Xᘁ).hom ▷ (A ⊗ M.X) ≫
            (α_ M.Xᘁ A (A ⊗ M.X)).hom =
          (β_ (A ⊗ A) M.Xᘁ).hom ▷ M.X ≫ (M.Xᘁ ◁ (β_ A A).hom) ▷ M.X ≫
            (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫ M.Xᘁ ◁ (α_ A A M.X).hom := by
        rw [← comp_whiskerRight_assoc (β_ (A ⊗ A) M.Xᘁ).hom, ← hyb]
        monoidal
      rw [reassoc_of% hl, hr, reassoc_of% hc] }

omit [RightRigidCategory C] in
/-- `(V, μ_V) ∈ Rep A`, for commutative `A`, as an `A`-bimodule: the left action is `μ_V`, the
right action `v · a = μ_V ∘ R_{A,V}⁻¹` (`a` passes back across `V` by the inverse braiding, then
acts). It is the bimodule structure behind KO's `V ⊗_A W = V ⊗ W / Im(μ₁ - μ₂)`, with
`μ₁ = μ_V ⊗ id_W` and `μ₂ = (id_V ⊗ μ_W) R_{A,V}`: precomposed with `R_{A,V}⁻¹`, these are the
right action on `V` and the left action on `W`. It carries neither rigidity maps nor a dual; it
supplies the relative tensor products `V ⊗_A V*` and `V* ⊗_A V` between which those maps go.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Theorem 1.5.
See more: kirillov-ostrik-ade p.7; entries p.5622
Catalogue: qt-con-rigidity-evaluation-coevaluation-maps-of-rep-a. -/
def toBimodBraided [IsCommMonObj A] (M : Mod C A) : Bimod (Mon.mk A) (Mon.mk A) where
  X := M.X
  actLeft := ModObj.smul (M := A) (X := M.X)
  one_actLeft := by simp only [ModObj.one_smul_self]
  left_assoc := by simp only [ModObj.mul_smul_self]
  actRight := (β_ A M.X).inv ≫ ModObj.smul (M := A) (X := M.X)
  actRight_one := by
    have h : η[A] ▷ M.X ≫ ModObj.smul (M := A) (X := M.X) = (λ_ M.X).hom := by
      simp only [ModObj.one_smul_self]
    show M.X ◁ η[A] ≫ _ = _
    rw [BraidedCategory.braiding_inv_naturality_right_assoc, h, braiding_inv_tensorUnit_left]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  right_assoc := by
    set s : A ⊗ M.X ⟶ M.X := ModObj.smul (M := A) (X := M.X)
    have h : μ[A] ▷ M.X ≫ s = (α_ A A M.X).hom ≫ A ◁ s ≫ s := ModObj.mul_smul (M := A) M.X
    have hk : (β_ A A).inv ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ s ≫ s =
        (α_ A A M.X).hom ≫ A ◁ s ≫ s := by
      have hc : (β_ A A).inv ≫ μ[A] = μ[A] := by rw [Iso.inv_comp_eq, IsCommMonObj.mul_comm]
      rw [← h, ← comp_whiskerRight_assoc, hc]
    show M.X ◁ μ[A] ≫ (β_ A M.X).inv ≫ s =
      (α_ M.X A A).inv ≫ ((β_ A M.X).inv ≫ s) ▷ A ≫ (β_ A M.X).inv ≫ s
    rw [BraidedCategory.braiding_inv_naturality_right_assoc, h, comp_whiskerRight,
      Category.assoc, BraidedCategory.braiding_inv_naturality_left_assoc,
      BraidedCategory.braiding_tensor_left_inv, BraidedCategory.braiding_tensor_right_inv]
    simp only [Category.assoc, hk, Iso.inv_hom_id_assoc]
  middle_assoc := by
    set s : A ⊗ M.X ⟶ M.X := ModObj.smul (M := A) (X := M.X)
    have h : μ[A] ▷ M.X ≫ s = (α_ A A M.X).hom ≫ A ◁ s ≫ s := ModObj.mul_smul (M := A) M.X
    have hk : (β_ A A).inv ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ s ≫ s =
        (α_ A A M.X).hom ≫ A ◁ s ≫ s := by
      have hc : (β_ A A).inv ≫ μ[A] = μ[A] := by rw [Iso.inv_comp_eq, IsCommMonObj.mul_comm]
      rw [← h, ← comp_whiskerRight_assoc, hc]
    show s ▷ A ≫ (β_ A M.X).inv ≫ s = (α_ A M.X A).hom ≫ A ◁ ((β_ A M.X).inv ≫ s) ≫ s
    rw [BraidedCategory.braiding_inv_naturality_left_assoc,
      BraidedCategory.braiding_tensor_right_inv]
    simp only [Category.assoc, hk, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]

variable (k : Type w) [Field k] [RibbonCategory C] [Preadditive C] [Linear k C]
  [IsAbsolutelySimple k (𝟙_ C)]

/-- The rigidity map `ĩ_V : A → V ⊗ V*` of `Rep A` (before the projection to `V ⊗_A V*`):
`(dim A)⁻¹ · (μ_V ⊗ id_{V*}) ∘ (id_A ⊗ coev_V)`, the `A`-linear extension of `coev_V / dim A`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Figure 11 (within proof of Theorem 1.15).
Catalogue: qt-con-rigidity-evaluation-coevaluation-maps-of-rep-a. -/
def rigidityCoev (M : Mod C A) : A ⟶ M.X ⊗ M.Xᘁ :=
  (RibbonCategory.qdim k A)⁻¹ • ((ρ_ A).inv ≫ A ◁ η_ M.X M.Xᘁ ≫ (α_ A M.X M.Xᘁ).inv ≫
    (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) ▷ M.Xᘁ)

variable {k}

/-- The rigidity map `ẽ_V : V* ⊗ V → A` of `Rep A` (before descending to `V* ⊗_A V`): the cup
`i_A` of the rigid algebra, its right leg passing `V*` by `R_{A,V*}` and acting on `V`, then
`ev_V`: `(id_A ⊗ ev_V) ∘ (id_A ⊗ id_{V*} ⊗ μ_V) ∘ (id_A ⊗ R_{A,V*} ⊗ id_V) ∘ (i_A ⊗ id)`.
The formula is a reconstruction of Figure 11; its crossing
`R_{A,V*} = (β_ A Vᘁ).hom` is that of `dualSmul`. KO's `θ_A = id` is not carried here.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Figure 11 (within proof of Theorem 1.15).
Catalogue: qt-con-rigidity-evaluation-coevaluation-maps-of-rep-a. -/
def rigidityEv (h : IsRigid A) (M : Mod C A) : M.Xᘁ ⊗ M.X ⟶ A :=
  (λ_ _).inv ≫ h.copairing ▷ _ ≫ (α_ A A _).hom ≫
    A ◁ ((α_ A M.Xᘁ M.X).inv ≫ (β_ A M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom ≫
      M.Xᘁ ◁ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X) ≫ ε_ M.X M.Xᘁ) ≫ (ρ_ A).hom

section RelTensor

open Limits

variable [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

variable (k) in
/-- The rigidity map `ĩ_V ∈ Hom_A(A, V ⊗_A V*)` of `Rep A`: `rigidityCoev` followed by the
projection `V ⊗ V* ↠ V ⊗_A V*`, with `V ⊗_A V*` the relative tensor product (Mathlib's
`Bimod.tensorBimod`) of the bimodules `toBimodBraided` of `V` and of `V*` (`Mod.dual`).
KO's regime (`A` rigid, `θ_A = id`, `dim A ≠ 0`) is not carried here; the statements of
Theorem 1.15 carry it.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Figure 11 (within proof of Theorem 1.15).
Catalogue: qt-con-rigidity-evaluation-coevaluation-maps-of-rep-a. -/
def rigidityCoevRel (M : Mod C A) :
    A ⟶ ((toBimodBraided M).tensorBimod (toBimodBraided (dual M))).X :=
  rigidityCoev k M ≫ coequalizer.π _ _

/-- The rigidity map `ẽ_V ∈ Hom_A(V* ⊗_A V, A)` of `Rep A`: the map out of the relative tensor
product `V* ⊗_A V` (Mathlib's `Bimod.tensorBimod` of the bimodules `toBimodBraided` of `V*` and
`V`) that `rigidityEv` descends to, `ẽ_V(φ · a ⊗ v) = ẽ_V(φ ⊗ a · v)`.
The crossings of `dualSmul` and `rigidityEv` are reconstructions of Figures 9 and 11, and that
of `toBimodBraided` is taken from the proof of Theorem 1.5.
KO's `θ_A = id` is not carried here; the statements of Theorem 1.15 carry it.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Figure 11 (within proof of Theorem 1.15).
Catalogue: qt-con-rigidity-evaluation-coevaluation-maps-of-rep-a. -/
def rigidityEvRel (h : IsRigid A) (M : Mod C A) :
    ((toBimodBraided (dual M)).tensorBimod (toBimodBraided M)).X ⟶ A :=
  coequalizer.desc (rigidityEv h M) (by
    show ((β_ A M.Xᘁ).inv ≫ dualSmul M) ▷ M.X ≫ rigidityEv h M =
      ((α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ (ModObj.smul (M := A) (X := M.X) : A ⊗ M.X ⟶ M.X)) ≫
        rigidityEv h M
    let _ : ExactPairing A A := h.exactPairing
    have hev : ε_ A A = pairing A := Classical.choose_spec h.1
    set s : A ⊗ M.X ⟶ M.X := ModObj.smul (M := A) (X := M.X)
    have hd : dualSmul M ▷ M.X ≫ ε_ M.X M.Xᘁ =
        (β_ A M.Xᘁ).hom ▷ M.X ≫ (α_ M.Xᘁ A M.X).hom ≫ M.Xᘁ ◁ s ≫ ε_ M.X M.Xᘁ := by
      apply (tensorRightHomEquiv _ M.X M.Xᘁ (𝟙_ C)).injective
      rw [tensorRightHomEquiv_whiskerRight_comp_evaluation, dualSmul, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have key : ∀ {X : C} (f : X ⟶ A),
        A ◁ f ≫ ε_ A A = (tensorLeftHomEquiv X A A (𝟙_ C)).symm (f ≫ (ρ_ A).inv) := by
      intro X f
      simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
      monoidal
    have inj : ∀ {X : C} {f g : X ⟶ A}, A ◁ f ≫ pairing A = A ◁ g ≫ pairing A → f = g := by
      intro X f g hfg
      rw [← hev, key, key] at hfg
      exact (cancel_mono (ρ_ A).inv).1 ((tensorLeftHomEquiv _ _ _ _).symm.injective hfg)
    have hp : A ◁ rigidityEv h M ≫ pairing A =
        (α_ A M.Xᘁ M.X).inv ≫ dualSmul M ▷ M.X ≫ ε_ M.X M.Xᘁ := by
      rw [hd, ← hev, key, Equiv.symm_apply_eq]
      simp only [rigidityEv, tensorLeftHomEquiv, Equiv.coe_fn_mk, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
      rfl
    have hs : μ[A] ▷ M.X ≫ s = (α_ A A M.X).hom ≫ A ◁ s ≫ s := ModObj.mul_smul (M := A) M.X
    have hmul : μ[A] ▷ M.Xᘁ ≫ dualSmul M = (α_ A A M.Xᘁ).hom ≫ A ◁ dualSmul M ≫ dualSmul M :=
      ModObj.mul_smul (M := A) (dual M).X
    have hm : A ◁ dualSmul M ≫ dualSmul M =
        (α_ A A M.Xᘁ).inv ≫ μ[A] ▷ M.Xᘁ ≫ dualSmul M := by
      rw [hmul, Iso.inv_hom_id_assoc]
    have hb : A ◁ (β_ A M.Xᘁ).inv ≫ (α_ A A M.Xᘁ).inv ≫ μ[A] ▷ M.Xᘁ ≫ (β_ A M.Xᘁ).hom =
        (α_ A M.Xᘁ A).inv ≫ (β_ A M.Xᘁ).hom ▷ A ≫ (α_ M.Xᘁ A A).hom ≫ M.Xᘁ ◁ μ[A] := by
      rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc]
      rw [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    have hL : A ◁ (((β_ A M.Xᘁ).inv ≫ dualSmul M) ▷ M.X) ≫ (α_ A M.Xᘁ M.X).inv ≫
        dualSmul M ▷ M.X = (α_ A (M.Xᘁ ⊗ A) M.X).inv ≫
          (A ◁ (β_ A M.Xᘁ).inv ≫ A ◁ dualSmul M ≫ dualSmul M) ▷ M.X := by
      monoidal
    apply inj
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, hp]
    rw [reassoc_of% hL, hm, hd, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc]
    have hL2 : (A ◁ (β_ A M.Xᘁ).inv ≫ (α_ A A M.Xᘁ).inv ≫ μ[A] ▷ M.Xᘁ ≫ dualSmul M) ▷ M.X ≫
        ε_ M.X M.Xᘁ = ((α_ A M.Xᘁ A).inv ≫ (β_ A M.Xᘁ).hom ▷ A ≫ (α_ M.Xᘁ A A).hom) ▷ M.X ≫
          (α_ M.Xᘁ (A ⊗ A) M.X).hom ≫ M.Xᘁ ◁ (α_ A A M.X).hom ≫ M.Xᘁ ◁ A ◁ s ≫ M.Xᘁ ◁ s ≫
            ε_ M.X M.Xᘁ := by
      have hb' := congrArg (· ▷ M.X) hb
      simp only [comp_whiskerRight] at hb'
      simp only [comp_whiskerRight, Category.assoc]
      rw [hd, reassoc_of% hb', associator_naturality_middle_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hs]
      monoidal
    rw [hL2]
    monoidal)

end RelTensor

end Mod

namespace FusionAlgebra

open TensorProduct

variable {D : Type u} [Category.{v} D] [Preadditive D] [MonoidalCategory D]

open scoped Classical in
/-- The projection `P : K(A) → K'(A)`, `D = Rep A`, `P` cutting out `Rep⁰ A`: the linear operator
with `P[X_π] = [X_π]` for `π ∈ Π₀` (`X_π` in `P` up to isomorphism) and `P[X_π] = 0` otherwise.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, §4, p. 18, prose (standing notation for Section 4).
Catalogue: qt-con-projection-operator-p-k-a-k-a. -/
def projection (P : ObjectProperty D) : Module.End ℂ (FusionAlgebra D) :=
  Classical.epsilon fun p : Module.End ℂ (FusionAlgebra D) => ∀ i : SimpleClass D,
    p ((1 : ℂ) ⊗ₜ GrothendieckRing.cls i.1.out) =
      if P.isoClosure i.1.out then ((1 : ℂ) ⊗ₜ GrothendieckRing.cls i.1.out : FusionAlgebra D)
      else 0

end FusionAlgebra

namespace RibbonCategory

variable (D : Type u) [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [RibbonCategory D] [Preadditive D] [Linear ℂ D]
  [IsAbsolutelySimple ℂ (𝟙_ D)]

/-- The operator `s̃_A` on `K'(A) = K(Rep⁰ A)`, `D = Rep⁰ A` with the ribbon structure of KO
Theorem 1.17: `s̃` of (4.2) built in `D`, `s̃_A[X] = ∑_π s̃_{X,X_π} [X_π]`,
`s̃_{X,Y} = tr(c_{Y,X*} c_{X*,Y})`, the unnormalised (`D = 1`) `sOperator` of `D`.
This is the generic `s̃` of (4.2) for a ribbon `D`; `s̃_A` is its instance at `D := Rep⁰ A`,
whose ribbon structure (rigidity through `rigidityEvRel`, `rigidityCoevRel`) is not built here.
The orientation of Figure 15 (`X*` on the first strand) is a reconstruction.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, §4, p. 18, prose (end of section, before Theorem 4.1).
Catalogue: qt-con-the-operator-s-a-on-k-a. -/
def sTildeOperator : Module.End ℂ (FusionAlgebra D) := sOperator D 1

end RibbonCategory

end CategoryTheory

namespace AbstractLabeledGraph

variable {Λ : Type*} {ν : Λ → Λ}

/-- An *end vertex* of a (Dynkin) diagram: a vertex adjacent to exactly one vertex other than
itself and carrying no loop (so the loop vertex of a tadpole `T_n` is not an end).
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, Remark 6.4.
Catalogue: qt-def-end-vertex-leaf-of-a-graph. -/
def IsEndVertex (Γ : AbstractLabeledGraph Λ ν) (v : Γ.V) : Prop :=
  (∃! w, w ≠ v ∧ ∃ e, Γ.tail e = v ∧ Γ.head e = w) ∧ ∀ e, Γ.tail e = v → Γ.head e ≠ v

/-- The *tadpole diagram* `T_n` (`L_n` of [EK]): the path `0 — 1 — ⋯ — (n-1)` with a loop at `0`.
Edge `i` (two directions `(i, true)`, `(i, false)`) joins `i - 1` and `i` for `i ≥ 1` and is the
loop at `0` for `i = 0`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, §6, p.29, unnumbered parenthetical remark, Figure 18.
Catalogue: qt-def-tadpole-diagram. -/
abbrev tadpole (n : ℕ) : AbstractLabeledGraph.{0, 0} Unit id where
  V := Fin n
  E := Fin n × Bool
  tail e := if e.2 then ⟨e.1.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) e.1.2⟩ else e.1
  rev e := (e.1, !e.2)
  rev_involutive e := by obtain ⟨i, b⟩ := e; cases b <;> rfl
  rev_ne e := fun h => Bool.not_ne_self e.2 (congrArg Prod.snd h)
  label _ := ()
  involutive _ := rfl
  label_rev _ := rfl
  ext := ∅
  valency_eq_one v hv := (Set.notMem_empty v hv).elim

end AbstractLabeledGraph

namespace CartanMatrix

/-- The Cartan matrix of the tadpole `T_n`: that of `A_n` (Mathlib's `n × n` tridiagonal
`CartanMatrix.A n`) with the diagonal entry at the loop vertex `a₁₁ = 1` instead of `2`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, §6, p.29, unnumbered parenthetical remark, Figure 18.
Catalogue: qt-def-tadpole-diagram. -/
def T (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i.1 = 0 ∧ j.1 = 0 then 1 else A n i j

end CartanMatrix

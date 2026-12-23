/-
Traces of closed braids cut down by projections that are constant on the components.
-/
import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.BraidRep.Generator
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.ReshetikhinTuraev.Invariant
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Closed braids cut down by projections

For an object `Z` and a family `p` of endomorphisms of `Z` indexed by the components of the
closure of a braid word, `ReshetikhinTuraev.cutTrace θ w p` is the trace of the braid on the
tensor power of `Z`, preceded in each position by the endomorphism of the component through this
position.  The invariant of a coloured closed braid is the case of the projections of a direct
sum on its summands.

## Main results

* `ReshetikhinTuraev.tensorPowMap_comp_rep`: a braid carries a tensor product of morphisms to the
  tensor product of the permuted family.
* `ReshetikhinTuraev.cutTrace_congr_retract`: the trace sees only the images of idempotents.
* `ReshetikhinTuraev.cutTrace_eq_sum`: the trace is multilinear along orthogonal idempotents.
* `ReshetikhinTuraev.cutTrace_eq_sum_colouredTrace`: a colour that is a direct sum expands into
  the coloured invariants.
-/

universe v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits TensorCat BraidRep Braid braidClosureValue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensor products of families of morphisms compose factor by factor. -/
theorem tensorPowMap_comp {X Y Z : C} : ∀ (n : ℕ) (f : Fin n → (X ⟶ Y)) (g : Fin n → (Y ⟶ Z)),
    braidClosureValue.tensorPowMap n f ≫ braidClosureValue.tensorPowMap n g =
      braidClosureValue.tensorPowMap n fun a => f a ≫ g a
  | 0, _, _ => Category.id_comp _
  | n + 1, f, g => by
    change (f 0 ⊗ₘ braidClosureValue.tensorPowMap n fun j => f j.succ) ≫
        (g 0 ⊗ₘ braidClosureValue.tensorPowMap n fun j => g j.succ) = _
    rw [tensorHom_comp_tensorHom, tensorPowMap_comp n]
    rfl

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- A tensor product with a vanishing factor vanishes. -/
theorem tensorPowMap_eq_zero {X Y : C} : ∀ (n : ℕ) (f : Fin n → (X ⟶ Y)) (a : Fin n), f a = 0 →
    braidClosureValue.tensorPowMap n f = 0
  | 0, _, a, _ => a.elim0
  | n + 1, f, a, h => by
    change (f 0 ⊗ₘ braidClosureValue.tensorPowMap n fun j => f j.succ) = 0
    induction a using Fin.cases with
    | zero => simp [h, MonoidalCategory.tensorHom_def]
    | succ b =>
      rw [tensorPowMap_eq_zero n (fun j => f j.succ) b h]
      simp [MonoidalCategory.tensorHom_def]

/-- A tensor product of sums is the sum, over the choices of a summand in every factor, of the
tensor products. -/
theorem tensorPowMap_sum {X Y : C} : ∀ (n : ℕ) (T : Fin n → Type*) [∀ a, Fintype (T a)]
    (f : ∀ a, T a → (X ⟶ Y)),
    braidClosureValue.tensorPowMap n (fun a => ∑ i, f a i) =
      ∑ s : ∀ a, T a, braidClosureValue.tensorPowMap n fun a => f a (s a)
  | 0, T, _, f =>
    (Fintype.sum_subsingleton (fun s : ∀ a, T a =>
      braidClosureValue.tensorPowMap 0 fun a => f a (s a)) fun a : Fin 0 => a.elim0).symm
  | n + 1, T, _, f => by
    change ((∑ i, f 0 i) ⊗ₘ braidClosureValue.tensorPowMap n fun j => ∑ i, f j.succ i) = _
    rw [tensorPowMap_sum n (fun j => T j.succ) fun j => f j.succ, sum_tensor,
      ← (Fin.consEquiv T).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tensor_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    change (f 0 i ⊗ₘ _) = (f 0 _ ⊗ₘ _)
    simp

end Preadditive

variable [BraidedCategory C]

/-- A generator carries a tensor product of morphisms to the one with two neighbours
exchanged. -/
theorem tensorPowMap_comp_gen {X Y : C} : ∀ (n : ℕ) (i : Fin n) (f : Fin (n + 1) → (X ⟶ Y)),
    braidClosureValue.tensorPowMap (n + 1) f ≫ (gen Y n i).hom =
      (gen X n i).hom ≫
        braidClosureValue.tensorPowMap (n + 1) (f ∘ ⇑(Equiv.swap i.castSucc i.succ))
  | 0, i, _ => i.elim0
  | n + 1, i, f => by
    induction i using Fin.cases with
    | zero =>
      change (f 0 ⊗ₘ (f (Fin.succ 0) ⊗ₘ _)) ≫ (gen Y (n + 1) 0).hom = (gen X (n + 1) 0).hom ≫
        ((f ∘ ⇑(Equiv.swap (Fin.castSucc 0) (Fin.succ 0))) 0 ⊗ₘ
          ((f ∘ ⇑(Equiv.swap (Fin.castSucc 0) (Fin.succ 0))) (Fin.succ 0) ⊗ₘ
            braidClosureValue.tensorPowMap n fun j =>
              (f ∘ ⇑(Equiv.swap (Fin.castSucc (0 : Fin (n + 1))) (Fin.succ 0))) j.succ.succ))
      have h : ∀ j : Fin n, (Equiv.swap (0 : Fin (n + 2)) 1) j.succ.succ = j.succ.succ :=
        fun j => Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Function.comp_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, h]
      exact (braidHead_naturality _ _ _).symm
    | succ i =>
      have h0 : Equiv.swap i.succ.castSucc i.succ.succ (0 : Fin (n + 2)) = 0 := by
        refine Equiv.swap_apply_of_ne_of_ne ?_ (Fin.succ_ne_zero _).symm
        rw [Fin.castSucc_succ]
        exact (Fin.succ_ne_zero _).symm
      have hr : ∀ j : Fin (n + 1), Equiv.swap i.succ.castSucc i.succ.succ j.succ =
          (Equiv.swap i.castSucc i.succ j).succ := fun j => by
        rw [Fin.castSucc_succ, (Fin.succ_injective (n + 1)).swap_apply]
      change (f 0 ⊗ₘ _) ≫ Y ◁ (gen Y n i).hom = X ◁ (gen X n i).hom ≫
        (f (Equiv.swap i.succ.castSucc i.succ.succ 0) ⊗ₘ braidClosureValue.tensorPowMap (n + 1)
          fun j => f (Equiv.swap i.succ.castSucc i.succ.succ j.succ))
      simp only [h0, hr]
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id, tensorPowMap_comp_gen n i]
      rfl

/-- A braid carries a tensor product of morphisms to the tensor product of the permuted
family. -/
theorem tensorPowMap_comp_rep {X Y : C} {n : ℕ} (b : BraidGroup n) : ∀ f : Fin n → (X ⟶ Y),
    braidClosureValue.tensorPowMap n f ≫ (rep Y n b).hom =
      (rep X n b).hom ≫
        braidClosureValue.tensorPowMap n (f ∘ ⇑(BraidGroup.toPerm n b)⁻¹) := by
  have h1 : ∀ f : Fin n → (X ⟶ Y), braidClosureValue.tensorPowMap n f ≫ (rep Y n 1).hom =
      (rep X n 1).hom ≫
        braidClosureValue.tensorPowMap n (f ∘ ⇑(BraidGroup.toPerm n 1)⁻¹) := fun f => by
    rw [map_one, map_one, map_one, inv_one, Equiv.Perm.coe_one, Function.comp_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  rcases n with _ | m
  · intro f
    have := BraidGroup.subsingleton_of_le_one (n := 0) (by omega)
    rw [Subsingleton.elim b 1]
    exact h1 f
  have hb : b ∈ Subgroup.closure
      (Set.range (BraidGroup.σ : Fin (m + 1 - 1) → BraidGroup (m + 1))) := by
    rw [BraidGroup.closure_range_σ (m + 1)]
    trivial
  induction hb using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro f
    rw [rep_σ, rep_σ, BraidGroup.toPerm_σ_eq_swap, Equiv.swap_inv]
    exact tensorPowMap_comp_gen m i f
  | one => exact h1
  | mul x y _ _ hx hy =>
    intro f
    rw [map_mul, map_mul, map_mul, mul_inv_rev]
    change _ ≫ (rep Y _ y).hom ≫ (rep Y _ x).hom = ((rep X _ y).hom ≫ (rep X _ x).hom) ≫ _
    rw [← Category.assoc, hy f, Category.assoc, hx, Category.assoc]
    rfl
  | inv x _ hx =>
    intro f
    have e : (f ∘ ⇑(BraidGroup.toPerm (m + 1) x)) ∘ ⇑(BraidGroup.toPerm (m + 1) x)⁻¹ = f := by
      funext a
      simp
    have h := hx (f ∘ ⇑(BraidGroup.toPerm (m + 1) x))
    rw [e] at h
    rw [map_inv, map_inv, map_inv, inv_inv]
    have inv_move : ∀ {A B : C} (gA : A ≅ A) (gB : B ≅ B) (t t' : A ⟶ B),
        t' ≫ gB.hom = gA.hom ≫ t → t ≫ gB.inv = gA.inv ≫ t' := fun gA gB t t' h => by
      rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
    exact inv_move _ _ _ _ h

/-- Families of morphisms composed along the strands of a braid word. -/
theorem tensorPowMap_comp_rep_strandPerm {X Y : C} {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (f : Fin n → (X ⟶ Y)) :
    braidClosureValue.tensorPowMap n f ≫
        (rep Y n (BraidGroup.mk n (FreeGroup.mk w))).hom =
      (rep X n (BraidGroup.mk n (FreeGroup.mk w))).hom ≫
        braidClosureValue.tensorPowMap n fun a => f (strandPerm w a) := by
  rw [tensorPowMap_comp_rep, ← strandPerm_eq_toPerm_inv w]
  rfl

variable [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The trace of the braid of a word on the tensor power of `Z`, preceded in every position by
the endomorphism given to the component through this position. -/
noncomputable def cutTrace {Z : C} {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (p : Component w → (Z ⟶ Z)) : End (𝟙_ C) :=
  ribbonTrace θ (braidClosureValue.tensorPowMap n (fun a => p (Component.mk w a)) ≫
    (rep Z n (BraidGroup.mk n (FreeGroup.mk w))).hom)

/-- The invariant of a coloured closed braid is the trace cut down by the projections on the
colours. -/
theorem colouredTrace_eq_cutTrace [Preadditive C] {I : Type*} (V : I → C) [HasBiproduct V]
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (col : Component w → I) :
    colouredTrace θ V w col =
      cutTrace θ w fun c => biproduct.π V (col c) ≫ biproduct.ι V (col c) := rfl

/-- The cut trace depends only on the images of the idempotents: the ambient object can be
changed. -/
theorem cutTrace_congr_retract {Z Z' : C} {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (X : Component w → C) (ι : ∀ c, X c ⟶ Z) (π : ∀ c, Z ⟶ X c) (h : ∀ c, ι c ≫ π c = 𝟙 _)
    (ι' : ∀ c, X c ⟶ Z') (π' : ∀ c, Z' ⟶ X c) (h' : ∀ c, ι' c ≫ π' c = 𝟙 _) :
    cutTrace θ w (fun c => π c ≫ ι c) = cutTrace θ w (fun c => π' c ≫ ι' c) := by
  let U : Component w → (Z ⟶ Z') := fun c => π c ≫ ι' c
  let V : Component w → (Z' ⟶ Z) := fun c => π' c ≫ ι c
  have hUV : ∀ c, U c ≫ V c = π c ≫ ι c := fun c => by simp [U, V, reassoc_of% (h' c)]
  have hVU : ∀ c, V c ≫ U c = π' c ≫ ι' c := fun c => by simp [U, V, reassoc_of% (h c)]
  simp only [cutTrace, ← hUV, ← hVU]
  rw [← tensorPowMap_comp, ← tensorPowMap_comp, Category.assoc, Category.assoc,
    tensorPowMap_comp_rep_strandPerm w fun a => V (Component.mk w a)]
  simp only [Component.mk_strandPerm]
  rw [← Category.assoc, ribbonTrace_comm]

section Sum

variable [Preadditive C] [MonoidalPreadditive C]

/-- The trace of a braid cut down by idempotents vanishes when a strand leads from one of them to
an orthogonal one. -/
theorem ribbonTrace_tensorPowMap_comp_rep_eq_zero {Z : C} {n : ℕ} (b : BraidGroup n)
    (f : Fin n → (Z ⟶ Z)) (hf : ∀ a, f a ≫ f a = f a) (a : Fin n)
    (h : f a ≫ f (BraidGroup.toPerm n b a) = 0) :
    ribbonTrace θ (braidClosureValue.tensorPowMap n f ≫ (rep Z n b).hom) = 0 := by
  have e : braidClosureValue.tensorPowMap n f =
      braidClosureValue.tensorPowMap n f ≫ braidClosureValue.tensorPowMap n f := by
    rw [tensorPowMap_comp]
    exact congrArg _ (funext fun a => (hf a).symm)
  rw [e, Category.assoc, tensorPowMap_comp_rep, ribbonTrace_comm, Category.assoc,
    tensorPowMap_comp, tensorPowMap_eq_zero n _ (BraidGroup.toPerm n b a) (by simpa using h),
    comp_zero, ribbonTrace_zero]

/-- The cut trace of sums of orthogonal idempotents is the sum, over the choices of one
idempotent for every component, of the cut traces. -/
theorem cutTrace_eq_sum {Z : C} {n : ℕ} (w : List (Fin (n - 1) × Bool))
    {S : Component w → Type*} [∀ c, Fintype (S c)]
    (p : Component w → (Z ⟶ Z)) (e : ∀ c, S c → (Z ⟶ Z)) (hp : ∀ c, ∑ i, e c i = p c)
    (he : ∀ c i, e c i ≫ e c i = e c i) (ho : ∀ c i j, i ≠ j → e c i ≫ e c j = 0) :
    cutTrace θ w p = ∑ col : (∀ c, S c), cutTrace θ w fun c => e c (col c) := by
  classical
  simp only [cutTrace, ← hp]
  rw [tensorPowMap_sum n (fun a => S (Component.mk w a)) fun a => e (Component.mk w a),
    Preadditive.sum_comp, ribbonTrace_sum]
  let pick : ∀ c, {a : Fin n // Component.mk w a = c} := fun c =>
    ⟨(Quotient.exists_rep c).choose, (Quotient.exists_rep c).choose_spec⟩
  refine (Fintype.sum_of_injective (fun (col : ∀ c, S c) a => col (Component.mk w a))
    (fun col col' h => funext fun c => ?_) _ _ (fun s hs => ?_) fun col => rfl).symm
  · obtain ⟨a, rfl⟩ : ∃ a, Component.mk w a = c := ⟨_, (pick c).2⟩
    exact congrFun h a
  · let F : Fin n → Σ c, S c := fun a => ⟨Component.mk w a, s a⟩
    obtain ⟨a, ha⟩ : ∃ a, e _ (s (strandPerm w a)) ≫ e _ (s a) = 0 := by
      by_contra hne
      simp only [not_exists] at hne
      have hstep : ∀ a, F (strandPerm w a) = F a := fun a => by
        have : ∀ c c' (i : S c) (j : S c'), c' = c → e c' j ≫ e c i ≠ 0 →
            (⟨c', j⟩ : Σ c, S c) = ⟨c, i⟩ := by
          intro c c' i j hc hne
          subst hc
          by_contra hij
          exact hne (ho _ _ _ fun hji => hij (by rw [hji]))
        exact this _ _ _ _ (Component.mk_strandPerm w a) (hne a)
      have hpow : ∀ (i : ℤ) (a : Fin n), F ((strandPerm w ^ i) a) = F a := by
        intro i
        induction i using Int.induction_on with
        | zero => simp
        | succ j ih =>
          intro a
          rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hstep]
        | pred j ih =>
          intro a
          rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← hstep ((strandPerm w)⁻¹ a)]
          simp
      apply hs
      refine ⟨fun c => (pick c).2 ▸ s (pick c).1, funext fun b => ?_⟩
      obtain ⟨i, hi⟩ : (strandPerm w).SameCycle (pick (Component.mk w b)).1 b :=
        Quotient.exact (pick (Component.mk w b)).2
      have hF : F b = F (pick (Component.mk w b)).1 := by
        have := hpow i (pick (Component.mk w b)).1
        rwa [hi] at this
      refine eq_of_heq (HEq.trans ?_ (Sigma.ext_iff.mp hF).2.symm)
      exact eqRec_heq _ _
    let f : Fin n → (Z ⟶ Z) := fun a => e _ (s a)
    calc
      ribbonTrace θ (braidClosureValue.tensorPowMap n f ≫
            (rep Z n (BraidGroup.mk n (FreeGroup.mk w))).hom) =
          ribbonTrace θ ((braidClosureValue.tensorPowMap n f ≫
            braidClosureValue.tensorPowMap n f) ≫ (rep Z n (BraidGroup.mk n (FreeGroup.mk w))).hom) := by
        rw [tensorPowMap_comp]
        simp only [f, he]
      _ = ribbonTrace θ ((rep Z n (BraidGroup.mk n (FreeGroup.mk w))).hom ≫
          braidClosureValue.tensorPowMap n fun a => f (strandPerm w a) ≫ f a) := by
        rw [Category.assoc, tensorPowMap_comp_rep_strandPerm w f, ribbonTrace_comm,
          Category.assoc, tensorPowMap_comp]
      _ = 0 := by
        rw [tensorPowMap_eq_zero n _ a ha, comp_zero, ribbonTrace_zero]

/-- A colour that is a direct sum of members of `V` expands into the coloured invariants, each
colouring counted with the product of the multiplicities of its colours. -/
theorem cutTrace_eq_sum_colouredTrace {I : Type*} [Fintype I] [DecidableEq I] (V : I → C)
    [HasBiproduct V] {Z : C} {n : ℕ} (w : List (Fin (n - 1) × Bool))
    {S : Component w → Type*} [∀ c, Fintype (S c)] (κ : ∀ c, S c → I)
    (p : Component w → (Z ⟶ Z)) (ι : ∀ c i, V (κ c i) ⟶ Z) (π : ∀ c i, Z ⟶ V (κ c i))
    (h : ∀ c i, ι c i ≫ π c i = 𝟙 _) (ho : ∀ c i j, i ≠ j → ι c i ≫ π c j = 0)
    (hp : ∀ c, ∑ i, π c i ≫ ι c i = p c) :
    cutTrace θ w p = ∑ f : Component w → I,
      (∏ c, Fintype.card {i : S c // κ c i = f c}) • colouredTrace θ V w f := by
  classical
  rw [cutTrace_eq_sum θ w p (fun c i => π c i ≫ ι c i) hp
    (fun c i => by rw [Category.assoc, reassoc_of% (h c i)])
    (fun c i j hij => by rw [Category.assoc, reassoc_of% (ho c i j hij)]; simp)]
  have hcol : ∀ col : ∀ c, S c, cutTrace θ w (fun c => π c (col c) ≫ ι c (col c)) =
      colouredTrace θ V w fun c => κ c (col c) := fun col => by
    rw [colouredTrace_eq_cutTrace]
    exact cutTrace_congr_retract θ w (fun c => V (κ c (col c))) _ _ (fun c => h c _) _ _
      fun c => biproduct.ι_π_self _ _
  rw [← Finset.sum_fiberwise Finset.univ (fun (col : ∀ c, S c) c => κ c (col c))]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => colouredTrace θ V w f) fun col hc => by
    rw [hcol, (Finset.mem_filter.mp hc).2], Finset.sum_const, ← Fintype.card_pi]
  congr 1
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr
    (((Equiv.refl _).subtypeEquiv fun col => funext_iff).trans Equiv.subtypePiEquivPi)

end Sum

end ReshetikhinTuraev

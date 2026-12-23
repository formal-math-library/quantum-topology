/-
The vectors of the fillings by the handlebody with loops.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Legs
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.AGS.CoendExistence
import Canon.Lemmas.AGS.StateSpaceTransport
import Canon.Lemmas.TensorCat.UnitRetract
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The vectors of the fillings

When the pairings with the closings are known and the state space is no larger than the space of
invariants of `F ^ (g + 1)`, the vectors of the fillings identify the two spaces.

## Main results

* `DefectTQFT.HandlebodyModel.linearMap_ext_pairLegs`: invariants are sums of coupons followed by
  the legs.
* `DefectTQFT.HandlebodyModel.exists_handleVectors`: the identification.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat
open DGGPR DGGPR.Spanning RibbonGraphB

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] (F : CoendAlgebra C)

omit [MonoidalLinear ℂ C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The identity of a power of the coend is a sum of maps followed by the legs at simple
colours. -/
theorem exists_sum_comp_pairLegs : ∀ n : ℕ,
    ∃ r : ∀ col : Fin n → TensorCat.SimpleClass C,
        Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) n ⟶
          rowObj (pairRow fun j => (col j).out),
      ∑ col, r col ≫ pairLegs F n (fun j => (col j).out) = 𝟙 _
  | 0 => ⟨fun _ => 𝟙 (𝟙_ C), by
      simp only [Fintype.sum_unique, pairLegs]
      exact Category.comp_id _⟩
  | n + 1 => by
    obtain ⟨r, hr⟩ := exists_sum_comp_pairLegs n
    obtain ⟨e, he⟩ := AGS.exists_biproduct_iso_coend ℂ F
    have hp : ∑ a : TensorCat.SimpleClass C,
        (e.inv ≫ biproduct.π _ a) ≫ F.ι a.out = 𝟙 F.X := by
      refine (cancel_epi e.hom).1 (biproduct.hom_ext' _ _ fun a => ?_)
      rw [Category.comp_id, Preadditive.comp_sum, Preadditive.comp_sum,
        Finset.sum_eq_single a (fun b _ hb => ?_) fun h => absurd (Finset.mem_univ a) h]
      · simp only [Category.assoc, Iso.hom_inv_id_assoc, biproduct.ι_π_self_assoc, he]
      · simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [biproduct.ι_π_ne_assoc _ (Ne.symm hb), zero_comp]
    have hrow : ∀ col : Fin (n + 1) → TensorCat.SimpleClass C,
        ∃ s : Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) (n + 1) ⟶
          rowObj (pairRow fun j => (col j).out),
        s ≫ pairLegs F (n + 1) (fun j => (col j).out) =
          (r (fun j => col j.castSucc) ≫ pairLegs F n (fun j => (col j.castSucc).out)) ⊗ₘ
            ((e.inv ≫ biproduct.π _ (col (Fin.last n))) ≫ F.ι (col (Fin.last n)).out) := by
      intro col
      let P : rowObj (pairRow fun j => (col j).out) ≅
          rowObj (pairRow fun j => (col j.castSucc).out) ⊗
            ((((col (Fin.last n)).out)ᘁ : C) ⊗ (col (Fin.last n)).out) :=
        eqToIso (congrArg rowObj (pairRow_succ fun j => (col j).out)) ≪≫
          eqToIso (congrArg RibbonGraphB.tensorList List.map_append) ≪≫
            (tensorListAppend _ ([((col (Fin.last n)).out, false),
              ((col (Fin.last n)).out, true)].map endColour)).symm
      refine ⟨(r (fun j => col j.castSucc) ⊗ₘ (e.inv ≫ biproduct.π _ (col (Fin.last n)))) ≫ P.inv,
        ?_⟩
      have hL : pairLegs F (n + 1) (fun j => (col j).out) =
          P.hom ≫ (pairLegs F n (fun j => (col j.castSucc).out) ⊗ₘ
            F.ι (col (Fin.last n)).out) := by
        simp only [P, Iso.trans_hom, eqToIso.hom]
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
      rw [hL]
      erw [Category.assoc, Iso.inv_hom_id_assoc]
      exact MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _
    choose s hs using hrow
    refine ⟨s, ?_⟩
    simp only [hs]
    have key : ∀ (A : (Fin n → TensorCat.SimpleClass C) →
          (Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) n ⟶
            Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) n))
        (B : TensorCat.SimpleClass C → (F.X ⟶ F.X)),
        ∑ col : Fin (n + 1) → TensorCat.SimpleClass C,
            (A (fun j => col j.castSucc) ⊗ₘ B (col (Fin.last n))) =
          (∑ c, A c) ⊗ₘ ∑ a, B a := fun A B => by
      rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => TensorCat.SimpleClass C).sum_comp,
        Fintype.sum_prod_type]
      simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last]
      rw [Finset.sum_comm, sum_tensor]
      exact Finset.sum_congr rfl fun c _ => (tensor_sum _ _ _).symm
    refine (key (fun c => r c ≫ pairLegs F n fun j => (c j).out)
      fun a => (e.inv ≫ biproduct.π _ a) ≫ F.ι a.out).trans ?_
    rw [hr, hp]
    exact id_tensorHom_id _ _

omit [MonoidalLinear ℂ C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- Linear maps on the invariants of `F ^ n` which agree on the coupons followed by the legs are
equal. -/
theorem linearMap_ext_pairLegs {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f f' : (𝟙_ C ⟶ Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) n) →ₗ[ℂ] V}
    (h : ∀ (X : Fin n → C) (φ : 𝟙_ C ⟶ rowObj (pairRow X)),
      f (φ ≫ pairLegs F n X) = f' (φ ≫ pairLegs F n X)) : f = f' := by
  obtain ⟨r, hr⟩ := exists_sum_comp_pairLegs F n
  refine LinearMap.ext fun x => ?_
  rw [← Category.comp_id x, ← hr, Preadditive.comp_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [← Category.assoc]
  exact h _ _

omit [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- An invariant on which every form vanishes is zero. -/
theorem eq_zero_of_forall_comp_eq_zero {W : C} {x : 𝟙_ C ⟶ W}
    (h : ∀ ψ : W ⟶ 𝟙_ C, x ≫ ψ = 0) : x = 0 := by
  by_contra hx
  obtain ⟨ε, hε⟩ := exists_comp_eq_id_of_unit_hom_ne_zero ℂ hx
  rw [h ε] at hε
  have hu := IsFusion.unit_end (k := ℂ) (C := C)
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (hu.injective (by rw [map_zero, map_one]; exact hε.symm))

variable {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ}

omit [MonoidalLinear ℂ C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- **The vectors of the fillings** identify the invariants of `F ^ (g + 1)` with the state
space. -/
theorem exists_handleVectors (Z : RTTheory ℂ θ D) (g : ℕ)
    (hclose : ∀ ψ : Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) (g + 1) ⟶ 𝟙_ C,
      ∃ (Λ : Z.obj (handleSurface g) →ₗ[ℂ] ℂ) (c : ℂ), c ≠ 0 ∧
        ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)),
          Λ (fillingVector Z.map Z.unit (handleFilling g X φ)) • 𝟙 (𝟙_ C) =
            c • (φ ≫ pairLegs F (g + 1) X ≫ ψ))
    (hfin : Module.Finite ℂ (Z.obj (handleSurface g)) ∧
      Module.finrank ℂ (Z.obj (handleSurface g)) ≤
        Module.finrank ℂ (ReshetikhinTuraev.stateSpace ℂ C (g + 1))) :
    ∃ L : (𝟙_ C ⟶ Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) (g + 1)) ≃ₗ[ℂ]
        Z.obj (handleSurface g),
      ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (footRow g X)),
        L (φ ≫ pairLegs F (g + 1) X) = fillingVector Z.map Z.unit (handleFilling g X φ) := by
  classical
  obtain ⟨hfin₁, hle⟩ := hfin
  let W : C := Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) (g + 1)
  have : Module.Finite ℂ (W ⟶ 𝟙_ C) := IsLocallyFinite.finite_hom _ _
  let b := Module.finBasis ℂ (W ⟶ 𝟙_ C)
  let u : ℂ ≃ₗ[ℂ] End (𝟙_ C) :=
    LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (𝟙_ C))) IsFusion.unit_end
  have hu : ∀ a : ℂ, u a = a • 𝟙 (𝟙_ C) := fun a => Algebra.algebraMap_eq_smul_one a
  choose Λ c hc hΛ using fun i => hclose (b i)
  let J : Z.obj (handleSurface g) →ₗ[ℂ] (Fin (Module.finrank ℂ (W ⟶ 𝟙_ C)) → ℂ) :=
    LinearMap.pi fun i => (c i)⁻¹ • Λ i
  let P : (𝟙_ C ⟶ W) →ₗ[ℂ] (Fin (Module.finrank ℂ (W ⟶ 𝟙_ C)) → ℂ) :=
    LinearMap.pi fun i => u.symm.toLinearMap ∘ₗ Linear.rightComp ℂ (𝟙_ C) (b i)
  have hJ : ∀ X φ, J (fillingVector Z.map Z.unit (handleFilling g X φ)) =
      P (φ ≫ pairLegs F (g + 1) X) := fun X φ => funext fun i => by
    show (c i)⁻¹ * Λ i _ = u.symm ((φ ≫ pairLegs F (g + 1) X) ≫ b i)
    rw [eq_comm, LinearEquiv.symm_apply_eq, hu, mul_smul, hΛ i X φ, smul_smul,
      inv_mul_cancel₀ (hc i), one_smul]
    exact Category.assoc _ _ _
  have hP : Function.Injective P := (injective_iff_map_eq_zero P).2 fun x hx =>
    eq_zero_of_forall_comp_eq_zero fun ψ => by
      have h : ∀ i, x ≫ b i = 0 := fun i =>
        u.symm.map_eq_zero_iff.1 (congrFun hx i)
      have hz : Linear.leftComp ℂ (𝟙_ C) x = 0 := b.ext fun i => by simpa using h i
      exact LinearMap.congr_fun hz ψ
  have hrange : P.range ≤ J.range := by
    have hq : J.range.mkQ ∘ₗ P = 0 := linearMap_ext_pairLegs (n := g + 1) F fun X φ => by
      rw [LinearMap.zero_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨_, hJ X φ⟩
    rintro _ ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hq x)
  obtain ⟨e, -⟩ := AGS.exists_biproduct_iso_coend ℂ F
  obtain ⟨d⟩ := AGS.nonempty_linearEquiv_unit_hom (k := ℂ) F.X e (g + 1)
  have hpow : ∀ n : ℕ, GluingPattern.tensorPow F.X n =
      Nat.rec (motive := fun _ => C) (𝟙_ C) (fun _ Y => Y ⊗ F.X) n := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun Y : C => Y ⊗ F.X) ih
  rw [hpow] at d
  have hJker : J.ker = ⊥ := by
    refine Submodule.finrank_eq_zero.1 ?_
    have h1 := Submodule.finrank_mono hrange
    have h2 := J.finrank_range_add_finrank_ker
    rw [LinearMap.finrank_range_of_inj hP, d.finrank_eq] at h1
    omega
  have hJ' : Function.Injective J := LinearMap.ker_eq_bot.1 hJker
  have heq : P.range = J.range := Submodule.eq_of_le_of_finrank_le hrange (by
    rw [LinearMap.finrank_range_of_inj hP, LinearMap.finrank_range_of_inj hJ', d.finrank_eq]
    exact hle)
  refine ⟨LinearEquiv.ofInjective P hP ≪≫ₗ LinearEquiv.ofEq _ _ heq ≪≫ₗ
    (LinearEquiv.ofInjective J hJ').symm, fun X φ => hJ' ?_⟩
  rw [hJ]
  simp

end DefectTQFT.HandlebodyModel

end

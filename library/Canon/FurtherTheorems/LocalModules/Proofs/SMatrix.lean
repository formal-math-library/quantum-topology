import Canon.Lemmas.TensorCat.CondensationDim.LocalTwist
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.FurtherTheorems.LocalModules.Proofs.TwistTrace

/-!
# The S-matrices of a category and of its local modules

Let `C` be a fusion category with a ribbon structure `θ` and `A` a condensable algebra with
`θ_A = 𝟙`, such that the local modules are a fusion category, with the twist `θA` that `θ` induces.

* `FurtherTheorems.Condensation.endScalar_sPairing_forget`: the trace of the double braiding of a
  simple object `V` with a simple local module `M` is `d(A)` times the sum, over the simple local
  modules `N`, of the multiplicity of `V` in `N` times the trace for `N` and `M`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace FurtherTheorems.Condensation

open TensorCat

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- Two objects on which the twist is a scalar have the same scalar if there is a non-zero morphism
between them. -/
theorem eq_of_finrank_hom_ne_zero {X Y : C} {a b : k} (hX : θ.hom.app X = a • 𝟙 X)
    (hY : θ.hom.app Y = b • 𝟙 Y) (h : Module.finrank k (X ⟶ Y) ≠ 0) : a = b := by
  have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h)
  obtain ⟨f, hf⟩ := exists_ne (0 : X ⟶ Y)
  have h1 : f ≫ θ.hom.app Y = θ.hom.app X ≫ f := θ.hom.naturality f
  rw [hX, hY] at h1
  erw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at h1
  exact smul_left_injective k hf h1.symm

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

omit [Preadditive C] [Linear k C] in
/-- The trace of the twist does not change along an isomorphism. -/
theorem ribbonTrace_twist_congr {X Y : C} (e : X ≅ Y) :
    ribbonTrace θ (θ.hom.app X) = ribbonTrace θ (θ.hom.app Y) := by
  rw [← ribbonTrace_conj θ e]
  exact congrArg (ribbonTrace θ) ((congrArg (e.inv ≫ ·) (θ.hom.naturality e.hom).symm).trans
    (e.inv_hom_id_assoc _))

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The trace of the twist of an object on which it is a scalar. -/
theorem endScalar_ribbonTrace_twist_of_eq (hU : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {X : C} {a : k} (hX : θ.hom.app X = a • 𝟙 X) :
    endScalar k (ribbonTrace θ (θ.hom.app X)) = a * ribbonScalarDim k θ X := by
  rw [hX]
  erw [ribbonTrace_smul]
  exact endScalar_smul hU _ _

/-- The trace of the twist of the tensor product of two objects on which it is a scalar. -/
theorem endScalar_ribbonTrace_twist_tensor (hU : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hθ : IsTwist θ) {X Y : C} {a b : k} (hX : θ.hom.app X = a • 𝟙 X)
    (hY : θ.hom.app Y = b • 𝟙 Y) :
    endScalar k (ribbonTrace θ (θ.hom.app (X ⊗ Y))) = a * b * endScalar k (sPairing θ X Y) := by
  have h : (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) =
      (a * b) • ((β_ X Y).hom ≫ (β_ Y X).hom) := by
    rw [hX, hY]
    simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]
  rw [hθ X Y, h, ribbonTrace_smul]
  exact endScalar_smul hU _ _

end Scalar

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] {A : C} [MonObj A]
  [IsCommMonObj A] [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsFusion k (LocalMod A)]

/-- A simple local module is simple as a module. -/
theorem simple_toRightMod_obj (hA : IsCondensable k A) (N : LocalMod A) [Simple N] :
    Simple ((LocalMod.toRightMod A).obj N) := by
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have := IsLocallyFinite.hasKernels k (LocalMod A)
  have : ∀ X Y : LocalMod A, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  refine simple_of_finrank_end_eq_one k _ ?_
  rw [LocalMod.finrank_end_toRightMod]
  exact finrank_endomorphism_simple_eq_one k N

/-- A simple local module has the same multiplicity in the free module on an object as that object
in it. -/
theorem finrank_toRightMod_hom_free (hA : IsCondensable k A) (V : C) (N : LocalMod A) [Simple N] :
    Module.finrank k ((LocalMod.toRightMod A).obj N ⟶ RightMod.free A V) =
      Module.finrank k (V ⟶ N.X) := by
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have := simple_toRightMod_obj k hA N
  rw [finrank_hom_simple_comm k, (RightMod.freeHomLinearEquiv k V _).finrank_eq]
  rfl

variable [RightRigidCategory C] [RightRigidCategory (LocalMod A)] {θ : 𝟭 C ≅ 𝟭 C}

/-- The trace of the twist of a local module, taken in `C`, is `d(A)` times its trace among local
modules. -/
theorem endScalar_ribbonTrace_twist_forget (hA : IsCondensable k A) (hθ : IsRibbon θ)
    (hθA : θ.hom.app A = 𝟙 A) (L : LocalMod A) :
    endScalar k (ribbonTrace θ (θ.hom.app L.X)) = ribbonScalarDim k θ A *
      endScalar k (ribbonTrace (LocalMod.twistIso (A := A) hθ.1 hθA)
        ((LocalMod.twistIso (A := A) hθ.1 hθA).hom.app L)) := by
  have hU := IsTensor.unit_end (k := k) (C := LocalMod A)
  have := SimpleClass.finite_of_isFiniteAbelian k (LocalMod A)
  let _ := Fintype.ofFinite (SimpleClass (LocalMod A))
  refine (endScalar_ribbonTrace_twist_obj_eq_sum k (LocalMod.forget A) L).trans (Eq.trans ?_
    (congrArg (_ * ·) (endScalar_ribbonTrace_twist_obj_eq_sum k (𝟭 (LocalMod A)) L).symm))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hP := (twistScalar_smul_id k (LocalMod.twistIso (A := A) hθ.1 hθA)
    (IsLocallyFinite.bijective_algebraMap_end k P.out)).symm
  refine (congrArg (_ * ·) (endScalar_ribbonTrace_twist_of_eq (θ := θ) (X := P.out.X)
    IsTensor.unit_end (congrArg Subtype.val hP))).trans
    (Eq.trans ?_ (congrArg (fun t => _ * (_ * t)) (endScalar_ribbonTrace_twist_of_eq hU hP).symm))
  rw [← LocalMod.ribbonScalarDim_twistIso_mul hA hθ.1 hθA hU P.out]
  ring

/-- **The double braiding of an object with a local module** (Kirillov–Ostrik, Theorem 4.1): the
S-matrix entry of a simple object `V` and of the object under a simple local module `M` is `d(A)`
times the sum of the entries of `M` and the simple local modules, with the multiplicities of `V` in
them. -/
theorem endScalar_sPairing_forget [Fintype (SimpleClass (LocalMod A))] (hA : IsCondensable k A)
    (hθ : IsRibbon θ) (hθA : θ.hom.app A = 𝟙 A) (V : C) [Simple V] (M : LocalMod A) [Simple M] :
    endScalar k (sPairing θ V M.X) = ribbonScalarDim k θ A * ∑ N : SimpleClass (LocalMod A),
      (Module.finrank k (V ⟶ N.out.X) : k) *
        endScalar k (sPairing (LocalMod.twistIso (A := A) hθ.1 hθA) N.out M) := by
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have := SimpleClass.finite_of_isFiniteAbelian k (RightMod A)
  let _ := Fintype.ofFinite (SimpleClass (RightMod A))
  have := IsLocallyFinite.hasKernels k (RightMod A)
  have : ∀ X Y : RightMod A, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  let ϑ := LocalMod.twistIso (A := A) hθ.1 hθA
  let J := LocalMod.toRightMod A
  have hbV := IsLocallyFinite.bijective_algebraMap_end k V
  have hbM := IsLocallyFinite.bijective_algebraMap_end k M
  have hV := (twistScalar_smul_id k θ hbV).symm
  have hM := (twistScalar_smul_id k ϑ hbM).symm
  obtain ⟨e⟩ := nonempty_free_tensor_iso V (J.obj M)
  have hsim : ∀ N : SimpleClass (LocalMod A), Simple (J.obj N.out) := fun N =>
    simple_toRightMod_obj k hA N.out
  let i : SimpleClass (LocalMod A) → SimpleClass (RightMod A) := fun N =>
    SimpleClass.mk (J.obj N.out)
  -- expand the trace of the twist of `V ⊗ M`, the tensor product of a free module with `M`
  refine mul_left_cancel₀ (mul_ne_zero (twistScalar_ne_zero k θ hbV)
    (twistScalar_ne_zero k ϑ hbM)) ?_
  refine (endScalar_ribbonTrace_twist_tensor IsTensor.unit_end hθ.1 hV
    (congrArg Subtype.val hM)).symm.trans
    ((congrArg (endScalar k) (ribbonTrace_twist_congr e)).symm.trans
      ((endScalar_ribbonTrace_twist_obj_eq_sum k (tensorRight (J.obj M) ⋙ RightMod.forget A)
        (RightMod.free A V)).trans ?_))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (Fintype.sum_of_injective i (fun N N' h => ?_) _ _ (fun R hR => ?_) fun N => ?_).symm
  · obtain ⟨t⟩ := (SimpleClass.mk_eq_mk_iff (J.obj N.out) (J.obj N'.out)).1 h
    exact SimpleClass.eq_of_nonempty_out_iso
      ⟨(LocalMod.toRightModFullyFaithful A).preimageIso t⟩
  · refine mul_eq_zero_of_right _ (endScalar_ribbonTrace_twist_tensor_eq_zero k hA hθ hθA
      (R := R.out) (M := J.obj M) (fun hl => hR ?_) M.act_local)
    let L := LocalMod.ofRightMod R.out hl
    have hL : Simple L := simple_of_finrank_end_eq_one k _ <| by
      rw [← LocalMod.finrank_end_toRightMod]
      exact finrank_endomorphism_simple_eq_one k R.out
    obtain ⟨t⟩ := SimpleClass.nonempty_out_mk_iso L
    exact ⟨SimpleClass.mk L, ((SimpleClass.mk_eq_mk_iff _ R.out).2 ⟨J.mapIso t⟩).trans
      (SimpleClass.mk_out R)⟩
  · obtain ⟨t⟩ := SimpleClass.nonempty_out_mk_iso (J.obj N.out)
    have hN := (twistScalar_smul_id k ϑ
      (IsLocallyFinite.bijective_algebraMap_end k N.out)).symm
    have h1 := (congrArg (endScalar k) (ribbonTrace_twist_congr (θ := θ)
        ((tensorRight (J.obj M) ⋙ RightMod.forget A).mapIso t))).trans
      ((endScalar_ribbonTrace_twist_forget k hA hθ hθA (N.out ⊗ M)).trans
        (congrArg (_ * ·) (endScalar_ribbonTrace_twist_tensor IsTensor.unit_end
          (LocalMod.isTwist_twistIso hθ.1 hθA) hN hM)))
    have h2 : Module.finrank k ((i N).out ⟶ RightMod.free A V) =
        Module.finrank k (V ⟶ N.out.X) :=
      (Linear.homCongr k t (Iso.refl _)).finrank_eq.trans (finrank_toRightMod_hom_free k hA V N.out)
    refine Eq.trans ?_ (congrArg₂ (fun (m : ℕ) (x : k) => (m : k) * x) h2 h1).symm
    by_cases h0 : Module.finrank k (V ⟶ N.out.X) = 0
    · rw [h0, Nat.cast_zero, zero_mul, zero_mul, mul_zero, mul_zero]
    · rw [eq_of_finrank_hom_ne_zero hV (congrArg Subtype.val hN) h0]
      ring

end FurtherTheorems.Condensation

import Canon.AlgebraicGeometry.Curve.Pfaffian.CechLagrangianModel
import Canon.AlgebraicGeometry.Curve.Pfaffian.LagrangianTriple.Sanity

universe u

namespace AlgebraicGeometry.Scheme.OmegaOrthogonalBundle

open CategoryTheory Limits Opposite Module

/-- Čech `H¹` vanishes on an affine scheme: a `1`-cocycle `c` is `δb` for `b(U) = c(X, U)`.
Catalogue: rt-def-pfaffian-line-bundle-2. -/
theorem CechLagrangianModel.subsingleton_cechH1_of_isAffine (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsAffine X] (M : X.Modules) :
    Subsingleton (Modules.CechH1 k M) := by
  let _ : ∀ U : X.Opens, Module k Γ(M, U) := fun U => Modules.moduleSections k M U
  let T : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ a : Modules.CechH1 k M, a = 0 by rw [h a, h b]
  intro a
  induction a using Submodule.Quotient.induction_on with
  | H c =>
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
  obtain ⟨c, hc⟩ := c
  refine ⟨fun U => M.presheaf.map (homOfLE (le_inf le_top le_rfl)).op (c T U), ?_⟩
  funext U V
  have hc' := congrFun (congrFun (congrFun (show (M.cechD1 k) c = 0 from hc) T) U) V
  have hle : ((U : X.Opens) ⊓ V) ≤ (T : X.Opens) ⊓ U ⊓ V :=
    le_inf (le_inf le_top inf_le_left) inf_le_right
  have e := congrArg (M.presheaf.map (homOfLE hle).op) hc'
  simp only [Modules.cechD1, LinearMap.coe_mk, AddHom.coe_mk, Modules.restrictₗ, map_add,
    map_sub, Pi.zero_apply, map_zero] at e
  simp only [Modules.cechD0, LinearMap.coe_mk, AddHom.coe_mk, Modules.restrictₗ]
  have hid : ∀ (g : op ((U : X.Opens) ⊓ V) ⟶ op ((U : X.Opens) ⊓ V)) y,
      M.presheaf.map g y = y := fun g y => by
    rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]
    rfl
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at e ⊢
  simp only [hid] at e
  rw [← sub_eq_zero, ← neg_eq_zero, ← e]
  abel!

/-- Čech `H¹` of a zero module vanishes.
Catalogue: rt-def-pfaffian-line-bundle-2. -/
theorem CechLagrangianModel.subsingleton_cechH1_of_isZero (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {M : X.Modules} (hM : IsZero M) :
    Subsingleton (Modules.CechH1 k M) := by
  let _ : ∀ U : X.Opens, Module k Γ(M, U) := fun U => Modules.moduleSections k M U
  have hsub : ∀ U : X.Opens, Subsingleton Γ(M, U) := fun U =>
    ⟨fun x y => by
      have h0 : ∀ z : Γ(M, U), z = 0 := fun z =>
        congrArg (fun g : M ⟶ M => g.val.app (op U) z) (hM.eq_of_src (𝟙 M) 0)
      rw [h0 x, h0 y]⟩
  have : Subsingleton M.Cech1 := ⟨fun a b => funext fun U => funext fun V => (hsub _).elim _ _⟩
  refine ⟨fun a b => ?_⟩
  induction a using Submodule.Quotient.induction_on with
  | H a =>
  induction b using Submodule.Quotient.induction_on with
  | H b => exact congrArg _ (Subtype.ext (Subsingleton.elim _ _))

/-- The zero `O_X`-module with the zero pairing is an `ω`-orthogonal bundle (of rank `0`).
Catalogue: rt-def-pfaffian-line-bundle-2. -/
theorem CechLagrangianModel.exists_isZero_bundle {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) [Invertible (2 : R)] : ∃ Q : OmegaOrthogonalBundle f, IsZero Q.bundle := by
  let Z : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}
  have hZ : IsZero Z :=
    (isColimitEquivIsInitialOfIsEmpty _ (SheafOfModules.freeCofan (R := X.ringCatSheaf) PEmpty)
      (SheafOfModules.isColimitFreeCofan PEmpty)).isZero
  have hsub : ∀ U : X.Opens, Subsingleton (Z.toCommPresheaf.obj (op U)) := fun U =>
    ⟨fun x y => by
      have h0 : ∀ z : Z.toCommPresheaf.obj (op U), z = 0 := fun z =>
        congrArg (fun g : Z ⟶ Z => g.val.app (op U) z) (hZ.eq_of_src (𝟙 Z) 0)
      rw [h0 x, h0 y]⟩
  refine ⟨⟨Z, ?_, fun U _ => ?_, fun U _ => ?_, 0, fun U x y => ?_, fun U _ => ⟨fun x y => ?_, ?_⟩⟩,
    hZ⟩
  · exact (inferInstance : Z.IsQuasicoherent)
  · have := hsub U
    infer_instance
  · have := hsub U
    infer_instance
  · have := hsub U
    rw [Subsingleton.elim x y]
  · have := hsub U
    rw [Subsingleton.elim x y]
  · have := hsub U
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun φ => ⟨0, Subsingleton.elim _ _⟩⟩

section Cohomology

variable {X : Scheme.{u}} {k : Type u} [Field k] [Invertible (2 : k)]
  {f : X ⟶ Spec (CommRingCat.of k)} {Q : OmegaOrthogonalBundle f}

/-- **Duality.** If `Q` has a Lagrangian model, then `H¹(X, Q)` and `H⁰(X, Q)` have the same
dimension. -/
theorem CechLagrangianModel.finrank_cechH1 (M : CechLagrangianModel Q) :
    letI := globalSectionsModule f Q.bundle
    letI : X.Over (Spec (CommRingCat.of k)) := ⟨f⟩
    finrank k (Modules.CechH1 k Q.bundle) = finrank k (Q.bundle.toCommPresheaf.obj (op ⊤)) := by
  let _ := globalSectionsModule f Q.bundle
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨f⟩
  have hp := LinearMap.BilinForm.finrank_orthogonal M.triple.nondegenerate M.triple.plus
  have hm := LinearMap.BilinForm.finrank_orthogonal M.triple.nondegenerate M.triple.minus
  rw [M.triple.orthogonal_plus] at hp
  rw [M.triple.orthogonal_minus] at hm
  have hs := Submodule.finrank_sup_add_finrank_inf_eq M.triple.plus M.triple.minus
  have hq := Submodule.finrank_quotient_add_finrank (M.triple.plus ⊔ M.triple.minus)
  have hle := Submodule.finrank_le M.triple.plus
  have hle' := Submodule.finrank_le M.triple.minus
  rw [← M.cohomology.finrank_eq, ← M.sections.finrank_eq]
  omega

/-- On an affine `X` the Lagrangians `L₊` and `L₋` of every Lagrangian model meet in `0`, since
there `H¹` vanishes. -/
theorem cechLagrangianModel_inf_eq_bot_of_isAffine [IsAffine X] (M : CechLagrangianModel Q) :
    M.triple.plus ⊓ M.triple.minus = ⊥ := by
  let _ := globalSectionsModule f Q.bundle
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨f⟩
  have := CechLagrangianModel.subsingleton_cechH1_of_isAffine k Q.bundle
  exact Submodule.finrank_eq_zero.1
    (M.sections.finrank_eq.trans (M.finrank_cechH1.symm.trans finrank_zero_of_subsingleton))

/-- The parity of a Lagrangian model is that of the dimension of `H⁰(X, Q)`. -/
theorem CechLagrangianModel.parity_eq_finrank (M : CechLagrangianModel Q) :
    letI := globalSectionsModule f Q.bundle
    M.triple.parity = (finrank k (Q.bundle.toCommPresheaf.obj (op ⊤)) : ZMod 2) := by
  let := globalSectionsModule f Q.bundle
  rw [LinearMap.BilinForm.LagrangianTriple.parity, M.sections.finrank_eq]

/-- The automorphism `-1` of `Q` acts on the Pfaffian line `det(L₊ ∩ L₋)` of a model by the sign
`(-1) ^ h⁰(X, Q)`. -/
theorem CechLagrangianModel.pfaffian_map_neg_one (M : CechLagrangianModel Q) :
    letI := globalSectionsModule f Q.bundle
    (exteriorPower.map _ ((-1 : k) • LinearMap.id) : M.triple.pfaffian →ₗ[k] M.triple.pfaffian) =
      (-1 : k) ^ finrank k (Q.bundle.toCommPresheaf.obj (op ⊤)) • LinearMap.id := by
  let := globalSectionsModule f Q.bundle
  rw [M.triple.pfaffian_map_neg_one, LinearMap.BilinForm.LagrangianTriple.parity,
    ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two, M.sections.finrank_eq]

end Cohomology

variable {X : Scheme.{u}} {k : Type u} [Field k] [Invertible (2 : k)]

/-- A Lagrangian model of the zero bundle: the zero triple on `V = 0`. -/
noncomputable def cechLagrangianModelZero (f : X ⟶ Spec (CommRingCat.of k)) :
    CechLagrangianModel (CechLagrangianModel.exists_isZero_bundle f).choose :=
  { V := PUnit.{u + 1}
    triple :=
      { form := 0
        isSymm := ⟨fun _ _ => rfl⟩
        nondegenerate := ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
        plus := ⊥
        minus := ⊥
        orthogonal_plus := Subsingleton.elim _ _
        orthogonal_minus := Subsingleton.elim _ _ }
    sections := by
      let _ := globalSectionsModule f (CechLagrangianModel.exists_isZero_bundle f).choose.bundle
      have hZ := (CechLagrangianModel.exists_isZero_bundle f).choose_spec
      have h0 : ∀ z : (CechLagrangianModel.exists_isZero_bundle f).choose.bundle.toCommPresheaf.obj
          (op ⊤), z = 0 :=
        fun z => congrArg (fun g => g.val.app (op ⊤) z) (hZ.eq_of_src (𝟙 _) 0)
      have : Subsingleton
          ((CechLagrangianModel.exists_isZero_bundle f).choose.bundle.toCommPresheaf.obj (op ⊤)) :=
        ⟨fun x y => by rw [h0 x, h0 y]⟩
      exact LinearEquiv.ofSubsingleton _ _
    cohomology := by
      let _ : X.Over (Spec (CommRingCat.of k)) := ⟨f⟩
      have := CechLagrangianModel.subsingleton_cechH1_of_isZero k
        (CechLagrangianModel.exists_isZero_bundle f).choose_spec
      exact LinearEquiv.ofSubsingleton _ _
    exists_trace := ⟨0, fun _ => rfl, fun _ _ _ _ => rfl⟩ }

end AlgebraicGeometry.Scheme.OmegaOrthogonalBundle


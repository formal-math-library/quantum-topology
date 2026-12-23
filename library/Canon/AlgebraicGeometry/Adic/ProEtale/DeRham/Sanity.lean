import Canon.AlgebraicGeometry.Adic.ProEtale.DeRham
import Canon.AlgebraicGeometry.Perfectoid.PeriodSheaf.Sanity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.NumberTheory.Padics.PadicIntegers

universe u

open TensorProduct Module

noncomputable section

namespace DeRhamSanity

attribute [local instance] FilteredConnection.instAddCommGroupExteriorPower

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- In rank one, `ι u ∧ ι v = 0`. -/
theorem ι_mul_ι_eq_zero (u v : A) : ExteriorAlgebra.ι A u * ExteriorAlgebra.ι A v = 0 := by
  have h (w : A) : ExteriorAlgebra.ι A w = w • ExteriorAlgebra.ι A (1 : A) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h u, h v, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]

/-- In rank one, `ω ∧ x = 0`. -/
theorem wedgeLeft_apply_eq_zero (M : Type*) [AddCommGroup M] [Module A M] (ω : A)
    (x : A ⊗[A] M) : wedgeLeft M ω x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul u m => rw [wedgeLeft, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, ι_mul_ι_eq_zero, zero_tmul]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- `∇ = d` is an integrable connection on `O_X` (rank-one `Ω¹`). -/
theorem exists_trivConn (d : Derivation k A A) :
    ∃ C : IntegrableConnection (⇑d) A, ∀ a, C.toFun a = d a ⊗ₜ 1 :=
  ⟨{ toFun := AddMonoidHom.mk' (fun a => d a ⊗ₜ (1 : A)) fun a b => by rw [map_add, add_tmul]
     leibniz := fun b m => by
       simp only [AddMonoidHom.mk'_apply]
       rw [smul_eq_mul b m, Derivation.leibniz]
       simp only [add_tmul, smul_tmul', smul_tmul]
       rw [smul_eq_mul m 1, mul_one]
     integrable := ⟨0, fun b x => by simp only [AddMonoidHom.zero_apply, smul_zero,
         wedgeLeft_apply_eq_zero, add_zero],
       fun b m => by simp only [AddMonoidHom.zero_apply, wedgeLeft_apply_eq_zero, neg_zero],
       fun m => rfl⟩ }, fun _ => rfl⟩

/-- `O_X` with `∇ = d` and the filtration `Fil^i = O_X` (`i ≤ n`), `0` (`i > n`) is a
filtered module with integrable connection; `n = 0` is `Fil⁰ = O_X`, `Fil¹ = 0`. -/
theorem exists_filteredConnection_structureSheaf (d : Derivation k A A) (n : ℤ) :
    ∃ F : FilteredConnection d A, (∀ a, F.toFun a = d a ⊗ₜ 1) ∧
      ∀ i, F.fil i = if i ≤ n then ⊤ else ⊥ := by
  obtain ⟨C, hC⟩ := exists_trivConn d
  refine ⟨{ toIntegrableConnection := C, finite := inferInstance, projective := inferInstance
            fil := fun i => if i ≤ n then ⊤ else ⊥
            fil_antitone := by
              intro i j hij
              show (if j ≤ n then (⊤ : Submodule A A) else ⊥) ≤ if i ≤ n then ⊤ else ⊥
              split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | (exfalso; omega)
            fil_separated := eq_bot_iff.mpr (iInf_le_of_le (n + 1) (by
              show (if n + 1 ≤ n then (⊤ : Submodule A A) else ⊥) ≤ ⊥
              split_ifs <;> first | exact le_rfl | (exfalso; omega)))
            fil_exhaustive := eq_top_iff.mpr (le_iSup_of_le n (by
              show (⊤ : Submodule A A) ≤ if n ≤ n then ⊤ else ⊥
              split_ifs <;> first | exact le_rfl | (exfalso; omega)))
            fil_complemented := by
              intro i
              show IsComplemented (if i ≤ n then (⊤ : Submodule A A) else ⊥)
              split_ifs
              exacts [isComplemented_top, isComplemented_bot]
            griffiths := by
              intro i e he
              change e ∈ (if i ≤ n then (⊤ : Submodule A A) else ⊥) at he
              show C.toFun e ∈ _
              rw [hC]
              split_ifs at he with h
              · refine LinearMap.mem_range.mpr ⟨d e ⊗ₜ ⟨1, ?_⟩, ?_⟩
                · show (1 : A) ∈ (if i - 1 ≤ n then (⊤ : Submodule A A) else ⊥)
                  rw [if_pos (by omega)]; exact Submodule.mem_top
                · simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply]
              · rw [Submodule.mem_bot] at he
                subst he
                rw [map_zero, zero_tmul]; exact zero_mem _ }, hC, fun _ => rfl⟩

/-- Non-instance (the zero connection): when `d ≠ 0`, `∇ = 0` is not a
connection on `O_X`. -/
theorem filteredConnection_toFun_ne_zero (d : Derivation k A A) (a : A) (ha : d a ≠ 0)
    (F : FilteredConnection d A) : F.toFun ≠ 0 := by
  intro h
  have h1 := F.leibniz a 1
  rw [h, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, smul_zero, zero_add] at h1
  apply ha
  have h2 := congrArg (TensorProduct.rid A A) h1
  rwa [map_zero, TensorProduct.rid_tmul, one_smul, eq_comm] at h2

section PeriodSheaf

variable (p : ℕ) {W A Ainf O Ω : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  [AddCommGroup Ω] [Module A Ω] [Module W Ω] [IsScalarTower W A Ω]

/-- Characterisation (Theorem 7.2's `∇_M = id ⊗ ∇`): on a horizontal section `m`,
`∇_M(b m) = ∇b ⊗ m` for the connection `∇` of `OB_dR⁺`. -/
theorem OBdRPlusModule.toFun_smul_of_horizontal (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O)
    (d : Derivation W A Ω) {M : Type*} [AddCommGroup M] [Module (PeriodSheaf.OBdRPlus p ι θ) M]
    (F : PeriodSheaf.OBdRPlusModule p ι θ d M) (b : PeriodSheaf.OBdRPlus p ι θ) (m : M)
    (hm : F.toFun m = 0) : F.toFun (b • m) = PeriodSheaf.connection p ι θ d b ⊗ₜ m := by
  rw [F.leibniz, hm, smul_zero, zero_add]

/-- On `OB_dR⁺` itself, `∇_M = 0` is no `OB_dR⁺`-module with integrable connection as soon as
`∇ x ≠ 0` for some `x ∈ OB_dR⁺`. -/
theorem OBdRPlusModule.toFun_ne_zero (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O)
    (d : Derivation W A Ω) (F : PeriodSheaf.OBdRPlusModule p ι θ d (PeriodSheaf.OBdRPlus p ι θ))
    (x : PeriodSheaf.OBdRPlus p ι θ) (hx : PeriodSheaf.connection p ι θ d x ≠ 0) :
    F.toFun ≠ 0 := by
  intro h
  have h1 := F.leibniz x 1
  rw [h, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, smul_zero, zero_add] at h1
  apply hx
  have h2 := congrArg (TensorProduct.rid (PeriodSheaf.OBdRPlus p ι θ) _) h1
  rwa [map_zero, TensorProduct.rid_tmul, one_smul, eq_comm] at h2

end PeriodSheaf

/-- Non-instance: in the toy period ring `B = B' = O_X` (trivially filtered, `∇ = d`), `O_X` with
the filtration jumping at `1` is not associated to `(O_X, d)`: `Fil¹` of `B' ⊗ M` is `0`. -/
theorem not_isAssociated_shift [Nontrivial A] (d : Derivation k A A)
    (C : IntegrableConnection (⇑d) A) (F : FilteredConnection d A)
    (hF : ∀ i, F.fil i = if i ≤ 1 then ⊤ else ⊥) :
    ¬ FilteredConnection.IsAssociated (B' := A) (Ω' := A)
      (fun i => if i ≤ 0 then (⊤ : AddSubgroup A) else ⊥)
      (⇑d) LinearMap.id LinearMap.id C F := by
  rintro ⟨φ, hfil, -⟩
  have hmem := (hfil 1).ge (AddSubgroup.subset_closure (show (1 : A) ⊗ₜ[A] (1 : A) ∈
      {x | ∃ (l : ℤ) (b : A) (e : A), b ∈ (fun i => if i ≤ 0 then (⊤ : AddSubgroup A) else ⊥)
        (1 - l) ∧ e ∈ F.fil l ∧ x = b ⊗ₜ[A] e} from ⟨1, 1, 1,
          by simp only [sub_self, Std.le_refl, ↓reduceIte, AddSubgroup.mem_top],
          by rw [hF]; simp only [Std.le_refl, ↓reduceIte, Submodule.mem_top], rfl⟩))
  obtain ⟨y, hy, hy1⟩ := AddSubgroup.mem_map.mp hmem
  have hle : AddSubgroup.closure {x : A ⊗[A] A | ∃ b ∈ (fun i => if i ≤ 0 then (⊤ : AddSubgroup A)
      else ⊥) 1, ∃ m : A, x = b ⊗ₜ[A] m} ≤ ⊥ := by
    rw [AddSubgroup.closure_le]
    rintro x ⟨b, hb, m, rfl⟩
    change b ∈ (if (1 : ℤ) ≤ 0 then (⊤ : AddSubgroup A) else ⊥) at hb
    rw [if_neg (by omega), AddSubgroup.mem_bot] at hb
    rw [hb, zero_tmul]; exact zero_mem _
  rw [AddSubgroup.mem_bot.mp (hle hy), map_zero] at hy1
  have h := congrArg (TensorProduct.lid A A) hy1
  rw [map_zero, TensorProduct.lid_tmul, one_smul] at h
  exact zero_ne_one h

/-- Instance: in the same toy period ring, `(O_X, d)` with `Fil⁰ = O_X`, `Fil¹ = 0` is associated
to `(O_X, d)` through the identity of `O_X ⊗ O_X`. -/
theorem isAssociated_structureSheaf (d : Derivation k A A) (C : IntegrableConnection (⇑d) A)
    (hC : ∀ a, C.toFun a = d a ⊗ₜ 1) (F : FilteredConnection d A)
    (hFt : ∀ a, F.toFun a = d a ⊗ₜ 1) (hF : ∀ i, F.fil i = if i ≤ 0 then ⊤ else ⊥) :
    FilteredConnection.IsAssociated (B' := A) (Ω' := A)
      (fun i => if i ≤ 0 then (⊤ : AddSubgroup A) else ⊥)
      (⇑d) LinearMap.id LinearMap.id C F := by
  refine ⟨LinearEquiv.refl A (A ⊗[A] A), fun i => ?_,
    AddMonoidHom.mk' (fun n => d (TensorProduct.lid A A n) ⊗ₜ[A] ((1 : A) ⊗ₜ[A] (1 : A)))
      (fun x y => by rw [map_add, map_add, add_tmul]), fun b n => ?_, fun e => ?_, fun m => ?_⟩
  · have hid : (LinearEquiv.refl A (A ⊗[A] A)).toLinearMap.toAddMonoidHom = AddMonoidHom.id _ :=
      AddMonoidHom.ext fun _ => rfl
    rw [hid, AddSubgroup.map_id]
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro x ⟨b, hb, m, rfl⟩
      exact AddSubgroup.subset_closure ⟨0, b, m, by simpa only [sub_zero] using hb,
        by rw [hF]; simp only [Std.le_refl, ↓reduceIte, Submodule.mem_top], rfl⟩
    · rw [AddSubgroup.closure_le]
      rintro x ⟨l, b, e, hb, he, rfl⟩
      rw [hF] at he
      by_cases hl : l ≤ 0
      · refine AddSubgroup.subset_closure ⟨b, ?_, e, rfl⟩
        change b ∈ (if i - l ≤ 0 then (⊤ : AddSubgroup A) else ⊥) at hb
        show b ∈ (if i ≤ 0 then (⊤ : AddSubgroup A) else ⊥)
        split_ifs at hb with h1
        · rw [if_pos (by omega)]; exact AddSubgroup.mem_top b
        · rw [AddSubgroup.mem_bot] at hb; rw [hb]; exact zero_mem _
      · rw [if_neg hl, Submodule.mem_bot] at he
        rw [he, tmul_zero]; exact zero_mem _
  · have hn : (TensorProduct.lid A A n) • ((1 : A) ⊗ₜ[A] (1 : A)) = n := by
      rw [smul_tmul', smul_tmul, smul_eq_mul, mul_one, ← TensorProduct.lid_symm_apply,
        LinearEquiv.symm_apply_apply]
    rw [AddMonoidHom.mk'_apply, map_smul, smul_eq_mul, Derivation.leibniz,
      add_tmul, smul_tmul', smul_tmul (TensorProduct.lid A A n), hn]
  · rw [hFt]
    simp only [IntegrableConnection.tensorCoeff, liftAddHom_tmul, AddMonoidHom.mk'_apply,
      LinearMap.id_apply,
      LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, TensorProduct.lid_tmul, one_smul]
  · rw [hC]
    simp only [IntegrableConnection.tensorCoeff, liftAddHom_tmul, AddMonoidHom.mk'_apply,
      LinearMap.id_apply,
      LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_comp, Function.comp_apply,
      TensorProduct.mk_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply,
      TensorProduct.lid_tmul, one_smul]

/-- Degenerate case (Remark 7.12 on an affinoid): for `E = O_X` with `Fil⁰ = O_X`, `Fil¹ = 0`,
`H^{i-j,j}_Hodge = H^{i-j}(X, Ω^j) = 0` when `i ≠ j`. -/
theorem hodgeCohomology_structureSheaf_subsingleton (d : Derivation k A A)
    (F : FilteredConnection d A) (hF : ∀ i, F.fil i = if i ≤ 0 then ⊤ else ⊥) (i : ℕ) (j : ℤ)
    (hij : (i : ℤ) ≠ j) : Subsingleton (F.hodgeCohomology i j) := by
  have hgr : ∀ x : F.gr (j - i), x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
      have key (y : A) (hy : y ∈ F.fil (j - i)) : y ∈ F.fil (j - i + 1) := by
        rw [hF] at hy ⊢
        split_ifs at hy ⊢ <;>
          first | exact Submodule.mem_top | omega
      exact key _ x.2
  have hterm : ∀ t : F.dRTerm j i, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul ω g => rw [hgr g, tmul_zero]
    | add s t hs ht => rw [hs, ht, add_zero]
  have hH (a : F.hodgeCohomology i j) :
      (a : F.dRTerm j i ⧸ F.hodgeBoundaries j i) = 0 := by
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp a.2
    rw [← hz, LinearMap.comp_apply, Submodule.subtype_apply, hterm (z : F.dRTerm j i), map_zero]
  exact ⟨fun a b => Subtype.ext ((hH a).trans (hH b).symm)⟩

/-- `1 ∈ ⋀⁰ O_X`. -/
def extOne : ⋀[A]^0 A := exteriorPower.ιMulti A 0 ![]

/-- `dx = 1 ∈ ⋀¹ O_X` (`Ω¹ = O_X`). -/
def extDx : ⋀[A]^1 A := exteriorPower.ιMulti A 1 ![1]

/-- Test (Remark 7.12, `i = j = 0`): for `E = O_X` with `Fil⁰ = O_X`, `Fil¹ = 0`,
`H^{0,0}_Hodge = H⁰(X, O_X) ≠ 0`: the class of `1 ⊗ 1` is a nonzero cocycle. -/
theorem hodgeCohomology_structureSheaf_zero_nontrivial [Nontrivial A] (d : Derivation k A A)
    (F : FilteredConnection d A) (hF : ∀ i, F.fil i = if i ≤ 0 then ⊤ else ⊥) :
    Nontrivial (F.hodgeCohomology 0 0) := by
  have h1 : (1 : A) ∈ F.fil ((0 : ℤ) - ((0 : ℕ) : ℤ)) := by
    rw [hF]; simp only [CharP.cast_eq_zero, sub_self, Std.le_refl, ↓reduceIte, Submodule.mem_top]
  have hker (x : F.fil ((0 : ℤ) - ((0 : ℕ) : ℤ)))
      (hx : x ∈ (F.fil ((0 : ℤ) - ((0 : ℕ) : ℤ) + 1)).comap
        (F.fil ((0 : ℤ) - ((0 : ℕ) : ℤ))).subtype) :
      x ∈ LinearMap.ker (F.fil _).subtype := by
    rw [Submodule.mem_comap, hF, if_neg (by omega), Submodule.mem_bot] at hx
    exact hx
  let g : F.gr ((0 : ℤ) - ((0 : ℕ) : ℤ)) →ₗ[A] A := Submodule.liftQ _ (F.fil _).subtype
    (fun x hx => hker x hx)
  let φ : F.dRTerm 0 0 →ₗ[A] A := (TensorProduct.lid A A).toLinearMap ∘ₗ
    TensorProduct.map (exteriorPower.zeroEquiv A A).toLinearMap g
  let t : F.dRTerm 0 0 := extOne ⊗ₜ Submodule.Quotient.mk ⟨1, h1⟩
  have ht : φ t = 1 := by
    simp only [φ, t, g, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      Submodule.liftQ_apply, Submodule.subtype_apply, TensorProduct.lid_tmul, smul_eq_mul,
      mul_one, extOne, exteriorPower.zeroEquiv_ιMulti]
  have hmem : (Submodule.Quotient.mk t : F.dRTerm 0 0 ⧸ F.hodgeBoundaries 0 0) ∈
      F.hodgeCohomology 0 0 := by
    refine LinearMap.mem_range.mpr ⟨⟨t, ?_⟩, rfl⟩
    rw [LinearMap.mem_ker]
    induction (F.hodgeDifferential 0 0 t) using TensorProduct.induction_on with
    | zero => rfl
    | tmul ω y =>
      induction y using Submodule.Quotient.induction_on with
      | H y =>
        rw [(Submodule.Quotient.mk_eq_zero _).mpr, tmul_zero]
        rw [Submodule.mem_comap, Submodule.subtype_apply, hF, if_pos (by omega)]
        exact Submodule.mem_top
    | add x y hx hy => rw [hx, hy, add_zero]
  refine ⟨⟨⟨_, hmem⟩, 0, fun h => ?_⟩⟩
  have h2 := congrArg Subtype.val h
  change Submodule.Quotient.mk t = 0 at h2
  rw [Submodule.Quotient.mk_eq_zero] at h2
  change t ∈ (⊥ : Submodule A _) at h2
  rw [Submodule.mem_bot] at h2
  have := congrArg φ h2
  rw [ht, map_zero] at this
  exact one_ne_zero this

/-- The filtration `Fil⁰ = O_X²`, `Fil¹ = O_X e₁`, `Fil² = 0` of `E = O_X²`. -/
def ksFil (i : ℤ) : Submodule A (A × A) :=
  if i ≤ 0 then ⊤ else if i = 1 then LinearMap.ker (LinearMap.snd A A A) else ⊥

/-- `N(f, g) = (df, dg + f)`, so that `∇ = 1 ⊗ N`. -/
def ksN (d : Derivation k A A) : A × A →+ A × A :=
  AddMonoidHom.mk' (fun x => (d x.1, d x.2 + x.1)) fun x y => by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add]; abel

/-- A rank-two filtered module with integrable connection on a one-dimensional affinoid
(`Ω¹ = O_X`): `E = O_X²`, `∇(f, g) = df ⊗ e₁ + (dg + f) ⊗ e₂`, `Fil¹ = O_X e₁`. Its Higgs
(Kodaira–Spencer) field `gr¹ → Ω¹ ⊗ gr⁰` is `e₁ ↦ 1 ⊗ e₂ ≠ 0`. -/
def ksConn (d : Derivation k A A) : FilteredConnection d (A × A) where
  toFun := (TensorProduct.lid A (A × A)).symm.toLinearMap.toAddMonoidHom.comp (ksN d)
  leibniz b m := by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
      LinearEquiv.coe_coe, TensorProduct.lid_symm_apply]
    rw [← tmul_smul, show d b ⊗ₜ[A] m = (1 : A) ⊗ₜ (d b • m) by
      rw [← smul_tmul, smul_eq_mul, mul_one], ← tmul_add]
    congr 1
    obtain ⟨f, g⟩ := m
    simp only [ksN, AddMonoidHom.mk'_apply, Prod.smul_mk, smul_eq_mul, Derivation.leibniz,
      Prod.mk_add_mk]
    ext <;> ring
  integrable := ⟨0, fun b x => by simp only [AddMonoidHom.zero_apply, smul_zero,
      wedgeLeft_apply_eq_zero, add_zero],
    fun b m => by simp only [AddMonoidHom.zero_apply, wedgeLeft_apply_eq_zero, neg_zero],
    fun m => rfl⟩
  finite := inferInstance
  projective := inferInstance
  fil := ksFil
  fil_antitone i j hij := by
    simp only [ksFil]
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  fil_separated := eq_bot_iff.mpr (iInf_le_of_le 2 (by
    simp only [ksFil, Int.reduceLE, ↓reduceIte, OfNat.ofNat_ne_one, Std.le_refl]))
  fil_exhaustive := eq_top_iff.mpr (le_iSup_of_le 0 (by
    simp only [ksFil, Std.le_refl, ↓reduceIte]))
  fil_complemented i := by
    simp only [ksFil]
    split_ifs
    · exact isComplemented_top
    · rw [LinearMap.ker_snd]; exact ⟨_, LinearMap.isCompl_range_inl_inr⟩
    · exact isComplemented_bot
  griffiths i e he := by
    by_cases hi : i ≤ 1
    · refine LinearMap.mem_range.mpr ⟨1 ⊗ₜ ⟨ksN d e, ?_⟩, ?_⟩
      · show _ ∈ ksFil (i - 1); rw [ksFil, if_pos (by omega)]; exact Submodule.mem_top
      · rfl
    · change e ∈ ksFil i at he
      rw [ksFil, if_neg (by omega), if_neg (by omega), Submodule.mem_bot] at he
      subst he
      rw [map_zero]; exact zero_mem _

/-- The Kodaira–Spencer field of `ksConn`: `θ(e₁) = 1 ⊗ e₂` (`gr¹ → Ω¹ ⊗ gr⁰`). -/
theorem ksConn_higgs (d : Derivation k A A) (m n : ℤ) (hm : m = 1) (hn : n = 0)
    (h : n + 1 = m) :
    (ksConn d).higgs m n h (Submodule.Quotient.mk ⟨(1, 0), by
      subst hm; show _ ∈ ksFil 1
      simp only [ksFil, Int.reduceLE, ↓reduceIte, LinearMap.mem_ker, LinearMap.snd_apply]⟩) =
      (1 : A) ⊗ₜ Submodule.Quotient.mk ⟨(0, 1), by
        subst hn; show _ ∈ ksFil 0
        simp only [ksFil, Std.le_refl, ↓reduceIte, Submodule.mem_top]⟩ := by
  subst hm hn
  simp only [FilteredConnection.higgs, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show (1 : A) ⊗ₜ[A] (Submodule.Quotient.mk ⟨(0, 1), _⟩ : (ksConn d).gr 0) =
    (((ksConn d).fil (0 + 1)).comap ((ksConn d).fil 0).subtype).mkQ.lTensor A
      ((1 : A) ⊗ₜ ⟨(0, 1), by
        show _ ∈ ksFil 0; simp only [ksFil, Std.le_refl, ↓reduceIte, Submodule.mem_top]⟩) from rfl]
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [LinearEquiv.ofInjective_apply, LinearMap.lTensor_tmul, Submodule.subtype_apply]
  show (1 : A) ⊗ₜ[A] (d 1, d 0 + 1) = _
  rw [Derivation.map_one_eq_zero, map_zero, zero_add]

/-- Nonzero Higgs field: in `gr¹ DR(E)` of `ksConn`, the degree-one class `dx ⊗ e₂` is the boundary
`θ(e₁)` of `1 ⊗ e₁`, so it vanishes in `C¹ / B¹` (the Kodaira–Spencer map kills
`H^{0,1}_Hodge`). -/
theorem ksConn_kodairaSpencer_boundary (d : Derivation k A A) :
    (Submodule.Quotient.mk (extDx ⊗ₜ Submodule.Quotient.mk ⟨(0, 1), by
      show _ ∈ ksFil (1 - ((1 : ℕ) : ℤ))
      simp only [ksFil, Nat.cast_one, sub_self, Std.le_refl, ↓reduceIte, Submodule.mem_top]⟩) :
      (ksConn d).dRTerm 1 1 ⧸ (ksConn d).hodgeBoundaries 1 1) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨extOne ⊗ₜ Submodule.Quotient.mk ⟨(1, 0), by
    show _ ∈ ksFil (1 - ((0 : ℕ) : ℤ))
    simp only [ksFil, CharP.cast_eq_zero, sub_zero, Int.reduceLE, ↓reduceIte, LinearMap.mem_ker,
      LinearMap.snd_apply]⟩, ?_⟩
  simp only [FilteredConnection.hodgeDifferential, pow_zero, one_smul, LinearMap.comp_apply,
    LinearMap.lTensor_tmul]
  rw [ksConn_higgs d _ _ (by omega) (by omega)]
  simp only [LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
  congr 1
  apply Subtype.ext
  simp only [Nat.reduceAdd, FilteredConnection.wedge, extOne, lift.tmul, LinearMap.mk₂_apply,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil,
    one_mul, extDx, Matrix.cons_val_fin_one, List.ofFn_succ, List.prod_cons, mul_one]

end DeRhamSanity

namespace DeRhamSanity

open PeriodSheaf Polynomial

section RankOne

variable {R B ΩB : Type*} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup ΩB]
  [Module B ΩB] [Module R ΩB]

/-- If `ι u ∧ ι v = 0` for all `u, v ∈ Ω_B`, then `ω ∧ x = 0`. -/
theorem wedgeLeft_eq_zero_of_rankOne (h : ∀ u v : ΩB, ExteriorAlgebra.ι B u *
    ExteriorAlgebra.ι B v = 0) (M : Type*) [AddCommGroup M] [Module B M] (ω : ΩB)
    (x : ΩB ⊗[B] M) : wedgeLeft M ω x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul u m => rw [wedgeLeft, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, h, zero_tmul]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- `∇ = D ⊗ 1` on `B` itself, for a derivation `D : B → Ω_B` with `⋀² Ω_B = 0`: an integrable
connection (`∇₁ = 0`). -/
def rankOneConn (D : Derivation R B ΩB)
    (h : ∀ u v : ΩB, ExteriorAlgebra.ι B u * ExteriorAlgebra.ι B v = 0) :
    IntegrableConnection (⇑D) B where
  toFun := AddMonoidHom.mk' (fun a => D a ⊗ₜ (1 : B)) fun a b => by rw [map_add, add_tmul]
  leibniz b m := by
    simp only [AddMonoidHom.mk'_apply]
    rw [smul_eq_mul b m, Derivation.leibniz]
    simp only [add_tmul, smul_tmul', smul_tmul]
    rw [smul_eq_mul m 1, mul_one]
  integrable := ⟨0, fun b x => by simp only [AddMonoidHom.zero_apply, smul_zero,
      wedgeLeft_eq_zero_of_rankOne h, add_zero],
    fun b m => by simp only [AddMonoidHom.zero_apply, wedgeLeft_eq_zero_of_rankOne h, neg_zero],
    fun m => rfl⟩

theorem rankOneConn_apply (D : Derivation R B ΩB)
    (h : ∀ u v : ΩB, ExteriorAlgebra.ι B u * ExteriorAlgebra.ι B v = 0) (a : B) :
    (rankOneConn D h).toFun a = D a ⊗ₜ 1 := rfl

end RankOne

/-- `d/dX` on `ℚ_2[X]`, a `ℚ_2`-derivation. -/
abbrev dX : Derivation ℚ_[2] ℚ_[2][X] ℚ_[2][X] := derivative'

/-- `O_X` of the affine line over `ℚ_2` with `∇ = d/dX`: an integrable connection.
Source model: `O_X` with the trivial connection `∇ = d` (Scholze, Definition 7.4, Remark 7.12). -/
def affineLineConn : IntegrableConnection (⇑dX) ℚ_[2][X] :=
  rankOneConn dX ι_mul_ι_eq_zero

theorem affineLineConn_apply (f : ℚ_[2][X]) :
    affineLineConn.toFun f = derivative f ⊗ₜ 1 := rfl

/-- `O_X` of the affine line over `ℚ_2` with `∇ = d/dX` and `Fil⁰ = O_X`, `Fil¹ = 0`: a filtered
module with integrable connection.
Source model: `O_X` with trivial filtration and connection, `Fil⁰ = O_X`, `Fil¹ = 0`, `∇ = d`
(Scholze, Definition 7.4, Remark 7.12). -/
def affineLineFilteredConn : FilteredConnection dX ℚ_[2][X] :=
  (exists_filteredConnection_structureSheaf dX 0).choose

theorem affineLineFilteredConn_apply (f : ℚ_[2][X]) :
    affineLineFilteredConn.toFun f = derivative f ⊗ₜ 1 :=
  (exists_filteredConnection_structureSheaf dX 0).choose_spec.1 f

theorem affineLineFilteredConn_fil (i : ℤ) :
    affineLineFilteredConn.fil i = if i ≤ 0 then ⊤ else ⊥ :=
  (exists_filteredConnection_structureSheaf dX 0).choose_spec.2 i

/-- `∇ ≠ 0`: `∇ X = 1 ⊗ 1`. -/
theorem affineLineFilteredConn_X :
    affineLineFilteredConn.toFun X = (1 : ℚ_[2][X]) ⊗ₜ 1 := by
  rw [affineLineFilteredConn_apply, derivative_X]

section OBdR

open ComplementaryLemmas

variable (p : ℕ) {W A Ainf O : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O)

/-- The completion of a module with one generator `g` has the generator `g`. -/
theorem exists_eq_smul_of {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (I : Ideal R)
    (g : N) (hg : Function.Surjective fun c : R => c • g) (z : AdicCompletion I N) :
    ∃ b : AdicCompletion I R, z = b • AdicCompletion.of I N g := by
  obtain ⟨b, rfl⟩ := AdicCompletion.map_surjective I (f := LinearMap.toSpanSingleton R N g) hg z
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ b
  exact ⟨AdicCompletion.mk I R c, AdicCompletion.ext fun n => rfl⟩

/-- For `Ω¹ = O_X`, `OB_dR⁺ ⊗ Ω¹` is generated by `1 ⊗ 1`. -/
theorem oBdRPlusOmega_self_eq_smul (z : OBdRPlusOmega p ι θ A) :
    ∃ b : OBdRPlus p ι θ, z = b • infOmegaToOBdRPlus p ι θ A (1 ⊗ₜ 1) := by
  have h1 : AdicCompletion.congr (tensorIdeal p W A Ainf) (AlgebraTensorModule.rid A (A ⊗[W] Ainf)
      (A ⊗[W] Ainf)) (AdicCompletion.of _ _ (1 ⊗ₜ 1)) = 1 :=
    congrArg (AdicCompletion.of _ _) ((AlgebraTensorModule.rid_tmul (R := A) (A := A ⊗[W] Ainf) 1
      (1 : A ⊗[W] Ainf)).trans (one_smul _ _))
  exact exists_eq_smul_of (kerThetaO p ι θ) _
    (PeriodSheafSanity.bijective_smul_one_tmul (CompletedOBinf p W A Ainf) _ h1).2 z

theorem ι_mul_ι_oBdRPlusOmega_self (u v : OBdRPlusOmega p ι θ A) :
    ExteriorAlgebra.ι (OBdRPlus p ι θ) u * ExteriorAlgebra.ι (OBdRPlus p ι θ) v = 0 := by
  obtain ⟨b, rfl⟩ := oBdRPlusOmega_self_eq_smul p ι θ u
  obtain ⟨c, rfl⟩ := oBdRPlusOmega_self_eq_smul p ι θ v
  rw [map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]

/-- The connections that make `OB_dR⁺` an `OB_dR⁺`-module with integrable connection, for `Ω¹ = O_X`
(one-dimensional `X`). -/
abbrev OBdRPlusConnection (d : Derivation W A A) : Type u :=
  OBdRPlusModule p ι θ d (OBdRPlus p ι θ)

/-- `OB_dR⁺` itself, with its own connection, for `Ω¹ = O_X` (one-dimensional `X`). -/
def oBdRPlusSelf (d : Derivation W A A) : OBdRPlusConnection p ι θ d where
  toIntegrableConnection :=
    rankOneConn (connection p ι θ d) (ι_mul_ι_oBdRPlusOmega_self p ι θ)
  finite := inferInstance
  free := inferInstance

end OBdR

section PerfectoidTorus

open ComplementaryLemmas ComplementaryLemmas.PerfectoidTorus ComplementaryLemmas.PeriodSheafSanity PadicComplexIntegers
open scoped LaurentPolynomial

variable (p : ℕ) [Fact p.Prime]

/-- `OB_dR⁺` of the perfectoid torus over `ℂ_p`, free of rank one over itself, with the connection
that extends `d / dT`: an `OB_dR⁺`-module with integrable connection.
Source model: `OB_dR⁺` with its connection (Scholze, Definition 7.1(ii), Proposition 6.10). -/
def oBdRPlusTorus :
    letI := algebraInf (primeFieldToTilt (TorusFunctions p) p)
    letI := algebraTheta (primeFieldToTilt (TorusFunctions p) p)
    OBdRPlusConnection p (torusToFunctions p (primeFieldToTilt (TorusFunctions p) p))
      (thetaAlgHom (primeFieldToTilt (TorusFunctions p) p))
      (torusDerivation p (WittVector p (ZMod p))) :=
  letI := algebraInf (primeFieldToTilt (TorusFunctions p) p)
  letI := algebraTheta (primeFieldToTilt (TorusFunctions p) p)
  oBdRPlusSelf p (torusToFunctions p (primeFieldToTilt (TorusFunctions p) p))
    (thetaAlgHom (primeFieldToTilt (TorusFunctions p) p))
    (torusDerivation p (WittVector p (ZMod p)))

/-- Non-instance: on a torus `∇_M = 0` is no connection on `OB_dR⁺`. -/
theorem OBdRPlusConnection.toFun_ne_zero {W Ainf O : Type u} [CommRing W] [CommRing Ainf]
    [Algebra W Ainf] [IsAdicComplete (Ideal.span {(p : Ainf)}) Ainf] [CommRing O] [Algebra W O]
    [IsAdicComplete (Ideal.span {(p : O)}) O] {ι : CompletedPlus W[T;T⁻¹] p →ₐ[W] O}
    {θ : Ainf →ₐ[W] O} {τ : Ainf} (hu : IsUnit τ)
    (hτ : θ τ = ι (algebraMap W[T;T⁻¹] _ (LaurentPolynomial.T 1)))
    [Nontrivial (Localization.Away (p : O))] (F : OBdRPlusConnection p ι θ (torusDerivation p W)) :
    F.toFun ≠ 0 :=
  OBdRPlusModule.toFun_ne_zero p ι θ _ F _
    (connection_torus_T_ne_zero p ι θ hu hτ (torusDerivation_T p W))

/-- Non-instance: on the perfectoid torus over `ℂ_p`, `∇_M = 0` is no connection on `OB_dR⁺`. -/
theorem oBdRPlusTorus_toFun_ne_zero :
    letI := algebraInf (primeFieldToTilt (TorusFunctions p) p)
    letI := algebraTheta (primeFieldToTilt (TorusFunctions p) p)
    ∀ F : OBdRPlusConnection p (torusToFunctions p (primeFieldToTilt (TorusFunctions p) p))
      (thetaAlgHom (primeFieldToTilt (TorusFunctions p) p))
      (torusDerivation p (WittVector p (ZMod p))), F.toFun ≠ 0 := by
  let _ := algebraInf (primeFieldToTilt (TorusFunctions p) p)
  let _ := algebraTheta (primeFieldToTilt (TorusFunctions p) p)
  have := nontrivial_torusFunctions p
  intro F
  exact OBdRPlusConnection.toFun_ne_zero p (isUnit_teichmuller_tiltCoordinate p (Integers p))
    (torusToFunctions_T p (primeFieldToTilt (TorusFunctions p) p)).symm F

end PerfectoidTorus

section Associated

open ComplementaryLemmas

variable (p : ℕ) {W A Ainf O Ω : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  [AddCommGroup Ω] [Module A Ω] [Module W Ω] [IsScalarTower W A Ω] (ι : A →ₐ[W] O)
  (θ : Ainf →ₐ[W] O) (ξ : Ainf) (d : Derivation W A Ω)

/-- `PeriodSheaf.IsAssociated` is `FilteredConnection.IsAssociated` at Scholze's data `OB_dR`,
`OBdR.fil`, `connectionOBdR`, `omegaToOBdR` and the localisation map. -/
theorem periodSheaf_isAssociated_iff {M E : Type*} [AddCommGroup M] [Module (OBdRPlus p ι θ) M]
    [AddCommGroup E] [Module (Localization.Away (p : A)) E] (nablaM : OBdRPlusModule p ι θ d M)
    (F : FilteredConnection (derivationInvertP p d) E) :
    PeriodSheaf.IsAssociated p ι θ ξ d nablaM F ↔
      FilteredConnection.IsAssociated (B' := OBdR p ι θ ξ)
        (fun i => (OBdR.fil p ι θ ξ i).toAddSubgroup) (connectionOBdR p ι θ d ξ)
        (omegaToOBdR p ι θ ξ)
        (TensorProduct.mk (OBdRPlus p ι θ) (OBdR p ι θ ξ) (OBdRPlusOmega p ι θ Ω) 1)
        nablaM.toIntegrableConnection F :=
  Iff.rfl

theorem tmul_eq_zero_of_subsingleton_right {R P N : Type*} [CommRing R] [AddCommGroup P]
    [Module R P] [AddCommGroup N] [Module R N] [Subsingleton N] (x : P ⊗[R] N) : x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul m n => rw [Subsingleton.elim n 0, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Degenerate case of Scholze's association: the zero `OB_dR⁺`-module and the zero filtered
module are associated (at any period datum and any `ξ`). -/
theorem periodSheaf_isAssociated_punit (nablaM : OBdRPlusModule p ι θ d PUnit.{u + 1})
    (F : FilteredConnection (derivationInvertP p d) PUnit.{u + 1}) :
    PeriodSheaf.IsAssociated p ι θ ξ d nablaM F := by
  have : Subsingleton (OBdR p ι θ ξ ⊗[OBdRPlus p ι θ] PUnit.{u + 1}) :=
    ⟨fun x y => (tmul_eq_zero_of_subsingleton_right x).trans
      (tmul_eq_zero_of_subsingleton_right y).symm⟩
  have : Subsingleton (OBdR p ι θ ξ ⊗[Localization.Away (p : A)] PUnit.{u + 1}) :=
    ⟨fun x y => (tmul_eq_zero_of_subsingleton_right x).trans
      (tmul_eq_zero_of_subsingleton_right y).symm⟩
  have : Subsingleton (OBdROmega p ι θ ξ Ω ⊗[OBdR p ι θ ξ]
      (OBdR p ι θ ξ ⊗[Localization.Away (p : A)] PUnit.{u + 1})) :=
    ⟨fun x y => (tmul_eq_zero_of_subsingleton_right x).trans
      (tmul_eq_zero_of_subsingleton_right y).symm⟩
  refine ⟨LinearEquiv.ofSubsingleton _ _, fun i => ?_, 0, fun _ _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  exact AddSubgroup.ext fun x => by rw [Subsingleton.elim x 0]; simp only [zero_mem]

end Associated

/-- `ℚ[x₀, x₁]`, the coordinate ring of the affine plane. -/
abbrev Plane : Type := MvPolynomial (Fin 2) ℚ

/-- The universal derivation `f ↦ (∂₀f, ∂₁f)` of `ℚ[x₀, x₁]` (`Ω¹ = ℚ[x₀, x₁]²`, rank two). -/
def dPlane (f : Plane) : Fin 2 → Plane := fun i => MvPolynomial.pderiv i f

theorem dPlane_X (i : Fin 2) : dPlane (MvPolynomial.X i) = Pi.single i 1 := by
  funext j
  simp only [dPlane, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]

theorem dPlane_one : dPlane 1 = 0 := by
  funext j; simp only [dPlane, Derivation.map_one_eq_zero, Pi.zero_apply]

/-- `dx₁ ∧ dx₀ ≠ 0` in `⋀ Ω¹` of the plane (`⋀² Ω¹ ≠ 0`): the determinant pairing with
`(pr₀, pr₁)` is `-1`. -/
theorem ι_mul_ι_dPlane_ne_zero :
    ExteriorAlgebra.ι Plane (dPlane (MvPolynomial.X 1)) *
      ExteriorAlgebra.ι Plane (dPlane (MvPolynomial.X 0)) ≠ 0 := by
  intro h
  have h2 : exteriorPower.ιMulti Plane 2
      ![dPlane (MvPolynomial.X 1), dPlane (MvPolynomial.X 0)] = 0 := by
    apply Subtype.ext
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
      ZeroMemClass.coe_zero] using h
  have h3 := congrArg (exteriorPower.pairingDual Plane (Fin 2 → Plane) 2
    (exteriorPower.ιMulti Plane 2 ![LinearMap.proj 0, LinearMap.proj 1])) h2
  rw [exteriorPower.pairingDual_ιMulti_ιMulti, map_zero, Matrix.det_fin_two] at h3
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.coe_proj,
    Function.eval, dPlane_X] at h3
  simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, one_ne_zero,
    mul_zero, Pi.single_eq_same, mul_one, zero_sub, neg_eq_zero] at h3

/-- `∇ = d + x₁ dx₀` on `O_X = ℚ[x₀, x₁]` satisfies the Leibniz rule (it is a connection). -/
theorem curvedConn_leibniz (b m : Plane) :
    (dPlane (b • m) + (b • m) • (MvPolynomial.X 1 : Plane) • dPlane (MvPolynomial.X 0)) ⊗ₜ[Plane]
        (1 : Plane) =
      b • ((dPlane m + m • (MvPolynomial.X 1 : Plane) • dPlane (MvPolynomial.X 0)) ⊗ₜ[Plane]
        (1 : Plane)) + dPlane b ⊗ₜ m := by
  have hd : dPlane (b • m) = b • dPlane m + m • dPlane b := by
    funext i; simp only [dPlane, smul_eq_mul, Derivation.leibniz, Pi.add_apply, Pi.smul_apply]
  have hm : dPlane b ⊗ₜ[Plane] m = (m • dPlane b) ⊗ₜ[Plane] (1 : Plane) := by
    rw [smul_tmul, smul_eq_mul, mul_one]
  rw [hd, hm, smul_tmul', ← add_tmul]
  congr 1
  simp only [smul_eq_mul, mul_smul, smul_add]
  abel

/-- Non-instance (integrability): the connection `∇ = d + x₁ dx₀` on `O_X = ℚ[x₀, x₁]`
(`curvedConn_leibniz`) has curvature `dx₁ ∧ dx₀ ≠ 0`, so it is not an integrable connection: any
`∇₁` with the Leibniz rules sends `∇ 1 = x₁ dx₀ ⊗ 1` to `dx₁ ∧ dx₀ ⊗ 1`. -/
theorem not_exists_integrableConnection_curved :
    ¬ ∃ C : IntegrableConnection dPlane Plane,
      ∀ m, C.toFun m = (dPlane m + m • (MvPolynomial.X 1 : Plane) • dPlane (MvPolynomial.X 0))
        ⊗ₜ 1 := by
  rintro ⟨C, hC⟩
  obtain ⟨ν, h1, h2, h3⟩ := C.integrable
  have hC1 : C.toFun 1 = (MvPolynomial.X 1 : Plane) •
      (dPlane (MvPolynomial.X 0) ⊗ₜ[Plane] (1 : Plane)) := by
    rw [hC, dPlane_one, zero_add, one_smul, smul_tmul']
  have h0 : ν (dPlane (MvPolynomial.X 0) ⊗ₜ[Plane] (1 : Plane)) = 0 := by
    rw [h2, hC1, map_smul, wedgeLeft, LinearMap.rTensor_tmul, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, ExteriorAlgebra.ι_sq_zero, zero_tmul, smul_zero, neg_zero]
  have h4 := h3 1
  rw [hC1, h1, h0, smul_zero, zero_add, wedgeLeft, LinearMap.rTensor_tmul, LinearMap.comp_apply,
    LinearMap.mulLeft_apply] at h4
  apply ι_mul_ι_dPlane_ne_zero
  have h5 := congrArg (TensorProduct.rid Plane _) h4
  rwa [TensorProduct.rid_tmul, one_smul, map_zero] at h5

end DeRhamSanity

namespace DeRhamSanity

attribute [local instance] FilteredConnection.instAddCommGroupExteriorPower

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The rank-two filtered module with integrable connection of `ksConn`, with explicit case
proofs: `E = O_X²`, `∇(f, g) = df ⊗ e₁ + (dg + f) ⊗ e₂`, `Fil⁰ = O_X²`, `Fil¹ = O_X e₁`,
`Fil² = 0` on a one-dimensional affinoid (`Ω¹ = O_X`). Its Higgs (Kodaira–Spencer) field
`gr¹ → Ω¹ ⊗ gr⁰` is `e₁ ↦ 1 ⊗ e₂ ≠ 0`.
Catalogue: nt-def-hodge-cohomology. -/
def ksConnHodge (d : Derivation k A A) : FilteredConnection d (A × A) where
  toFun := (TensorProduct.lid A (A × A)).symm.toLinearMap.toAddMonoidHom.comp (ksN d)
  leibniz b m := by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
      LinearEquiv.coe_coe, TensorProduct.lid_symm_apply]
    rw [← tmul_smul, show d b ⊗ₜ[A] m = (1 : A) ⊗ₜ (d b • m) by
      rw [← smul_tmul, smul_eq_mul, mul_one], ← tmul_add]
    congr 1
    obtain ⟨f, g⟩ := m
    simp only [ksN, AddMonoidHom.mk'_apply, Prod.smul_mk, smul_eq_mul, Derivation.leibniz,
      Prod.mk_add_mk]
    ext <;> ring
  integrable := ⟨0, fun b x => by simp only [AddMonoidHom.zero_apply, smul_zero,
      wedgeLeft_apply_eq_zero, add_zero],
    fun b m => by simp only [AddMonoidHom.zero_apply, wedgeLeft_apply_eq_zero, neg_zero],
    fun m => rfl⟩
  finite := inferInstance
  projective := inferInstance
  fil := ksFil
  fil_antitone i j hij := by
    simp only [ksFil]
    split_ifs <;> (try omega) <;> simp
  fil_separated := eq_bot_iff.mpr (iInf_le_of_le 2 (by
    simp only [ksFil, Int.reduceLE, ↓reduceIte, OfNat.ofNat_ne_one, Std.le_refl]))
  fil_exhaustive := eq_top_iff.mpr (le_iSup_of_le 0 (by
    simp only [ksFil, Std.le_refl, ↓reduceIte]))
  fil_complemented i := by
    simp only [ksFil]
    split_ifs
    · exact isComplemented_top
    · rw [LinearMap.ker_snd]; exact ⟨_, LinearMap.isCompl_range_inl_inr⟩
    · exact isComplemented_bot
  griffiths i e he := by
    by_cases hi : i ≤ 1
    · refine LinearMap.mem_range.mpr ⟨1 ⊗ₜ ⟨ksN d e, ?_⟩, ?_⟩
      · show _ ∈ ksFil (i - 1); rw [ksFil, if_pos (by omega)]; exact Submodule.mem_top
      · rfl
    · change e ∈ ksFil i at he
      rw [ksFil, if_neg (by omega), if_neg (by omega), Submodule.mem_bot] at he
      subst he
      rw [map_zero]; exact zero_mem _

/-- The Kodaira–Spencer field of `ksConnHodge`: `θ(e₁) = 1 ⊗ e₂` (`gr¹ → Ω¹ ⊗ gr⁰`).
Catalogue: nt-def-hodge-cohomology. -/
theorem ksConnHodge_higgs (d : Derivation k A A) (m n : ℤ) (hm : m = 1) (hn : n = 0)
    (h : n + 1 = m) :
    (ksConnHodge d).higgs m n h (Submodule.Quotient.mk ⟨(1, 0), by
      subst hm; show _ ∈ ksFil 1
      simp only [ksFil, Int.reduceLE, ↓reduceIte, LinearMap.mem_ker, LinearMap.snd_apply]⟩) =
      (1 : A) ⊗ₜ Submodule.Quotient.mk ⟨(0, 1), by
        subst hn; show _ ∈ ksFil 0
        simp only [ksFil, Std.le_refl, ↓reduceIte, Submodule.mem_top]⟩ := by
  subst hm hn
  simp only [FilteredConnection.higgs, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show (1 : A) ⊗ₜ[A] (Submodule.Quotient.mk ⟨(0, 1), _⟩ : (ksConnHodge d).gr 0) =
    (((ksConnHodge d).fil (0 + 1)).comap ((ksConnHodge d).fil 0).subtype).mkQ.lTensor A
      ((1 : A) ⊗ₜ ⟨(0, 1), by
        show _ ∈ ksFil 0; simp only [ksFil, Std.le_refl, ↓reduceIte, Submodule.mem_top]⟩) from rfl]
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [LinearEquiv.ofInjective_apply, LinearMap.lTensor_tmul, Submodule.subtype_apply]
  show (1 : A) ⊗ₜ[A] (d 1, d 0 + 1) = _
  rw [Derivation.map_one_eq_zero, map_zero, zero_add]

/-- The differential `d⁰` of `gr¹ DR(E)` for `ksConnHodge`: `d⁰(1 ⊗ e₁) = dx ⊗ e₂`.
Catalogue: nt-def-hodge-cohomology. -/
theorem ksConnHodge_hodgeDifferential (d : Derivation k A A) :
    (ksConnHodge d).hodgeDifferential 1 0 (extOne ⊗ₜ Submodule.Quotient.mk ⟨(1, 0), by
      show _ ∈ ksFil (1 - ((0 : ℕ) : ℤ))
      simp only [ksFil, CharP.cast_eq_zero, sub_zero, Int.reduceLE, ↓reduceIte, LinearMap.mem_ker,
        LinearMap.snd_apply]⟩) =
      extDx ⊗ₜ Submodule.Quotient.mk ⟨(0, 1), by
        show _ ∈ ksFil (1 - ((1 : ℕ) : ℤ))
        simp only [ksFil, Nat.cast_one, sub_self, Std.le_refl, ↓reduceIte, Submodule.mem_top]⟩ := by
  simp only [FilteredConnection.hodgeDifferential, pow_zero, one_smul, LinearMap.comp_apply,
    LinearMap.lTensor_tmul]
  rw [ksConnHodge_higgs d _ _ (by omega) (by omega)]
  simp only [LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
  congr 1
  apply Subtype.ext
  simp only [Nat.reduceAdd, FilteredConnection.wedge, extOne, lift.tmul, LinearMap.mk₂_apply,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_zero, List.prod_nil,
    one_mul, extDx, Matrix.cons_val_fin_one, List.ofFn_succ, List.prod_cons, mul_one]

/-- `dx ⊗ e₂ ≠ 0` in `⋀¹Ω ⊗ gr⁰` of `ksConnHodge`: pair `⋀¹Ω = O_X` with
`gr⁰ = Fil⁰ / Fil¹ → O_X`, `(f, g) ↦ g`.
Catalogue: nt-def-hodge-cohomology. -/
theorem ksConnHodge_extDx_tmul_ne_zero [Nontrivial A] (d : Derivation k A A) :
    (extDx ⊗ₜ Submodule.Quotient.mk ⟨(0, 1), by
        show _ ∈ ksFil (1 - ((1 : ℕ) : ℤ))
        simp only [ksFil, Nat.cast_one, sub_self, Std.le_refl, ↓reduceIte, Submodule.mem_top]⟩ :
      (ksConnHodge d).dRTerm 1 1) ≠ 0 := by
  let g : (ksConnHodge d).gr (1 - ((1 : ℕ) : ℤ)) →ₗ[A] A :=
    Submodule.liftQ _ (LinearMap.snd A A A ∘ₗ ((ksConnHodge d).fil _).subtype) fun x hx => by
      change (x : A × A) ∈ ksFil (1 - ((1 : ℕ) : ℤ) + 1) at hx
      rw [ksFil, if_neg (by omega), if_pos (by omega)] at hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
      exact LinearMap.mem_ker.mp hx
  let φ : (ksConnHodge d).dRTerm 1 1 →ₗ[A] A := (TensorProduct.lid A A).toLinearMap ∘ₗ
    TensorProduct.map (exteriorPower.oneEquiv A A).toLinearMap g
  intro h
  have h1 := congrArg φ h
  simp [φ, g, extDx] at h1

/-- With a nonzero Higgs field: for `ksConnHodge`, `1 ⊗ e₁ ∈ ⋀⁰Ω ⊗ gr¹` is a cochain of
`gr¹ DR(E)` with `d⁰(1 ⊗ e₁) = dx ⊗ e₂ ≠ 0`, so `H^{-1,1}_Hodge = H⁰(gr¹ DR(E))` is not all of
`C⁰ / B⁰ = C⁰`. Catches Hodge cohomology formed without the cocycle condition.
Catalogue: nt-def-hodge-cohomology. -/
theorem ksConnHodge_hodgeCohomology_ne_top [Nontrivial A] (d : Derivation k A A) :
    (ksConnHodge d).hodgeCohomology 0 1 ≠ ⊤ := by
  intro h
  have hmem : (Submodule.Quotient.mk (extOne ⊗ₜ Submodule.Quotient.mk ⟨(1, 0), by
      show _ ∈ ksFil (1 - ((0 : ℕ) : ℤ))
      simp only [ksFil, CharP.cast_eq_zero, sub_zero, Int.reduceLE, ↓reduceIte, LinearMap.mem_ker,
        LinearMap.snd_apply]⟩ : (ksConnHodge d).dRTerm 1 0) :
      (ksConnHodge d).dRTerm 1 0 ⧸ (ksConnHodge d).hodgeBoundaries 1 0) ∈
      (ksConnHodge d).hodgeCohomology 0 1 := by
    rw [h]; exact Submodule.mem_top
  obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hmem
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.subtype_apply,
    Submodule.Quotient.eq] at hz
  change _ ∈ (⊥ : Submodule A _) at hz
  rw [Submodule.mem_bot, sub_eq_zero] at hz
  have h0 := z.2
  rw [LinearMap.mem_ker, hz, ksConnHodge_hodgeDifferential] at h0
  exact ksConnHodge_extDx_tmul_ne_zero d h0

/-- Over the affine line over `ℚ_2` (`d = d/dX`): `H⁰(gr¹ DR(E)) ≠ C⁰` for
`ksConnHodge dX`, since `d⁰(1 ⊗ e₁) = dx ⊗ e₂ ≠ 0`. Catches Hodge cohomology formed without the
cocycle condition (all cochains modulo the boundaries), which is all of `C⁰` here; on `E = O_X`
(zero Higgs field) the two agree.
Catalogue: nt-def-hodge-cohomology. -/
theorem ksConn_dX_hodgeCohomology_ne_top : (ksConnHodge dX).hodgeCohomology 0 1 ≠ ⊤ :=
  ksConnHodge_hodgeCohomology_ne_top dX

end DeRhamSanity


import Canon.AlgebraicGeometry.Stack.BunG.LevelStructure
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.TensorProduct.Finite

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace LevelStructureSanity

section Level

variable {X S : Scheme.{u}}

/-- The point `x` lies on every infinitesimal neighbourhood `x^{(n)}`, including `x^{(0)}`. -/
theorem exists_lift_infinitesimalNbhd (x : S ⟶ X) (n : ℕ) :
    ∃ y : S ⟶ (x.infinitesimalNbhd n).left, y ≫ (x.infinitesimalNbhd n).hom = x := by
  have h : x.ker ^ (n + 1) ≤ x.ker := Scheme.IdealSheafData.le_def.2 fun U => by
    simpa using Ideal.pow_le_self (I := x.ker.ideal U) n.succ_ne_zero
  refine ⟨x.toImage ≫ Scheme.IdealSheafData.inclusion h, ?_⟩
  change (x.toImage ≫ Scheme.IdealSheafData.inclusion h) ≫ (x.ker ^ (n + 1)).subschemeι = x
  rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
  exact x.toImage_imageι

private lemma hom_ext_of_isEmpty [IsEmpty X] {A B : Over X} (f g : A ⟶ B) : f = g := by
  have : IsEmpty A.left := ⟨fun a => isEmptyElim (A.hom.base a)⟩
  ext1
  exact isInitialOfIsEmpty.hom_ext _ _

/-- Degenerate base: over the empty `S` every point of `Bun_𝒢` carries exactly one full level
structure, i.e. `Bun_{𝒢,x} → Bun_𝒢` is a bijection on objects. -/
theorem toBun_bijective_of_isEmpty (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (x : S ⟶ X)
    [IsEmpty S] :
    Function.Bijective (Bun.LevelStructure.toBun (p := p) (𝒢 := 𝒢) (x := x)) := by
  have : IsEmpty X := ⟨fun a => isEmptyElim (p.base a)⟩
  refine ⟨fun a b h => ?_, fun B => ?_⟩
  · obtain ⟨B, t, _, _⟩ := a
    obtain ⟨B', t', _, _⟩ := b
    cases h
    congr
    funext n
    exact hom_ext_of_isEmpty _ _
  · refine ⟨⟨B, fun n => ?_, fun _ => hom_ext_of_isEmpty _ _, fun _ => hom_ext_of_isEmpty _ _⟩,
      rfl⟩
    have : IsEmpty (x.infinitesimalNbhd n ⊗ (Over.pullback p).obj B.base).left :=
      ⟨fun a => isEmptyElim ((x.infinitesimalNbhd n ⊗ (Over.pullback p).obj B.base).hom.base a)⟩
    exact Over.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)

/-- `Bun_{𝒢,x}` is fibred in groupoids over `Bun_𝒢`: a morphism of `Bun_{𝒢,x}` whose underlying
morphism of `Bun_𝒢` is invertible is invertible (the inverse carries the level structures back). -/
theorem isIso_of_isIso_toBun (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] (x : S ⟶ X)
    {a b : Bun.LevelStructure p 𝒢 x} (f : a ⟶ b) [IsIso f.1] : IsIso f := by
  have ht : Bun.Hom.tot f.1 ≫ Bun.Hom.tot (inv f.1) = 𝟙 _ :=
    congrArg Bun.Hom.tot (IsIso.hom_inv_id f.1)
  have hb : Bun.Hom.base (inv f.1) ≫ Bun.Hom.base f.1 = 𝟙 _ :=
    congrArg Bun.Hom.base (IsIso.inv_hom_id f.1)
  refine ⟨⟨⟨inv f.1, fun n => ?_⟩, Subtype.ext (IsIso.hom_inv_id f.1),
    Subtype.ext (IsIso.inv_hom_id f.1)⟩⟩
  calc b.triv n ≫ Bun.Hom.tot (inv f.1)
      = (_ ◁ (Over.pullback p).map (Bun.Hom.base (inv f.1) ≫ Bun.Hom.base f.1)) ≫ b.triv n ≫
          Bun.Hom.tot (inv f.1) := by
        rw [hb, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = (_ ◁ (Over.pullback p).map (Bun.Hom.base (inv f.1))) ≫ a.triv n := by
        rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          ← reassoc_of% (f.2 n), ht, Category.comp_id]

end Level

section Twisted

variable {X S : Scheme.{u}} (p : X ⟶ S) {𝒢 𝒢' : Over X} [GrpObj 𝒢] [GrpObj 𝒢'] (χ : 𝒢 ⟶ 𝒢')
  [IsMonHom χ] (Q : Scheme.Torsor 𝒢' (Over.mk (𝟙 X)))

/-- Pointwise equivariance `φ(g · q) = χ(g) · φ(q)` for `W`-valued points `g` of `𝒢`, `q` of `P`. -/
theorem twisted_twist_smul_apply (a : Bun.Twisted p χ Q) {W : Over X} (g : W ⟶ 𝒢)
    (q : W ⟶ a.toBun.torsor.tot) :
    lift g q ≫ ModObj.smul (M := 𝒢) (X := a.toBun.torsor.tot) ≫ a.twist =
      lift (g ≫ χ) (q ≫ a.twist) ≫ ModObj.smul (M := 𝒢') (X := Q.tot) := by
  rw [a.twist_smul, ← Category.assoc, lift_map]

/-- A morphism of twisted bundles commutes with the identifications `P → Q`. -/
theorem twisted_hom_twist {a b : Bun.Twisted p χ Q} (f : a ⟶ b) :
    Bun.Hom.tot f.1 ≫ b.twist = a.twist :=
  f.2

omit [GrpObj 𝒢'] [IsMonHom χ] in
/-- Degenerate twist `χ = 𝟙`: the twisting map `P → Q` is then a `𝒢`-equivariant map. -/
theorem twist_isModHom_of_id {Q : Scheme.Torsor 𝒢 (Over.mk (𝟙 X))}
    (a : Bun.Twisted p (𝟙 𝒢) Q) : IsModHom 𝒢 a.twist :=
  ⟨by
    simpa only [selfLeftAction_actionObj, selfLeftAction_actionHomRight, id_tensorHom] using
      a.twist_smul⟩

/-- Degenerate `Q`: a twisted bundle maps to `Q`, so if `Q` is empty so is `P`. -/
theorem isEmpty_tot_of_isEmpty (a : Bun.Twisted p χ Q) [IsEmpty Q.tot.left] :
    IsEmpty a.toBun.torsor.tot.left :=
  ⟨fun y => isEmptyElim (a.twist.left.base y)⟩

end Twisted

section Det

variable {k : Type*} [Field k]

/-- `det A ⊗ (det B)^∨` is a line (the top exterior powers, not the spaces themselves). -/
theorem finrank_detRatio (A B : Type*) [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [FiniteDimensional k A] [FiniteDimensional k B] :
    Module.finrank k (Module.detRatio k A B) = 1 := by
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, exteriorPower.finrank_eq,
    exteriorPower.finrank_eq, Nat.choose_self, Nat.choose_self]

/-- The canonical functional `⋀^m A → k`, the degree-zero part of the exterior algebra; for
`m = 0` it is the identification `⋀⁰ A = k`. -/
def degreeZeroForm (k : Type*) [Field k] (A : Type*) [AddCommGroup A] [Module k A] (m : ℕ) :
    Module.Dual k (⋀[k]^m A) :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ (⋀[k]^m A).subtype

private lemma degreeZeroForm_ne_zero {A : Type*} [AddCommGroup A] [Module k A] :
    ∀ {m : ℕ}, m = 0 → degreeZeroForm k A m ≠ 0 := by
  rintro m rfl h
  have := LinearMap.congr_fun h (exteriorPower.ιMulti k 0 ![])
  simp only [degreeZeroForm, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply, AlgHom.toLinearMap_apply,
    map_one, LinearMap.zero_apply, one_ne_zero] at this

private lemma ιMulti_ne_zero_of_eq_zero {A : Type*} [AddCommGroup A] [Module k A] :
    ∀ {n : ℕ} (v : Fin n → A), n = 0 → exteriorPower.ιMulti k n v ≠ 0 := by
  rintro n v rfl h
  have := congrArg (degreeZeroForm k A 0) h
  simp only [degreeZeroForm, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply, AlgHom.toLinearMap_apply,
    map_one, map_zero, one_ne_zero] at this

private lemma finrank_top (A : Type*) [AddCommGroup A] [Module k A] [FiniteDimensional k A] :
    Module.finrank k (⋀[k]^(Module.finrank k A) A) = 1 := by
  rw [exteriorPower.finrank_eq, Nat.choose_self]

/-- A nonzero vector `v` of a line `ℓ` gives `W ≅ ℓ ⊗ W`, `w ↦ v ⊗ w`. -/
private lemma bijective_mk {ℓ W : Type*} [AddCommGroup ℓ] [Module k ℓ] [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] (hℓ : Module.finrank k ℓ = 1) {v : ℓ} (hv : v ≠ 0) :
    Function.Bijective (TensorProduct.mk k ℓ W v) := by
  have : FiniteDimensional k ℓ := Module.finite_of_finrank_eq_succ hℓ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual k ℓ, ψ v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 h)
  have hinj : Function.Injective (TensorProduct.mk k ℓ W v) := fun w w' h => by
    have := congrArg ((TensorProduct.lid k W).toLinearMap ∘ₗ ψ.rTensor W) h
    simp only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul] at this
    exact smul_right_injective W hψ this
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [Module.finrank_tensorProduct, hℓ, one_mul]

/-- `⋀^n` of a linear equivalence is bijective. -/
private lemma bijective_map_linearEquiv {A B : Type*} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] (n : ℕ) (e : A ≃ₗ[k] B) :
    Function.Bijective (exteriorPower.map n e.toLinearMap) := by
  refine Function.bijective_iff_has_inverse.2 ⟨exteriorPower.map n e.symm.toLinearMap,
    fun w => ?_, fun w => ?_⟩
  · rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, LinearEquiv.symm_comp,
      exteriorPower.map_id, LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, LinearEquiv.comp_symm,
      exteriorPower.map_id, LinearMap.id_apply]

/-- A nonzero vector `ε` of a line `ℓ` gives `W ≅ W ⊗ ℓ`, `w ↦ w ⊗ ε`. -/
private lemma bijective_mk_flip {W ℓ : Type*} [AddCommGroup ℓ] [Module k ℓ] [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] (hℓ : Module.finrank k ℓ = 1) {ε : ℓ} (hε : ε ≠ 0) :
    Function.Bijective ((TensorProduct.mk k W ℓ).flip ε) := by
  have h : ⇑((TensorProduct.mk k W ℓ).flip ε) =
      TensorProduct.comm k ℓ W ∘ TensorProduct.mk k ℓ W ε :=
    funext fun w => (TensorProduct.comm_tmul k ℓ W ε w).symm
  rw [h]
  exact (TensorProduct.comm k ℓ W).bijective.comp (bijective_mk hℓ hε)

variable {V : Type*} [AddCommGroup V] [Module k V] (L Λ₁ Λ₂ : Submodule k V) (h₁ : L ≤ Λ₁)
  (h₂ : L ≤ Λ₂) [FiniteDimensional k (Λ₁ ⧸ L.comap Λ₁.subtype)]
  [FiniteDimensional k (Λ₂ ⧸ L.comap Λ₂.subtype)]

/-- The Tate fibre `det(Λ₁/L) ⊗ det(Λ₂/L)^{-1}` is a line. -/
theorem finrank_relativeDeterminant :
    Module.finrank k (L.relativeDeterminant Λ₁ Λ₂ h₁ h₂) = 1 :=
  finrank_detRatio _ _

omit [FiniteDimensional k (Λ₁ ⧸ L.comap Λ₁.subtype)]
  [FiniteDimensional k (Λ₂ ⧸ L.comap Λ₂.subtype)] in
/-- `L^loc_Tate` is trivial on the diagonal: for `Λ₁ = Λ₂ = Λ`, contraction
`det(Λ/L) ⊗ det(Λ/L)^{-1} → k` is an isomorphism (the second factor is the dual of the first). -/
theorem bijective_contractRight_relativeDeterminant (Λ : Submodule k V) (h : L ≤ Λ)
    [FiniteDimensional k (Λ ⧸ L.comap Λ.subtype)] :
    Function.Bijective (contractRight k (⋀[k]^(Module.finrank k (Λ ⧸ L.comap Λ.subtype))
      (Λ ⧸ L.comap Λ.subtype)) : L.relativeDeterminant Λ Λ h h →ₗ[k] k) := by
  set ℓ := ⋀[k]^(Module.finrank k (Λ ⧸ L.comap Λ.subtype)) (Λ ⧸ L.comap Λ.subtype)
  have hℓ : Module.finrank k ℓ = 1 := finrank_top _
  have : FiniteDimensional k ℓ := Module.finite_of_finrank_eq_succ hℓ
  have : Nontrivial ℓ := Module.nontrivial_of_finrank_eq_succ hℓ
  obtain ⟨v, hv⟩ := exists_ne (0 : ℓ)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual k ℓ, ψ v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 h)
  have hsurj : Function.Surjective (contractRight k ℓ) := fun c =>
    ⟨(((ψ v)⁻¹ * c) • v) ⊗ₜ ψ, by
      rw [contractRight_apply, map_smul, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hψ,
        one_mul]⟩
  have H : Module.finrank k (TensorProduct k ℓ (Module.Dual k ℓ)) = Module.finrank k k := by
    rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq, hℓ, Module.finrank_self]
  have key := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := k)
    (V := TensorProduct k ℓ (Module.Dual k ℓ)) (V₂ := k) H (f := contractRight k ℓ)
  exact ⟨key.2 hsurj, hsurj⟩

omit [FiniteDimensional k (Λ₁ ⧸ L.comap Λ₁.subtype)] in
/-- `Λ₁ = L` enters positively and `Λ₂` negatively: for `Λ₁ = L` the Tate line is
`det(Λ₂/L)^{-1}`, via `φ ↦ 1 ⊗ φ` with `1 = ⋀⁰` the wedge of the empty basis of `L/L = 0`. -/
theorem bijective_relativeDeterminant_self_left [FiniteDimensional k (L ⧸ L.comap L.subtype)] :
    Function.Bijective (TensorProduct.mk k _ (Module.Dual k
        (⋀[k]^(Module.finrank k (Λ₂ ⧸ L.comap Λ₂.subtype)) (Λ₂ ⧸ L.comap Λ₂.subtype)))
      (exteriorPower.ιMulti k _ (Module.finBasis k (L ⧸ L.comap L.subtype))) :
      Module.Dual k (⋀[k]^(Module.finrank k (Λ₂ ⧸ L.comap Λ₂.subtype)) (Λ₂ ⧸ L.comap Λ₂.subtype))
        →ₗ[k] L.relativeDeterminant L Λ₂ le_rfl h₂) := by
  have h0 : Module.finrank k (L ⧸ L.comap L.subtype) = 0 := by
    have : Subsingleton (L ⧸ L.comap L.subtype) := by
      rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_self]
    exact Module.finrank_zero_of_subsingleton
  exact bijective_mk (finrank_top _) (ιMulti_ne_zero_of_eq_zero _ h0)

variable {C₀ C₁ : Type*} [AddCommGroup C₀] [Module k C₀] [AddCommGroup C₁] [Module k C₁]
  [FiniteDimensional k C₀] [FiniteDimensional k C₁] (d : C₀ →ₗ[k] C₁)

/-- The fibre `det RΓ` of `ω_{Bun_G}` is a line. -/
theorem finrank_detCohomology : Module.finrank k d.detCohomology = 1 :=
  finrank_detRatio _ _

omit [FiniteDimensional k C₁] in
/-- `H⁰` enters positively and `H¹` negatively: for `d = 0 : C₀ → 0` (so `H⁰ = C₀`, `H¹ = 0`),
`det RΓ = det C₀` via `w ↦ w|_{ker d} ⊗ ε`, with `ε : ⋀⁰ 0 → k` the canonical functional. -/
theorem bijective_detCohomology_zero [Subsingleton C₁] :
    Function.Bijective
      ((TensorProduct.mk k _ _).flip (degreeZeroForm k (C₁ ⧸ LinearMap.range (0 : C₀ →ₗ[k] C₁))
          (Module.finrank k (C₁ ⧸ LinearMap.range (0 : C₀ →ₗ[k] C₁)))) ∘ₗ
        exteriorPower.map _ (LinearEquiv.ofTop _ LinearMap.ker_zero).symm.toLinearMap :
        ⋀[k]^(Module.finrank k (LinearMap.ker (0 : C₀ →ₗ[k] C₁))) C₀ →ₗ[k]
          (0 : C₀ →ₗ[k] C₁).detCohomology) := by
  have h0 : Module.finrank k (C₁ ⧸ LinearMap.range (0 : C₀ →ₗ[k] C₁)) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [LinearMap.coe_comp]
  exact (bijective_mk_flip (by rw [Subspace.dual_finrank_eq, finrank_top])
    (degreeZeroForm_ne_zero h0)).comp (bijective_map_linearEquiv _ _)

end Det

section Spin

variable {k K : Type*} [Field k] [PerfectField k] [Field K] [Algebra k K]

/-- Changing the rational section `s ↦ g s` multiplies `ω = s²` by `g²`: still a spin structure. -/
theorem spinStructure_exists_sq_smul (s : FunctionField.SpinStructure k K) {g : K} (hg : g ≠ 0) :
    ∃ s' : FunctionField.SpinStructure k K, s'.form = g ^ 2 • s.form :=
  ⟨{ form := g ^ 2 • s.form
     form_ne_zero := smul_ne_zero (pow_ne_zero 2 hg) s.form_ne_zero
     even_order := fun O hk hO => by
       obtain ⟨π, hπ, v, f, hf, h⟩ := s.even_order O hk hO
       refine ⟨π, hπ, v, g * f, mul_ne_zero hg hf, ?_⟩
       rw [h, smul_smul]
       congr 1
       ring }, rfl⟩

/-- The field `k` over itself has no differentials, hence no spin structure. -/
theorem isEmpty_spinStructure_self : IsEmpty (FunctionField.SpinStructure k k) := by
  have := KaehlerDifferential.subsingleton_of_surjective k k
    (show Function.Surjective (algebraMap k k) from fun x => ⟨x, rfl⟩)
  exact ⟨fun s => s.form_ne_zero (Subsingleton.elim _ _)⟩

end Spin

section Canonical

variable {Y : Scheme.{u}} {k : CommRingCat.{u}} (f : Y ⟶ Spec k)

/-- `Ω^{⊗0} = 𝒪_Y`. -/
theorem canonicalPower_zero : Scheme.canonicalPower f 0 = SheafOfModules.unit Y.ringCatSheaf := rfl

/-- `Ω^{⊗(j+1)} = Ω^{⊗j} ⊗ Ω`. -/
theorem canonicalPower_succ (j : ℕ) :
    Scheme.canonicalPower f (j + 1) =
      Scheme.Modules.tensorObj (Scheme.canonicalPower f j) (Scheme.relativeDifferentials f) :=
  Function.iterate_succ_apply' _ _ _

/-- For `k = 1` and `M₁ = 𝒪`, the identity `Ω^0 = 𝒪 → 𝒪` is an (invertible) point of `E_1`. -/
theorem exists_isIso_canonicalSectionsFiber_zero :
    ∃ s : Scheme.canonicalSectionsFiber f 0 (SheafOfModules.unit Y.ringCatSheaf), IsIso s :=
  ⟨𝟙 (SheafOfModules.unit Y.ringCatSheaf), IsIso.id _⟩

/-- Over the zero sheaf the fibre of `E_k` is a single point. -/
theorem subsingleton_canonicalSectionsFiber_of_isZero (j : ℕ) {M : Y.Modules} (hM : IsZero M) :
    Subsingleton (Scheme.canonicalSectionsFiber f j M) :=
  ⟨fun a b => hM.eq_of_tgt a b⟩

/-- In a point of `E_k^∨`, `Ω^k → M_{k+1}` is a monomorphism. -/
theorem canonicalExtension_mono_i {j : ℕ} {M : Y.Modules} (e : Scheme.CanonicalExtension f j M) :
    Mono e.i :=
  e.shortExact.mono_f

/-- In a point of `E_k^∨`, `M_{k+1} → M_k` is an epimorphism. -/
theorem canonicalExtension_epi_π {j : ℕ} {M : Y.Modules} (e : Scheme.CanonicalExtension f j M) :
    Epi e.π :=
  e.shortExact.epi_g

/-- The zero vector of `Ext¹(M_k, Ω^k)`: the split extension `Ω^k → Ω^k ⊞ M_k → M_k` is a point
of `E_k^∨` over every `M_k`. -/
theorem nonempty_canonicalExtension (j : ℕ) (M : Y.Modules) :
    Nonempty (Scheme.CanonicalExtension f j M) :=
  ⟨{ mid := Scheme.canonicalPower f (j + 1) ⊞ M
     i := biprod.inl
     π := biprod.snd
     w := biprod.inl_snd
     shortExact := (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact }⟩

/-- Degenerate `M_k = 0`: in every point of `E_k^∨` over `0`, `Ω^k → M_{k+1}` is an isomorphism. -/
theorem isIso_i_of_isZero {j : ℕ} {M : Y.Modules} (hM : IsZero M)
    (e : Scheme.CanonicalExtension f j M) : IsIso e.i :=
  e.shortExact.isIso_f_iff.2 hM

/-- The fibre of `E_1` over `M_1` (`j = 0`, `Hom(𝒪, M)`) is `H⁰(M)`, via `unitHomEquiv`. -/
theorem bijective_canonicalSectionsFiber_zero (M : Y.Modules) :
    Function.Bijective (fun s : Scheme.canonicalSectionsFiber f 0 M => M.unitHomEquiv s) :=
  M.unitHomEquiv.bijective

end Canonical

section Mod

/-- `s(t · id_{R²}) = (t²)`: the divisor counts multiplicity (here `2x`). -/
theorem detDivisor_smul_id {R : Type*} [CommRing R] [Nontrivial R] (t : R) :
    LinearMap.detDivisor (t • LinearMap.id : (Fin 2 → R) →ₗ[R] (Fin 2 → R)) =
      Ideal.span {t ^ 2} := by
  rw [LinearMap.detDivisor, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one]

/-- An isomorphism `M ≅ M'` has empty divisor. -/
theorem detDivisor_id {R : Type*} [CommRing R] (n : ℕ) :
    LinearMap.detDivisor (LinearMap.id : (Fin n → R) →ₗ[R] (Fin n → R)) = ⊤ := by
  rw [LinearMap.detDivisor, LinearMap.det_id, Ideal.span_singleton_one]

/-- `diag(1, 2)` over `ℤ`. -/
def diag12 : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) := Matrix.toLin' !![1, 0; 0, 2]

lemma det_diag12 : LinearMap.det diag12 = 2 := by
  rw [diag12, LinearMap.det_toLin', Matrix.det_fin_two_of]; norm_num

/-- `diag(1, t)` at `x = V(2)`: in `Mod_{2,++}` (`det M₀ ⊂ (det M)(x)`) but not in `Mod_{2,+-}`. -/
theorem exists_boundedDetEmbedding_not_isSharp :
    ∃ e : BoundedDetEmbedding ℤ 2, e.t = 2 ∧ ¬ e.IsSharp :=
  ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero, diag12,
    by rw [det_diag12]; exact mem_nonZeroDivisors_of_ne_zero two_ne_zero,
    by rw [det_diag12]; exact ⟨1, by norm_num⟩⟩, rfl, by
    show ¬ (2 : ℤ) ^ 2 ∣ LinearMap.det diag12
    rw [det_diag12]; decide⟩

/-- `M₀ = M(x)` (`t · β = id`, rank 2): `det M₀ = (det M)(2x)` is not bounded by `(det M)(x)`. -/
theorem not_exists_boundedDetEmbedding_id :
    ¬ ∃ e : BoundedDetEmbedding ℤ 2, e.t = 2 ∧ e.emb = LinearMap.id := by
  rintro ⟨e, ht, he⟩
  have h := e.det_dvd
  rw [ht, he, LinearMap.det_id] at h
  exact absurd h (by decide)

/-- `M₀ = M` (`t · β = t · id`) lies in the closed substack `Mod_{2,+-}`. -/
theorem exists_isSharp_smul_id :
    ∃ e : BoundedDetEmbedding ℤ 2, e.emb = (2 : ℤ) • LinearMap.id ∧ e.IsSharp := by
  have hd : LinearMap.det ((2 : ℤ) • LinearMap.id : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ)) = 4 := by
    rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]; norm_num
  exact ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero, (2 : ℤ) • LinearMap.id,
    by rw [hd]; exact mem_nonZeroDivisors_of_ne_zero (by norm_num),
    by rw [hd]; exact ⟨2, by norm_num⟩⟩, rfl, by
    show (2 : ℤ) ^ 2 ∣ LinearMap.det ((2 : ℤ) • LinearMap.id : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ))
    rw [hd]; exact ⟨1, by norm_num⟩⟩

end Mod

end LevelStructureSanity

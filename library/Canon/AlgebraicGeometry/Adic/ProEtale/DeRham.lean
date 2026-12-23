import Canon.AlgebraicGeometry.Perfectoid.PeriodSheaf
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.RingTheory.Flat.Basic

universe u

open TensorProduct

noncomputable section

namespace Module

section Connection

variable {B ΩB : Type*} [CommRing B] [AddCommGroup ΩB] [Module B ΩB]

/-- Left exterior multiplication `x ↦ ω ∧ x`, `Ω_B ⊗_B M → ⋀Ω_B ⊗_B M`, `η ⊗ m ↦ (ω ∧ η) ⊗ m`.
See more: scholze-padic-hodge-rigid, Definition 7.4.
Catalogue: nt-def-filtered-module-with-integrable-connection. -/
def wedgeLeft (M : Type*) [AddCommGroup M] [Module B M] (ω : ΩB) :
    ΩB ⊗[B] M →ₗ[B] ExteriorAlgebra B ΩB ⊗[B] M :=
  (LinearMap.mulLeft B (ExteriorAlgebra.ι B ω) ∘ₗ ExteriorAlgebra.ι B).rTensor M

/-- An integrable connection on a `B`-module `M` over `D : B → Ω_B`: an additive
`∇ : M → Ω_B ⊗_B M` with `∇(b m) = b ∇m + D b ⊗ m`, and `∇₁ ∘ ∇ = 0` for an extension
`∇₁ : Ω_B ⊗ M → ⋀Ω_B ⊗ M` obeying the Leibniz rules of `ω ⊗ m ↦ dω ⊗ m - ω ∧ ∇m`.
See more: scholze-padic-hodge-rigid, Definition 7.4.
Catalogue: nt-def-filtered-module-with-integrable-connection. -/
structure IntegrableConnection (D : B → ΩB) (M : Type*) [AddCommGroup M] [Module B M] where
  /-- The connection `∇ : M → Ω_B ⊗_B M`. -/
  toFun : M →+ ΩB ⊗[B] M
  /-- The Leibniz rule `∇(b m) = b ∇m + D b ⊗ m`. -/
  leibniz (b : B) (m : M) : toFun (b • m) = b • toFun m + D b ⊗ₜ m
  /-- Integrability: the next differential `∇₁` of the de Rham complex kills `∇ M`. -/
  integrable : ∃ nabla₁ : ΩB ⊗[B] M →+ ExteriorAlgebra B ΩB ⊗[B] M,
    (∀ (b : B) (x : ΩB ⊗[B] M), nabla₁ (b • x) = b • nabla₁ x + wedgeLeft M (D b) x) ∧
    (∀ (b : B) (m : M), nabla₁ (D b ⊗ₜ m) = -wedgeLeft M (D b) (toFun m)) ∧
    ∀ m, nabla₁ (toFun m) = 0

end Connection

variable {k A Ω : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup Ω] [Module A Ω]
  [Module k Ω] [IsScalarTower k A Ω]

/-- A filtered `O_X`-module with integrable connection, on sections over an affinoid `U`: a finite
projective `A`-module `E`, a decreasing filtration `Fil^i E` (`i ∈ ℤ`), separated and exhaustive,
by direct summands, and an integrable connection `∇` over `d` with Griffiths transversality
`∇ Fil^i ⊆ Ω ⊗ Fil^{i-1}`. The trivial object is `E = A`, `∇ = d` (not `∇ = 0`).
See more: scholze-padic-hodge-rigid, Definition 7.4.
Catalogue: nt-def-filtered-module-with-integrable-connection. -/
structure FilteredConnection (d : Derivation k A Ω) (E : Type*) [AddCommGroup E] [Module A E]
    extends IntegrableConnection (⇑d) E where
  /-- `E` is finitely generated. -/
  finite : Module.Finite A E
  /-- `E` is projective: with `finite`, locally free of finite rank. -/
  projective : Module.Projective A E
  /-- The filtration `Fil^i E`. -/
  fil : ℤ → Submodule A E
  /-- The filtration is decreasing. -/
  fil_antitone : Antitone fil
  /-- The filtration is separated. -/
  fil_separated : ⨅ i, fil i = ⊥
  /-- The filtration is exhaustive. -/
  fil_exhaustive : ⨆ i, fil i = ⊤
  /-- Each `Fil^i E` is a direct summand. -/
  fil_complemented (i : ℤ) : IsComplemented (fil i)
  /-- Griffiths transversality `∇ Fil^i ⊆ Ω ⊗ Fil^{i-1}`. -/
  griffiths (i : ℤ) {e : E} : e ∈ fil i →
    toFun e ∈ LinearMap.range ((fil (i - 1)).subtype.lTensor Ω)

section Associated

variable {B ΩB B' Ω' : Type*} [CommRing B] [AddCommGroup ΩB] [Module B ΩB] [CommRing B']
  [Algebra A B'] [Algebra B B'] [AddCommGroup Ω'] [Module B' Ω'] [Module A Ω']
  [IsScalarTower A B' Ω'] [Module B Ω'] [IsScalarTower B B' Ω']

/-- The extension of coefficients `Ω_R ⊗_R M → Ω' ⊗_{B'} N`, `ω ⊗ m ↦ j ω ⊗ ψ m`, along an
`R`-linear `j` and an additive `ψ` with `ψ(r m) = r ψ(m)`.
See more: scholze-padic-hodge-rigid, Definition 7.5.
Catalogue: nt-def-associated-ob-dr-module-and-filtered-module-with-connection. -/
def IntegrableConnection.tensorCoeff {R ΩR M N : Type*} [CommRing R] [Algebra R B']
    [AddCommGroup ΩR] [Module R ΩR] [Module R Ω'] [IsScalarTower R B' Ω'] [AddCommGroup M]
    [Module R M]
    [AddCommGroup N] [Module B' N] (j : ΩR →ₗ[R] Ω') (ψ : M →+ N)
    (hψ : ∀ (r : R) (m : M), ψ (r • m) = algebraMap R B' r • ψ m) : ΩR ⊗[R] M →+ Ω' ⊗[B'] N :=
  liftAddHom (AddMonoidHom.mk' (fun ω => AddMonoidHom.mk' (fun m => j ω ⊗ₜ ψ m) fun m m' => by
      rw [map_add, tmul_add]) fun ω ω' => AddMonoidHom.ext fun m => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_tmul])
    fun r ω m => by
      change j (r • ω) ⊗ₜ ψ m = j ω ⊗ₜ ψ (r • m)
      rw [map_smul, hψ, ← algebraMap_smul B' r (j ω), smul_tmul]

/-- `M` (a module with integrable connection over `D : B → Ω_B`, `B = OB_dR⁺(U)`) and `E` are
associated: some `B'`-linear `φ : B' ⊗_B M ≅ B' ⊗_A E` (`B' = OB_dR(U)`) maps
`Fil^i = ⟨Fil^i B' ⊗ M⟩` onto `Fil^i = ⟨Fil^{i-l} B' ⊗ Fil^l E⟩`, and one connection on
`B' ⊗_A E` over `D'` extends both `∇_E` (on `1 ⊗ e`) and `∇_M` transported by `φ` (on `φ(1 ⊗ m)`).
See more: scholze-padic-hodge-rigid, Definition 7.5.
Catalogue: nt-def-associated-ob-dr-module-and-filtered-module-with-connection. -/
def FilteredConnection.IsAssociated {D : B → ΩB} {d : Derivation k A Ω}
    (fil' : ℤ → AddSubgroup B') (D' : B' → Ω') (jA : Ω →ₗ[A] Ω') (jB : ΩB →ₗ[B] Ω')
    {M E : Type*} [AddCommGroup M] [Module B M] [AddCommGroup E] [Module A E]
    (nablaM : IntegrableConnection D M)
    (F : FilteredConnection d E) : Prop :=
  ∃ φ : B' ⊗[B] M ≃ₗ[B'] B' ⊗[A] E,
    (∀ i, (AddSubgroup.closure {x | ∃ b ∈ fil' i, ∃ m : M, x = b ⊗ₜ[B] m}).map
        φ.toLinearMap.toAddMonoidHom = AddSubgroup.closure
          {x | ∃ (l : ℤ) (b : B') (e : E), b ∈ fil' (i - l) ∧ e ∈ F.fil l ∧ x = b ⊗ₜ[A] e}) ∧
    ∃ nablaN : B' ⊗[A] E →+ Ω' ⊗[B'] (B' ⊗[A] E),
      (∀ (b : B') (n : B' ⊗[A] E), nablaN (b • n) = b • nablaN n + D' b ⊗ₜ n) ∧
      (∀ e, nablaN (1 ⊗ₜ e) =
        IntegrableConnection.tensorCoeff jA (TensorProduct.mk A B' E 1).toAddMonoidHom
        (fun a e => by
          change (1 : B') ⊗ₜ (a • e) = algebraMap A B' a • ((1 : B') ⊗ₜ e)
          rw [smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one, smul_tmul])
        (F.toFun e)) ∧
      ∀ m, nablaN (φ (1 ⊗ₜ m)) = IntegrableConnection.tensorCoeff jB
        (φ.toLinearMap.toAddMonoidHom.comp (TensorProduct.mk B B' M 1).toAddMonoidHom)
        (fun b m => by
          change φ ((1 : B') ⊗ₜ (b • m)) = algebraMap B B' b • φ ((1 : B') ⊗ₜ m)
          rw [← map_smul, smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
            smul_tmul])
        (nablaM.toFun m)

end Associated

namespace FilteredConnection

variable {d : Derivation k A Ω} {E : Type*} [AddCommGroup E] [Module A E]
  (F : FilteredConnection d E)

/-- The graded piece `gr^k E = Fil^k E / Fil^{k+1} E`.
See more: scholze-padic-hodge-rigid, Remark 1.7.
Catalogue: nt-def-hodge-cohomology. -/
abbrev gr (k : ℤ) : Type _ := F.fil k ⧸ (F.fil (k + 1)).comap (F.fil k).subtype

variable [Module.Flat A Ω]

/-- The Higgs field `θ = gr ∇ : gr^m E → Ω ⊗ gr^n E` (`n + 1 = m`), `A`-linear by Griffiths
transversality; `Ω ⊗ Fil^n E ⊆ Ω ⊗ E` since `Ω` is flat.
See more: scholze-padic-hodge-rigid, Remark 1.7.
Catalogue: nt-def-hodge-cohomology. -/
def higgs (m n : ℤ) (h : n + 1 = m) : F.gr m →ₗ[A] Ω ⊗[A] F.gr n :=
  let f := (F.fil n).subtype.lTensor Ω
  let e := LinearEquiv.ofInjective f
    (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _))
  have hG (x : F.fil m) : F.toFun x ∈ LinearMap.range f := by
    have := F.griffiths m x.2; rwa [show m - 1 = n by omega] at this
  have hl : F.fil m ≤ F.fil n := F.fil_antitone (by omega)
  have hq (y : F.fil n) (hy : (y : E) ∈ F.fil (n + 1)) :
      ((F.fil (n + 1)).comap (F.fil n).subtype).mkQ y = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hy
  have hsymm (x : F.fil m) (z : Ω ⊗[A] F.fil n) (hz : F.toFun x = f z) :
      e.symm ⟨F.toFun x, hG x⟩ = z := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (by rw [LinearEquiv.ofInjective_apply]; exact hz)
  Submodule.liftQ _
    { toFun := fun x => ((F.fil (n + 1)).comap (F.fil n).subtype).mkQ.lTensor Ω
        (e.symm ⟨F.toFun x, hG x⟩)
      map_add' := fun x y => by
        have hx := LinearMap.mem_range.mp (hG x); have hy := LinearMap.mem_range.mp (hG y)
        obtain ⟨z, hz⟩ := hx; obtain ⟨z', hz'⟩ := hy
        rw [hsymm (x + y) (z + z') (by rw [map_add, hz, hz']; exact map_add F.toFun (x : E) y),
          hsymm x z hz.symm, hsymm y z' hz'.symm, map_add]
      map_smul' := fun a x => by
        have hx := LinearMap.mem_range.mp (hG x); obtain ⟨z, hz⟩ := hx
        rw [hsymm (a • x) (a • z + d a ⊗ₜ ⟨x, hl x.2⟩) (by
            rw [map_add, map_smul, hz, Submodule.coe_smul, F.leibniz]; rfl),
          hsymm x z hz.symm, map_add, map_smul, LinearMap.lTensor_tmul, hq ⟨x, hl x.2⟩ (h ▸ x.2),
          tmul_zero, add_zero, RingHom.id_apply] }
    fun x hx => by
      have hgr := F.griffiths (m + 1) hx; rw [show m + 1 - 1 = m by omega] at hgr
      obtain ⟨z, hz⟩ := hgr
      rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
        hsymm x ((Submodule.inclusion hl).lTensor Ω z) (by
          change _ = (F.fil n).subtype.lTensor Ω _
          rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, Submodule.subtype_comp_inclusion]
          exact hz.symm)]
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul ω y => rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hq _ (h ▸ y.2), tmul_zero]
      | add y y' hy hy' => rw [map_add, map_add, hy, hy', add_zero]

variable (Ω) in
/-- Exterior multiplication `ω ⊗ η ↦ ω ∧ η`, `⋀^p Ω ⊗ Ω → ⋀^{p+1} Ω`.
See more: scholze-padic-hodge-rigid, Remark 1.7.
Catalogue: nt-def-hodge-cohomology. -/
def wedge (p : ℕ) : ⋀[A]^p Ω ⊗[A] Ω →ₗ[A] ⋀[A]^(p + 1) Ω :=
  lift <| LinearMap.mk₂ A (fun ω x => ⟨ω * ExteriorAlgebra.ι A x, by
      change _ ∈ LinearMap.range (ExteriorAlgebra.ι A : Ω →ₗ[A] _) ^ (p + 1)
      rw [pow_succ]; exact Submodule.mul_mem_mul ω.2 (LinearMap.mem_range_self _ x)⟩)
    (fun ω ω' x => Subtype.ext (add_mul _ _ _)) (fun a ω x => Subtype.ext (smul_mul_assoc _ _ _))
    (fun ω x x' => Subtype.ext (by simp only [map_add, mul_add, Submodule.coe_add]))
    (fun a ω x => Subtype.ext (by simp only [map_smul, mul_smul_comm, Submodule.coe_smul]))

/-- `⋀^p Ω` is an abelian group: `Submodule.addCommGroup`, which instance search misses through
the ring structure of the exterior algebra. -/
local instance instAddCommGroupExteriorPower (p : ℕ) : AddCommGroup (⋀[A]^p Ω) :=
  (⋀[A]^p Ω).addCommGroup

/-- The degree-`p` term `⋀^p Ω ⊗ gr^{j-p} E` of `gr^j DR(E)`, `Fil^j(Ω^p ⊗ E) = Ω^p ⊗ Fil^{j-p}E`.
See more: scholze-padic-hodge-rigid, Remark 1.7.
Catalogue: nt-def-hodge-cohomology. -/
abbrev dRTerm (j : ℤ) (p : ℕ) : Type _ := ⋀[A]^p Ω ⊗[A] F.gr (j - p)

/-- The differential of `gr^j DR(E)`: `ω ⊗ e ↦ (-1)^p ω ∧ θ(e)`.
See more: scholze-padic-hodge-rigid, Remark 1.7.
Catalogue: nt-def-hodge-cohomology. -/
def hodgeDifferential (j : ℤ) (p : ℕ) : F.dRTerm j p →ₗ[A] F.dRTerm j (p + 1) :=
  ((-1 : A) ^ p) • ((wedge Ω p).rTensor _ ∘ₗ (TensorProduct.assoc A _ _ _).symm.toLinearMap ∘ₗ
    (F.higgs (j - p) (j - ↑(p + 1)) (by omega)).lTensor _)

/-- The boundaries of `gr^j DR(E)` in degree `p`: `0` for `p = 0`, else the image of `d^{p-1}`.
See more: scholze-padic-hodge-rigid, Remark 1.7.
Catalogue: nt-def-hodge-cohomology. -/
def hodgeBoundaries (j : ℤ) : (p : ℕ) → Submodule A (F.dRTerm j p)
  | 0 => ⊥
  | p + 1 => LinearMap.range (F.hodgeDifferential j p)

/-- Hodge cohomology `H^{i-j,j}_Hodge(X, E) = H^i(X, gr^j DR(E))` for `X = U` affinoid: the image
of the cocycles `Z^i = ker d^i` of `gr^j DR(E)` in `C^i / B^i`, i.e. `Z^i / (Z^i ∩ B^i)`. For
`E = O_X` it is `⋀^j Ω` if `i = j`, `0` otherwise.
See more: scholze-padic-hodge-rigid, Remark 1.7.
Catalogue: nt-def-hodge-cohomology. -/
abbrev hodgeCohomology (i : ℕ) (j : ℤ) : Submodule A (F.dRTerm j i ⧸ F.hodgeBoundaries j i) :=
  LinearMap.range ((F.hodgeBoundaries j i).mkQ ∘ₗ (LinearMap.ker (F.hodgeDifferential j i)).subtype)

end FilteredConnection

end Module

namespace PeriodSheaf

open ComplementaryLemmas

variable (p : ℕ) {W A Ainf O Ω : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  [AddCommGroup Ω] [Module A Ω] [Module W Ω] [IsScalarTower W A Ω]

/-- An `OB_dR⁺`-module with integrable connection on an affinoid perfectoid `U`: a free
`OB_dR⁺(U)`-module `M` of finite rank (rank `0` allowed) with an integrable connection
`∇_M : M → (OB_dR⁺ ⊗ Ω¹) ⊗ M = M ⊗_{O_X} Ω¹` satisfying the Leibniz rule for `∇ = connection`.
See more: scholze-padic-hodge-rigid, Definition 7.1(ii).
Catalogue: nt-def-ob-dr-module-with-integrable-connection. -/
structure OBdRPlusModule (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) (d : Derivation W A Ω) (M : Type*)
    [AddCommGroup M] [Module (OBdRPlus p ι θ) M] extends
    Module.IntegrableConnection (⇑(connection p ι θ d)) M where
  /-- `M` is finitely generated. -/
  finite : Module.Finite (OBdRPlus p ι θ) M
  /-- `M` is free. -/
  free : Module.Free (OBdRPlus p ι θ) M

/-- The coefficient module of `OB_dR(U)`: `Ω' = OB_dR ⊗ (OB_dR⁺ ⊗ Ω¹)`, the target of
`connectionOBdR`.
See more: scholze-padic-hodge-rigid, Definition 7.5.
Catalogue: nt-def-associated-ob-dr-module-and-filtered-module-with-connection. -/
abbrev OBdROmega (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) (ξ : Ainf) (Ω : Type u) [AddCommGroup Ω]
    [Module A Ω] : Type u :=
  OBdR p ι θ ξ ⊗[OBdRPlus p ι θ] OBdRPlusOmega p ι θ Ω

/-- The coefficient map `j_A : Ω¹(U_i) → Ω'`, `ω ↦ 1 ⊗ (1 ⊗ ω)`.
See more: scholze-padic-hodge-rigid, Definition 7.5.
Catalogue: nt-def-associated-ob-dr-module-and-filtered-module-with-connection. -/
def omegaToOBdR (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) (ξ : Ainf) :
    Localization.Away (p : A) ⊗[A] Ω →ₗ[Localization.Away (p : A)] OBdROmega p ι θ ξ Ω :=
  (TensorProduct.mk (OBdRPlus p ι θ) (OBdR p ι θ ξ) (OBdRPlusOmega p ι θ Ω) 1).restrictScalars
    (Localization.Away (p : A)) ∘ₗ omegaToOBdRPlus p ι θ Ω

/-- Scholze's association of an `OB_dR⁺`-module with integrable connection `M` and a filtered
`O_X`-module with integrable connection `E`: `FilteredConnection.IsAssociated` with
`B' = OB_dR(U)`, its filtration `OBdR.fil`, its connection `connectionOBdR`, `Ω' = OBdROmega`,
`j_A = omegaToOBdR` and `j_B(ω) = 1 ⊗ ω`.
See more: scholze-padic-hodge-rigid, Definition 7.5.
Catalogue: nt-def-associated-ob-dr-module-and-filtered-module-with-connection. -/
def IsAssociated (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) (ξ : Ainf) (d : Derivation W A Ω)
    {M E : Type*} [AddCommGroup M] [Module (OBdRPlus p ι θ) M] [AddCommGroup E]
    [Module (Localization.Away (p : A)) E] (nablaM : OBdRPlusModule p ι θ d M)
    (F : Module.FilteredConnection (derivationInvertP p d) E) : Prop :=
  Module.FilteredConnection.IsAssociated (B' := OBdR p ι θ ξ)
    (fun i => (OBdR.fil p ι θ ξ i).toAddSubgroup) (connectionOBdR p ι θ d ξ)
    (omegaToOBdR p ι θ ξ)
    (TensorProduct.mk (OBdRPlus p ι θ) (OBdR p ι θ ξ) (OBdRPlusOmega p ι θ Ω) 1)
    nablaM.toIntegrableConnection F

end PeriodSheaf

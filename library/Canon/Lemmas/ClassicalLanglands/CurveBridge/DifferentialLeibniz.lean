import Canon.Lemmas.ClassicalLanglands.CurveBridge.DifferentialTopClass
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega

/-!
# Connections in frames and their top hypercohomology

Let `D : E ⟶ M` be a map, linear over the constants, of modules on a smooth projective connected
curve such that locally, for a frame `eᵢ` of `E`, a frame `εᵢ` of `M` and a basis `η` of the
differentials, `D (a eᵢ) = a D eᵢ + c εᵢ` whenever `da = c η`.  At the generic point `M` becomes
the forms with values in `E` and `D` a connection, and the dual of the second hypercohomology of
`D` consists of the horizontal regular functionals.

## Main definitions

* `CurveBridge.HasLeibnizFrames`: the local Leibniz rule.

## Main results

* `CurveBridge.exists_formEquiv`: `M` at the generic point.
* `CurveBridge.exists_connection_dual_hypercohomology_equiv`: the duality.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet Module
open scoped TensorProduct

noncomputable section

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V W W' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup W'] [Module k W']
  {L : Place k K → Submodule k V} {M : Place k K → Submodule k W} {M' : Place k K → Submodule k W'}

/-- An isomorphism of families identifies the cokernels of compatible maps on first cohomology. -/
theorem nonempty_cokernel_mapH1_equiv (Ψ : W ≃ₗ[k] W') (hΨ : ∀ P w, Ψ w ∈ M' P ↔ w ∈ M P)
    {c : V →ₗ[k] W} {d : V →ₗ[k] W'} (hc : ∀ P, ∀ v ∈ L P, c v ∈ M P)
    (hd : ∀ P, ∀ v ∈ L P, d v ∈ M' P) (h : ∀ v, Ψ (c v) = d v) :
    Nonempty ((H1 M ⧸ LinearMap.range (mapH1 hc)) ≃ₗ[k]
      H1 M' ⧸ LinearMap.range (mapH1 hd)) := by
  have h₁ : ∀ P, ∀ w ∈ M P, Ψ.toLinearMap w ∈ M' P := fun P w hw => (hΨ P w).2 hw
  have h₂ : ∀ P, ∀ w ∈ M' P, Ψ.symm.toLinearMap w ∈ M P := fun P w hw =>
    (hΨ P _).1 ((Ψ.apply_symm_apply w).symm ▸ hw)
  have e₁ : mapH1 h₁ ∘ₗ mapH1 h₂ = LinearMap.id := Submodule.linearMap_qext _ <| LinearMap.ext
    fun a => congrArg Submodule.Quotient.mk (Subtype.ext (funext fun P => Ψ.apply_symm_apply _))
  have e₂ : mapH1 h₂ ∘ₗ mapH1 h₁ = LinearMap.id := Submodule.linearMap_qext _ <| LinearMap.ext
    fun a => congrArg Submodule.Quotient.mk (Subtype.ext (funext fun P => Ψ.symm_apply_apply _))
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofLinearMap _ _ e₁ e₂) ?_⟩
  refine (LinearMap.range_comp _ _).symm.trans (congrArg LinearMap.range ?_)
  exact Submodule.linearMap_qext _ <| LinearMap.ext fun a =>
    congrArg Submodule.Quotient.mk (Subtype.ext (funext fun P => h _))

end CurveField

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (toConstantScalars)

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {E M : X.Modules}
  (D : (toConstantScalars f).obj E ⟶ (toConstantScalars f).obj M)

/-- The Leibniz rule in frames: near every point there are an affine open with a basis element of
its differentials and frames of the two modules on it in which `D` satisfies it. -/
def HasLeibnizFrames : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : IsAffineOpen U)
    (b : letI := (constants f U).toAlgebra; Basis Unit Γ(X, U) Ω[Γ(X, U)⁄k])
    (n : ℕ) (e : Fin n → Γ(E, U)) (ε : Fin n → Γ(M, U)),
    x ∈ U ∧ IsFrame E e ∧ IsFrame M ε ∧
    ∀ (W : X.Opens) (hW : W ≤ U) (a c : Γ(X, W)), differential f a =
        c • ((differentials f).map (homOfLE hW).op (b ()) : (differentials f).obj (op W)) →
      ∀ i, (constantsPresheafMap D).app (op W) (a • E.presheaf.map (homOfLE hW).op (e i)) =
        a • (constantsPresheafMap D).app (op W) (E.presheaf.map (homOfLE hW).op (e i)) +
          c • M.presheaf.map (homOfLE hW).op (ε i)

variable {D}

/-- Modules in such frames have frames. -/
theorem HasLeibnizFrames.hasFrames_source (h : HasLeibnizFrames D) : HasFrames E := fun x => by
  obtain ⟨U, -, -, n, e, ε, hx, he, -, -⟩ := h x
  exact ⟨U, hx, n, e, he⟩

/-- Modules in such frames have frames. -/
theorem HasLeibnizFrames.hasFrames_target (h : HasLeibnizFrames D) : HasFrames M := fun x => by
  obtain ⟨U, -, -, n, e, ε, hx, -, hε, -⟩ := h x
  exact ⟨U, hx, n, ε, hε⟩

variable [AlgebraicGeometry.IsIntegral X]

/-- The value of a differential at a basis element. -/
theorem exists_formBasisAt {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (b : letI := (constants f U).toAlgebra; Basis Unit Γ(X, U) Ω[Γ(X, U)⁄k])
    {n : ℕ} {e : Fin n → Γ(E, U)} (he : IsFrame E e) :
    letI := functionFieldAlgebra f
    ∃ b' : Basis (Fin n) X.functionField (GenericFibre E ⊗[X.functionField] Ω[X.functionField⁄k]),
      (∀ i, b' i = toFibre E U (e i) ⊗ₜ genericDifferential f U (b ())) ∧
      genericDifferential f U (b ()) ≠ 0 := by
  let _ := functionFieldAlgebra f
  obtain ⟨B, hB⟩ := exists_basis_genericDifferential f hU b
  refine ⟨(he.fibreBasis.tensorProduct B).reindex (Equiv.prodPUnit _), fun i => ?_,
    hB () ▸ B.ne_zero ()⟩
  simp [← hB ()]

/-- A multiple of the value of a basis element is regular at a point exactly when the factor
is. -/
theorem smul_genericDifferential_mem_iff [IsAlgClosed k] [IsSmoothProjectiveCurve f]
    {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (b : letI := (constants f U).toAlgebra; Basis Unit Γ(X, U) Ω[Γ(X, U)⁄k])
    (x : closedPoints X) (hx : x.1 ∈ U) :
    letI := functionFieldAlgebra f
    haveI := isCurveField f
    ∀ g : X.functionField, g • genericDifferential f U (b ()) ∈
      CurveField.regularForms (toPlace f x) ↔ g ∈ (toPlace f x).ring := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f (Scheme.canonicalBundle f)
  have := isCurveField f
  have := fibreModule_isScalarTower f (Scheme.canonicalBundle f)
  intro g
  have hb := isFrame_toOmega f hU b
  rw [← omegaFibre_toFibre_toOmega f U (b ()), ← map_smul, ← mem_lattice_canonicalBundle_iff,
    lattice_eq_basisLattice f hb x hx, CurveField.mem_basisLattice,
    show toFibre (Scheme.canonicalBundle f) U (toOmega f (b ())) = hb.fibreBasis () from
      (hb.fibreBasis_apply ()).symm]
  simp [-IsFrame.fibreBasis_apply]

/-- The Leibniz rule at the generic point. -/
theorem constantsFibreMapAux_smul_frame {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (b : letI := (constants f U).toAlgebra; Basis Unit Γ(X, U) Ω[Γ(X, U)⁄k])
    {n : ℕ} (e : Fin n → Γ(E, U)) (ε : Fin n → Γ(M, U))
    (hD : ∀ (W : X.Opens) (hW : W ≤ U) (a c : Γ(X, W)), differential f a =
        c • ((differentials f).map (homOfLE hW).op (b ()) : (differentials f).obj (op W)) →
      ∀ i, (constantsPresheafMap D).app (op W) (a • E.presheaf.map (homOfLE hW).op (e i)) =
        a • (constantsPresheafMap D).app (op W) (E.presheaf.map (homOfLE hW).op (e i)) +
          c • M.presheaf.map (homOfLE hW).op (ε i))
    (g : X.functionField) :
    letI := functionFieldAlgebra f
    ∃ c : X.functionField,
      KaehlerDifferential.D k X.functionField g = c • genericDifferential f U (b ()) ∧
      ∀ i, constantsFibreMapAux D (g • toFibre E U (e i)) =
        g • constantsFibreMapAux D (toFibre E U (e i)) + c • toFibre M U (ε i) := by
  let _ := functionFieldAlgebra f
  obtain ⟨W₀, hW₀, a, rfl⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) g
  obtain ⟨W, hW, hxW, hbij⟩ := exists_nhds_bijective_combination f hU b
    (inf_le_right : W₀ ⊓ U ≤ U) (x := genericPoint X) ⟨hW₀, genericPoint_mem U⟩
  have : Nonempty W₀ := ⟨⟨_, hW₀⟩⟩
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  have hWU : W ≤ U := hW.trans inf_le_right
  let a' := X.presheaf.map (homOfLE (hW.trans inf_le_left)).op a
  obtain ⟨c, hc⟩ := hbij.2 (differential f a')
  replace hc : c () • ((differentials f).map (homOfLE hWU).op (b ()) :
      (differentials f).obj (op W)) = differential f a' := (Fintype.sum_unique _).symm.trans hc
  have ha : X.germToFunctionField W a' = X.presheaf.germ W₀ _ hW₀ a :=
    X.presheaf.germ_res_apply _ _ _ a
  refine ⟨X.germToFunctionField W (c ()), ?_, fun i => ?_⟩
  · rw [← ha, ← genericDifferential_differential f W a', ← hc]
    exact (genericDifferential_smul f W (c ()) _).trans
      (congrArg _ (genericDifferential_map f hWU _))
  · rw [← ha, ← toFibre_res hWU (e i), ← toFibre_smul, constantsFibreMapAux_toFibre,
      hD W hWU a' (c ()) hc.symm i, map_add, toFibre_smul, toFibre_smul, toFibre_res hWU (ε i),
      constantsFibreMapAux_toFibre]

/-- Where the rule holds in frames, `M` at the generic point is the forms with values in `E`. -/
theorem exists_formEquivAt {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U)
    (b : letI := (constants f U).toAlgebra; Basis Unit Γ(X, U) Ω[Γ(X, U)⁄k])
    {n : ℕ} {e : Fin n → Γ(E, U)} {ε : Fin n → Γ(M, U)} (he : IsFrame E e) (hε : IsFrame M ε)
    (hD : ∀ (W : X.Opens) (hW : W ≤ U) (a c : Γ(X, W)), differential f a =
        c • ((differentials f).map (homOfLE hW).op (b ()) : (differentials f).obj (op W)) →
      ∀ i, (constantsPresheafMap D).app (op W) (a • E.presheaf.map (homOfLE hW).op (e i)) =
        a • (constantsPresheafMap D).app (op W) (E.presheaf.map (homOfLE hW).op (e i)) +
          c • M.presheaf.map (homOfLE hW).op (ε i)) :
    letI := functionFieldAlgebra f
    ∃ Ψ : GenericFibre E ⊗[X.functionField] Ω[X.functionField⁄k] ≃ₗ[X.functionField]
        GenericFibre M,
      (∀ i, Ψ (toFibre E U (e i) ⊗ₜ genericDifferential f U (b ())) = toFibre M U (ε i)) ∧
      ∀ (g : X.functionField) (v : GenericFibre E), constantsFibreMapAux D (g • v) =
        g • constantsFibreMapAux D v + Ψ (v ⊗ₜ KaehlerDifferential.D k X.functionField g) := by
  let _ := functionFieldAlgebra f
  obtain ⟨b', hb', -⟩ := exists_formBasisAt hU b he
  let Ψ := b'.equiv hε.fibreBasis (Equiv.refl _)
  have hΨ : ∀ i, Ψ (toFibre E U (e i) ⊗ₜ genericDifferential f U (b ())) = toFibre M U (ε i) :=
    fun i => by rw [← hb', Basis.equiv_apply, Equiv.refl_apply, IsFrame.fibreBasis_apply]
  have key : ∀ (g : X.functionField) i, constantsFibreMapAux D (g • toFibre E U (e i)) =
      g • constantsFibreMapAux D (toFibre E U (e i)) +
        Ψ (toFibre E U (e i) ⊗ₜ KaehlerDifferential.D k X.functionField g) := fun g i => by
    obtain ⟨c, hc, hi⟩ := constantsFibreMapAux_smul_frame hU b e ε hD g
    rw [hi, hc, TensorProduct.tmul_smul, map_smul, hΨ]
  refine ⟨Ψ, hΨ, fun g v => ?_⟩
  have hv : v ∈ Submodule.span X.functionField (Set.range fun i => toFibre E U (e i)) := by
    rw [he.span_toFibre_eq_top]
    trivial
  induction hv using Submodule.span_induction generalizing g with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    exact key g i
  | zero => simp
  | add v w _ _ hv hw =>
    rw [smul_add, map_add, map_add, hv, hw, smul_add, TensorProduct.add_tmul, map_add]
    abel
  | smul c v _ hv =>
    rw [smul_smul, hv, hv, Derivation.leibniz, TensorProduct.tmul_add, map_add, smul_add,
      mul_smul, TensorProduct.tmul_smul, map_smul, add_assoc]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl ?_)
    rw [TensorProduct.smul_tmul]

/-- **At the generic point the target of a connection is the forms with values in the source.** -/
theorem exists_formEquiv [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve f]
    (h : HasLeibnizFrames D) :
    letI := functionFieldAlgebra f
    letI := fibreModule f E
    letI := fibreModule f M
    haveI := isCurveField f
    haveI := fibreModule_isScalarTower f E
    ∃ Ψ : GenericFibre E ⊗[X.functionField] Ω[X.functionField⁄k] ≃ₗ[X.functionField]
        GenericFibre M,
      (∀ (g : X.functionField) (v : GenericFibre E), constantsFibreMap D (g • v) =
        g • constantsFibreMap D v + Ψ (v ⊗ₜ KaehlerDifferential.D k X.functionField g)) ∧
      ∀ P w, Ψ w ∈ lattice f M P ↔ w ∈ CurveField.formLattice (lattice f E) P := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f E
  let _ := fibreModule f M
  have := isCurveField f
  have := fibreModule_isScalarTower f E
  have := fibreModule_isScalarTower f M
  obtain ⟨U₀, hU₀, b₀, n₀, e₀, ε₀, hx₀, he₀, hε₀, hD₀⟩ := h (genericPoint X)
  have : Nonempty U₀ := ⟨⟨_, hx₀⟩⟩
  obtain ⟨Ψ, -, hΨ⟩ := exists_formEquivAt hU₀ b₀ he₀ hε₀ hD₀
  refine ⟨Ψ, hΨ, fun P w => ?_⟩
  obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
  change Ψ w ∈ lattice f M (toPlace f x) ↔
    w ∈ CurveField.formLattice (lattice f E) (toPlace f x)
  obtain ⟨U, hU, b, n, e, ε, hx, he, hε, hD⟩ := h x.1
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  obtain ⟨Ψ', hval, hΨ'⟩ := exists_formEquivAt hU b he hε hD
  obtain ⟨b', hb', hη⟩ := exists_formBasisAt hU b he
  have heq : Ψ.toLinearMap = Ψ'.toLinearMap := TensorProduct.ext' fun v ω => by
    have hω : ω ∈ Submodule.span X.functionField
        (Set.range (KaehlerDifferential.D k X.functionField)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hω using Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨g, rfl⟩ := hω
      exact add_left_cancel ((hΨ g v).symm.trans (hΨ' g v))
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add ω ω' _ _ hω hω' => rw [TensorProduct.tmul_add, map_add, map_add, hω, hω']
    | smul c ω _ hω => rw [TensorProduct.tmul_smul, map_smul, map_smul, hω]
  have hb : b'.map Ψ = hε.fibreBasis := Basis.eq_of_apply_eq fun i => by
    rw [Basis.map_apply, hb', IsFrame.fibreBasis_apply, ← hval i]
    exact LinearMap.congr_fun heq _
  rw [lattice_eq_basisLattice f hε x hx, CurveField.formLattice_eq_basisLattice he.fibreBasis _
      (lattice_eq_basisLattice f he x hx) hη (smul_genericDifferential_mem_iff hU b x hx) b'
      (Equiv.refl _) (fun i => by rw [hb', Equiv.refl_apply, IsFrame.fibreBasis_apply]),
    CurveField.mem_basisLattice, CurveField.mem_basisLattice, ← hb]
  simp

/-- **The dual of the second hypercohomology of a connection: the horizontal regular
functionals.** -/
theorem exists_connection_dual_hypercohomology_equiv [IsAlgClosed k] [CharZero k]
    [IsSmoothProjectiveCurve f] [NoetherianSpace X] (h : HasLeibnizFrames D) :
    letI := functionFieldAlgebra f
    letI := fibreModule f E
    letI := fibreModule f M
    haveI := isCurveField f
    haveI := fibreModule_isScalarTower f E
    ∃ conn : GenericFibre E →ₗ[k] GenericFibre E ⊗[X.functionField] Ω[X.functionField⁄k],
      (∀ (g : X.functionField) (v : GenericFibre E),
        conn (g • v) = g • conn v + v ⊗ₜ KaehlerDifferential.D k X.functionField g) ∧
      (∃ Ψ : GenericFibre E ⊗[X.functionField] Ω[X.functionField⁄k] ≃ₗ[X.functionField]
          GenericFibre M, ∀ v, Ψ (conn v) = constantsFibreMap D v) ∧
      Nonempty (Dual k ((hypercohomology k X.toTopCat 2).obj
          (doublePlus (constantsResolutionMap (f := f) D)) : Type u) ≃ₗ[k]
        CurveField.horizontalRegular (lattice f E) conn) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f E
  let _ := fibreModule f M
  have := isCurveField f
  have := fibreModule_isScalarTower f E
  have := fibreModule_isScalarTower f M
  obtain ⟨Ψ, hΨ, hlat⟩ := exists_formEquiv h
  let Ψk := Ψ.restrictScalars k
  let conn := Ψk.symm.toLinearMap ∘ₗ constantsFibreMap D
  have happ : ∀ v, Ψ (conn v) = constantsFibreMap D v := fun v => Ψ.apply_symm_apply _
  have hconn : ∀ (g : X.functionField) (v : GenericFibre E),
      conn (g • v) = g • conn v + v ⊗ₜ KaehlerDifferential.D k X.functionField g := fun g v =>
    Ψ.injective (by rw [happ, hΨ, map_add, map_smul, happ])
  have hLM : ∀ P, ∀ v ∈ lattice f E P, conn v ∈ CurveField.formLattice (lattice f E) P :=
    fun P v hv => (hlat P _).1 ((happ v).symm ▸ constantsFibreMap_mem_lattice D P v hv)
  refine ⟨conn, hconn, ⟨Ψ, happ⟩, ?_⟩
  obtain ⟨e⟩ := nonempty_hypercohomology_differential_equiv h.hasFrames_source
    h.hasFrames_target D
  obtain ⟨e'⟩ := CurveField.nonempty_cokernel_mapH1_equiv Ψk (fun P w => (hlat P w)) hLM
    (constantsFibreMap_mem_lattice D) happ
  exact ⟨((e.trans e'.symm).dualMap).symm ≪≫ₗ (LinearEquiv.ofBijective _
    (CurveField.bijective_horizontalPairing hconn
      (isLatticeFamily_lattice f h.hasFrames_source) hLM)).symm⟩

end ClassicalLanglands.CurveBridge

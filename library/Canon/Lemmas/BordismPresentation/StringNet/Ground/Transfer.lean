import Canon.Lemmas.BordismPresentation.StringNet.Ground.Cylinder

/-!
# The ground space of string nets from the one of normal forms

Given the comparison of normal forms with string nets for every decomposition of a surface, the
plaquettes, the two moves and the existence of operators of the cylinder, the theorem on normal
forms gives the theorem on string nets.

## Main results

* `BordismPresentation.StringNets.groundSpace_of_realisations`: the ground space theorem.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set TensorCat
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]

omit [IsAlgClosed k] [CharZero k] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSphericalFusion k C] in
/-- A list product of conjugates is the conjugate of the list product. -/
theorem list_prod_conj {W W' : Type*} [AddCommGroup W] [Module k W] [AddCommGroup W']
    [Module k W'] (Φ : W ≃ₗ[k] W') {V : Type*} (B : V → Module.End k W) (L : List V) :
    (L.map fun p => Φ.conj (B p)).prod = Φ.conj (L.map B).prod := by
  induction L with
  | nil => simp [LinearEquiv.conj_id, Module.End.one_eq_id]
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, ih, Module.End.mul_eq_comp, LinearEquiv.conj_comp]

/-- **The ground space theorem from the comparison of normal forms with string nets.** -/
theorem groundSpace_of_realisations
    {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
    (hreal : ∀ {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
      {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
      (o : _root_.StringNet.Orientation M),
      ∃ Φ : _root_.StringNet.space k C M o base.1 ≃ₗ[k] NetSpace k C σ (range Δ.point)ᶜ,
        IsRealisation k Δ o Φ.toLinearMap)
    (hclosed : ∀ {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
      {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
      (o : _root_.StringNet.Orientation M)
      (Φ : _root_.StringNet.space k C M o base.1 ≃ₗ[k] NetSpace k C σ (range Δ.point)ᶜ),
      IsRealisation k Δ o Φ.toLinearMap →
      ∃ Φc : _root_.StringNet.closedSpace k C M o base.1 ≃ₗ[k] NetSpace k C σ univ,
        inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ Φ.toLinearMap =
          Φc.toLinearMap ∘ₗ _root_.StringNet.toClosed k C M o base.1)
    (hplaquette : ∀ {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
      {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
      (o : _root_.StringNet.Orientation M)
      (Φ : _root_.StringNet.space k C M o base.1 ≃ₗ[k] NetSpace k C σ (range Δ.point)ᶜ),
      IsRealisation k Δ o Φ.toLinearMap → ∀ p : V, IsPlaquette k (range Δ.point) (Δ.point p)
        (Φ.toLinearMap ∘ₗ _root_.StringNet.plaquette k (C := C) M o base.1 p ∘ₗ
          Φ.symm.toLinearMap))
    (hvertex : ∀ {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
      {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
      {o₁ : _root_.StringNet.Orientation M₁} {o₂ : _root_.StringNet.Orientation M₂}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
      (Δ₁ : CellDecomposition σ M₁ base₁) (Δ₂ : CellDecomposition σ M₂ base₂) {ι : D₂ → D₁}
      {d : D₁} (h : M₁.IsVertexErasure M₂ ι d), (∀ x, o₂.1 x = o₁.1 (ι x)) →
      (∀ f, base₁.1 (M₁.face (ι (base₂.1 f))) = ι (base₂.1 f)) → Extends Δ₂ Δ₁ ι →
      ∀ (Φ₁ : _root_.StringNet.space k C M₁ o₁ base₁.1 →ₗ[k] NetSpace k C σ (range Δ₁.point)ᶜ)
        (Φ₂ : _root_.StringNet.space k C M₂ o₂ base₂.1 →ₗ[k] NetSpace k C σ (range Δ₂.point)ᶜ),
        IsRealisation k Δ₁ o₁ Φ₁ → IsRealisation k Δ₂ o₂ Φ₂ →
        inclusion k σ (subset_univ (range Δ₂.point)ᶜ) ∘ₗ Φ₂ ∘ₗ
            _root_.StringNet.eraseVertexNet k h base₁.2 base₂.2 =
          inclusion k σ (subset_univ (range Δ₁.point)ᶜ) ∘ₗ Φ₁)
    (hedge : ∀ {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
      {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
      {o₁ : _root_.StringNet.Orientation M₁} {o₂ : _root_.StringNet.Orientation M₂}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
      (Δ₁ : CellDecomposition σ M₁ base₁) (Δ₂ : CellDecomposition σ M₂ base₂) {ι : D₂ → D₁}
      {d : D₁} (h : M₁.IsEdgeErasure M₂ ι d) (ho : ∀ x, o₂.1 x = o₁.1 (ι x))
      (hd : base₁.1 (M₁.face d) = d) (hd' : base₁.1 (M₁.face (M₁.flip d)) = M₁.flip d)
      (hb : ∀ f, ι (base₂.1 f) = (M₁.rot⁻¹ * M₁.flip) d ∨
        base₁.1 (M₁.face (ι (base₂.1 f))) = ι (base₂.1 f)), Extends Δ₂ Δ₁ ι →
      ∀ (Φ₁ : _root_.StringNet.space k C M₁ o₁ base₁.1 →ₗ[k] NetSpace k C σ (range Δ₁.point)ᶜ)
        (Φ₂ : _root_.StringNet.space k C M₂ o₂ base₂.1 →ₗ[k] NetSpace k C σ (range Δ₂.point)ᶜ),
        IsRealisation k Δ₁ o₁ Φ₁ → IsRealisation k Δ₂ o₂ Φ₂ →
        inclusion k σ (subset_univ (range Δ₂.point)ᶜ) ∘ₗ Φ₂ ∘ₗ
            _root_.StringNet.eraseEdgeNet k C h ho hd hd' hb base₂.2 =
          inclusion k σ (subset_univ (range Δ₁.point)ᶜ) ∘ₗ Φ₁)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {o : _root_.StringNet.Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    (Δ : CellDecomposition σ M base)
    (hchain : ∀ {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
      {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} (Δ' : CellDecomposition σ M' base')
      (o' : _root_.StringNet.Orientation M'), ∃ f, IsCylinderOperator k r Dg Δ o Δ' o' f) :
    ∃ (π : _root_.StringNet.stateSpace k C M o base →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
      (B : V → Module.End k (NetSpace k C σ (range Δ.point)ᶜ)),
      IsDualGraphMap k Δ o r π ∧ (∀ p, IsPlaquette k (range Δ.point) (Δ.point p) (B p)) ∧
      Function.Bijective π ∧
      ((∀ p, IsIdempotentElem (B p)) ∧ (∀ p q, Commute (B p) (B q)) ∧
        (∀ L : List V, L.Nodup → (∀ p, p ∈ L) →
          π ∘ₗ _root_.StringNet.cylinderStateSum k M o base r = (L.map B).prod ∘ₗ π) ∧
        ⨅ p, LinearMap.ker (B p - 1) =
          (LinearMap.range (_root_.StringNet.cylinderStateSum k M o base r)).map π) ∧
      Function.Bijective (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ
        (⨅ p, LinearMap.ker (B p - 1)).subtype) ∧
      (Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π)) ∘ₗ
          _root_.StringNet.cylinderStateSum k M o base r =
        Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π) ∧
      ∀ {D' V' E' F' : Type t} [Finite D'] (M' : CombinatorialMapB D' V' E' F')
        (o' : {o : D' → Bool // ∀ d, o (M'.flip d) = !o d})
        (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
        (Δ' : CellDecomposition σ M' base'),
        (∃! f, IsCylinderOperator k r Dg Δ o Δ' o' f) ∧
        ∀ f, IsCylinderOperator k r Dg Δ o Δ' o' f →
          ∀ π' : _root_.StringNet.stateSpace k C M' o' base' →ₗ[k]
              NetSpace k C σ (range Δ'.point)ᶜ,
            IsDualGraphMap k Δ' o' r π' →
            (Dg.1⁻¹ ^ Nat.card V' •
                (inclusion k σ (subset_univ (range Δ'.point)ᶜ) ∘ₗ π')) ∘ₗ f =
              Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π) := by
  obtain ⟨Φ, hΦ⟩ := hreal Δ o
  obtain ⟨Φc, hc⟩ := hclosed Δ o Φ hΦ
  obtain ⟨hbij, ⟨hidem, hcomm, hprod, hker⟩, hcl, hA, -⟩ :=
    _root_.StringNet.normalForm_groundSpace r Dg M o base.1 base.2
  set π₀ := _root_.StringNet.puncturedDualGraphMap k M o base r
  set B₀ := _root_.StringNet.plaquette k (C := C) M o base.1
  have hcx : ∀ a, inclusion k σ (subset_univ (range Δ.point)ᶜ) (Φ a) =
      Φc (_root_.StringNet.toClosed k C M o base.1 a) := fun a => LinearMap.congr_fun hc a
  have hfix : ∀ x, x ∈ ⨅ p, LinearMap.ker (Φ.conj (B₀ p) - 1) ↔
      Φ.symm x ∈ ⨅ p, LinearMap.ker (B₀ p - 1) := fun x => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
      LinearEquiv.conj_apply_apply, Module.End.one_apply]
    exact forall_congr' fun p => (LinearEquiv.eq_symm_apply Φ).symm
  refine ⟨Φ.toLinearMap ∘ₗ π₀, fun p => Φ.conj (B₀ p), hΦ.isDualGraphMap, fun p => ?_, ?_,
    ⟨fun p => ?_, fun p q => ?_, fun L hL hmem => ?_, ?_⟩, ?_, ?_, fun M' o' base' Δ' => ?_⟩
  · show IsPlaquette k _ _ (Φ.conj (B₀ p))
    rw [LinearEquiv.conj_apply, LinearMap.comp_assoc]
    exact hplaquette Δ o Φ hΦ p
  · exact Φ.bijective.comp hbij
  · show Φ.conj (B₀ p) ∘ₗ Φ.conj (B₀ p) = _
    rw [← LinearEquiv.conj_comp]
    exact congrArg Φ.conj (hidem p)
  · show Φ.conj (B₀ p) ∘ₗ Φ.conj (B₀ q) = Φ.conj (B₀ q) ∘ₗ Φ.conj (B₀ p)
    rw [← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp]
    exact congrArg Φ.conj (hcomm p q)
  · rw [list_prod_conj, LinearMap.comp_assoc, hprod L hL hmem]
    refine LinearMap.ext fun x => ?_
    simp [LinearEquiv.conj_apply]
  · ext x
    rw [hfix, hker, Submodule.map_comp, Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap]
    rfl
  · constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have := congrArg Subtype.val (hcl.injective (a₁ := ⟨_, (hfix x).1 hx⟩)
        (a₂ := ⟨_, (hfix y).1 hy⟩) (Φc.injective ?_))
      · exact Subtype.ext (Φ.symm.injective this)
      · refine (hcx _).symm.trans (Eq.trans ?_ (hcx _))
        show inclusion k σ _ (Φ (Φ.symm x)) = inclusion k σ _ (Φ (Φ.symm y))
        rw [Φ.apply_symm_apply, Φ.apply_symm_apply]
        exact hxy
    · intro z
      obtain ⟨⟨a, ha⟩, he⟩ := hcl.surjective (Φc.symm z)
      exact ⟨⟨Φ a, (hfix _).2 (by rwa [Φ.symm_apply_apply])⟩,
        (hcx a).trans ((congrArg Φc he).trans (Φc.apply_symm_apply z))⟩
  · refine LinearMap.ext fun x => ?_
    have := congrArg Φc (LinearMap.congr_fun hA x)
    simp only [_root_.StringNet.dualGraphMap, LinearMap.smul_apply, LinearMap.comp_apply,
      map_smul] at this
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hcx]
    exact this
  · obtain ⟨f, hf⟩ := hchain Δ' o'
    refine ⟨⟨f, hf, fun g hg =>
      cylinderOperator_unique hreal hclosed hvertex hedge hg hf⟩, fun f hf π' hπ' => ?_⟩
    obtain ⟨Φ', hΦ'⟩ := hreal Δ' o'
    rw [hΦ'.eq_of_isDualGraphMap hπ']
    exact rho_comp_cylinderOperator hreal hclosed hvertex hedge hf hΦ hΦ'

end BordismPresentation.StringNets

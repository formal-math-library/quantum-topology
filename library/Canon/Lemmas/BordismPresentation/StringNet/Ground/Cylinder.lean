import Canon.Lemmas.BordismPresentation.StringNet.Ground.Empty
import Canon.Lemmas.StringNet.GroundStates
import Canon.Lemmas.StringNet.NormalFormGroundSpace

/-!
# Operators of the cylinder and string nets

Let normal forms be realised on every decomposition of a surface, let the closed normal forms be
the string nets of the surface, and let the maps of the two moves keep the class in the surface.
Then every operator of the cylinder carries one normalised map of the dual graphs to the other, and
there is at most one.

## Main results

* `BordismPresentation.StringNets.rho_comp_cylinderOperator`: the maps correspond along an
  operator of the cylinder.
* `BordismPresentation.StringNets.cylinderOperator_unique`: there is at most one operator.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set TensorCat
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]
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
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}}
  {Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {o : _root_.StringNet.Orientation M} {D' V' E' F' : Type t} [Finite D']
  {M' : CombinatorialMapB D' V' E' F'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Δ' : CellDecomposition σ M' base'} {o' : _root_.StringNet.Orientation M'}
  {f g : _root_.StringNet.stateSpace k C M o base →ₗ[k]
    _root_.StringNet.stateSpace k C M' o' base'}

omit [T2Space S] in
/-- The product cylinder over the last decomposition does not change an operator of the cylinder. -/
theorem cylinderStateSum_comp_cylinderOperator (h : IsCylinderOperator k r Dg Δ o Δ' o' f) :
    _root_.StringNet.cylinderStateSum k M' o' base' r ∘ₗ f = f := by
  induction h with
  | @product _ _ _ _ _ M base _ o =>
    exact _root_.StringNet.cylinderStateSum_comp_cylinderStateSum k M o base.1 base.2 ⟨r.1, r.2.1⟩
  | glue _ _ _ ih => rw [← LinearMap.comp_assoc, ih]
  | eraseVertex h ho hb _ =>
    exact (_root_.StringNet.isTransition_eraseVertexStateSum h ho hb).cylinderStateSum_comp k r Dg
  | addVertex h ho hb _ =>
    exact (_root_.StringNet.isTransition_addVertexStateSum h ho hb).cylinderStateSum_comp k r Dg
  | eraseEdge h ho hd hd' hb _ =>
    exact (_root_.StringNet.isTransition_eraseEdgeStateSum hd hd' h ho hb).cylinderStateSum_comp
      k r Dg
  | addEdge h ho hd hd' hb _ =>
    exact (_root_.StringNet.isTransition_addEdgeStateSum hd hd' h ho hb).cylinderStateSum_comp
      k r Dg
  | @empty _ _ _ _ _ _ _ _ _ _ _ M' _ base' _ _ Δ' o' f hS _ =>
    -- there are no vertices, so the product of their operators is the identity
    obtain ⟨hbij, ⟨-, -, hA, -⟩, -⟩ :=
      _root_.StringNet.normalForm_groundSpace r Dg M' o' base'.1 base'.2
    exact LinearMap.ext fun x => hbij.injective
      (LinearMap.congr_fun (hA [] List.nodup_nil (isEmpty_cells Δ').2.1.elim) (f x))

include hreal hclosed in
/-- The maps of the dual graphs correspond along a sequence of moves which keeps the class in the
surface. -/
theorem rho_comp_transition {R} (hR : _root_.StringNet.IsTransition k r Dg M o base M' o' base' f R)
    {Φ : _root_.StringNet.space k C M o base.1 →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ}
    {Φ' : _root_.StringNet.space k C M' o' base'.1 →ₗ[k] NetSpace k C σ (range Δ'.point)ᶜ}
    (hΦ : IsRealisation k Δ o Φ) (hΦ' : IsRealisation k Δ' o' Φ')
    (hRi : ∀ a b, R a b → inclusion k σ (subset_univ (range Δ'.point)ᶜ) (Φ' b) =
      inclusion k σ (subset_univ (range Δ.point)ᶜ) (Φ a)) :
    (Dg.1⁻¹ ^ Nat.card V' • (inclusion k σ (subset_univ (range Δ'.point)ᶜ) ∘ₗ Φ' ∘ₗ
        _root_.StringNet.puncturedDualGraphMap k M' o' base' r)) ∘ₗ f =
      Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ Φ ∘ₗ
        _root_.StringNet.puncturedDualGraphMap k M o base r) := by
  obtain ⟨T, hT, hρ⟩ := hR.exists_linearEquiv k r Dg M o base
  obtain ⟨Φ₀, hΦ₀⟩ := hreal Δ o
  obtain ⟨Φ₀', hΦ₀'⟩ := hreal Δ' o'
  obtain rfl := hΦ.unique hΦ₀
  obtain rfl := hΦ'.unique hΦ₀'
  obtain ⟨Φc, hc⟩ := hclosed Δ o Φ₀ hΦ
  obtain ⟨Φc', hc'⟩ := hclosed Δ' o' Φ₀' hΦ'
  have hTc : Φc'.toLinearMap ∘ₗ T.toLinearMap = Φc.toLinearMap :=
    Submodule.linearMap_qext _ (LinearMap.ext fun a => by
      obtain ⟨b, hb⟩ := hR.exists_rel k r Dg M o base a
      exact (congrArg Φc' (hT a b hb)).trans ((LinearMap.congr_fun hc' b).symm.trans
        ((hRi a b hb).trans (LinearMap.congr_fun hc a))))
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hc, hc', ← hTc]
  refine LinearMap.ext fun x => ?_
  have := congrArg Φc' (LinearMap.congr_fun hρ x)
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul] at this ⊢
  exact this

include hreal hclosed hvertex hedge in
/-- **The maps of the dual graphs correspond along an operator of the cylinder.** -/
theorem rho_comp_cylinderOperator (h : IsCylinderOperator k r Dg Δ o Δ' o' f)
    {Φ : _root_.StringNet.space k C M o base.1 →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ}
    {Φ' : _root_.StringNet.space k C M' o' base'.1 →ₗ[k] NetSpace k C σ (range Δ'.point)ᶜ}
    (hΦ : IsRealisation k Δ o Φ) (hΦ' : IsRealisation k Δ' o' Φ') :
    (Dg.1⁻¹ ^ Nat.card V' • (inclusion k σ (subset_univ (range Δ'.point)ᶜ) ∘ₗ Φ' ∘ₗ
        _root_.StringNet.puncturedDualGraphMap k M' o' base' r)) ∘ₗ f =
      Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ Φ ∘ₗ
        _root_.StringNet.puncturedDualGraphMap k M o base r) := by
  -- one class of normal forms in the closed surface is one class of string nets
  have hcl : ∀ {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
      {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}
      {o : _root_.StringNet.Orientation M} {Φ}, IsRealisation k Δ o Φ → ∀ b c,
      _root_.StringNet.toClosed k C M o base.1 b = _root_.StringNet.toClosed k C M o base.1 c →
      inclusion k σ (subset_univ (range Δ.point)ᶜ) (Φ b) =
        inclusion k σ (subset_univ (range Δ.point)ᶜ) (Φ c) := by
    intro _ _ _ _ _ _ _ Δ o Φ hΦ b c e
    obtain ⟨Φ₀, hΦ₀⟩ := hreal Δ o
    obtain ⟨Φc, hc⟩ := hclosed Δ o Φ₀ hΦ₀
    rw [hΦ.unique hΦ₀]
    exact (LinearMap.congr_fun hc b).trans
      ((congrArg Φc e).trans (LinearMap.congr_fun hc c).symm)
  induction h with
  | product =>
    exact rho_comp_transition hreal hclosed .refl hΦ hΦ' fun a b e =>
      (congrArg _ (LinearMap.congr_fun (hΦ'.unique hΦ) b)).trans (hcl hΦ _ _ e.symm)
  | @glue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o₁ _ _ _ _ _ Δ₁ _ _ _ _ _ ih ih' =>
    obtain ⟨Φ₁, hΦ₁⟩ := hreal Δ₁ o₁
    rw [← LinearMap.comp_assoc, ih' hΦ₁ hΦ', ih hΦ hΦ₁]
  | eraseVertex h ho hb he =>
    exact rho_comp_transition hreal hclosed
      (_root_.StringNet.isTransition_eraseVertexStateSum h ho hb) hΦ hΦ' fun a c e =>
        (hcl hΦ' _ _ e).symm.trans (LinearMap.congr_fun (hvertex _ _ h ho hb he _ _ hΦ hΦ') a)
  | addVertex h ho hb he =>
    exact rho_comp_transition hreal hclosed
      (_root_.StringNet.isTransition_addVertexStateSum h ho hb) hΦ hΦ' fun a c e =>
        ((hcl hΦ _ _ e).trans (LinearMap.congr_fun (hvertex _ _ h ho hb he _ _ hΦ' hΦ) c)).symm
  | eraseEdge h ho hd hd' hb he =>
    exact rho_comp_transition hreal hclosed
      (_root_.StringNet.isTransition_eraseEdgeStateSum hd hd' h ho hb) hΦ hΦ' fun a c e =>
        (hcl hΦ' _ _ e).symm.trans (LinearMap.congr_fun (hedge _ _ h ho hd hd' hb he _ _ hΦ hΦ') a)
  | addEdge h ho hd hd' hb he =>
    exact rho_comp_transition hreal hclosed
      (_root_.StringNet.isTransition_addEdgeStateSum hd hd' h ho hb) hΦ hΦ' fun a c e =>
        ((hcl hΦ _ _ e).trans (LinearMap.congr_fun (hedge _ _ h ho hd hd' hb he _ _ hΦ' hΦ) c)).symm
  | @empty _ _ E F _ _ E' F' _ _ M M' base base' Δ o Δ' o' f hS hf =>
    obtain ⟨-, hV, hE, hF⟩ := isEmpty_cells Δ
    obtain ⟨-, hV', hE', hF'⟩ := isEmpty_cells Δ'
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty, pow_zero, one_smul, one_smul]
    refine _root_.StringNet.stateSpace_hom_ext fun l ψ => ?_
    let l' : E' → SimpleClass C := fun e => hE'.elim e
    obtain ⟨G, hG⟩ := exists_isDualGraph Δ o (fun e => (l e).out) ψ
    obtain ⟨G', hG'⟩ := exists_isDualGraph Δ' o' (fun e => (l' e).out) fun x => hF'.elim x
    have e1 := hΦ.apply_puncturedDualGraphMap (r := r) l ψ G hG
    have e2 := hΦ'.apply_puncturedDualGraphMap (r := r) l' _ G' hG'
    rw [← hf l ψ l', finprod_of_isEmpty, one_smul] at e2
    rw [finprod_of_isEmpty, one_smul] at e1
    refine (congrArg (inclusion k σ _) e2).trans (.trans ?_ (congrArg (inclusion k σ _) e1).symm)
    rw [inclusion_netClass, inclusion_netClass, eq_of_isEmpty (G'.ofSubset _) (G.ofSubset _)]

include hreal hclosed hvertex hedge in
/-- **There is at most one operator of the cylinder.** -/
theorem cylinderOperator_unique (h : IsCylinderOperator k r Dg Δ o Δ' o' f)
    (h' : IsCylinderOperator k r Dg Δ o Δ' o' g) : f = g := by
  obtain ⟨Φ, hΦ⟩ := hreal Δ o
  obtain ⟨Φ', hΦ'⟩ := hreal Δ' o'
  obtain ⟨Φc', hc'⟩ := hclosed Δ' o' Φ' hΦ'
  have key := (rho_comp_cylinderOperator hreal hclosed hvertex hedge h hΦ hΦ').trans
    (rho_comp_cylinderOperator hreal hclosed hvertex hedge h' hΦ hΦ').symm
  refine _root_.StringNet.eq_of_cylinderStateSum_comp_eq k M' o' base'.1 base'.2 ⟨r.1, r.2.1⟩ f g
    (cylinderStateSum_comp_cylinderOperator h) (cylinderStateSum_comp_cylinderOperator h')
    (LinearMap.ext fun x => Φc'.injective ?_)
  exact (LinearMap.congr_fun hc' _).symm.trans ((smul_right_injective _ (pow_ne_zero _
    (inv_ne_zero (_root_.StringNet.ne_zero_of_sq_smul_id_eq_finsum_dim k Dg.2)))
      (LinearMap.congr_fun key x)).trans (LinearMap.congr_fun hc' _))

end BordismPresentation.StringNets

/-
Surgery on a strand traded for a coupon in a modular category.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.LabelArrow
import Canon.DGGPR.Proofs.ClosedInvariant.TradeGlued
import Canon.DGGPR.Proofs.ClosedInvariant.TradeParts
import Canon.DGGPR.Proofs.ClosedInvariant.TradeWeight
import Canon.Homfly.GraphBasis.Proofs.Setting
import Canon.Homfly.GraphBasis.Proofs.Trade.Reading

/-!
# The surgery trade of a modular category

On the strand of a colour of which every simple object is a retract, surgery is the Kirby colour,
that is a coupon, whatever stands beside it: fillings that differ by such a trade have proportional
closed values after every cobordism, hence proportional vectors in the graph theory.

## Main results

* `SkeinStructure.GraphBasis.exists_trade_factor`: closed values after every cobordism.
* `SkeinStructure.GraphBasis.exists_fillingVector_trade`: vectors of fillings.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Limits RibbonGraphB DGGPR DGGPR.Spanning Set Function
open Canon Canon.SlicedTangle Lyubashenko.Contraction

noncomputable section

namespace SkeinStructure.GraphBasis

universe w v u

/-- The strands of a column keep their places beside the core under an injective map of a column
that holds them. -/
theorem hleft_map {X Y : Type*} {e : X → Y} (he : Injective e) {τ : Circle × ℂ → X}
    {τ' : Circle × ℂ → Y} (hτ : ∀ p, e (τ p) = τ' p) {χ : ℝ × ℝ × ℝ → X} {χ' : ℝ × ℝ × ℝ → Y}
    (hχ : ∀ p ∈ column, e (χ p) = χ' p) :
    (∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ coreCircle τ ∧
      χ (1 / 2, 3 / 4, t) ∉ coreCircle τ) ↔
    ∀ t ∈ Ioo (-1 : ℝ) 2, χ' (1 / 2, 1 / 4, t) ∈ coreCircle τ' ∧
      χ' (1 / 2, 3 / 4, t) ∉ coreCircle τ' := by
  refine forall₂_congr fun t ht => ?_
  have hcol : ∀ b ∈ Icc (0 : ℝ) 1, ((1 / 2 : ℝ), b, t) ∈ column := fun b hb => by
    simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, hb.1, hb.2⟩, ht.1.le, ht.2.le⟩
  have hcore : coreCircle τ' = e '' coreCircle τ := by
    rw [coreCircle, coreCircle, ← range_comp]
    exact congrArg range (funext fun c => (hτ _).symm)
  rw [← hχ _ (hcol _ ⟨by norm_num, by norm_num⟩), ← hχ _ (hcol _ ⟨by norm_num, by norm_num⟩),
    hcore, he.mem_set_image, he.mem_set_image]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

variable (hmod : TensorCat.IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = TensorCat.premodularDim k θ)

include hmod hS hD

/-- **The law of a trade between connected closed cobordisms.**  Some colour and coupon take the
place of surgery on a strand, whatever the colour of the strand beside it: the closed values
differ by `D⁻¹` and a power of the anomaly. -/
theorem exists_connected_trade_law (p : C × Bool) :
    ∃ (G : C) (f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
        RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))),
      ∀ (V W : Closed C) (τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier)
        (σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier)
        (ψ : V.toBordismB.carrier → W.toBordismB.carrier)
        (χ : ℝ × ℝ × ℝ → V.toBordismB.carrier) (U : Set (ℝ × ℝ × ℝ))
        (graph rest : BordismFigure C V.toBordismB.carrier),
      IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
        graph rest →
      (∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ coreCircle (τ 0) ∧
        χ (1 / 2, 3 / 4, t) ∉ coreCircle (τ 0)) →
      ConnectedSpace V.toBordismB.carrier →
      ∃ (Z₀ : Type) (_ : TopologicalSpace Z₀) (e : Z₀ → V.toBordismB.carrier)
        (θ₀ : Fin 1 → Circle × ℂ → Z₀) (hθ₀ : IsEmbeddedTubeFamily θ₀) (n : ℕ)
        (A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ),
        Continuous e ∧ Injective e ∧ (∀ j q, e (θ₀ j q) = τ j q) ∧ A.IsSymm ∧
        (∀ u, hθ₀.values u ∈ linkingRelation A) ∧
        closedValue k θ D W = D⁻¹ * (D / TensorCat.gaussSum k θ (-1)) ^ (W.weight - V.weight -
          (IntegralForm.signature A - IntegralForm.signature A.toBlocks₁₁)) *
          closedValue k θ D V := by
  have hF : TensorCat.IsFusion k C := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear k C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory k C := hmod.toOtherModular k
  have : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := fun s =>
    TensorCat.hasScalarEnd_other k (hS s.rep inferInstance)
  have : Finite (Canon.SimpleClass C) := Canon.IsMultifusionCategory.finite_simpleClass (k := k)
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  have hmod' : TensorCat.IsModular k (TensorCat.otherTwist C) := htw.symm ▸ hmod
  have hD' : D ^ 2 = TensorCat.premodularDim k (TensorCat.otherTwist C) := htw.symm ▸ hD
  rw [← htw]
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  classical
  let rep : Canon.SimpleClass C → C := fun s => s.rep
  let box : Box C [(⨁ rep, true), p] [(⨁ rep, true), p] :=
    ∑ s, qdim k s.rep • strandBox (biproduct.π rep s ≫ biproduct.ι rep s) p
  obtain ⟨f, hf⟩ := exists_labelArrow_eq (⨁ rep, true) p box
  refine ⟨⨁ rep, f, fun V W τ σ ψ χ U graph rest h hleft hc => ?_⟩
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  obtain ⟨M, fV, hV⟩ := exists_closedModel V.toBordismB
  have read := closedValue_reading_of_trade hmod' hS hD' (biproduct.ι rep) (biproduct.π rep)
    (fun s => biproduct.ι_π_self rep s) (box := box) rfl hf h hleft M fV hV
  obtain ⟨hθ₀, l, A, hA, hvals, hval⟩ :=
    closedValue_eq_mul_of_reading hmod' hS hD' h M fV hV read
  rw [gaussSum_neg_one_eq]
  exact ⟨M.carrier, inferInstance, fV.symm, fun j => fV ∘ τ j, hθ₀, l, A, fV.symm.continuous,
    fV.symm.injective, fun j q => fV.symm_apply_apply _, hA, hvals, hval⟩

/-- **The factor of a trade between fillings.**  Some colour and coupon take the place of surgery
on a strand: fillings that differ by such a trade have proportional closed values after every
cobordism, with one factor. -/
theorem exists_trade_factor (p : C × Bool) :
    ∃ (G : C) (f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
        RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))),
      ∀ {S : DecoratedSurface C} {V W : DecoratedCobordism DecoratedSurface.empty S}
        {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
        {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
        {ψ : V.toBordismB.carrier → W.toBordismB.carrier}
        {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier} {U : Set (ℝ × ℝ × ℝ)}
        {graph rest : BordismFigure C V.toBordismB.carrier},
      IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
        graph rest →
      (∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ coreCircle (τ 0) ∧
        χ (1 / 2, 3 / 4, t) ∉ coreCircle (τ 0)) →
      ∃ a : k, ∀ (N : DecoratedCobordism S DecoratedSurface.empty) (V' W' : Closed C),
        V.IsGluing N V' → W.IsGluing N W' →
          closedValue k θ D W' = a * closedValue k θ D V' := by
  obtain ⟨G, f, hlaw⟩ := exists_connected_trade_law hmod hS hD p
  refine ⟨G, f, fun {S V W τ σ ψ χ U graph rest} h hleft => ?_⟩
  have : IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  obtain ⟨n, hn⟩ := exists_weight_gluing_shift V W h.surgery
  refine ⟨D⁻¹ * (D / TensorCat.gaussSum k θ (-1)) ^ n, fun N V' W' hgV hgW => ?_⟩
  obtain ⟨j₁, j₂, σ', ψ', graph', rest', hg, h'⟩ := h.exists_glue_right hgV hgW
  have hleft' := (hleft_map hg.injective_left (fun _ => rfl) fun _ _ => rfl).1 hleft
  have hmeet : ((j₁ ∘ χ) '' column ∩ range (j₁ ∘ τ 0)).Nonempty := by
    obtain ⟨c, hc⟩ := (hleft' 0 ⟨by norm_num, by norm_num⟩).1
    exact ⟨_, mem_image_of_mem _ (by
      simp only [column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc]
      norm_num), _, hc⟩
  obtain ⟨P, P', Q, j, jQ, j', τ₀, σ₀, ψ₀, χ₀, U₀, graph₀, rest₀, h₀, hjτ, hjχ, hc, -, hP,
    hQ, hcompl, hP', hQ', hcompl', hwP, hwP', hwQ⟩ := h'.exists_parts hmeet
  obtain ⟨Z₀, iZ, e, θ₀, hθ₀, m, A, he, hei, heθ, hA, hval, hformula⟩ :=
    hlaw P P' τ₀ σ₀ ψ₀ χ₀ U₀ graph₀ rest₀ h₀ ((hleft_map hP.injective (hjτ 0) hjχ).2 hleft') hc
  have hδ := anomaly_ne_zero hmod hS hD
  rw [closedValue_mul hδ (DecoratedCobordism.isGluing_of_isPart hP hQ hcompl (by omega)),
    closedValue_mul hδ (DecoratedCobordism.isGluing_of_isPart hP' hQ' hcompl' (by omega)),
    hformula, hwP, hwP', hn hgV hgW hg (j ∘ e)
      (hP.isLocalDiffeomorph.contMDiff.continuous.comp he) (hP.injective.comp hei) θ₀ hθ₀
      (fun i q => (congrArg j (heθ i q)).trans (hjτ i q)) A hA hval]
  ring_nf

/-- **The trade in a graph theory.**  In a functor of the universal construction with the closed
values, fillings that differ by a trade have proportional vectors. -/
theorem exists_fillingVector_trade (p : C × Bool) {obj : DecoratedSurface C → ModuleCat.{w} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
    (hfun : IsGraphFunctor obj map μ u)
    (huniv : ReshetikhinTuraev.IsUniversalConstruction k (fun X => u.inv.hom ((u.hom ≫ map X).hom (1 : k))) obj map u)
    (hval : ∀ X : Closed C,
      u.hom ≫ map X ≫ u.inv = closedValue k θ D X • 𝟙 (𝟙_ (ModuleCat.{w} k))) :
    ∃ (G : C) (f : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
        RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))),
      ∀ {S : DecoratedSurface C} {V W : DecoratedCobordism DecoratedSurface.empty S}
        {τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier}
        {σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier}
        {ψ : V.toBordismB.carrier → W.toBordismB.carrier}
        {χ : ℝ × ℝ × ℝ → V.toBordismB.carrier} {U : Set (ℝ × ℝ × ℝ)}
        {graph rest : BordismFigure C V.toBordismB.carrier},
      IsSurgeryTrade (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f G V W τ σ ψ χ U
        graph rest →
      (∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ coreCircle (τ 0) ∧
        χ (1 / 2, 3 / 4, t) ∉ coreCircle (τ 0)) →
      ∃ a : k, fillingVector map u W = a • fillingVector map u V := by
  obtain ⟨G, f, hfac⟩ := exists_trade_factor hmod hS hD p
  refine ⟨G, f, fun {S V W τ σ ψ χ U graph rest} h hleft => ?_⟩
  obtain ⟨a, ha⟩ := hfac h hleft
  refine ⟨a, sub_eq_zero.1 (IsUniversalConstruction.separates huniv _ fun N => ?_)⟩
  obtain ⟨V', hV'⟩ := DecoratedCobordism.exists_isGluing V N
  obtain ⟨W', hW'⟩ := DecoratedCobordism.exists_isGluing W N
  have e : ∀ (M : DecoratedCobordism DecoratedSurface.empty S) (X : Closed C), M.IsGluing N X →
      (map N).hom (fillingVector map u M) = closedValue k θ D X • u.hom.hom 1 := by
    intro M X hX
    have h1 : u.hom ≫ map X = closedValue k θ D X • u.hom := by
      have h2 := congrArg (· ≫ u.hom) (hval X)
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp,
        Category.id_comp] at h2
      exact h2
    rw [hfun.map_comp _ _ _ hX] at h1
    exact congrArg (fun f : 𝟙_ (ModuleCat.{w} k) ⟶ obj DecoratedSurface.empty => f.hom (1 : k)) h1
  rw [map_sub, map_smul, e W W' hW', e V V' hV', smul_smul, ha N V' W' hV' hW', sub_self]

end SkeinStructure.GraphBasis

end

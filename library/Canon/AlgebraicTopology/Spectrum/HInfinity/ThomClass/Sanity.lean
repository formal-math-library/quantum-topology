import Canon.AlgebraicTopology.Spectrum.HInfinity.ThomClass
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Analysis.Complex.Circle

universe u uB uE w

open CategoryTheory MonoidalCategory Limits Bundle Topology CoordinateFree ComplexConjugate

noncomputable section

namespace ThomClass.Sanity

/-- The zero map of the trivial line bundle over a point is not a B-structure: a B-structure is
an isomorphism on fibres, not an arbitrary map of vector bundles. -/
theorem bStructure_fiberMap_ne_zero
    (g : BStructure ℝ (Bundle.Trivial Unit ℝ) ℝ (Bundle.Trivial Unit ℝ)) : g.fiberMap () ≠ 0 := by
  intro h0
  have h1 : g.fiberMap () (1 : ℝ) = g.fiberMap () (0 : ℝ) := by
    rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]
  exact one_ne_zero ((g.bijective_fiberMap ()).1 h1 : (1 : ℝ) = 0)

/-- The canonical framing of the trivial line bundle `W = ℝ × ℝ → ℝ`: the B-structure for
`B = *` (`ξ = ℝ` over the point, `M = S` the sphere spectrum), covering `ℝ → *` with the identity
`W_x = ℝ ≅ ξ_*` on every fibre. Its M-Thom class is the framed (stable cohomotopy) Thom class. -/
def trivialLineFraming : BStructure ℝ (Bundle.Trivial ℝ ℝ) ℝ (Bundle.Trivial Unit ℝ) where
  baseMap _ := ()
  fiberMap _ := LinearMap.id
  continuous_baseMap := continuous_const
  continuous_toFun := (Trivial.isInducing_toProd Unit ℝ).continuous_iff.2 <|
    continuous_const.prodMk (Trivial.homeomorphProd ℝ ℝ).continuous.snd
  bijective_fiberMap _ := Function.bijective_id

/-- The Möbius line over `z ∈ S¹ ⊆ ℂ`, the real line `ℝ·√z = {w ∈ ℂ | z · w̄ = w}` (a
square root `r` of `z` spans it: `w = t r` with `t ∈ ℝ` iff `w̄ r = w r̄` iff `z w̄ = w`). -/
def mobiusLine (z : Circle) : Submodule ℝ ℂ where
  carrier := {w | (z : ℂ) * conj w = w}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
    rw [ha, hb]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]
  smul_mem' c w hw := by
    simp only [Set.mem_ofPred_eq, Complex.real_smul, map_mul, Complex.conj_ofReal] at *
    rw [mul_left_comm, hw]

/-- The Möbius line bundle over the circle, fibre `mobiusLine z` over `z`. -/
def mobiusBundle (z : Circle) : Type := mobiusLine z

instance (z : Circle) : AddCommGroup (mobiusBundle z) :=
  inferInstanceAs (AddCommGroup (mobiusLine z))

instance (z : Circle) : Module ℝ (mobiusBundle z) :=
  inferInstanceAs (Module ℝ (mobiusLine z))

/-- The total space of the Möbius bundle carries the subspace topology of `S¹ × ℂ`. -/
instance : TopologicalSpace (TotalSpace ℝ mobiusBundle) :=
  TopologicalSpace.induced (fun x => (x.proj, (show mobiusLine x.proj from x.snd).1)) inferInstance

/-- The double cover `z ↦ z²` of the circle. -/
def circleSq : Circle → Circle := fun z => z ^ 2

/-- The pullback `W = p*ξ` of the Möbius line bundle `ξ` over `B = S¹` along the double cover
`p : S¹ → S¹, z ↦ z²`, with its canonical B-structure: covering `p`, the identity `W_z = ξ_{z²}` on
every fibre (the total-space map is `Pullback.lift`). The target is a non-trivial bundle over a
non-point base, and the base map is neither constant nor the identity. -/
def mobiusDoubleCover : BStructure ℝ (circleSq *ᵖ mobiusBundle) ℝ mobiusBundle where
  baseMap := circleSq
  fiberMap _ := LinearMap.id
  continuous_baseMap := continuous_pow 2
  continuous_toFun := Pullback.continuous_lift ℝ mobiusBundle circleSq
  bijective_fiberMap _ := Function.bijective_id

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {X Y B : Type uB} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  {E₁ : X → Type uE} {E₂ : Y → Type uE} {E₃ : B → Type uE}
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [TopologicalSpace (TotalSpace F₃ E₃)] [∀ b, AddCommGroup (E₃ b)] [∀ b, Module ℝ (E₃ b)]
  [∀ b, TopologicalSpace (E₃ b)] [FiberBundle F₃ E₃] [VectorBundle ℝ F₃ E₃]

/-- The identity B-structure of `ξ` over `B` (`X = B`, `W = ξ`, `f = id`). -/
def idBStructure : BStructure F₃ E₃ F₃ E₃ where
  toVectorBundleMap := VectorBundleMap.id ℝ F₃ E₃
  bijective_fiberMap _ := Function.bijective_id

/-- The composite of a B-structure `h` on `W` relative to `ξ'` and one `g` on `ξ'`
relative to `ξ`. -/
def compBStructure (g : BStructure F₂ E₂ F₃ E₃) (h : BStructure F₁ E₁ F₂ E₂) :
    BStructure F₁ E₁ F₃ E₃ where
  toVectorBundleMap := g.toVectorBundleMap.comp h.toVectorBundleMap
  bijective_fiberMap x := (g.bijective_fiberMap _).comp (h.bijective_fiberMap x)

/-- On the bottom cell `S^{V'-V} ∧ X^W` the M-Thom class is the Thom-space map of the
B-structure: `Φ_M(W)(η(p, x)) = η(p, T(g) x)`, so `⟨x, w⟩ ↦ ⟨f x, g_x w⟩` and `∞ ↦ ∞`. -/
theorem thomClass_unit (g : BStructure F₁ E₁ F₃ E₃) (hg : Continuous g.thomSpaceMap) {V : 𝕌}
    (XW : ThomSpectrum F₁ E₁ V) (M : ThomSpectrum F₃ E₃ V) (W : 𝕌) (hW : V.1 ≤ W.1)
    (p : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (x : ThomSpace F₁ E₁) :
    (g.thomClass hg XW M).hom.map W (XW.unit.map W hW (p, x)) =
      M.unit.map W hW (p, g.thomSpaceMap x) :=
  DFunLike.congr_fun ((XW.universal M.spectrum _).exists.choose_spec W hW) (p, x)

/-- The M-Thom class of the identity B-structure of `ξ` (the Thom class of `ξ` itself, `W = ξ`)
is the identity of `M = B^{ξ-V}`. -/
theorem thomClass_id (hg : Continuous (idBStructure (F₃ := F₃) (E₃ := E₃)).thomSpaceMap)
    {V : 𝕌} (M : ThomSpectrum F₃ E₃ V) :
    (idBStructure (F₃ := F₃) (E₃ := E₃)).thomClass hg M M = 𝟙 M.spectrum := by
  have H := M.universal M.spectrum
    { map := fun W h => (M.unit.map W h).comp ((ContinuousMap.id _).prodMap ⟨_, hg⟩)
      map_infty := fun W h _ => M.unit.map_infty W h _
      map_base := fun W h p => M.unit.map_base W h p
      map_structureMap := fun W W' h h' p a x =>
        M.unit.map_structureMap W W' h h' p a (idBStructure.thomSpaceMap x) }
  refine H.unique H.exists.choose_spec fun W h => ContinuousMap.ext fun ⟨p, x⟩ => ?_
  cases x <;> rfl

/-- The M-Thom class is functorial: for B-structures `h : W → ξ'` and `g : ξ' → ξ`,
`Φ(g ∘ h) = Φ(g) ∘ Φ(h)` as maps `X^{W-V} → Y^{ξ'-V} → B^{ξ-V}`. -/
theorem thomClass_comp (g : BStructure F₂ E₂ F₃ E₃) (h : BStructure F₁ E₁ F₂ E₂)
    (hg : Continuous g.thomSpaceMap) (hh : Continuous h.thomSpaceMap)
    (hgh : Continuous (compBStructure g h).thomSpaceMap) {V : 𝕌} (XW : ThomSpectrum F₁ E₁ V)
    (YW : ThomSpectrum F₂ E₂ V) (M : ThomSpectrum F₃ E₃ V) :
    (compBStructure g h).thomClass hgh XW M = h.thomClass hh XW YW ≫ g.thomClass hg YW M := by
  have H := XW.universal M.spectrum
    { map := fun W h' => (M.unit.map W h').comp ((ContinuousMap.id _).prodMap ⟨_, hgh⟩)
      map_infty := fun W h' _ => M.unit.map_infty W h' _
      map_base := fun W h' p => M.unit.map_base W h' p
      map_structureMap := fun W W' h₁ h₂ p a x =>
        M.unit.map_structureMap W W' h₁ h₂ p a ((compBStructure g h).thomSpaceMap x) }
  refine H.unique H.exists.choose_spec fun W hW => ContinuousMap.ext fun ⟨p, x⟩ => ?_
  change (g.thomClass hg YW M).hom.map W ((h.thomClass hh XW YW).hom.map W
    (XW.unit.map W hW (p, x))) = M.unit.map W hW (p, (compBStructure g h).thomSpaceMap x)
  rw [thomClass_unit h hh XW YW W hW p x, thomClass_unit g hg YW M W hW p]
  cases x <;> rfl

section Even

variable {SH : Type*} [Category SH] [Preadditive SH] [MonoidalCategory SH] [BraidedCategory SH]
  [HasShift SH ℤ] (S : SymmetricSpectrum.HomotopySetting.{w} UnitarySpectrum.{0})
  (L : UnitarySpectrum.{0} ⥤ SH) [L.IsLocalization S.stableEquivalence]
  (e : L.obj S.sphere ≅ 𝟙_ SH) (σ : S.susp ⋙ L ≅ L ⋙ shiftFunctor SH (1 : ℤ)) (E : SH) [MonObj E]
  [IsCommMonObj E]

/-- If `MUP` becomes a zero object (tensor additive in each variable) then `MUP ∧ E = 0`, so every
commutative ring spectrum is even: the condition is on `MUP_* E`, not on `π_* E`. -/
theorem isEvenRingSpectrum_of_isZero [MonoidalPreadditive SH]
    (hL : IsZero (L.obj PeriodicComplexCobordism.ringSpectrum.toMatrixGroupSpectrum)) :
    PeriodicComplexCobordism.IsEvenRingSpectrum S L e σ E := by
  intro n _ f
  have h : 𝟙 (L.obj PeriodicComplexCobordism.ringSpectrum.toMatrixGroupSpectrum ⊗ E) = 0 := by
    rw [← id_whiskerRight, hL.eq_of_src (𝟙 _) 0, MonoidalPreadditive.zero_whiskerRight]
  rw [← Category.comp_id f, h, comp_zero]

/-- A nonzero class in `MUP_1 E` makes `E` not even. -/
theorem not_isEvenRingSpectrum_of_degree_one
    (f : (𝟙_ SH)⟦(1 : ℤ)⟧ ⟶ L.obj PeriodicComplexCobordism.ringSpectrum.toMatrixGroupSpectrum ⊗ E)
    (hf : f ≠ 0) : ¬ PeriodicComplexCobordism.IsEvenRingSpectrum S L e σ E :=
  fun h => hf (h 1 odd_one f)

/-- A nonzero class in `MUP_{-1} E` makes `E` not even: negative odd degrees count. -/
theorem not_isEvenRingSpectrum_of_degree_neg_one
    (f : (𝟙_ SH)⟦(-1 : ℤ)⟧ ⟶ L.obj PeriodicComplexCobordism.ringSpectrum.toMatrixGroupSpectrum ⊗ E)
    (hf : f ≠ 0) : ¬ PeriodicComplexCobordism.IsEvenRingSpectrum S L e σ E :=
  fun h => hf (h (-1) ⟨-1, by decide⟩ f)

/-- Through the tie `L(𝕊) ≅ 𝟙`, evenness is the vanishing of `[L(𝕊)⟦n⟧, L(MUP) ⊗ E]`, the odd
stable homotopy groups of `MUP ∧ E` computed on the localized sphere. -/
theorem isEvenRingSpectrum_iff_sphere :
    PeriodicComplexCobordism.IsEvenRingSpectrum S L e σ E ↔ ∀ n : ℤ, Odd n →
      ∀ f : (L.obj S.sphere)⟦n⟧ ⟶
        L.obj PeriodicComplexCobordism.ringSpectrum.toMatrixGroupSpectrum ⊗ E, f = 0 := by
  constructor
  · intro h n hn f
    have h0 := h n hn ((shiftFunctor SH n).map e.inv ≫ f)
    simpa only [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, comp_zero] using congrArg ((shiftFunctor SH n).map e.hom ≫ ·) h0
  · intro h n hn f
    have h0 := h n hn ((shiftFunctor SH n).map e.hom ≫ f)
    simpa only [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, comp_zero] using congrArg ((shiftFunctor SH n).map e.inv ≫ ·) h0

/-- Through both ties (`L(Σ𝕊) ≅ L(𝕊)⟦1⟧ ≅ 𝟙⟦1⟧`), an even `E` has no nonzero map from the
localized suspended sphere `L(Σ𝕊)` to `MUP ∧ E`: `MUP_1 E = π_1(MUP ∧ E) = 0`. -/
theorem isEvenRingSpectrum_susp_sphere (hE : PeriodicComplexCobordism.IsEvenRingSpectrum S L e σ E)
    (f : L.obj (S.susp.obj S.sphere) ⟶
      L.obj PeriodicComplexCobordism.ringSpectrum.toMatrixGroupSpectrum ⊗ E) :
    f = 0 := by
  let i : L.obj (S.susp.obj S.sphere) ≅ (𝟙_ SH)⟦(1 : ℤ)⟧ :=
    σ.app S.sphere ≪≫ (shiftFunctor SH (1 : ℤ)).mapIso e
  rw [← i.hom_inv_id_assoc f, hE 1 odd_one (i.inv ≫ f), comp_zero]

/-- The sphere spectrum is even, reduced to
`π_odd MUP = 0`: through the right unitor and the tie `L(𝕊) ≅ 𝟙`, `𝟙_ SH` is even iff every map
`L(𝕊)⟦n⟧ → L(MUP)` vanishes for odd `n`, i.e. iff the odd stable homotopy groups of `MUP` vanish. -/
theorem isEvenRingSpectrum_unit_iff :
    PeriodicComplexCobordism.IsEvenRingSpectrum S L e σ (𝟙_ SH) ↔ ∀ n : ℤ, Odd n →
      ∀ f : (L.obj S.sphere)⟦n⟧ ⟶
        L.obj PeriodicComplexCobordism.ringSpectrum.toMatrixGroupSpectrum, f = 0 := by
  constructor
  · intro h n hn f
    have h0 := h n hn ((shiftFunctor SH n).map e.inv ≫ f ≫ (ρ_ _).inv)
    have h1 := congrArg (fun k => (shiftFunctor SH n).map e.hom ≫ k ≫ (ρ_ _).hom) h0
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Functor.map_comp_assoc,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, zero_comp, comp_zero]
      using h1
  · intro h n hn g
    have h0 := h n hn ((shiftFunctor SH n).map e.hom ≫ g ≫ (ρ_ _).hom)
    have h1 := congrArg (fun k => (shiftFunctor SH n).map e.inv ≫ k ≫ (ρ_ _).inv) h0
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, zero_comp, comp_zero]
      using h1

end Even

end ThomClass.Sanity

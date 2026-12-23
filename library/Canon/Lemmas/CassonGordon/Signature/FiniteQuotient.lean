/-
The transfer along the quotient by a finite group acting freely on an open piece.
-/
import Canon.Lemmas.CassonGordon.Signature.CompactExtension
import Canon.Lemmas.CassonGordon.Signature.FixedPart
import Canon.Lemmas.CassonGordon.Signature.QuotientCochains
import Canon.Lemmas.CassonGordon.Signature.RestrictedVanishing

/-!
# Finite transfer

Let a finite abelian group `H` act on a closed manifold `P`, freely on an invariant open `W`,
and let `π : W → X` be a local homeomorphism to a closed manifold whose fibres are the orbits.
Pulling back and extending sends the cocycles with compact support in `range π` onto the classes
of `P` supported in `W` and fixed by `H`, multiplying the intersection form by `|H|`: so the
signatures on the two sides agree, also after projecting by a polynomial in compatible maps.

## Main definitions

* `CassonGordon.finiteTransfer`.

## Main results

* `CassonGordon.range_finiteTransfer`, `CassonGordon.selfPairing_finiteTransfer`.
* `CassonGordon.signatureOn_map_aeval_eq`, `CassonGordon.signatureOn_classesIn_range_eq`.
* `CassonGordon.signatureOn_inf_fixedPart_eq_zero`: no cohomology below, no invariant signature.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology Pointwise
  Polynomial QuadraticMap LinearMap.BilinForm

noncomputable section

namespace CassonGordon

section Intertwining

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- A map intertwining two endomorphisms intertwines their polynomials. -/
theorem comp_aeval_eq_aeval_comp {N : Type*} [AddCommGroup N] [Module ℚ N] {φ : M →ₗ[ℚ] N}
    {S : Module.End ℚ M} {T : Module.End ℚ N} (h : φ ∘ₗ S = T ∘ₗ φ) (a : ℚ[X]) :
    φ ∘ₗ aeval S a = aeval T a ∘ₗ φ := by
  refine LinearMap.ext fun x => ?_
  induction a using Polynomial.induction_on generalizing x with
  | C r => simp [Module.algebraMap_end_apply]
  | add p q hp hq => simp_all
  | monomial m r ih =>
    rw [pow_succ, ← mul_assoc, LinearMap.comp_apply, LinearMap.comp_apply,
      map_mul (aeval S) (Polynomial.C r * Polynomial.X ^ m),
      map_mul (aeval T) (Polynomial.C r * Polynomial.X ^ m), aeval_X, aeval_X, Module.End.mul_apply, Module.End.mul_apply, ← LinearMap.comp_apply φ, ih,
      LinearMap.comp_apply, ← LinearMap.comp_apply φ S, h, LinearMap.comp_apply]

end Intertwining

variable {P X H : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P] [TopologicalSpace X]
  [T2Space X] [CommGroup H] [Fintype H] [MulAction H P] [ContinuousConstSMul H P] {W : Set P}

/-- The action on an invariant subset. -/
abbrev invariantAction (hWinv : ∀ h : H, ∀ x ∈ W, h • x ∈ W) : MulAction H ↥W where
  smul h x := ⟨h • x.1, hWinv h x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul H x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

/-- A free open piece with a local homeomorphism to `X` whose fibres are the orbits. -/
structure IsOrbitMap (W : Set P) (π : C(↥W, X)) (H : Type) [Group H] [MulAction H P] : Prop where
  /-- The piece is open. -/
  isOpen : IsOpen W
  /-- The piece is invariant. -/
  mem : ∀ h : H, ∀ x ∈ W, h • x ∈ W
  /-- The action on the piece is free. -/
  free : ∀ h : H, ∀ x ∈ W, h • x = x → h = 1
  /-- The map is a local homeomorphism. -/
  isLocalHomeomorph : IsLocalHomeomorph π
  /-- The fibres are the orbits. -/
  fibre : ∀ x y : ↥W, π x = π y ↔ ∃ h : H, h • (y : P) = x

variable {π : C(↥W, X)}

/-- The map onto the image. -/
def rangeMap (π : C(↥W, X)) : C(↥W, ↥(range π)) :=
  ⟨fun x => ⟨π x, mem_range_self x⟩, π.continuous.subtype_mk _⟩

omit [CompactSpace P] [T2Space X] in
/-- The piece is a quotient covering of its image. -/
theorem IsOrbitMap.isQuotientCoveringMap (hπ : IsOrbitMap W π H) :
    letI := invariantAction hπ.mem
    IsQuotientCoveringMap (rangeMap π) H := by
  let _ := invariantAction hπ.mem
  have hR : IsOpen (range π) := hπ.isLocalHomeomorph.isOpenMap.isOpen_range
  have hsurj : Function.Surjective (rangeMap π) := fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  have hopen : IsOpenMap (rangeMap π) := fun V hV => by
    rw [hR.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen, ← image_comp]
    exact hπ.isLocalHomeomorph.isOpenMap V hV
  refine { toIsQuotientMap := hopen.isQuotientMap (rangeMap π).continuous hsurj,
           continuous_const_smul := fun h =>
             ((continuous_const_smul h).comp continuous_subtype_val).subtype_mk _,
           apply_eq_iff_mem_orbit := fun {x y} => ⟨fun e => ?_, ?_⟩,
           disjoint := fun x => ?_ }
  · obtain ⟨h, hh⟩ := (hπ.fibre x y).1 (congrArg Subtype.val e)
    exact ⟨h, Subtype.ext hh⟩
  · rintro ⟨h, rfl⟩
    exact Subtype.ext ((hπ.fibre _ _).2 ⟨h, rfl⟩)
  · -- separate `x` from its finitely many translates
    choose V V' hV hV' hxV hxV' hdisj using fun h : {h : H // h ≠ 1} =>
      t2_separation (show h.1 • (x : P) ≠ x from fun e => h.2 (hπ.free _ _ x.2 e))
    refine ⟨⋂ h : {h : H // h ≠ 1}, (fun y : ↥W => h.1 • (y : P)) ⁻¹' V h ∩
      Subtype.val ⁻¹' V' h, Filter.iInter_mem.2 fun h => Filter.inter_mem
        (((continuous_const_smul h.1).comp continuous_subtype_val).continuousAt.preimage_mem_nhds
          ((hV h).mem_nhds (hxV h)))
        (continuous_subtype_val.continuousAt.preimage_mem_nhds ((hV' h).mem_nhds (hxV' h))),
      fun h hne => by_contra fun h1 => ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hne
    exact (hdisj ⟨h, h1⟩).ne_of_mem (mem_iInter.1 hy ⟨h, h1⟩).1 (mem_iInter.1 hy' ⟨h, h1⟩).2 rfl

variable {k : ℕ}

/-- The pull-back along `π` of a cocycle with compact support in its image has compact support. -/
theorem IsOrbitMap.cochainMap_mem (hπ : IsOrbitMap W π H) {θ : singularCochain X ℚ k}
    (hθ : θ ∈ compactSupportCocycles (range π) k) :
    singularCochainMap ℚ ℚ k π θ ∈ compactSupportCocycles (univ : Set ↥W) k := by
  let _ := invariantAction hπ.mem
  have : LocallyCompactSpace ↥W := hπ.isOpen.locallyCompactSpace
  have h := cochainMap_quotient_mem hπ.isQuotientCoveringMap
    (restrict_mem_compactSupportCocycles hπ.isLocalHomeomorph.isOpenMap.isOpen_range hθ)
  rwa [← LinearMap.comp_apply, ← singularCochainMap_comp] at h

/-- **The finite transfer**: pull back to `W` and extend. -/
def finiteTransfer (hπ : IsOrbitMap W π H) (k : ℕ) :
    compactSupportCocycles (range π) k →ₗ[ℚ] singularCohomologyB ℚ P ℚ k :=
  classExtension hπ.isOpen k ∘ₗ
    (singularCochainMap ℚ ℚ k π).restrict fun _ hθ => hπ.cochainMap_mem hθ

/-- **The range** is the fixed classes supported in `W`. -/
theorem range_finiteTransfer (hπ : IsOrbitMap W π H) :
    LinearMap.range (finiteTransfer hπ k) =
      classesIn W k ⊓ fixedPart (⊤ : Subgroup H) (cohomologyRep H P k) := by
  let _ := invariantAction hπ.mem
  have hq := hπ.isQuotientCoveringMap
  have hW := hπ.isOpen
  have hR : IsOpen (range π) := hπ.isLocalHomeomorph.isOpenMap.isOpen_range
  have hpre : ∀ h : H, (Homeomorph.smul h : P ≃ₜ P) ⁻¹' W = W := fun h => by
    ext y
    refine ⟨fun hy => ?_, fun hy => hπ.mem h y hy⟩
    have := hπ.mem h⁻¹ _ hy
    rwa [Homeomorph.smul_apply, inv_smul_smul] at this
  have hnat : ∀ (h : H) (φ' : compactSupportCocycles (univ : Set ↥W) k),
      ∃ hm : singularCochainMap ℚ ℚ k (quotientDeck hq h⁻¹) φ'.1 ∈
          compactSupportCocycles (univ : Set ↥W) k,
        cohomologyRep H P k h (classExtension hW k φ') = classExtension hW k ⟨_, hm⟩ := by
    intro h φ'
    obtain ⟨⟨C, hC, -, hφC⟩, hδ⟩ := φ'.2
    have hm : singularCochainMap ℚ ℚ k (quotientDeck hq h⁻¹) φ'.1 ∈
        compactSupportCocycles (univ : Set ↥W) k := by
      refine mem_compactSupportCocycles.2 ⟨⟨quotientDeck hq h '' C,
        hC.image (quotientDeck hq h).continuous, subset_univ _, fun σ hσ => hφC _ fun t ht =>
          hσ t ⟨_, ht, ?_⟩⟩, ?_⟩
      · exact smul_inv_smul h (toMap σ t)
      · rw [← singularCochainMap_singularCoboundary,
          show singularCoboundary ℚ ↥W ℚ k φ'.1 = 0 from hδ, map_zero]
    exact ⟨hm, map_classExtension hW _ (hpre h⁻¹) (quotientDeck hq h⁻¹) (fun _ => rfl) φ' hm⟩
  refine le_antisymm ?_ ?_
  · rintro _ ⟨θ, rfl⟩
    refine ⟨(range_classExtension hW).le ⟨_, rfl⟩, fun h => ?_⟩
    change cohomologyRep H P k (h : H) (classExtension hW k _) = classExtension hW k _
    obtain ⟨hm, he⟩ := hnat (h : H) ((singularCochainMap ℚ ℚ k π).restrict
      (fun _ hθ => hπ.cochainMap_mem hθ) θ)
    rw [he]
    refine congrArg _ (Subtype.ext ?_)
    change singularCochainMap ℚ ℚ k _ (singularCochainMap ℚ ℚ k π θ.1) = _
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
    exact congrArg (fun f => singularCochainMap ℚ ℚ k f θ.1) (ContinuousMap.ext fun y =>
      (hπ.fibre _ y).2 ⟨(h : H)⁻¹, rfl⟩)
  · rintro x ⟨hxW, hxH⟩
    obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hxW
    let φ' : compactSupportCocycles (univ : Set ↥W) k :=
      ⟨_, restrict_mem_compactSupportCocycles hW hφ⟩
    have hφ' : classExtension hW k φ' =
        cocycleClass (show φ ∈ singularCocyclesB ℚ P ℚ k from hφ.2) :=
      classExtension_eq hW φ' hφ rfl
    choose hm he using fun h : H => hnat h⁻¹ φ'
    let ψ : compactSupportCocycles (univ : Set ↥W) k :=
      (Fintype.card H : ℚ)⁻¹ • ∑ h : H, ⟨_, hm h⟩
    have hψ : (ψ : singularCochain ↥W ℚ k) = averageCochain hq k φ'.1 := by
      rw [averageCochain_apply, Submodule.coe_smul, Submodule.coe_sum]
      exact congrArg _ (Finset.sum_congr rfl fun h _ =>
        congrArg (fun g => singularCochainMap ℚ ℚ k (quotientDeck hq g) φ'.1) (inv_inv h))
    have hψx : classExtension hW k ψ =
        cocycleClass (show φ ∈ singularCocyclesB ℚ P ℚ k from hφ.2) := by
      rw [map_smul, map_sum, Finset.sum_congr rfl fun h _ => (he h).symm, hφ',
        Finset.sum_congr rfl fun h _ => show cohomologyRep H P k h⁻¹ _ = _ from
          hxH ⟨h⁻¹, trivial⟩, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ,
        smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
    obtain ⟨θ₀, hθ₀⟩ := exists_cochainMap_quotient_eq hq (φ := (ψ : singularCochain ↥W ℚ k))
      fun g => by rw [hψ]; exact cochainMap_deck_average hq g _
    have hθ₀c : θ₀ ∈ compactSupportCocycles (univ : Set ↥(range π)) k := by
      obtain ⟨⟨C, hC, -, hψC⟩, hδ⟩ := ψ.2
      refine mem_compactSupportCocycles.2 ⟨⟨rangeMap π '' C, hC.image (rangeMap π).continuous,
        subset_univ _, fun σ hσ => ?_⟩, injective_cochainMap_quotient hq ?_⟩
      · obtain ⟨e₀, he₀⟩ := hq.surjective (toMap σ (stdSimplex.vertex 0))
        obtain ⟨τ, hτ, -⟩ := exists_lift_quotient hq σ e₀ he₀
        rw [← hτ]
        exact (congrFun hθ₀ τ).trans (hψC τ fun t ht => hσ t ⟨_, ht, congrArg
          (fun q => toMap q t) hτ⟩)
      · rw [singularCochainMap_singularCoboundary, hθ₀,
          show singularCoboundary ℚ ↥W ℚ k (ψ : singularCochain ↥W ℚ k) = 0 from hδ, map_zero]
    obtain ⟨θ, hθ, hθres⟩ := exists_extendCocycle hR hθ₀c
    refine ⟨⟨θ, hθ⟩, Eq.trans ?_ hψx⟩
    refine congrArg (classExtension hW k) (Subtype.ext ?_)
    change singularCochainMap ℚ ℚ k π θ = _
    rw [← hθ₀, ← hθres, ← LinearMap.comp_apply, ← singularCochainMap_comp]
    rfl

variable {n : ℕ} {OP : singularChain P n → P → Prop} {O : singularChain X n → X → Prop}

omit [T2Space X] in
/-- If the quotient of the piece has no cohomology in the middle degree, the fixed classes
supported in the piece carry no signature. -/
theorem signatureOn_inf_fixedPart_eq_zero (hπ : IsOrbitMap W π H)
    (hsurj : Function.Surjective π) {i : ℕ} [Subsingleton (singularCohomologyB ℚ X ℚ (i + 1))]
    (hOP : IsOrientation OP) (hn : n ≠ 0) (hk : (i + 1) + (i + 1) = n) :
    (Oriented.selfPairing hOP hk).signatureOn
      (classesIn W (i + 1) ⊓ fixedPart (⊤ : Subgroup H) (cohomologyRep H P (i + 1))) = 0 := by
  let _ := invariantAction hπ.mem
  have hq := hπ.isQuotientCoveringMap
  refine Oriented.signatureOn_eq_zero_of_map_eq_zero hOP hn hk hπ.isOpen inf_le_left fun x hx => ?_
  obtain ⟨b, hb⟩ := exists_map_quotient_eq hq
    (c := singularCohomologyB.map ℚ ℚ (i + 1) (subsetInclusion W) x) fun h => by
      have hfx : cohomologyRep H P (i + 1) h⁻¹ x = x := hx.2 ⟨h⁻¹, trivial⟩
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show (subsetInclusion W).comp (quotientDeck hq h) =
          ((Homeomorph.smul h⁻¹⁻¹ : P ≃ₜ P) : C(P, P)).comp (subsetInclusion W) from
            ContinuousMap.ext fun y => by rw [inv_inv]; rfl,
        singularCohomologyB.map_comp, LinearMap.comp_apply]
      exact congrArg _ hfx
  let s : C(X, ↥(range π)) := ⟨fun y => ⟨y, hsurj y⟩, continuous_id.subtype_mk _⟩
  rw [← hb, show rangeMap π = s.comp π from ContinuousMap.ext fun y => rfl,
    singularCohomologyB.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (singularCohomologyB.map ℚ ℚ (i + 1) s b) 0, map_zero]

variable [CompactSpace X]

/-- **The factor.**  The transfer multiplies the form by `|H|`. -/
theorem selfPairing_finiteTransfer (hπ : IsOrbitMap W π H) (hOP : IsOrientation OP)
    (hO : IsOrientation O) (hor : MapsOrientation (subsetInclusion W) (pullbackOrientation π O) OP)
    (hk : k + k = n) (θ θ' : compactSupportCocycles (range π) k) :
    Oriented.selfPairing hOP hk (finiteTransfer hπ k θ) (finiteTransfer hπ k θ') =
      (Fintype.card H : ℚ) * Oriented.selfPairing hO hk
        (cocycleClass (show θ.1 ∈ singularCocyclesB ℚ X ℚ k from θ.2.2))
        (cocycleClass (show θ'.1 ∈ singularCocyclesB ℚ X ℚ k from θ'.2.2)) := by
  let _ := invariantAction hπ.mem
  have hq := hπ.isQuotientCoveringMap
  have : LocallyCompactSpace ↥W := hπ.isOpen.locallyCompactSpace
  have hR : IsOpen (range π) := hπ.isLocalHomeomorph.isOpenMap.isOpen_range
  have heW : IsOpenEmbedding (subsetInclusion W) := hπ.isOpen.isOpenEmbedding_subtypeVal
  have heR : IsOpenEmbedding (subsetInclusion (range π)) := hR.isOpenEmbedding_subtypeVal
  have hOR := hO.pullback (show IsLocalHomeomorph (subsetInclusion (range π)) from
    heR.isLocalHomeomorph)
  -- the orientation pulled back in two steps
  have hor' : MapsOrientation (subsetInclusion W)
      (pullbackOrientation (rangeMap π) (pullbackOrientation (subsetInclusion (range π)) O))
      OP := fun z y ⟨V, hV, hyV, hinj, z', hz', hzz', hO'⟩ =>
    hor z y ⟨V, hV, hyV, fun a ha b hb e => hinj ha hb (Subtype.ext e), z', hz', hzz', by
      have h := mapsOrientation_pullbackOrientation_self hO
        (ι := subsetInclusion (range π)) Subtype.val_injective _ _ hO'
      rwa [← singularChainPush_comp] at h⟩
  obtain ⟨hφ, hφr⟩ := extendCocycle_spec hπ.isOpen
    ((singularCochainMap ℚ ℚ k π).restrict (fun _ hθ => hπ.cochainMap_mem hθ) θ)
  obtain ⟨hψ, hψr⟩ := extendCocycle_spec hπ.isOpen
    ((singularCochainMap ℚ ℚ k π).restrict (fun _ hθ => hπ.cochainMap_mem hθ) θ')
  change Oriented.selfPairing hOP hk (cocycleClass _) (cocycleClass _) = _
  rw [Oriented.selfPairing_mk, Oriented.selfPairing_mk,
    ← Oriented.cupPairing_singularCochainMap_of_isOpenEmbedding heW
      (hOR.pullback hq.isCoveringMap.isLocalHomeomorph) hOP hor' hk hφ.2
      (show _ ∈ compactSupportCocycles (range (subsetInclusion W)) k by
        rw [show range (subsetInclusion W) = W from Subtype.range_val]; exact hψ),
    hφr, hψr,
    ← Oriented.cupPairing_singularCochainMap_of_isOpenEmbedding heR hOR hO
      (mapsOrientation_pullbackOrientation_self hO Subtype.val_injective) hk θ.2.2
      (show _ ∈ compactSupportCocycles (range (subsetInclusion (range π))) k by
        rw [show range (subsetInclusion (range π)) = range π from Subtype.range_val]; exact θ'.2)]
  refine Eq.trans ?_ (cupPairing_quotient hq hOR hk
    (singularCocycleMap ℚ ℚ k (subsetInclusion (range π)) ⟨θ.1, θ.2.2⟩).2
    (restrict_mem_compactSupportCocycles hR θ'.2))
  change _ = Oriented.cupPairing _ univ
    (singularCochainMap ℚ ℚ k (rangeMap π) (singularCochainMap ℚ ℚ k _ θ.1))
    (singularCochainMap ℚ ℚ k (rangeMap π) (singularCochainMap ℚ ℚ k _ θ'.1))
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp, ← LinearMap.comp_apply,
    ← singularCochainMap_comp]
  rfl

omit [CompactSpace X] in
/-- **Naturality.**  The transfer commutes with compatible homeomorphisms. -/
theorem map_finiteTransfer (hπ : IsOrbitMap W π H) (f : X ≃ₜ X) (f' : P ≃ₜ P)
    (hf' : f' ⁻¹' W = W) (fW : C(↥W, ↥W)) (hfW : ∀ y, (fW y : P) = f' y)
    (hfπ : ∀ y, f (π y) = π (fW y)) (θ : compactSupportCocycles (range π) k)
    (hm : singularCochainMap ℚ ℚ k (f : C(X, X)) θ.1 ∈ compactSupportCocycles (range π) k) :
    finiteTransfer hπ k ⟨_, hm⟩ =
      singularCohomologyB.map ℚ ℚ k (f' : C(P, P)) (finiteTransfer hπ k θ) := by
  have he : singularCochainMap ℚ ℚ k fW (singularCochainMap ℚ ℚ k π θ.1) =
      singularCochainMap ℚ ℚ k π (singularCochainMap ℚ ℚ k (f : C(X, X)) θ.1) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
      ← singularCochainMap_comp, show π.comp fW = (f : C(X, X)).comp π from
        ContinuousMap.ext fun y => (hfπ y).symm]
  change classExtension hπ.isOpen k _ =
    singularCohomologyB.map ℚ ℚ k (f' : C(P, P)) (classExtension hπ.isOpen k _)
  rw [map_classExtension hπ.isOpen f' hf' fW hfW
    ((singularCochainMap ℚ ℚ k π).restrict (fun _ hθ => hπ.cochainMap_mem hθ) θ)
    (he ▸ hπ.cochainMap_mem hm)]
  exact congrArg _ (Subtype.ext he.symm)

/-- **The signature of the quotient piece**, after projecting by a polynomial in compatible
homeomorphisms. -/
theorem signatureOn_map_aeval_eq (hπ : IsOrbitMap W π H) (hOP : IsOrientation OP)
    (hO : IsOrientation O) (hor : MapsOrientation (subsetInclusion W) (pullbackOrientation π O) OP)
    (hn : n ≠ 0) (hk : k + k = n) (f : X ≃ₜ X) (f' : P ≃ₜ P) (hf : f ⁻¹' range π = range π)
    (hf' : f' ⁻¹' W = W) (fW : C(↥W, ↥W)) (hfW : ∀ y, (fW y : P) = f' y)
    (hfπ : ∀ y, f (π y) = π (fW y)) (a : ℚ[X]) :
    (Oriented.selfPairing hO hk).signatureOn ((classesIn (range π) k).map
        (aeval (singularCohomologyB.map ℚ ℚ k (f : C(X, X)) : Module.End ℚ _) a)) =
      (Oriented.selfPairing hOP hk).signatureOn
        ((classesIn W k ⊓ fixedPart (⊤ : Subgroup H) (cohomologyRep H P k)).map
          (aeval (singularCohomologyB.map ℚ ℚ k (f' : C(P, P)) : Module.End ℚ _) a)) := by
  have := Oriented.finiteDimensional_middle hO hn hk
  have := Oriented.finiteDimensional_middle hOP hn hk
  have hinv : ∀ θ ∈ compactSupportCocycles (range π) k,
      singularCochainMap ℚ ℚ k (f : C(X, X)) θ ∈ compactSupportCocycles (range π) k := fun θ hθ => by
    have h := singularCochainMap_mem_compactSupportCocycles f hθ
    rwa [hf] at h
  let S : Module.End ℚ (compactSupportCocycles (range π) k) :=
    (singularCochainMap ℚ ℚ k (f : C(X, X))).restrict hinv
  let c : compactSupportCocycles (range π) k →ₗ[ℚ] singularCohomologyB ℚ X ℚ k :=
    ((singularCoboundariesB ℚ X ℚ k).submoduleOf (singularCocyclesB ℚ X ℚ k)).mkQ ∘ₗ
      Submodule.inclusion (fun _ hθ => hθ.2)
  have hcrange : LinearMap.range c = classesIn (range π) k := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨θ, rfl⟩
      exact mk_mem_classesIn θ.2
    · obtain ⟨θ, hθ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
      exact ⟨⟨θ, hθ⟩, rfl⟩
  have hca := comp_aeval_eq_aeval_comp (φ := c) (S := S)
    (T := (singularCohomologyB.map ℚ ℚ k (f : C(X, X)) : Module.End ℚ _))
    (LinearMap.ext fun θ => rfl) a
  have hta := comp_aeval_eq_aeval_comp (φ := finiteTransfer hπ k) (S := S)
    (T := (singularCohomologyB.map ℚ ℚ k (f' : C(P, P)) : Module.End ℚ _))
    (LinearMap.ext fun θ => map_finiteTransfer hπ f f' hf' fW hfW hfπ θ (hinv θ.1 θ.2)) a
  rw [← LinearMap.BilinForm.signatureOn_smul_of_pos (Oriented.selfPairing hO hk) _
    (c := (Fintype.card H : ℚ)) (Nat.cast_pos.2 Fintype.card_pos)]
  refine signatureOn_eq_of_pullback _ _ (p := c ∘ₗ aeval S a)
    (p' := finiteTransfer hπ k ∘ₗ aeval S a) ?_ ?_ fun θ => ?_
  · rw [hca, LinearMap.range_comp, hcrange]
  · rw [hta, LinearMap.range_comp, range_finiteTransfer]
  · exact (selfPairing_finiteTransfer hπ hOP hO hor hk _ _).symm

/-- **The signature of the quotient piece.** -/
theorem signatureOn_classesIn_range_eq (hπ : IsOrbitMap W π H) (hOP : IsOrientation OP)
    (hO : IsOrientation O) (hor : MapsOrientation (subsetInclusion W) (pullbackOrientation π O) OP)
    (hn : n ≠ 0) (hk : k + k = n) :
    (Oriented.selfPairing hO hk).signatureOn (classesIn (range π) k) =
      (Oriented.selfPairing hOP hk).signatureOn
        (classesIn W k ⊓ fixedPart (⊤ : Subgroup H) (cohomologyRep H P k)) := by
  have h := signatureOn_map_aeval_eq hπ hOP hO hor hn hk (Homeomorph.refl X) (Homeomorph.refl P)
    rfl rfl (ContinuousMap.id _) (fun _ => rfl) (fun _ => rfl) 1
  simpa [map_one, Module.End.one_eq_id] using h

end CassonGordon

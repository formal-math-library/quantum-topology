/-
The classes of one half of a glued bounding manifold.
-/
import Canon.Lemmas.BordismPresentation.Signature.Additivity
import Canon.Lemmas.BordismPresentation.Signature.Wall.Classes
import Canon.Lemmas.BordismPresentation.Signature.Wall.Duality
import Canon.Lemmas.Inertia.CommonPullback
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# One half of a glued bounding manifold

A map `j : W → Z` of bounding manifolds, injective and an orientation-preserving local
diffeomorphism in the interior, makes `W` a half of `Z` when an open set `U` inside the image of
the interior contains the image of `W` off a collar, misses the other half `B`, and `A` can be
deformed inside itself into `U`.  Then the classes supported in `U` carry the signature of `W`,
and a class orthogonal to them is exact on `A`.

## Main definitions

* `BordismPresentation.SignatureLayer.IsHalf`.

## Main results

* `BordismPresentation.SignatureLayer.IsHalf.signature_supportedClasses`.
* `BordismPresentation.SignatureLayer.IsHalf.mem_exactClasses`.
* `BordismPresentation.SignatureLayer.IsHalf.restrict`.
-/

open Set Function Module TopologicalSpace AlgebraicTopology Topology BordismB
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- The real cochain of a rational cocycle is a cocycle. -/
theorem singularCoboundary_realCochain_eq_zero {X : Type} [TopologicalSpace X] {n : ℕ}
    {χ : singularCochain X ℚ n} (h : singularCoboundary ℚ X ℚ n χ = 0) :
    singularCoboundary ℝ X ℝ n (realCochain χ) = 0 := by
  rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ, h]
  funext τ
  simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {q : Manifold.Orientation I Q}

/-- The bounding manifold `W` is, through `j`, the half `A` of `Z`, with interior part `U` off
`B`. -/
structure IsHalf (W : Bounding I P o) (Z : Bounding I Q q) (j : W.carrier → Z.carrier)
    (U : Opens Z.carrier) (A B : Set Z.carrier) : Prop where
  continuous : Continuous j
  injective : Injective j
  isLocalDiffeomorphAt : ∀ x, ((𝓡∂ 1).prod I).IsInteriorPoint x →
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j x ∧
      W.orientation.PreservesAt Z.orientation j x
  subset_image : (U : Set Z.carrier) ⊆ j '' ((𝓡∂ 1).prod I).interior W.carrier
  mem_of_notMem_collar : ∀ x, x ∉ W.collar '' {p | Manifold.halfLineCoord p.1 < 1} → j x ∈ U
  disjoint : Disjoint (U : Set Z.carrier) B
  exists_homotopy : ∃ G : C(unitInterval × A, A),
    (∀ x, G (0, x) = x) ∧ ∀ x, (G (1, x) : Z.carrier) ∈ U

namespace IsHalf

variable {W : Bounding I P o} {Z : Bounding I Q q} {j : W.carrier → Z.carrier}
  {U : Opens Z.carrier} {A B : Set Z.carrier}

/-- The points of the interior part are interior points. -/
theorem isInteriorPoint (h : IsHalf W Z j U A B) :
    ∀ y ∈ U, ((𝓡∂ 1).prod I).IsInteriorPoint y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.subset_image hy
  exact ((h.isLocalDiffeomorphAt x hx).1.isInteriorPoint_iff (by simp)).1 hx

/-- The interior part is the image only of interior points. -/
theorem isInteriorPoint_of_mem (h : IsHalf W Z j U A B) {x : W.carrier} (hx : j x ∈ U) :
    ((𝓡∂ 1).prod I).IsInteriorPoint x := by
  obtain ⟨x', hx', he⟩ := h.subset_image hx
  exact h.injective he ▸ hx'

/-- **A class orthogonal to those supported in the interior part is exact on the half.** -/
theorem mem_exactClasses (h : IsHalf W Z j U A B) {z : singularChain Z.carrier (1 + 1 + (1 + 1))}
    (hz : Manifold.IsFundamentalCycle Z.orientation z)
    (x : relativeCohomology ℝ Z.carrier ℝ (((𝓡∂ 1).prod I).boundary Z.carrier) (1 + 1))
    (hx : ∀ y ∈ supportedClasses _ (U : Set Z.carrier) (1 + 1), cupForm hz.2.1 x y = 0) :
    x ∈ exactClasses (((𝓡∂ 1).prod I).boundary Z.carrier) A 1 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨G, h0, h1⟩ := h.exists_homotopy
  refine mem_exactClasses_iff.2 (exists_isVanishingOn_sub_of_forall_cup_eq_zero (q := 1) hz
    (by decide) rfl U h.isInteriorPoint (mem_singularCocycles_iff.1 φ.2.2) (fun χ hχ => ?_) G h0 h1)
  obtain ⟨⟨K, hK, hKU, hχK⟩, hχd⟩ := hχ
  have hv : IsVanishingOn (realCochain χ) Kᶜ := fun σ hσ => by simp [realCochain, hχK σ hσ]
  have hS : realCochain χ ∈
      relativeCocycles ℝ Z.carrier ℝ (((𝓡∂ 1).prod I).boundary Z.carrier) (1 + 1) :=
    ⟨mem_relativeCochains_iff_forall.2 (hv.mono fun y hy hyK =>
      disjoint_left.1 ((𝓡∂ 1).prod I).disjoint_interior_boundary
        (h.isInteriorPoint y (hKU hyK)) hy),
      mem_singularCocycles_iff.2 (singularCoboundary_realCochain_eq_zero hχd)⟩
  exact hx _ (mk_mem_supportedClasses (φ := ⟨_, hS⟩) ⟨K, hK, hKU, hv⟩)

/-- **The classes supported in the interior part carry the signature of the half.** -/
theorem signature_supportedClasses (h : IsHalf W Z j U A B)
    {z : singularChain Z.carrier (1 + 1 + (1 + 1))}
    (hz : Manifold.IsFundamentalCycle Z.orientation z) {s : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s) :
    (sigPos ((cupForm hz.2.1).toQuadraticMap.restrict
        (supportedClasses _ (U : Set Z.carrier) (1 + 1))) : ℤ) -
      sigNeg ((cupForm hz.2.1).toQuadraticMap.restrict
        (supportedClasses _ (U : Set Z.carrier) (1 + 1))) = s := by
  obtain ⟨w, Qw, hw, hQw, rfl⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
  let S := ((𝓡∂ 1).prod I).boundary Z.carrier
  let T := ((𝓡∂ 1).prod I).boundary W.carrier
  let jc : C(W.carrier, Z.carrier) := ⟨j, h.continuous⟩
  let M : Submodule ℝ (relativeCocycles ℝ Z.carrier ℝ S (1 + 1)) :=
    { carrier := {φ | HasCompactSupportIn φ.1 (U : Set Z.carrier)}
      add_mem' := fun a b => a.add b
      zero_mem' := hasCompactSupportIn_zero _ _
      smul_mem' := fun r _ a => a.smul r }
  have hvan : ∀ φ : M, singularCochainMap ℝ ℝ (1 + 1) jc φ.1.1 ∈
      relativeCocycles ℝ W.carrier ℝ T (1 + 1) := by
    rintro ⟨φ, K, hK, hKU, hφK⟩
    refine ⟨mem_relativeCochains_iff_forall.2 ((hφK.singularCochainMap ℝ jc).mono
      fun x hx hxK => disjoint_left.1 ((𝓡∂ 1).prod I).disjoint_interior_boundary
        (h.isInteriorPoint_of_mem (hKU hxK)) hx), mem_singularCocycles_iff.2 ?_⟩
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 φ.2.2, map_zero]
  let r : M →ₗ[ℝ] relativeCocycles ℝ W.carrier ℝ T (1 + 1) :=
    ((singularCochainMap ℝ ℝ (1 + 1) jc).comp
      ((Submodule.subtype _).comp M.subtype)).codRestrict _ hvan
  let p₁ : M →ₗ[ℝ] supportedClasses S (U : Set Z.carrier) (1 + 1) :=
    ((Submodule.mkQ _).comp M.subtype).codRestrict _ fun φ => mk_mem_supportedClasses φ.2
  let p₂ : M →ₗ[ℝ] relativeCohomology ℝ W.carrier ℝ T (1 + 1) := (Submodule.mkQ _).comp r
  have hp₁ : Surjective p₁ := fun ⟨x, hx⟩ => by
    obtain ⟨φ, rfl, hφ⟩ := exists_of_mem_supportedClasses hx
    exact ⟨⟨φ, hφ⟩, rfl⟩
  have hp₂ : Surjective p₂ := by
    intro c
    obtain ⟨φ', rfl, hφ'⟩ := W.exists_isVanishingOn_collar c
    set K : Set W.carrier := (W.collar '' {p | Manifold.halfLineCoord p.1 < 1})ᶜ with hKdef
    have hK : IsCompact K := W.isOpen_collar_lt_one.isClosed_compl.isCompact
    have hjK : IsCompact (jc '' K) := hK.image jc.continuous
    let U' : Set W.carrier := jc ⁻¹' U
    have hU' : IsOpen U' := U.2.preimage jc.continuous
    have hKU' : K ⊆ U' := fun x hx => h.mem_of_notMem_collar x hx
    let v : C(U', W.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
    let ι : C(U', Z.carrier) := jc.comp v
    have hι : IsOpenEmbedding ι := by
      refine .of_continuous_injective_isOpenMap ι.continuous
        (h.injective.comp Subtype.val_injective) (IsOpenMap.of_nhds_le fun x => ?_)
      rw [show (⇑ι : U' → Z.carrier) = j ∘ Subtype.val from rfl, ← Filter.map_map,
        hU'.isOpenEmbedding_subtypeVal.map_nhds_eq]
      exact ((h.isLocalDiffeomorphAt x.1 (h.isInteriorPoint_of_mem x.2)).1.map_nhds_eq').ge
    have hUV : interior (range ι) ∪ interior (jc '' K)ᶜ = univ := by
      rw [hι.isOpen_range.interior_eq, hjK.isClosed.isOpen_compl.interior_eq,
        eq_univ_iff_forall]
      intro y
      by_cases hy : y ∈ jc '' K
      · obtain ⟨x, hx, rfl⟩ := hy
        exact Or.inl ⟨⟨x, hKU' hx⟩, rfl⟩
      · exact Or.inr hy
    have hVpre : ι ⁻¹' (jc '' K)ᶜ = v ⁻¹' Kᶜ := by
      ext x
      exact not_congr h.injective.mem_set_image
    have hφ'K : φ'.1 ∈ relativeCocycles ℝ W.carrier ℝ Kᶜ (1 + 1) :=
      ⟨mem_relativeCochains_iff_forall.2 (by rw [hKdef, compl_compl]; exact hφ'), φ'.2.2⟩
    have hm : MapsTo ι (v ⁻¹' Kᶜ) (jc '' K)ᶜ := fun x hx => hVpre.ge hx
    obtain ⟨c, hc⟩ := (relativeCohomology.bijective_map_excision ℝ ℝ ι hι.isEmbedding
      (jc '' K)ᶜ hUV (1 + 1) (mapsTo_preimage ι _)).2
      (relativeCohomology.map ℝ ℝ (1 + 1) v (hVpre ▸ mapsTo_preimage v Kᶜ)
        (Submodule.Quotient.mk ⟨φ'.1, hφ'K⟩))
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hφK : IsVanishingOn φ.1 (jc '' K)ᶜ := mem_relativeCochains_iff_forall.1 φ.2.1
    have hφS : φ.1 ∈ relativeCocycles ℝ Z.carrier ℝ S (1 + 1) :=
      ⟨mem_relativeCochains_iff_forall.2 (hφK.mono fun y hy ⟨x, hx, hxy⟩ =>
        disjoint_left.1 ((𝓡∂ 1).prod I).disjoint_interior_boundary
          (h.isInteriorPoint y (hxy ▸ hKU' hx)) hy), φ.2.2⟩
    let φM : M := ⟨⟨φ.1, hφS⟩, jc '' K, hjK, image_subset_iff.2 hKU', hφK⟩
    refine ⟨φM, ?_⟩
    have hrK : (r φM).1 ∈ relativeCocycles ℝ W.carrier ℝ Kᶜ (1 + 1) :=
      ⟨mem_relativeCochains_iff_forall.2 ((hφK.singularCochainMap ℝ jc).mono
        fun x hx hxK => hx (h.injective.mem_set_image.1 hxK)), (r φM).2.2⟩
    have hUV' : interior (range v) ∪ interior Kᶜ = univ := by
      rw [show range v = U' from Subtype.range_val, hU'.interior_eq,
        hK.isClosed.isOpen_compl.interior_eq, eq_univ_iff_forall]
      exact fun x => (em (x ∈ K)).imp (fun hx => hKU' hx) id
    have heq := (relativeCohomology.bijective_map_excision ℝ ℝ v IsEmbedding.subtypeVal Kᶜ hUV'
      (1 + 1) (mapsTo_preimage v _)).1
      (a₁ := Submodule.Quotient.mk ⟨(r φM).1, hrK⟩) (a₂ := Submodule.Quotient.mk ⟨φ'.1, hφ'K⟩) (by
        rw [relativeCohomology.map_mk, relativeCohomology.map_mk,
          relativeCohomology.mk_eq_mk_iff]
        rw [relativeCohomology.map_mk, relativeCohomology.map_mk,
          relativeCohomology.mk_eq_mk_iff] at hc
        change singularCochainMap ℝ ℝ (1 + 1) ι φ.1 - singularCochainMap ℝ ℝ (1 + 1) v φ'.1 ∈
          relativeCoboundaries ℝ U' ℝ (ι ⁻¹' (jc '' K)ᶜ) (1 + 1) at hc
        change singularCochainMap ℝ ℝ (1 + 1) v (singularCochainMap ℝ ℝ (1 + 1) jc φ.1) -
          singularCochainMap ℝ ℝ (1 + 1) v φ'.1 ∈
            relativeCoboundaries ℝ U' ℝ (v ⁻¹' Kᶜ) (1 + 1)
        rw [← LinearMap.comp_apply, ← singularCochainMap_comp, ← hVpre]
        exact hc)
    rw [relativeCohomology.mk_eq_mk_iff] at heq
    show Submodule.Quotient.mk (r φM) = _
    rw [relativeCohomology.mk_eq_mk_iff]
    obtain ⟨η, hη, hηd⟩ := mem_relativeCoboundaries_succ_iff.1 heq
    refine mem_relativeCoboundaries_succ_iff.2 ⟨η, mem_relativeCochains_iff_forall.2
      (IsVanishingOn.mono (φ := η) (S := Kᶜ) (mem_relativeCochains_iff_forall.1 hη)
        fun x hx => ?_), hηd⟩
    rw [hKdef, compl_compl]
    exact W.boundary_subset_collar_lt_one hx
  have : FiniteDimensional ℝ (relativeCohomology ℝ Z.carrier ℝ S (1 + 1)) :=
    Z.finiteDimensional_relativeCohomology_boundary 1
  have : FiniteDimensional ℝ (relativeCohomology ℝ W.carrier ℝ T (1 + 1)) :=
    W.finiteDimensional_relativeCohomology_boundary 1
  let Qw' : QuadraticForm ℝ (relativeCohomology ℝ W.carrier ℝ T (1 + 1)) := Qw
  show _ = (sigPos Qw' : ℤ) - sigNeg Qw'
  have key : ((cupForm hz.2.1).toQuadraticMap.restrict
      (supportedClasses S (U : Set Z.carrier) (1 + 1))).comp p₁ =
        Qw'.comp p₂ := by
    ext ⟨φ, hφ⟩
    obtain ⟨K, hK, hKU, hφK⟩ := id hφ
    refine Eq.trans ?_ (hQw (r ⟨φ, hφ⟩)).symm
    show Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℝ ℝ) (1 + 1) (1 + 1) (1 + 1 + (1 + 1)) φ.1 φ.1) z =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) (1 + 1) (1 + 1)
        (1 + 1 + (1 + 1)) (singularCochainMap ℝ ℝ (1 + 1) jc φ.1)
        (singularCochainMap ℝ ℝ (1 + 1) jc φ.1)) w
    rw [← singularCochainMap_cochainCupAux, linearCombination_singularCochainMap_eq (R := ℝ)]
    have hKi : ∀ y ∈ K, ((𝓡∂ 1).prod I).IsInteriorPoint y := fun y hy =>
      h.isInteriorPoint y (hKU hy)
    refine linearCombination_eq_of_forall_isLocalCycleAt hz.1 hK hKi
      (singularChainsIn_mono (fun y hy hyK => disjoint_left.1
        ((𝓡∂ 1).prod I).disjoint_interior_boundary (hKi y hyK) hy) _ hz.2.1) ?_
      (fun y hy => hz.2.2 y (hKi y hy)) (fun y hy => ?_)
      (mem_singularCocycles_iff.1
        (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2.2 φ.2.2))
      (hφK.cochainCupAux_left (LinearMap.mul ℝ ℝ) (1 + 1) _ φ.1)
    · rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ jc (S := T) (T := Kᶜ) (fun x hx hxK =>
        disjoint_left.1 ((𝓡∂ 1).prod I).disjoint_interior_boundary
          (h.isInteriorPoint_of_mem (hKU hxK)) hx) hw.2.1
    · obtain ⟨x, hx, rfl⟩ := h.subset_image (hKU hy)
      exact Manifold.IsLocalCycleAt.push (o' := Z.orientation) hw.1 jc hx (hKi _ hy)
        ((h.isLocalDiffeomorphAt x hx).1.mdifferentiableAt (by simp))
        (h.isLocalDiffeomorphAt x hx).2 (fun x' hx' => h.injective hx') (hw.2.2 x hx)
  have e₁ := @QuadraticForm.sigPos_eq_of_comp_eq ℝ M
    (supportedClasses S (U : Set Z.carrier) (1 + 1))
    (relativeCohomology ℝ W.carrier ℝ T (1 + 1)) _ _ _ _ _ _ _ _ _ _ _ Qw' p₁ p₂ hp₁ hp₂ key
  have e₂ := @QuadraticForm.sigNeg_eq_of_comp_eq ℝ M
    (supportedClasses S (U : Set Z.carrier) (1 + 1))
    (relativeCohomology ℝ W.carrier ℝ T (1 + 1)) _ _ _ _ _ _ _ _ _ _ _ Qw' p₁ p₂ hp₁ hp₂ key
  rw [e₁, e₂]

/-- A half restricts to every open and closed part of the glued manifold. -/
theorem restrict (h : IsHalf W Z j U A B) (V : Opens Z.carrier)
    (hV : IsClosed (V : Set Z.carrier)) :
    IsHalf (W.restrict ⟨j ⁻¹' V, V.2.preimage h.continuous⟩ (hV.preimage h.continuous))
      (Z.restrict V hV) (fun x => ⟨j x.1, x.2⟩)
      ⟨Subtype.val ⁻¹' (U : Set Z.carrier), U.2.preimage continuous_subtype_val⟩
      (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) where
  continuous := (h.continuous.comp continuous_subtype_val).subtype_mk _
  injective _ _ he := Subtype.ext (h.injective (congrArg Subtype.val he :))
  isLocalDiffeomorphAt x hx := by
    obtain ⟨hd, ho⟩ := h.isLocalDiffeomorphAt x.1
      (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.1 hx)
    let W' : Opens W.carrier := ⟨j ⁻¹' V, V.2.preimage h.continuous⟩
    let f : W' → V := fun y => ⟨j y.1, y.2⟩
    have hf : IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ f x :=
      Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
        (Manifold.isLocalDiffeomorph_subtype_val V _)
        ((Manifold.isLocalDiffeomorph_subtype_val W' x).comp _ _ hd)
        ((h.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt
    have h1 : (W.orientation.restrictOpens W').PreservesAt Z.orientation (j ∘ Subtype.val) x :=
      Manifold.Orientation.PreservesAt.comp ho (W.orientation.restrictOpens_preserves W' x)
        (hd.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero x)
    exact ⟨hf, Manifold.Orientation.PreservesAt.of_comp_left
      (Z.orientation.restrictOpens_preserves V _) h1
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (hf.mdifferentiableAt (by simp))⟩
  subset_image := fun y hy => by
    obtain ⟨x, hx, he⟩ := h.subset_image hy
    exact ⟨⟨x, show j x ∈ V from he ▸ y.2⟩,
      ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 hx, Subtype.ext he⟩
  mem_of_notMem_collar x hx := h.mem_of_notMem_collar x.1 fun ⟨p, hp, he⟩ => hx
    ⟨(p.1, ⟨p.2, (W.collar_mem_iff (U := ⟨j ⁻¹' V, V.2.preimage h.continuous⟩)
      (hV.preimage h.continuous) p.1 p.2).1 (he ▸ x.2)⟩), hp, Subtype.ext he⟩
  disjoint := h.disjoint.preimage _
  exists_homotopy := by
    obtain ⟨G, h0, h1⟩ := h.exists_homotopy
    have hstay : ∀ (t : unitInterval) (x : A), (x : Z.carrier) ∈ V →
        (G (t, x) : Z.carrier) ∈ V := fun t x hx => by
      have hc : IsClopen ((fun t => (G (t, x) : Z.carrier)) ⁻¹' V) :=
        IsClopen.preimage ⟨hV, V.2⟩ (continuous_subtype_val.comp
          (G.continuous.comp (continuous_id.prodMk continuous_const)))
      rcases isClopen_iff.1 hc with he | he
      · refine absurd (show (0 : unitInterval) ∈ _ from ?_) (eq_empty_iff_forall_notMem.1 he 0)
        show (G (0, x) : Z.carrier) ∈ V
        rwa [h0]
      · exact eq_univ_iff_forall.1 he t
    let G' : C(unitInterval × ↥(Subtype.val ⁻¹' A : Set V), ↥(Subtype.val ⁻¹' A : Set V)) :=
      ⟨fun p => ⟨⟨(G (p.1, ⟨p.2.1.1, p.2.2⟩) : Z.carrier), hstay _ _ p.2.1.2⟩,
        (G (p.1, ⟨p.2.1.1, p.2.2⟩)).2⟩,
        ((continuous_subtype_val.comp (G.continuous.comp (continuous_fst.prodMk
          ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
            _)))).subtype_mk _).subtype_mk _⟩
    exact ⟨G', fun x => Subtype.ext (Subtype.ext (congrArg Subtype.val (h0 ⟨x.1.1, x.2⟩) :)),
      fun x => h1 _⟩

end IsHalf

end BordismPresentation.SignatureLayer

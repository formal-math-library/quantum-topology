/-
Invariance of the signatures of bounding 4-manifolds under bordism.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.Bordism.BoundingSignature
import Canon.Lemmas.Bordism.SeamSignature
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# The signature weight of a 2-morphism does not depend on the representative

If two bounding 4-manifolds are cobordant along a homeomorphism of their boundaries, corresponding
open and closed parts of them have the same signatures: glued along their common boundary they
form a part of a closed manifold which bounds, so Novikov additivity and Thom's theorem apply
(`BordismB.Bounding.signature_eq_of_seam`).  Hence equivalent representatives of a 2-morphism of
the componentwise-signature bordism bicategory have the same signatures, component by component.

## Main results

* `BordismB.Bounding.IsCobordant.isSignature_iff`: corresponding parts of cobordant bounding
  manifolds have the same signature.
* `BordismB.Bounding.IsCobordant.hasZeroSignature_iff`.
* `BordismB.CSig.TwoClass.hasZeroSignature_mk_iff`: signature weight zero may be read off from
  any representative.
* `BordismB.CSig.TwoClass.isSignature_iff_of_mk_eq_mk`: the total signature is a function of the
  class.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module TopologicalSpace AlgebraicTopology

noncomputable section

namespace BordismB

namespace Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'} {W : Bounding I P o} {W' : Bounding I P' o'}

/-- **Corresponding parts of cobordant bounding manifolds have equal signatures.** -/
theorem IsCobordant.signature_eq (hE : finrank ℝ E = 3) (φ : P ≃ₜ P')
    (h : W.IsCobordant W' φ) {U : Opens W.carrier} (hU : IsClosed (U : Set W.carrier))
    {U' : Opens W'.carrier} (hU' : IsClosed (U' : Set W'.carrier))
    (hUU' : ∀ x, x ∈ W.boundaryPart U ↔ φ x ∈ W'.boundaryPart U') {s s' : ℤ}
    (hs : Manifold.IsSignature 1 (W.orientation.restrictOpens U) s)
    (hs' : Manifold.IsSignature 1 (W'.orientation.restrictOpens U') s') : s = s' := by
  classical
  obtain ⟨V, _, _, _, oV, k, k', ⟨⟨hkc, hkc'⟩, ⟨hki, hki'⟩, ⟨hcov, hagree⟩, hkd, hkd', hseam, -⟩,
    Z, hZ⟩ := h
  have := Z.compactSpace_boundary
  have hiZ : Topology.IsEmbedding fun v : V => Z.collar (Manifold.halfLineMk 0, v) :=
    Z.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkRight _)
  have : T2Space V := hiZ.t2Space
  -- the part of `V` over the two parts
  set D : Set V := k '' U ∪ k' '' U'
  have hDc : Dᶜ = k '' (U : Set W.carrier)ᶜ ∪ k' '' (U' : Set W'.carrier)ᶜ := by
    have hne : ∀ a b, k a = k' b → (a ∈ U ↔ b ∈ U') := by
      intro a b hab
      obtain ⟨y, rfl, rfl⟩ := (hagree a b).1 hab
      exact hUU' y
    ext v
    constructor
    · intro hv
      rcases hcov.ge (mem_univ v) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨a, fun ha => hv (Or.inl ⟨a, ha, rfl⟩), rfl⟩
      · exact Or.inr ⟨b, fun hb => hv (Or.inr ⟨b, hb, rfl⟩), rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) (⟨a', ha', he⟩ | ⟨b', hb', he⟩)
      · exact ha (hki he ▸ ha')
      · exact ha ((hne a b' he.symm).2 hb')
      · exact hb ((hne a' b he).1 ha')
      · exact hb (hki' he ▸ hb')
  have hD : IsClopen D := by
    refine ⟨((hU.isCompact.image hkc).union (hU'.isCompact.image hkc')).isClosed, ?_⟩
    rw [← isClosed_compl_iff, hDc]
    exact ((U.2.isClosed_compl.isCompact.image hkc).union
      (U'.2.isClosed_compl.isCompact.image hkc')).isClosed
  obtain ⟨UZ, hUZ, hUZD⟩ := hZ.exists_opens_preimage_eq hD
  set DV : Opens V := Z.boundaryPart UZ
  have hDV : ∀ v, v ∈ DV ↔ v ∈ D := fun v => Set.ext_iff.1 hUZD v
  have hDVc : IsClosed (DV : Set V) := by
    rw [show (DV : Set V) = D from Set.ext hDV]
    exact hD.isClosed
  have : CompactSpace DV := isCompact_iff_compactSpace.1 hDVc.isCompact
  let kU : C((W.restrict U hU).carrier, DV) :=
    ⟨fun u => ⟨k u.1, (hDV _).2 (Or.inl ⟨u.1, u.2, rfl⟩)⟩,
      (hkc.comp continuous_subtype_val).subtype_mk _⟩
  let kU' : C((W'.restrict U' hU').carrier, DV) :=
    ⟨fun u => ⟨k' u.1, (hDV _).2 (Or.inr ⟨u.1, u.2, rfl⟩)⟩,
      (hkc'.comp continuous_subtype_val).subtype_mk _⟩
  let φU : W.boundaryPart U ≃ₜ W'.boundaryPart U' := φ.subtype hUU'
  have hb : ∀ q : W.carrier, q ∈ ((𝓡∂ 1).prod I).boundary W.carrier ↔
      q ∈ W.collar '' {p | p.1.1 0 = 0} := fun q => by rw [W.boundary_eq]
  have hb' : ∀ q : W'.carrier, q ∈ (W'.collar ∘ Prod.map id φ) '' {p | p.1.1 0 = 0} →
      q ∈ ((𝓡∂ 1).prod I).boundary W'.carrier := by
    rintro _ ⟨p, hp, rfl⟩
    rw [W'.boundary_eq]
    exact ⟨(p.1, φ p.2), hp, rfl⟩
  refine signature_eq_of_seam (W := W.restrict U hU) (W' := W'.restrict U' hU')
    (oV := oV.restrictOpens DV) hE φU kU kU'
    (fun a b he => Subtype.ext (hki (congrArg Subtype.val he)))
    (fun a b he => Subtype.ext (hki' (congrArg Subtype.val he))) ?_ ?_ ?_ ?_ ?_
    (Z.restrict UZ hUZ) ?_ hs hs'
  · refine eq_univ_of_forall fun v => ?_
    rcases (hDV _).1 v.2 with ⟨a, ha, hav⟩ | ⟨b, hb, hbv⟩
    · exact Or.inl ⟨⟨a, ha⟩, Subtype.ext hav⟩
    · exact Or.inr ⟨⟨b, hb⟩, Subtype.ext hbv⟩
  · intro a b
    constructor
    · intro he
      obtain ⟨y, hay, hby⟩ := (hagree a.1 b.1).1 (congrArg Subtype.val he)
      have hy : W.collar (Manifold.halfLineMk 0, y) ∈ U := hay ▸ a.2
      exact ⟨⟨y, hy⟩, Subtype.ext hay, Subtype.ext hby⟩
    · rintro ⟨y, rfl, rfl⟩
      exact Subtype.ext ((hagree _ _).2 ⟨y.1, rfl, rfl⟩)
  · intro w hw
    have hw' : w.1 ∉ W.collar '' {p | p.1.1 0 = 0} := fun hq => hw (by
      show w ∈ ((𝓡∂ 1).prod I).boundary U
      rw [ModelWithCorners.boundary_open]
      exact (hb _).2 hq)
    have hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
        (k ∘ (Subtype.val : U → W.carrier)) w :=
      (Manifold.isLocalDiffeomorph_subtype_val U w).comp _ _ (hkd _ hw').1
    have hl : IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ kU w :=
      Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
        (Manifold.isLocalDiffeomorph_subtype_val DV _) hd kU.continuous.continuousAt
    have hp : (W.orientation.restrictOpens U).PreservesAt oV (k ∘ (Subtype.val : U → W.carrier))
        w :=
      Manifold.Orientation.PreservesAt.comp (hkd _ hw').2
        (W.orientation.restrictOpens_preserves U w) ((hkd _ hw').1.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
    exact ⟨hl, Manifold.Orientation.PreservesAt.of_comp_left (oV.restrictOpens_preserves DV _) hp
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (hl.mdifferentiableAt (by simp))⟩
  · intro w hw
    have hw' : w.1 ∉ (W'.collar ∘ Prod.map id φ) '' {p | p.1.1 0 = 0} := fun hq => hw (by
      show w ∈ ((𝓡∂ 1).prod I).boundary U'
      rw [ModelWithCorners.boundary_open]
      exact hb' _ hq)
    have hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
        (k' ∘ (Subtype.val : U' → W'.carrier)) w :=
      (Manifold.isLocalDiffeomorph_subtype_val U' w).comp _ _ (hkd' _ hw').1
    have hl : IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ kU' w :=
      Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
        (Manifold.isLocalDiffeomorph_subtype_val DV _) hd kU'.continuous.continuousAt
    have hp : ((-W'.orientation).restrictOpens U').PreservesAt oV
        (k' ∘ (Subtype.val : U' → W'.carrier)) w :=
      Manifold.Orientation.PreservesAt.comp (hkd' _ hw').2
        ((-W'.orientation).restrictOpens_preserves U' w)
        ((hkd' _ hw').1.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
    exact ⟨hl, Manifold.Orientation.PreservesAt.of_comp_left (oV.restrictOpens_preserves DV _) hp
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (hl.mdifferentiableAt (by simp))⟩
  · intro x
    set bU := seamBicollar (W.restrict U hU).collar
      ((W'.restrict U' hU').collar ∘ Prod.map id φU) kU kU'
    set b := seamBicollar W.collar (W'.collar ∘ Prod.map id φ) k k'
    have hcomp : Subtype.val ∘ bU = b ∘ Prod.map id Subtype.val := funext fun p => by
      simp only [bU, b, seamBicollar, comp_apply, Prod.map_fst, apply_ite Subtype.val, id]
      rfl
    have hval : Topology.IsOpenEmbedding
        (Prod.map id Subtype.val : ℝ × W.boundaryPart U → ℝ × P) :=
      Topology.IsOpenEmbedding.id.prodMap (W.boundaryPart U).2.isOpenEmbedding_subtypeVal
    refine (map_le_map_iff Subtype.val_injective).1 ?_
    rw [map_map, hcomp, ← map_map, hval.map_nhds_eq,
      show map Subtype.val (𝓝 (bU (0, x))) = 𝓝 (bU (0, x)).1 from
        DV.2.isOpenEmbedding_subtypeVal.map_nhds_eq _]
    exact ((congrArg 𝓝 (congrFun hcomp (0, x))).trans (hseam x.1).map_nhds_eq'.symm).le
  · intro μ hμ
    let μ' : V → ℚ := fun v => if hv : v ∈ DV then μ ⟨v, hv⟩ else 0
    have hμ' : IsLocallyConstant μ' := (IsLocallyConstant.iff_eventually_eq _).2 fun v => by
      by_cases hv : v ∈ DV
      · have he := (IsLocallyConstant.iff_eventually_eq _).1 hμ ⟨v, hv⟩
        rw [← DV.2.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨v, hv⟩, eventually_map]
        exact he.mono fun y hy => by simp [μ', hy, hv, y.2]
      · exact eventually_of_mem (hDVc.isOpen_compl.mem_nhds hv) fun y hy => by
          simp [μ', hv, show y ∉ DV from hy]
    obtain ⟨ν, hν, hνμ⟩ := hZ.exists_isLocallyConstant hμ'
    refine ⟨ν ∘ Subtype.val, hν.comp_continuous continuous_subtype_val, fun v => ?_⟩
    exact (hνμ v.1).trans (dif_pos v.2)

/-- **Corresponding parts of cobordant bounding manifolds have the same signatures.** -/
theorem IsCobordant.isSignature_iff (hE : finrank ℝ E = 3) (φ : P ≃ₜ P')
    (h : W.IsCobordant W' φ) {U : Opens W.carrier} (hU : IsClosed (U : Set W.carrier))
    {U' : Opens W'.carrier} (hU' : IsClosed (U' : Set W'.carrier))
    (hUU' : ∀ x, x ∈ W.boundaryPart U ↔ φ x ∈ W'.boundaryPart U') {s : ℤ} :
    Manifold.IsSignature 1 (W.orientation.restrictOpens U) s ↔
      Manifold.IsSignature 1 (W'.orientation.restrictOpens U') s := by
  constructor
  · intro hs
    obtain ⟨s', hs'⟩ := W'.exists_isSignature_restrictOpens hE U' hU'
    rwa [h.signature_eq hE φ hU hU' hUU' hs hs']
  · intro hs'
    obtain ⟨t, ht⟩ := W.exists_isSignature_restrictOpens hE U hU
    rwa [← h.signature_eq hE φ hU hU' hUU' ht hs']

/-- Cobordant componentwise bounding manifolds both have signature zero on every component, or
neither has. -/
theorem IsCobordant.hasZeroSignature_iff (hE : finrank ℝ E = 3) (φ : P ≃ₜ P')
    (h : W.IsCobordant W' φ)
    (hW : IsComponentwise fun x => W.collar (Manifold.halfLineMk 0, x))
    (hW' : IsComponentwise fun x => W'.collar (Manifold.halfLineMk 0, x)) :
    W.HasZeroSignature ↔ W'.HasZeroSignature := by
  constructor
  · intro h0 U' hU'
    have hA : IsClopen (φ ⁻¹' (W'.boundaryPart U' : Set P')) :=
      IsClopen.preimage ⟨hU'.preimage (W'.isOpenEmbedding_collar.continuous.comp
        (continuous_const.prodMk continuous_id)), (W'.boundaryPart U').2⟩ φ.continuous
    obtain ⟨U, hU, hUA⟩ := hW.exists_opens_preimage_eq hA
    exact (h.isSignature_iff hE φ hU hU' fun x => Set.ext_iff.1 hUA x).1 (h0 U hU)
  · intro h0 U hU
    have hA : IsClopen (φ.symm ⁻¹' (W.boundaryPart U : Set P)) :=
      IsClopen.preimage ⟨hU.preimage (W.isOpenEmbedding_collar.continuous.comp
        (continuous_const.prodMk continuous_id)), (W.boundaryPart U).2⟩ φ.symm.continuous
    obtain ⟨U', hU', hUA⟩ := hW'.exists_opens_preimage_eq hA
    refine (h.isSignature_iff hE φ hU hU' fun x => ?_).2 (h0 U' hU')
    refine Iff.trans ?_ (Set.ext_iff.1 hUA (φ x)).symm
    rw [mem_preimage, φ.symm_apply_apply]
    rfl

end Bounding

namespace CSig

variable {A B : Obj} {f g : Hom A B}

/-- The model of the closed-up 3-manifolds has dimension 3. -/
theorem finrank_closedModel :
    finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (1 + 1))) = 3 := by
  simp

/-- Equivalent representatives of a 2-morphism have signature weight zero together. -/
theorem TwoHom.Equiv.hasZeroSignature_iff {x y : TwoHom f g} (h : x.Equiv y) :
    x.bounding.HasZeroSignature ↔ y.bounding.HasZeroSignature := by
  obtain ⟨ψ, φ, -, -, hc⟩ := h
  exact hc.hasZeroSignature_iff finrank_closedModel φ.toHomeomorph x.componentwise y.componentwise

/-- Equivalent representatives of a 2-morphism have the same total signature. -/
theorem TwoHom.Equiv.isSignature_top_iff {x y : TwoHom f g} (h : x.Equiv y) {s : ℤ} :
    Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) s ↔
      Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens ⊤) s := by
  obtain ⟨ψ, φ, -, -, hc⟩ := h
  exact hc.isSignature_iff (U := ⊤) (U' := ⊤) finrank_closedModel φ.toHomeomorph isClosed_univ
    isClosed_univ fun _ => ⟨fun _ => trivial, fun _ => trivial⟩

namespace TwoClass

/-- **Signature weight zero may be read off from any representative of a class.** -/
theorem hasZeroSignature_mk_iff (x : TwoHom f g) :
    (mk x).HasZeroSignature ↔ x.bounding.HasZeroSignature := by
  refine ⟨?_, fun h => ⟨x, rfl, h⟩⟩
  rintro ⟨y, hy, h⟩
  have he := Quot.eqvGen_exact hy
  suffices ∀ a b : TwoHom f g, Relation.EqvGen TwoHom.Equiv a b →
      (a.bounding.HasZeroSignature ↔ b.bounding.HasZeroSignature) from (this y x he).1 h
  intro a b hab
  induction hab with
  | rel a b hab => exact hab.hasZeroSignature_iff
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- Representatives of one class have the same total signature. -/
theorem isSignature_iff_of_mk_eq_mk {x y : TwoHom f g} (hxy : mk x = mk y) {s : ℤ} :
    Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) s ↔
      Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens ⊤) s := by
  suffices ∀ a b : TwoHom f g, Relation.EqvGen TwoHom.Equiv a b →
      (Manifold.IsSignature 1 (a.bounding.orientation.restrictOpens ⊤) s ↔
        Manifold.IsSignature 1 (b.bounding.orientation.restrictOpens ⊤) s) from
    this x y (Quot.eqvGen_exact hxy)
  intro a b hab
  induction hab with
  | rel a b hab => exact hab.isSignature_top_iff
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

end TwoClass

end CSig

end BordismB

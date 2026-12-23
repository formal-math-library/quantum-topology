import Canon.Lemmas.ComplementaryLemmas.InstantonCategory.CylinderData

/-!
# Bundle data on a cylinder over a cover with four sheets

Singular bundle data on a cylinder pull back to the space in which the surface is replaced by two
copies of its double cover. The result has all the properties of singular bundle data but one: the
cover has four sheets.

## Main result

* `ComplementaryLemmas.exists_fourSheetedData`
-/

open Set Topology MulOpposite InstantonFloer

namespace ComplementaryLemmas

/-- Two local homeomorphisms to one space are a local homeomorphism together. -/
theorem isLocalHomeomorph_sumElim {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A → C} {g : B → C} (hf : IsLocalHomeomorph f)
    (hg : IsLocalHomeomorph g) : IsLocalHomeomorph (Sum.elim f g) := by
  rintro (a | b)
  · exact IsLocalHomeomorphOn.of_comp_right (g := Sum.elim f g) (f := Sum.inl) (s := univ)
      hf.isLocalHomeomorphOn IsOpenEmbedding.inl.isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨a, trivial, rfl⟩
  · exact IsLocalHomeomorphOn.of_comp_right (g := Sum.elim f g) (f := Sum.inr) (s := univ)
      hg.isLocalHomeomorphOn IsOpenEmbedding.inr.isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨b, trivial, rfl⟩

section Pullback

variable {B B' : Type} [TopologicalSpace B] [TopologicalSpace B'] {P : SO3Bundle B} {Q : Set P.E}
  (F : C(B', B))

/-- The part of the base with frames in a reduction pulls back to an open set. -/
theorem isOpen_proj_pullback (h : IsOpen (P.proj '' Q)) :
    IsOpen ((P.pullback F).proj '' {q | q.1.2 ∈ Q}) := by
  suffices h' : (P.pullback F).proj '' {q | q.1.2 ∈ Q} = F ⁻¹' (P.proj '' Q) from
    h' ▸ h.preimage F.continuous
  refine Set.ext fun x => ⟨?_, fun ⟨y, hy, h⟩ => ⟨⟨(x, y), h⟩, hy, rfl⟩⟩
  rintro ⟨q, hq, rfl⟩
  exact ⟨q.1.2, hq, q.2⟩

/-- Local frames in a reduction pull back. -/
theorem exists_localFrame_pullback {x : (P.pullback F).E}
    (h : ∃ U ∈ 𝓝 (P.proj x.1.2), ∃ τ : U × SO3 → P.E, IsOpenEmbedding τ ∧
        (∀ w g, P.proj (τ (w, g)) = w) ∧ (∀ w g k, τ (w, g * k) = op k • τ (w, g)) ∧
        (∀ y, P.proj y ∈ U → y ∈ range τ) ∧ ∀ w g, τ (w, g) ∈ Q ↔ g ∈ lineStabilizer) :
    ∃ U ∈ 𝓝 ((P.pullback F).proj x), ∃ τ : U × SO3 → (P.pullback F).E, IsOpenEmbedding τ ∧
        (∀ w g, (P.pullback F).proj (τ (w, g)) = w) ∧
        (∀ w g k, τ (w, g * k) = op k • τ (w, g)) ∧
        (∀ y, (P.pullback F).proj y ∈ U → y ∈ range τ) ∧
        ∀ w g, τ (w, g) ∈ {q : (P.pullback F).E | q.1.2 ∈ Q} ↔ g ∈ lineStabilizer := by
  have hxF : P.proj x.1.2 = F x.1.1 := x.2
  obtain ⟨U, hU, τ, hτ, hτP, hτe, hτU, hτQ⟩ := h
  have hUo : IsOpen U := by
    convert P.isOpenMap_proj _ hτ.isOpen_range
    refine Set.ext fun u => ⟨fun hu => ⟨_, mem_range_self (⟨u, hu⟩, 1), hτP _ _⟩, ?_⟩
    rintro ⟨_, ⟨⟨u, g⟩, rfl⟩, rfl⟩
    exact hτP u g ▸ u.2
  refine ⟨F ⁻¹' U, (hUo.preimage F.continuous).mem_nhds
      (show F x.1.1 ∈ U from hxF ▸ mem_of_mem_nhds hU),
    fun q => ⟨(q.1, τ (U.restrictPreimage F q.1, q.2)), hτP _ _⟩,
    isOpenEmbedding_pullback (f := F) Subtype.val_injective
      (hUo.preimage F.continuous).isOpenEmbedding_subtypeVal F.continuous.restrictPreimage hτ hτP
      fun _ => rfl,
    fun _ _ => rfl, fun w g k => Subtype.ext (Prod.ext rfl (hτe _ _ _)), ?_, fun w g => hτQ _ _⟩
  rintro ⟨⟨x', y⟩, hy⟩ hx'
  obtain ⟨⟨u, g⟩, rfl⟩ := hτU y (hy ▸ hx')
  exact ⟨(⟨x', hx'⟩, g), Subtype.ext (Prod.ext rfl (congrArg (fun u => τ (u, g))
    (Subtype.ext (hy.symm.trans (hτP u g)))))⟩

end Pullback

section Fold

variable {X E : Type} {K : Set X} (p : E → K)

/-- Two copies of a cover. -/
abbrev fourSheets : E ⊕ E → K := Sum.elim p p

/-- The map of doubled spaces that folds the two copies. -/
def foldDouble : NonHausdorffDouble K (fourSheets p) → NonHausdorffDouble K p :=
  doubledMap _ p id (Sum.elim id id) fun _ => id

/-- The map of doubled spaces that takes the first copy. -/
def firstCopy : NonHausdorffDouble K p → NonHausdorffDouble K (fourSheets p) :=
  doubledMap p _ id Sum.inl fun _ => id

/-- The first copy is folded back onto the doubled space. -/
theorem foldDouble_firstCopy (q : NonHausdorffDouble K p) : foldDouble p (firstCopy p q) = q := by
  obtain ⟨x | e, hq⟩ := q <;> rfl

/-- The map to the first copy lies over the identity. -/
theorem proj_firstCopy (q : NonHausdorffDouble K p) : (firstCopy p q).proj = q.proj := by
  obtain ⟨x | e, hq⟩ := q <;> rfl

variable [TopologicalSpace X] [TopologicalSpace E]

/-- Folding the two copies is continuous. -/
theorem continuous_foldDouble : Continuous (foldDouble p) := by
  refine continuous_doubledMap continuous_id (continuous_id.sumElim continuous_id) (fun _ => .rfl)
    (fun e => ?_) fun x e h => ⟨.inl e, Subtype.ext h, rfl⟩
  rcases e with e | e <;> rfl

variable {p} in
/-- The map to the first copy is continuous if the subset is closed. -/
theorem continuous_firstCopy (hK : IsClosed K) (hp : IsOpenMap p) : Continuous (firstCopy p) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, hU, hV, hpV, rfl⟩
  obtain ⟨U', hU', hpU'⟩ := isOpen_induced_iff.1 (hp _ (hV.preimage continuous_inl))
  have h : firstCopy p ⁻¹' {y | Sum.elim (· ∈ U) (· ∈ V) y.toSum} =
      {y | Sum.elim (· ∈ U \ K) (· ∈ (∅ : Set E)) y.toSum} ∪
        {y | Sum.elim (· ∈ U ∩ U') (· ∈ Sum.inl ⁻¹' V) y.toSum} := by
    ext ⟨x | e, hq⟩
    · exact ⟨fun hx => .inl ⟨hx, hq x rfl⟩, fun h => h.elim (·.1) (·.1)⟩
    · exact ⟨.inr, fun h => h.resolve_left id⟩
  rw [h]
  refine (SingularInstanton.isOpen_setOf_elim p (hU.sdiff hK) isOpen_empty ?_).union
    (SingularInstanton.isOpen_setOf_elim p (hU.inter hU') (hV.preimage continuous_inl) ?_)
  · rw [image_empty]
    exact (eq_empty_of_forall_notMem fun x hx => hx.2 x.2).symm
  · rw [preimage_inter, hpU', eq_comm, inter_eq_right]
    rintro _ ⟨e, he, rfl⟩
    exact hpV ▸ mem_image_of_mem (fourSheets p) he

variable {p}

/-- Two copies of a double cover have four sheets. -/
theorem card_fourSheets (hp : IsDoubleCover p) (x : K) : Nat.card (fourSheets p ⁻¹' {x}) = 4 := by
  have h : Nat.card (p ⁻¹' {x}) = 2 := hp.card_fiber x
  have : Finite (p ⁻¹' {x}) := Nat.finite_of_card_ne_zero (by omega)
  let e : fourSheets p ⁻¹' {x} ≃ (p ⁻¹' {x} : Set E) ⊕ (p ⁻¹' {x} : Set E) := Equiv.subtypeSum
  rw [Nat.card_congr e, Nat.card_sum, h]

/-- The standard form of a bundle is one of its pull-back to two copies of the cover. -/
theorem HasStandardForm.fourSheets {D : Type} [TopologicalSpace D]
    {P : SO3Bundle (NonHausdorffDouble K p)} {Q : Set P.E} (hp : IsLocalHomeomorph p) {x : X}
    (h : HasStandardForm D P Q x) :
    HasStandardForm D (P.pullback ⟨foldDouble p, continuous_foldDouble p⟩) {q | q.1.2 ∈ Q} x := by
  obtain ⟨φ, hφ, ht, hφK, s, hs, hne, hps, τ, hτ, hτP, hτe, hτQ, hτc⟩ := h
  have hcc (b : Bool) (q : D × ℂ) : foldDouble p (sheetChart (ComplementaryLemmas.fourSheets p) φ hφK
      (fun d => .inl (s b d)) q) = sheetChart p φ hφK (s b) q := by
    refine NonHausdorffDouble.ext_toSum ?_
    change Sum.map id _ (sheetChart _ _ _ _ q).toSum = _
    by_cases hq : q.2 = 0
    · rw [sheetChart_toSum_of_eq hq, sheetChart_toSum_of_eq hq]
      rfl
    · rw [sheetChart_toSum_of_ne hq, sheetChart_toSum_of_ne hq]
      rfl
  refine ⟨φ, hφ, ht, hφK, fun b d => .inl (s b d), fun b => continuous_inl.comp (hs b),
    fun d h => hne d (Sum.inl_injective h), hps,
    fun b q => ⟨(sheetChart _ φ hφK _ q.1, τ b q), (hτP _ _ _).trans (hcc b _).symm⟩, fun b => ?_,
    fun _ _ _ => rfl, fun b q g k => ?_, fun b q g => hτQ b _ g, fun q g hq => ?_⟩
  · exact isOpenEmbedding_pullback (c := sheetChart p φ hφK (s b)) (g := id)
      (isOpenEmbedding_sheetChart hp hφ (hs b) (hps b)).injective
      (isOpenEmbedding_sheetChart (isLocalHomeomorph_sumElim hp hp) hφ
        (continuous_inl.comp (hs b)) (hps b)) continuous_id (hτ b) (hτP b) (hcc b)
  · exact Subtype.ext (Prod.ext rfl (hτe b _ g k))
  · refine Subtype.ext (Prod.ext (NonHausdorffDouble.ext_toSum ?_) (hτc _ _ hq))
    exact (sheetChart_toSum_of_ne (hφ := hφK) hq).trans (sheetChart_toSum_of_ne (hφ := hφK) hq).symm

end Fold

/-- On a cylinder there are data with all properties of singular bundle data, but over a cover of
the surface with four sheets. -/
theorem exists_fourSheetedData {Y : Type} [TopologicalSpace Y] {K : Set Y} (hK : IsClosed K)
    (Z : SingularBundleData Y K) {W : Type} [TopologicalSpace W] (h : W ≃ₜ Y × Icc (0 : ℝ) 1)
    {S : Set W} (hS : S = {w | (h w).1 ∈ K}) :
    ∃ (Δ : Type) (_ : TopologicalSpace Δ) (cover : Δ → S)
      (P : SO3Bundle (NonHausdorffDouble S cover)) (Q : Set P.E),
      (∀ x, Nat.card (cover ⁻¹' {x}) = 4) ∧ IsOpen (P.proj '' Q) ∧
      (∀ x ∈ Q, ∀ k : SO3, op k • x ∈ Q ↔ k ∈ lineStabilizer) ∧
      (∀ x ∈ Q, ∃ U ∈ 𝓝 (P.proj x), ∃ τ : U × SO3 → P.E, IsOpenEmbedding τ ∧
        (∀ w g, P.proj (τ (w, g)) = w) ∧ (∀ w g k, τ (w, g * k) = op k • τ (w, g)) ∧
        (∀ y, P.proj y ∈ U → y ∈ range τ) ∧ ∀ w g, τ (w, g) ∈ Q ↔ g ∈ lineStabilizer) ∧
      (∀ x ∈ S, HasStandardForm (ℝ × ℝ) P Q x ∨ HasStandardForm (ℝ × Ici (0 : ℝ)) P Q x) ∧
      ∃ Φ : Icc (0 : ℝ) 1 → Z.bundle.E → P.E,
        ∀ t, IsBundleDataMap Z.bundle Z.reduction P Q univ (fun y => h.symm (y, t)) (Φ t) := by
  have hSc : IsClosed S := hS ▸ hK.preimage (continuous_fst.comp h.continuous)
  obtain ⟨Δ, _, cover, P, Q, hc, hQo, hQ, hτ, hx, Φ, -, hΦ, -⟩ := exists_cylinderData Z h hS
  have hcl := hc.isCoveringMap.isLocalHomeomorph
  refine ⟨_, inferInstance, fourSheets cover,
    P.pullback ⟨foldDouble cover, continuous_foldDouble _⟩, {q | q.1.2 ∈ Q}, card_fourSheets hc,
    isOpen_proj_pullback _ hQo, fun x hx k => hQ _ hx k,
    fun x hx => exists_localFrame_pullback _ (hτ _ hx),
    fun x h => (hx x h).imp (.fourSheets hcl) (.fourSheets hcl),
    fun t q => ⟨(firstCopy cover (P.proj (Φ t q)), Φ t q), (foldDouble_firstCopy _ _).symm⟩,
    fun t => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hΦ t
  have h1 : Continuous (Φ t) := continuousOn_univ.1 h1
  exact ⟨((((continuous_firstCopy hSc hcl.isOpenMap).comp (P.continuous_proj.comp h1)).prodMk
      h1).subtype_mk _).continuousOn,
    fun g q hq => Subtype.ext (Prod.ext (congrArg (firstCopy cover) ((congrArg P.proj
      (h2 g q hq)).trans (P.proj_smul _ _))) (h2 g q hq)),
    fun q hq => (proj_firstCopy _ _).trans (h3 q hq),
    fun q q' hq hq' h => h4 q q' hq hq' (congrArg (fun z => z.1.2) h), h5⟩

end ComplementaryLemmas

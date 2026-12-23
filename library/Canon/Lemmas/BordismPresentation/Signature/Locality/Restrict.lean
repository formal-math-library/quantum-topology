/-
The four quarters of an open and closed part.
-/
import Canon.Lemmas.BordismPresentation.Signature.Locality.Quarters
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThickeningRetraction
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# Four quarters restricted to a part

An open and closed part of a manifold made of four quarters is made of the parts of the quarters
in it, so its signature is the sum of the differences of their signatures.

## Main results

* `BordismPresentation.SignatureLayer.IsFourQuarters.signatureIn_part_eq`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module AlgebraicTopology BordismB TopologicalSpace
open BordismPresentation.Signature (HasOutwardRetraction)

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {P' : Type} [TopologicalSpace P'] [ChartedSpace H P']
  [IsManifold I ∞ P'] {o' : Manifold.Orientation I P'}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {p : Manifold.Orientation I Q} {Q' : Type} [TopologicalSpace Q'] [ChartedSpace H Q']
  [IsManifold I ∞ Q'] {p' : Manifold.Orientation I Q'}
  {V : Type} [TopologicalSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V] [IsManifold ((𝓡∂ 1).prod I) ∞ V]
  {W : Bounding I P o} {W' : Bounding I P' o'} {Y : Bounding I Q p} {Y' : Bounding I Q' p'}
  {φ : P ≃ₘ^∞⟮I, I⟯ P'} {ψ : Q ≃ₘ^∞⟮I, I⟯ Q'} {S : Set P} {T : Set Q}
  {oV : Manifold.Orientation ((𝓡∂ 1).prod I) V}

/-- A map to `V` which keeps the orientations on the interior does so from a part to a part. -/
theorem IsOrientedOnCore.restrict {oW : Manifold.Orientation ((𝓡∂ 1).prod I) W.carrier}
    {a : C(W.carrier, V)} (h : IsOrientedOnCore W oW oV a) {U : Opens W.carrier}
    (hU : IsClosed (U : Set W.carrier)) {D : Opens V} (aD : C(U, D))
    (haD : ∀ w : U, (aD w : V) = a w) :
    IsOrientedOnCore (W.restrict U hU) (oW.restrictOpens U) (oV.restrictOpens D) aD := by
  intro w hw
  have hw' : (w : U).1 ∈ W.core := fun hb => hw (by
    show w ∈ ((𝓡∂ 1).prod I).boundary U
    rw [ModelWithCorners.boundary_open]
    exact hb)
  obtain ⟨hd, ho⟩ := h _ hw'
  have hfun : Subtype.val ∘ aD = a ∘ (Subtype.val : U → W.carrier) := funext haD
  have hd' : IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (Subtype.val ∘ aD) w :=
    hfun ▸ (Manifold.isLocalDiffeomorph_subtype_val U w).comp _ _ hd
  have hl : IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ aD w :=
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val D _) hd' aD.continuous.continuousAt
  have hp : (oW.restrictOpens U).PreservesAt oV (Subtype.val ∘ aD) w :=
    hfun ▸ Manifold.Orientation.PreservesAt.comp ho (oW.restrictOpens_preserves U w)
      (hd.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
  exact ⟨hl, Manifold.Orientation.PreservesAt.of_comp_left (oV.restrictOpens_preserves D _) hp
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
    (hl.mdifferentiableAt (by simp))⟩

/-- The reversed orientation of a part is the part of the reversed orientation. -/
theorem restrictOpens_neg (oW : Manifold.Orientation ((𝓡∂ 1).prod I) W.carrier)
    (U : Opens W.carrier) : (-oW).restrictOpens U = -(oW.restrictOpens U) :=
  Manifold.Orientation.ext fun w => by
    rw [Manifold.Orientation.restrictOpens_toFun, Manifold.Orientation.neg_toFun,
      Manifold.Orientation.neg_toFun, Manifold.Orientation.restrictOpens_toFun]
    rfl

omit [FiniteDimensional ℝ E] [ChartedSpace H P] [IsManifold I ∞ P] in
/-- The closure of a complement in an open part is computed in the whole. -/
theorem closure_preimage_compl_eq (A : Opens P) (S : Set P) :
    closure (Subtype.val ⁻¹' S : Set A)ᶜ = Subtype.val ⁻¹' closure Sᶜ :=
  (A.2.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val Sᶜ).symm

/-- A homotopy from the identity keeps the points of an open and closed set in it. -/
theorem homotopy_mem_iff_of_isClopen {X : Type} [TopologicalSpace X] {A : Set X} (hA : IsClopen A)
    (γ : C(unitInterval, X)) (τ : unitInterval) : γ τ ∈ A ↔ γ 0 ∈ A := by
  rcases isClopen_iff.1 (hA.preimage γ.continuous) with h | h
  · exact iff_of_false (fun hτ => eq_empty_iff_forall_notMem.1 h τ hτ)
      fun h0 => eq_empty_iff_forall_notMem.1 h 0 h0
  · exact iff_of_true (eq_univ_iff_forall.1 h τ) (eq_univ_iff_forall.1 h 0)

namespace IsFourQuarters

variable {a : C(W.carrier, V)} {a' : C(W'.carrier, V)} {b : C(Y.carrier, V)}
  {b' : C(Y'.carrier, V)}

/-- **Locality for a part of four quarters.** -/
theorem signatureIn_part_eq [T2Space V] (h : IsFourQuarters W W' Y Y' φ ψ S T oV a a' b b')
    (hE : finrank ℝ E = 3) (D : Opens V) [CompactSpace D]
    (hO : IsOrientation fun (z : singularChain D 4) x =>
      Manifold.IsLocalCycleAt (oV.restrictOpens D) z x)
    (hV : ∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v)
    {U₁ : Opens W.carrier} (hU₁ : IsClosed (U₁ : Set W.carrier)) (ha : ∀ w, w ∈ U₁ ↔ a w ∈ D)
    {U₁' : Opens W'.carrier} (hU₁' : IsClosed (U₁' : Set W'.carrier))
    (ha' : ∀ w, w ∈ U₁' ↔ a' w ∈ D)
    {U₂ : Opens Y.carrier} (hU₂ : IsClosed (U₂ : Set Y.carrier)) (hb : ∀ y, y ∈ U₂ ↔ b y ∈ D)
    {U₂' : Opens Y'.carrier} (hU₂' : IsClosed (U₂' : Set Y'.carrier))
    (hb' : ∀ y, y ∈ U₂' ↔ b' y ∈ D)
    (hP : ∀ x, x ∈ W.boundaryPart U₁ ↔ φ x ∈ W'.boundaryPart U₁')
    (hQ : ∀ q, q ∈ Y.boundaryPart U₂ ↔ ψ q ∈ Y'.boundaryPart U₂')
    (Φ : C(unitInterval × P, P)) (hΦ0 : ∀ x, Φ (0, x) = x)
    (hΦ : ∀ τ, ∀ x ∈ closure Sᶜ, Φ (τ, x) ∈ closure Sᶜ) (hΦ1 : ∀ x ∈ closure Sᶜ, Φ (1, x) ∉ S)
    (hT : HasOutwardRetraction T) {sW sW' sY sY' : ℤ}
    (hsW : Manifold.IsSignature 1 (W.orientation.restrictOpens U₁) sW)
    (hsW' : Manifold.IsSignature 1 (W'.orientation.restrictOpens U₁') sW')
    (hsY : Manifold.IsSignature 1 (Y.orientation.restrictOpens U₂) sY)
    (hsY' : Manifold.IsSignature 1 (Y'.orientation.restrictOpens U₂') sY') :
    signatureIn hO (k := 1 + 1) rfl univ = (sW - sW') + (sY - sY') := by
  -- the diffeomorphisms of the boundaries of the parts
  obtain ⟨φD, hφD⟩ := Manifold.exists_diffeomorph_opens (j := φ) (V := W.boundaryPart U₁)
    (U := W'.boundaryPart U₁') (fun x _ => φ.isLocalDiffeomorph x) φ.injective.injOn
    (ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ (hP y).1 hy,
      fun hx => ⟨φ.symm x, (hP _).2 (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply x⟩⟩)
  obtain ⟨ψD, hψD⟩ := Manifold.exists_diffeomorph_opens (j := ψ) (V := Y.boundaryPart U₂)
    (U := Y'.boundaryPart U₂') (fun x _ => ψ.isLocalDiffeomorph x) ψ.injective.injOn
    (ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ (hQ y).1 hy,
      fun hx => ⟨ψ.symm x, (hQ _).2 (by rwa [ψ.apply_symm_apply]), ψ.apply_symm_apply x⟩⟩)
  let aD : C((W.restrict U₁ hU₁).carrier, D) := ⟨fun w => ⟨a w.1, (ha _).1 w.2⟩,
    (a.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let aD' : C((W'.restrict U₁' hU₁').carrier, D) := ⟨fun w => ⟨a' w.1, (ha' _).1 w.2⟩,
    (a'.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let bD : C((Y.restrict U₂ hU₂).carrier, D) := ⟨fun w => ⟨b w.1, (hb _).1 w.2⟩,
    (b.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let bD' : C((Y'.restrict U₂' hU₂').carrier, D) := ⟨fun w => ⟨b' w.1, (hb' _).1 w.2⟩,
    (b'.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hclP := closure_preimage_compl_eq (W.boundaryPart U₁) S
  have hclQ := closure_preimage_compl_eq (Y.boundaryPart U₂) T
  have hq : IsFourQuarters (W.restrict U₁ hU₁) (W'.restrict U₁' hU₁') (Y.restrict U₂ hU₂)
      (Y'.restrict U₂' hU₂') φD ψD (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' T) (oV.restrictOpens D)
      aD aD' bD bD' := by
    have hcore : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
        {oX : Manifold.Orientation I X} (B : Bounding I X oX) {U : Opens B.carrier}
        (hU : IsClosed (U : Set B.carrier)) {x : X} (hx : x ∈ B.boundaryPart U) {w : U},
        w.1 = B.collar (Manifold.halfLineMk 0, x) →
          w = (B.restrict U hU).collar (Manifold.halfLineMk 0, ⟨x, hx⟩) :=
      by intros; exact Subtype.ext ‹_›
    have hpart : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
        {oX : Manifold.Orientation I X} {B : Bounding I X oX} {U : Opens B.carrier} (w : U)
        {x : X}, w.1 = B.collar (Manifold.halfLineMk 0, x) → x ∈ B.boundaryPart U := by
      intro X _ _ _ oX B U w x hw
      show B.collar (Manifold.halfLineMk 0, x) ∈ U
      rw [← hw]
      exact w.2
    exact
    { isClosed_left := h.isClosed_left.preimage continuous_subtype_val
      isClosed_right := h.isClosed_right.preimage continuous_subtype_val
      preserves_left := Manifold.Orientation.preserves_restrictOpens_of_comp hφD
        (φD.contMDiff.mdifferentiable (by simp))
        (fun x _ => φ.contMDiff.mdifferentiable (by simp) x) fun x _ => h.preserves_left x
      preserves_right := Manifold.Orientation.preserves_restrictOpens_of_comp hψD
        (ψD.contMDiff.mdifferentiable (by simp))
        (fun x _ => ψ.contMDiff.mdifferentiable (by simp) x) fun x _ => h.preserves_right x
      injective := ⟨⟨fun w w' e => Subtype.ext (h.injective.1.1 (congrArg Subtype.val e)),
        fun w w' e => Subtype.ext (h.injective.1.2 (congrArg Subtype.val e))⟩,
        fun w w' e => Subtype.ext (h.injective.2.1 (congrArg Subtype.val e)),
        fun w w' e => Subtype.ext (h.injective.2.2 (congrArg Subtype.val e))⟩
      cover := fun v => by
        rcases h.cover v.1 with (⟨w, e⟩ | ⟨w, e⟩) | ⟨w, e⟩ | ⟨w, e⟩
        · exact Or.inl (Or.inl ⟨⟨w, (ha w).2 (e.symm ▸ v.2)⟩, Subtype.ext e⟩)
        · exact Or.inl (Or.inr ⟨⟨w, (ha' w).2 (e.symm ▸ v.2)⟩, Subtype.ext e⟩)
        · exact Or.inr (Or.inl ⟨⟨w, (hb w).2 (e.symm ▸ v.2)⟩, Subtype.ext e⟩)
        · exact Or.inr (Or.inr ⟨⟨w, (hb' w).2 (e.symm ▸ v.2)⟩, Subtype.ext e⟩)
      outer_left := fun w w' e => by
        obtain ⟨x, hx, e₁, e₂⟩ := h.outer_left w.1 w'.1 (congrArg Subtype.val e)
        have hx₁ : x ∈ W.boundaryPart U₁ := hpart w e₁
        refine ⟨⟨x, hx₁⟩, by rw [hclP]; exact hx, hcore W hU₁ hx₁ e₁, ?_⟩
        exact Subtype.ext (e₂.trans (by rw [← hφD ⟨x, hx₁⟩]; rfl))
      outer_left_eq := fun x hx => by
        rw [hclP] at hx
        refine Subtype.ext ((h.outer_left_eq x.1 hx).trans ?_)
        show a' _ = a' (W'.collar (Manifold.halfLineMk 0, (φD x).1))
        rw [hφD]
      outer_right := fun w w' e => by
        obtain ⟨x, e₁, e₂⟩ := h.outer_right w.1 w'.1 (congrArg Subtype.val e)
        have hx₁ : x ∈ Y.boundaryPart U₂ := hpart w e₁
        refine ⟨⟨x, hx₁⟩, hcore Y hU₂ hx₁ e₁, ?_⟩
        exact Subtype.ext (e₂.trans (by rw [← hψD ⟨x, hx₁⟩]; rfl))
      outer_right_eq := fun x hx => by
        rw [hclQ] at hx
        refine Subtype.ext ((h.outer_right_eq x.1 hx).trans ?_)
        show b' _ = b' (Y'.collar (Manifold.halfLineMk 0, (ψD x).1))
        rw [hψD]
      inner := fun w y e => by
        obtain ⟨x, hx, q, hq, e₁, e₂⟩ := h.inner w.1 y.1 (congrArg Subtype.val e)
        exact ⟨⟨x, hpart w e₁⟩, hx, ⟨q, hpart y e₂⟩, hq, hcore W hU₁ _ e₁, hcore Y hU₂ _ e₂⟩
      inner_right := fun w y e => by
        obtain ⟨x, hx, q, hq, e₁, e₂⟩ := h.inner_right w.1 y.1 (congrArg Subtype.val e)
        have hq' : q ∈ Y.boundaryPart U₂ := (hQ q).2 (hpart y e₂)
        exact ⟨⟨x, hpart w e₁⟩, hx, ⟨q, hq'⟩, hq, hcore W hU₁ _ e₁,
          Subtype.ext (e₂.trans (by rw [← hψD ⟨q, hq'⟩]; rfl))⟩
      inner_left := fun w y e => by
        obtain ⟨x, hx, q, hq, e₁, e₂⟩ := h.inner_left w.1 y.1 (congrArg Subtype.val e)
        have hx' : x ∈ W.boundaryPart U₁ := (hP x).2 (hpart w e₁)
        exact ⟨⟨x, hx'⟩, hx, ⟨q, hpart y e₂⟩, hq,
          Subtype.ext (e₁.trans (by rw [← hφD ⟨x, hx'⟩]; rfl)), hcore Y hU₂ _ e₂⟩
      inner' := fun w y e => by
        obtain ⟨x, hx, q, hq, e₁, e₂⟩ := h.inner' w.1 y.1 (congrArg Subtype.val e)
        have hx' : x ∈ W.boundaryPart U₁ := (hP x).2 (hpart w e₁)
        have hq' : q ∈ Y.boundaryPart U₂ := (hQ q).2 (hpart y e₂)
        exact ⟨⟨x, hx'⟩, hx, ⟨q, hq'⟩, hq,
          Subtype.ext (e₁.trans (by rw [← hφD ⟨x, hx'⟩]; rfl)),
          Subtype.ext (e₂.trans (by rw [← hψD ⟨q, hq'⟩]; rfl))⟩
      piece_left := fun x hx => by
        obtain ⟨⟨y, hy⟩, y', hy'⟩ := h.piece_left x.1 hx
        have h₁ : a (W.collar (Manifold.halfLineMk 0, x.1)) ∈ D := (ha _).1 x.2
        have h₂ : a' (W'.collar (Manifold.halfLineMk 0, φ x.1)) ∈ D :=
          (ha' _).1 ((hP _).1 x.2)
        refine ⟨⟨⟨y, (hb y).2 (hy.symm ▸ h₁)⟩, Subtype.ext hy⟩,
          ⟨⟨y', (hb' y').2 (hy'.symm ▸ h₂)⟩, Subtype.ext (hy'.trans ?_)⟩⟩
        show a' _ = a' (W'.collar (Manifold.halfLineMk 0, (φD x).1))
        rw [hφD]
      piece_right := fun q hq => by
        obtain ⟨⟨w, hw⟩, w', hw'⟩ := h.piece_right q.1 hq
        have h₁ : b (Y.collar (Manifold.halfLineMk 0, q.1)) ∈ D := (hb _).1 q.2
        have h₂ : b' (Y'.collar (Manifold.halfLineMk 0, ψ q.1)) ∈ D :=
          (hb' _).1 ((hQ _).1 q.2)
        refine ⟨⟨⟨w, (ha w).2 (hw.symm ▸ h₁)⟩, Subtype.ext hw⟩,
          ⟨⟨w', (ha' w').2 (hw'.symm ▸ h₂)⟩, Subtype.ext (hw'.trans ?_)⟩⟩
        show b' _ = b' (Y'.collar (Manifold.halfLineMk 0, (ψD q).1))
        rw [hψD]
      oriented := ⟨⟨h.oriented.1.1.restrict hU₁ aD fun _ => rfl,
          restrictOpens_neg W'.orientation U₁' ▸
            h.oriented.1.2.restrict hU₁' aD' fun _ => rfl⟩,
        h.oriented.2.1.restrict hU₂ bD fun _ => rfl,
        restrictOpens_neg Y'.orientation U₂' ▸ h.oriented.2.2.restrict hU₂' bD' fun _ => rfl⟩ }
  have hcP : IsClopen (W.boundaryPart U₁ : Set P) :=
    ⟨hU₁.preimage (W.isOpenEmbedding_collar.continuous.comp
      (continuous_const.prodMk continuous_id)), (W.boundaryPart U₁).2⟩
  have hcQ : IsClopen (Y.boundaryPart U₂ : Set Q) :=
    ⟨hU₂.preimage (Y.isOpenEmbedding_collar.continuous.comp
      (continuous_const.prodMk continuous_id)), (Y.boundaryPart U₂).2⟩
  have hΦm : ∀ z : unitInterval × W.boundaryPart U₁, Φ (z.1, z.2.1) ∈ W.boundaryPart U₁ :=
    fun z => (homotopy_mem_iff_of_isClopen hcP
      (Φ.comp ⟨fun τ => (τ, z.2.1), by fun_prop⟩) z.1).2 (by simp [hΦ0])
  obtain ⟨N, hN, hTN, r, hr0, hr1, hrT, hr, -⟩ := hT
  let M : Set (Y.boundaryPart U₂) := Subtype.val ⁻¹' N
  let γ : C(unitInterval × M, Q) := ⟨fun z => (r (z.1, ⟨z.2.1.1, z.2.2⟩)).1,
    continuous_subtype_val.comp (r.continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))⟩
  have hΨm : ∀ z : unitInterval × M, γ z ∈ Y.boundaryPart U₂ := fun z =>
    (homotopy_mem_iff_of_isClopen hcQ (γ.comp ⟨fun τ => (τ, z.2), by fun_prop⟩) z.1).2
      (by simp [γ, hr0])
  refine hq.signatureIn_univ_eq hO hE
    (fun v => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hV v.1))
    ⟨fun z => ⟨Φ (z.1, z.2.1), hΦm z⟩, (Φ.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
    (fun x => Subtype.ext (hΦ0 x.1)) (fun τ x hx => ?_) (fun x hx => hΦ1 x.1 ?_)
    (hN.preimage continuous_subtype_val) (preimage_mono hTN)
    ⟨fun z => ⟨γ z, hΨm z⟩, γ.continuous.subtype_mk _⟩
    (fun x => Subtype.ext (congrArg Subtype.val (hr0 ⟨x.1.1, x.2⟩) :))
    (fun τ x hx => Subtype.ext (congrArg Subtype.val (hrT τ ⟨x.1.1, x.2⟩ hx) :))
    (fun τ x hx => ?_) (fun x => hr1 ⟨x.1.1, x.2⟩) hsW hsW' hsY hsY'
  · rw [hclP] at hx ⊢
    exact hΦ τ x.1 hx
  · rwa [hclP] at hx
  · rw [hclQ] at hx ⊢
    exact hr τ ⟨x.1.1, x.2⟩ hx

end IsFourQuarters

end BordismPresentation.SignatureLayer

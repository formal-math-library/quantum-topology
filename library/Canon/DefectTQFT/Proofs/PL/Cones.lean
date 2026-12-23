/-
Common subdivisions of two linear fans with the same support.
-/
import Canon.Bridge.Proofs.Stellar.PLHomeomorph
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Common subdivisions of cones

Two cones over complexes that are matched by a bijection which, on the cells of finitely many
linear functionals, is linear in either direction have a common subdivision by starrings of
edges. This applies to the cones of two linear fans with the same support.

* `DefectTQFT.exists_common_subdivision_of_coneBijection`: the common subdivision.
* `DefectTQFT.exists_common_subdivision_of_fans`: the case of two fans.
-/

open Set
open Canon.Stellar

namespace DefectTQFT

variable {α β E : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- A bijection of cones that is linear on the cells of linear functionals in both directions
gives a common subdivision; the carrier of a new vertex on either side is the support of one
point and of its image. -/
theorem exists_common_subdivision_of_coneBijection [Nonempty α] [Nonempty β]
    {L : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex β}
    {G : (α → ℝ) → β → ℝ} {G' : (β → ℝ) → α → ℝ}
    (hG : MapsTo G (coneOn (baseFaces L) \ {0}) (coneOn (baseFaces K) \ {0}))
    (hG' : MapsTo G' (coneOn (baseFaces K) \ {0}) (coneOn (baseFaces L) \ {0}))
    (hGG' : LeftInvOn G' G (coneOn (baseFaces L) \ {0}))
    (hG'G : LeftInvOn G G' (coneOn (baseFaces K) \ {0})) (hG0 : G 0 = 0) (hG'0 : G' 0 = 0)
    {m n : ℕ} (ψ : Fin m → (α → ℝ) →ₗ[ℝ] ℝ) (φ : Fin n → (β → ℝ) →ₗ[ℝ] ℝ)
    (hψ : ∀ x₀ ∈ coneOn (baseFaces L) \ {0}, ∃ l : (α → ℝ) →ₗ[ℝ] β → ℝ,
      ∀ x ∈ coneOn (baseFaces L) \ {0},
        IsFace (signs (fun j y => ψ j y) x) (signs (fun j y => ψ j y) x₀) → G x = l x)
    (hφ : ∀ y₀ ∈ coneOn (baseFaces K) \ {0}, ∃ l : (β → ℝ) →ₗ[ℝ] α → ℝ,
      ∀ y ∈ coneOn (baseFaces K) \ {0},
        IsFace (signs (fun j z => φ j z) y) (signs (fun j z => φ j z) y₀) → G' y = l y) :
    ∃ (A : Set (Finset (Label α))) (e : Label α → Label β),
      Linked carrier (baseFaces L) (labelledFaces L) A ∧ InjOn e (verts A) ∧
      Linked carrier (baseFaces K) (labelledFaces K) (Finset.image e '' A) ∧
      ∀ x ∈ verts A, ∃ z ∈ coneOn (baseFaces L) \ {0},
        (∀ w, w ∈ carrier x ↔ z w ≠ 0) ∧ ∀ v, v ∈ carrier (e x) ↔ G z v ≠ 0 := by
  classical
  set F : Fin 0 ⊕ Fin m → (α → ℝ) → ℝ := Sum.elim Fin.elim0 fun j x => ψ j x with hF
  set H : β ⊕ Fin n → (α → ℝ) → ℝ := Sum.elim (fun v x => G x v) fun i x => φ i (G x) with hH
  set F' : Fin 0 ⊕ Fin n → (β → ℝ) → ℝ := Sum.elim Fin.elim0 fun i y => φ i y with hF'
  set H' : α ⊕ Fin m → (β → ℝ) → ℝ := Sum.elim (fun w y => G' y w) fun j y => ψ j (G' y) with hH'
  have hFlin : IsPiecewiseLinearFamily (baseFaces L) F := by
    have e : F = fun i x => Sum.elim (Fin.elim0 : Fin 0 → (α → ℝ) →ₗ[ℝ] ℝ) ψ i x := by
      funext i x
      rcases i with k | j
      exacts [k.elim0, rfl]
    exact e ▸ isPiecewiseLinearFamily_of_linear _
  have hFlin' : IsPiecewiseLinearFamily (baseFaces K) F' := by
    have e : F' = fun i x => Sum.elim (Fin.elim0 : Fin 0 → (β → ℝ) →ₗ[ℝ] ℝ) φ i x := by
      funext i x
      rcases i with k | j
      exacts [k.elim0, rfl]
    exact e ▸ isPiecewiseLinearFamily_of_linear _
  have hsigns : ∀ x ∈ coneOn (baseFaces L) \ {0},
      signs (Sum.elim F H) x = signs (Sum.elim F' H') (G x) ∘ indexMap := fun x hx => funext <| by
    rintro (w | (k | j) | (v | i))
    · simp [signs, withCoords, indexMap, hH', hGG' hx]
    · exact k.elim0
    · simp [signs, withCoords, indexMap, hF, hH', hGG' hx]
    · simp [signs, withCoords, indexMap, hH]
    · simp [signs, withCoords, indexMap, hH, hF']
  set cL := cells (baseFaces L) (Sum.elim F H) with hcL
  set cK := cells (baseFaces K) (Sum.elim F' H') with hcK
  have himage : (· ∘ indexMap) '' cK = cL := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨G' y, hG' hy, by rw [hsigns _ (hG' hy), hG'G hy]⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, ⟨G x, hG hx, rfl⟩, (hsigns x hx).symm⟩
  obtain ⟨f₁, hf₁, hcf₁⟩ := exists_naming (car := carrier)
    (Set.toFinite (cells (baseFaces L) F)) cellSupport (fun c => cellSupport_nonempty)
    infinite_carrier_eq
  obtain ⟨f₂, hf₂, hcf₂⟩ := exists_naming (car := carrier) (Set.toFinite cL) cellSupport
    (fun c => cellSupport_nonempty) infinite_carrier_eq
  obtain ⟨f₁', hf₁', hcf₁'⟩ := exists_naming (car := carrier)
    (Set.toFinite (cells (baseFaces K) F')) cellSupport (fun c => cellSupport_nonempty)
    infinite_carrier_eq
  obtain ⟨f₂', hf₂', hcf₂'⟩ := exists_naming (car := carrier) (Set.toFinite cK) cellSupport
    (fun c => cellSupport_nonempty) infinite_carrier_eq
  have hL : Linked carrier (baseFaces L) (labelledFaces L) (chains CellComparable f₂ cL) := by
    refine (linked_chains_cells_linear ψ hf₁ hcf₁).trans (linked_chains_refinement
      (isLowerSet_baseFaces L) (empty_mem_baseFaces L) infinite_carrier_eq hFlin (fun c hc => ?_)
      hf₁ hcf₁ hf₂ hcf₂)
    obtain ⟨x₀, hx₀, rfl⟩ := hc
    obtain ⟨l, hl⟩ := hψ x₀ hx₀
    refine ⟨Sum.elim (fun v => LinearMap.proj v ∘ₗ l) fun i => φ i ∘ₗ l, fun x hx h j => ?_⟩
    obtain rfl | hne := eq_or_ne x 0
    · rcases j with v | i <;> simp [hH, hG0]
    have e := hl x ⟨hx, hne⟩ fun i => by
      rcases i with w | j
      exacts [h (Sum.inl w), h (Sum.inr (Sum.inr j))]
    rcases j with v | i <;> simp [hH, e]
  have hK : Linked carrier (baseFaces K) (labelledFaces K) (chains CellComparable f₂' cK) := by
    refine (linked_chains_cells_linear φ hf₁' hcf₁').trans (linked_chains_refinement
      (isLowerSet_baseFaces K) (empty_mem_baseFaces K) infinite_carrier_eq hFlin' (fun c hc => ?_)
      hf₁' hcf₁' hf₂' hcf₂')
    obtain ⟨y₀, hy₀, rfl⟩ := hc
    obtain ⟨l, hl⟩ := hφ y₀ hy₀
    refine ⟨Sum.elim (fun w => LinearMap.proj w ∘ₗ l) fun j => ψ j ∘ₗ l, fun y hy h j => ?_⟩
    obtain rfl | hne := eq_or_ne y 0
    · rcases j with v | i <;> simp [hH', hG'0]
    have e := hl y ⟨hy, hne⟩ fun i => by
      rcases i with w | j
      exacts [h (Sum.inl w), h (Sum.inr (Sum.inr j))]
    rcases j with v | i <;> simp [hH', e]
  let e : Label α → Label β := fun x =>
    if h : ∃ d ∈ cK, f₂ (d ∘ indexMap) = x then f₂' h.choose
    else baseLabel (Classical.arbitrary β)
  have hinj : InjOn (fun d => d ∘ indexMap (V := β) (W := α) (m := m) (n := n)) cK :=
    indexMap_surjective.injective_comp_right.injOn
  have he : ∀ d ∈ cK, e (f₂ (d ∘ indexMap)) = f₂' d := fun d hd => by
    have h : ∃ d' ∈ cK, f₂ (d' ∘ indexMap) = f₂ (d ∘ indexMap) := ⟨d, hd, rfl⟩
    simp only [e, dif_pos h]
    rw [hinj h.choose_spec.1 hd (hf₂ (himage.subset (mem_image_of_mem _ h.choose_spec.1))
      (himage.subset (mem_image_of_mem _ hd)) h.choose_spec.2)]
  have hchains : Finset.image e '' chains CellComparable f₂ cL
      = chains CellComparable f₂' cK := by
    rw [image_chains, ← himage, chains_image (R' := CellComparable) hinj]
    · ext s
      constructor <;> rintro ⟨C, hC, hR, rfl⟩ <;>
        refine ⟨C, hC, hR, Finset.image_congr fun d hd => ?_⟩
      exacts [(he d (hC hd)).symm, he d (hC hd)]
    · intro d _ d' _
      exact or_congr (indexMap_surjective.forall (p := fun i => SignLE (d i) (d' i))).symm
        (indexMap_surjective.forall (p := fun i => SignLE (d' i) (d i))).symm
  refine ⟨chains CellComparable f₂ cL, e, hL, ?_, hchains ▸ hK, ?_⟩
  · rw [verts_chains, ← himage]
    rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩ _ ⟨_, ⟨d', hd', rfl⟩, rfl⟩ h
    rw [he d hd, he d' hd'] at h
    rw [hf₂' hd hd' h]
  · rw [verts_chains]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hd : signs (Sum.elim F' H') (G z) ∈ cK := ⟨G z, hG hz, rfl⟩
    refine ⟨z, hz, fun w => ?_, fun v => ?_⟩
    · rw [hcf₂ _ ⟨z, hz, rfl⟩, mem_cellSupport]
    · rw [hsigns z hz, he _ hd, hcf₂' _ hd, mem_cellSupport]

variable [AddCommGroup E] [Module ℝ E]

omit [Fintype β] [DecidableEq β] in
/-- A linear map that is one-to-one on the non-negative vectors supported in a face has a linear
left inverse on the vectors supported in it. -/
theorem exists_leftInverse_on_face {K : AbstractSimplicialComplex β}
    {Φ : (β → ℝ) →ₗ[ℝ] E} (hinj : InjOn Φ (coneOn (baseFaces K))) {t : Finset β}
    (ht : t ∈ baseFaces K) :
    ∃ B : E →ₗ[ℝ] β → ℝ, ∀ z : β → ℝ, (∀ b, b ∉ t → z b = 0) → B (Φ z) = z := by
  let W : Submodule ℝ (β → ℝ) := ⨅ b ∈ {b | b ∉ t}, LinearMap.ker (LinearMap.proj b)
  have hW : ∀ z, z ∈ W ↔ ∀ b, b ∉ t → z b = 0 := fun z => by simp [W, Submodule.mem_iInf]
  have hker : LinearMap.ker (Φ.domRestrict W) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun z hz => ?_
    have hpm : ∀ (f : ℝ → ℝ), (∀ r, 0 ≤ f r) → f 0 = 0 →
        (fun b => f (z.1 b)) ∈ coneOn (baseFaces K) := fun f hf h0 =>
      ⟨fun _ => hf _, t, ht, fun b hb => by_contra fun h => hb (show f (z.1 b) = 0 by rw [(hW _).1 z.2 b h, h0])⟩
    have hsplit : z.1 = (fun b => max (z.1 b) 0) - fun b => max (-(z.1 b)) 0 := funext fun b => by
      show z.1 b = max (z.1 b) 0 - max (-(z.1 b)) 0
      rcases le_total (z.1 b) 0 with h | h <;> simp [h]
    have h0 : Φ (fun b => max (z.1 b) 0) = Φ fun b => max (-(z.1 b)) 0 := by
      rw [← sub_eq_zero, ← map_sub, ← hsplit]
      exact hz
    refine Subtype.ext ?_
    rw [hsplit, hinj (hpm (fun r => max r 0) (fun r => le_max_right _ _) (by simp))
      (hpm (fun r => max (-r) 0) (fun r => le_max_right _ _) (by simp)) h0]
    simp
  obtain ⟨B, hB⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  exact ⟨W.subtype ∘ₗ B, fun z hz => congrArg Subtype.val (LinearMap.congr_fun hB ⟨z, (hW z).2 hz⟩)⟩

variable [FiniteDimensional ℝ E]

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
/-- The change from one fan to another with the same support is linear on the cells of finitely
many linear functionals. -/
theorem exists_linearizing_fans {L : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex β}
    {Φ : (α → ℝ) →ₗ[ℝ] E} {Ψ : (β → ℝ) →ₗ[ℝ] E} (hΨ : InjOn Ψ (coneOn (baseFaces K)))
    (hle : MapsTo Φ (coneOn (baseFaces L)) (Ψ '' coneOn (baseFaces K))) :
    ∃ (m : ℕ) (ψ : Fin m → (α → ℝ) →ₗ[ℝ] ℝ), ∀ x₀ ∈ coneOn (baseFaces L),
      ∃ l : (α → ℝ) →ₗ[ℝ] β → ℝ, ∀ x ∈ coneOn (baseFaces L),
        IsFace (signs (fun j y => ψ j y) x) (signs (fun j y => ψ j y) x₀) →
          Function.invFunOn Ψ (coneOn (baseFaces K)) (Φ x) = l x := by
  classical
  choose B hB using fun t : {t // t ∈ baseFaces K} => exists_leftInverse_on_face hΨ t.2
  let crd := Module.finBasis ℝ E
  let ψ₀ : {t // t ∈ baseFaces K} × (β ⊕ Fin (Module.finrank ℝ E)) → (α → ℝ) →ₗ[ℝ] ℝ := fun i =>
    i.2.elim (fun b => LinearMap.proj b ∘ₗ (B i.1) ∘ₗ Φ)
      fun k => crd.coord k ∘ₗ (Φ - Ψ ∘ₗ (B i.1) ∘ₗ Φ)
  let ε := Fintype.equivFin ({t // t ∈ baseFaces K} × (β ⊕ Fin (Module.finrank ℝ E)))
  refine ⟨_, ψ₀ ∘ ε.symm, fun x₀ hx₀ => ?_⟩
  obtain ⟨y₀, hy₀, hy₀x⟩ := hle hx₀
  obtain ⟨t, ht, hy₀t⟩ := hy₀.2
  have hsupp : ∀ b, b ∉ t → y₀ b = 0 := fun b hb => by_contra fun h => hb (hy₀t b h)
  have hy₀B : B ⟨t, ht⟩ (Φ x₀) = y₀ := hy₀x ▸ hB ⟨t, ht⟩ y₀ hsupp
  refine ⟨B ⟨t, ht⟩ ∘ₗ Φ, fun x hx h => ?_⟩
  have hi : ∀ i, SignLE (SignType.sign (ψ₀ (⟨t, ht⟩, i) x))
      (SignType.sign (ψ₀ (⟨t, ht⟩, i) x₀)) := fun i => by
    have := h (Sum.inr (ε (⟨t, ht⟩, i)))
    simpa [signs, withCoords] using this
  set y := B ⟨t, ht⟩ (Φ x)
  have hcoord : ∀ b, SignLE (SignType.sign (y b)) (SignType.sign (y₀ b)) := fun b => by
    have := hi (Sum.inl b)
    rwa [show ψ₀ (⟨t, ht⟩, Sum.inl b) x₀ = y₀ b from congrFun hy₀B b] at this
  have hzero : ∀ b, b ∉ t → y b = 0 := fun b hb => by
    have := hcoord b
    rwa [hsupp b hb, sign_zero, signLE_zero, sign_eq_zero_iff] at this
  have hy : y ∈ coneOn (baseFaces K) := by
    refine ⟨fun b => ?_, t, ht, fun b hb => by_contra fun h => hb (hzero b h)⟩
    rcases hcoord b with h | h
    · exact (sign_eq_zero_iff.1 h).ge
    · refine le_of_not_gt fun hlt => ?_
      rw [sign_neg hlt, eq_comm, sign_eq_neg_one_iff] at h
      exact (hy₀.1 b).not_gt h
  have hres : Ψ y = Φ x := by
    have e : Φ x₀ - Ψ (B ⟨t, ht⟩ (Φ x₀)) = 0 := by rw [hy₀B, hy₀x, sub_self]
    refine (sub_eq_zero.1 (crd.forall_coord_eq_zero_iff.1 fun k => ?_)).symm
    have := hi (Sum.inr k)
    simp only [ψ₀, Sum.elim_inr, LinearMap.comp_apply, LinearMap.sub_apply, e, map_zero,
      sign_zero, signLE_zero, sign_eq_zero_iff] at this
    exact this
  rw [← hres, hΨ.leftInvOn_invFunOn hy]
  rfl

/-- Two fans with the same support have a common subdivision; the carriers of a new vertex on
the two sides are the supports of coordinates of one vector in the two fans. -/
theorem exists_common_subdivision_of_fans [Nonempty α] [Nonempty β]
    {L : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex β}
    {Φ : (α → ℝ) →ₗ[ℝ] E} {Ψ : (β → ℝ) →ₗ[ℝ] E} {S : Set E}
    (hΦ : BijOn Φ (coneOn (baseFaces L)) S) (hΨ : BijOn Ψ (coneOn (baseFaces K)) S) :
    ∃ (A : Set (Finset (Label α))) (e : Label α → Label β),
      Linked carrier (baseFaces L) (labelledFaces L) A ∧ InjOn e (verts A) ∧
      Linked carrier (baseFaces K) (labelledFaces K) (Finset.image e '' A) ∧
      ∀ x ∈ verts A, ∃ z ∈ coneOn (baseFaces L), ∃ y ∈ coneOn (baseFaces K), Φ z = Ψ y ∧
        (∀ w, w ∈ carrier x ↔ z w ≠ 0) ∧ ∀ v, v ∈ carrier (e x) ↔ y v ≠ 0 := by
  classical
  set CL := coneOn (baseFaces L)
  set CK := coneOn (baseFaces K)
  obtain ⟨m, ψ, hψ⟩ := exists_linearizing_fans (L := L) hΨ.injOn
    (fun x hx => hΨ.surjOn (hΦ.mapsTo hx))
  obtain ⟨n, φ, hφ⟩ := exists_linearizing_fans (L := K) hΦ.injOn
    (fun y hy => hΦ.surjOn (hΨ.mapsTo hy))
  set G := fun x => Function.invFunOn Ψ CK (Φ x) with hGdef
  set G' := fun y => Function.invFunOn Φ CL (Ψ y) with hG'def
  have hL0 : (0 : α → ℝ) ∈ CL :=
    ⟨fun _ => le_rfl, ∅, empty_mem_baseFaces L, fun _ h => absurd rfl h⟩
  have hK0 : (0 : β → ℝ) ∈ CK :=
    ⟨fun _ => le_rfl, ∅, empty_mem_baseFaces K, fun _ h => absurd rfl h⟩
  have hG : ∀ x ∈ CL, G x ∈ CK ∧ Ψ (G x) = Φ x := fun x hx =>
    have h := hΨ.surjOn (hΦ.mapsTo hx)
    ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hG' : ∀ y ∈ CK, G' y ∈ CL ∧ Φ (G' y) = Ψ y := fun y hy =>
    have h := hΦ.surjOn (hΨ.mapsTo hy)
    ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hGG' : LeftInvOn G' G CL := fun x hx =>
    hΦ.injOn (hG' _ (hG x hx).1).1 hx ((hG' _ (hG x hx).1).2.trans (hG x hx).2)
  have hG'G : LeftInvOn G G' CK := fun y hy =>
    hΨ.injOn (hG _ (hG' y hy).1).1 hy ((hG _ (hG' y hy).1).2.trans (hG' y hy).2)
  have hG0 : G 0 = 0 := hΨ.injOn (hG 0 hL0).1 hK0
    (by rw [(hG 0 hL0).2, map_zero, map_zero])
  have hG'0 : G' 0 = 0 := hΦ.injOn (hG' 0 hK0).1 hL0
    (by rw [(hG' 0 hK0).2, map_zero, map_zero])
  have hmaps : MapsTo G (CL \ {0}) (CK \ {0}) := fun x hx =>
    ⟨(hG x hx.1).1, fun h => hx.2 (by
      rw [mem_singleton_iff, ← hGG' hx.1, mem_singleton_iff.1 h, hG'0])⟩
  have hmaps' : MapsTo G' (CK \ {0}) (CL \ {0}) := fun y hy =>
    ⟨(hG' y hy.1).1, fun h => hy.2 (by
      rw [mem_singleton_iff, ← hG'G hy.1, mem_singleton_iff.1 h, hG0])⟩
  obtain ⟨A, e, hL, he, hK, hcar⟩ := exists_common_subdivision_of_coneBijection hmaps hmaps'
    (hGG'.mono sdiff_subset) (hG'G.mono sdiff_subset) hG0 hG'0 ψ φ
    (fun x₀ hx₀ => (hψ x₀ hx₀.1).imp fun l hl x hx => hl x hx.1)
    (fun y₀ hy₀ => (hφ y₀ hy₀.1).imp fun l hl y hy => hl y hy.1)
  exact ⟨A, e, hL, he, hK, fun x hx =>
    let ⟨z, hz, h1, h2⟩ := hcar x hx
    ⟨z, hz.1, G z, (hG z hz.1).1, (hG z hz.1).2.symm, h1, h2⟩⟩

end DefectTQFT

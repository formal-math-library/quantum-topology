/-
Equivalence of cobordisms with singular bundle data is an equivalence relation.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.Unique
import Canon.Lemmas.InstantonFloer.BundledEquivSymm

/-!
# Equivalence of cobordisms with singular bundle data

Two cobordisms with singular bundle data represent one morphism when a diffeomorphism carries one
pair to the other and the bundle data are identified over it off finitely many points.  This is an
equivalence relation.  For the symmetry, an identification of bundle data over a homeomorphism has
an inverse that is again one: it carries the two sheets at a point of the surface to the two sheets
at its image, so it is bijective, and the inverse of the map of the doubled spaces is continuous.

* `AdditionalLemmas.SingularCobordism.exists_bundleMap_inverse`: a map of principal bundles has a
  continuous inverse wherever the map of their bases has one.
* `AdditionalLemmas.SingularCobordism.exists_isBundleIdentification_symm`: inverse identifications.
* `AdditionalLemmas.SingularCobordism.equivalence_equiv`: **equivalence is an equivalence relation**.
* `AdditionalLemmas.SingularCobordism.mk_eq_mk_iff`: equal morphisms have equivalent representatives.
-/

open Set Topology MulOpposite InstantonFloer
open SingularInstanton (ofCover continuous_ofCover isOpen_setOf_elim)
open scoped Manifold

noncomputable section

namespace AdditionalLemmas.SingularCobordism

/-- A map of principal bundles has a continuous inverse wherever the map of their bases has one. -/
theorem exists_bundleMap_inverse {G B B' : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] [TopologicalSpace B'] (P : PrincipalBundle.{0} G B)
    (P' : PrincipalBundle.{0} G B') {D : Set B} {D' : Set B'} (hD' : IsOpen D') {f : B' → B}
    (hf : ContinuousOn f D') (hm : MapsTo f D' D) {Ψ : P.E → P'.E}
    (hΨ : ContinuousOn Ψ (P.proj ⁻¹' D))
    (hp : ∀ r, ∀ b' ∈ D', P.proj r = f b' → P'.proj (Ψ r) = b')
    (hg : ∀ r, P.proj r ∈ D → ∀ g : G, Ψ (op g • r) = op g • Ψ r) :
    ∃ Ψ' : P'.E → P.E, ContinuousOn Ψ' (P'.proj ⁻¹' D') ∧
      ∀ r', P'.proj r' ∈ D' → P.proj (Ψ' r') = f (P'.proj r') ∧ Ψ (Ψ' r') = r' := by
  have hex : ∀ r', ∃ r, P'.proj r' ∈ D' → P.proj r = f (P'.proj r') ∧ Ψ r = r' := fun r' => by
    obtain ⟨r, hr⟩ := P.surjective_proj (f (P'.proj r'))
    by_cases hD : P'.proj r' ∈ D'
    · obtain ⟨g, hg'⟩ := P'.exists_smul_eq (hp r _ hD hr)
      exact ⟨op g • r, fun _ => ⟨(P.proj_smul _ _).trans hr, by rw [hg r (hr ▸ hm hD), hg']⟩⟩
    · exact ⟨r, fun h => absurd h hD⟩
  choose Ψ' hΨ' using hex
  refine ⟨Ψ', fun r₀ hr₀ => ?_, hΨ'⟩
  obtain ⟨e, he₀, he⟩ := P.exists_trivialization (f (P'.proj r₀))
  obtain ⟨e', he₀', he'⟩ := P'.exists_trivialization (P'.proj r₀)
  let s : P'.E → P.E := fun r' => e.toOpenPartialHomeomorph.symm (f (P'.proj r'), 1)
  let γ : P'.E → G := fun r' => (e' (Ψ (s r'))).2⁻¹ * (e' r').2
  let U : Set P'.E := P'.proj ⁻¹' (e'.baseSet ∩ (D' ∩ f ⁻¹' e.baseSet))
  have hU : IsOpen U := P'.continuous_proj.isOpen_preimage _
    (e'.open_baseSet.inter (hf.isOpen_inter_preimage hD' e.open_baseSet))
  have hs : ∀ r' ∈ U, P.proj (s r') = f (P'.proj r') := fun r' hr' => e.proj_symm_apply' hr'.2.2
  have hsD : ∀ r' ∈ U, P.proj (s r') ∈ D := fun r' hr' => (hs r' hr').symm ▸ hm hr'.2.1
  have hΨs : ∀ r' ∈ U, P'.proj (Ψ (s r')) = P'.proj r' := fun r' hr' =>
    hp _ _ hr'.2.1 (hs r' hr')
  have hsrc : ∀ r' ∈ U, Ψ (s r') ∈ e'.source := fun r' hr' =>
    e'.mem_source.2 ((hΨs r' hr').symm ▸ hr'.1)
  have key : ∀ r' ∈ U, Ψ' r' = op (γ r') • s r' := fun r' hr' => by
    have h1 : Ψ (op (γ r') • s r') = r' := by
      rw [hg _ (hsD r' hr')]
      exact P'.smul_eq_of_proj_eq he' (hsrc r' hr') (hΨs r' hr')
    obtain ⟨k, hk⟩ := P.exists_smul_eq (((hΨ' r' hr'.2.1).1.trans (hs r' hr').symm).trans
      (P.proj_smul (op (γ r')) (s r')).symm)
    have h2 := hg (Ψ' r') (by rw [(hΨ' r' hr'.2.1).1]; exact hm hr'.2.1) k
    rw [hk, h1, (hΨ' r' hr'.2.1).2] at h2
    rw [← hk, P'.eq_one_of_smul_eq h2.symm, op_one, one_smul]
  have hsc : ContinuousOn s U := e.toOpenPartialHomeomorph.continuousOn_symm.comp
    ((hf.comp P'.continuous_proj.continuousOn fun r' hr' => hr'.2.1).prodMk continuousOn_const)
    fun r' hr' => e.mem_target.2 hr'.2.2
  have hec : ContinuousOn (fun r' : P'.E => e' r') e'.source :=
    e'.toOpenPartialHomeomorph.continuousOn
  have hγ : ContinuousOn γ U :=
    (continuous_snd.comp_continuousOn (hec.comp (hΨ.comp hsc hsD) hsrc)).inv.mul
      (continuous_snd.comp_continuousOn (hec.mono fun r' hr' => e'.mem_source.2 hr'.1))
  have hc : ContinuousOn (fun r' => op (γ r') • s r') U :=
    (continuous_op.comp_continuousOn hγ).smul hsc
  exact ((hc.congr key).continuousAt (hU.mem_nhds ⟨he₀', hr₀, he₀⟩)).continuousWithinAt

section Double

variable {X E : Type} {S : Set X} {p : E → S}

/-- Off the doubled subset, a point of the doubled space is determined by its projection. -/
theorem eq_of_proj_eq {a b : NonHausdorffDouble S p} (h : a.proj = b.proj) (ha : a.proj ∉ S) :
    a = b := by
  obtain ⟨y | e, ha'⟩ := a
  · obtain ⟨z | e, hb'⟩ := b
    · exact NonHausdorffDouble.ext_toSum (congrArg Sum.inl h)
    · exact absurd (h ▸ (p e).2) ha
  · exact absurd (p e).2 ha

/-- A point of the doubled space over the doubled subset is a point of the covering. -/
theorem exists_toSum_eq {a : NonHausdorffDouble S p} (ha : a.proj ∈ S) :
    ∃ e, a.toSum = .inr e ∧ (p e : X) = a.proj := by
  obtain ⟨y | e, ha'⟩ := a
  · exact absurd ha (ha' y rfl)
  · exact ⟨e, rfl, rfl⟩

/-- Every point is the projection of a point of the doubled space. -/
theorem surjective_proj (hs : Function.Surjective p) :
    Function.Surjective (NonHausdorffDouble.proj : NonHausdorffDouble S p → X) := fun y => by
  by_cases hy : y ∈ S
  · obtain ⟨e, he⟩ := hs ⟨y, hy⟩
    exact ⟨⟨.inr e, fun _ h => absurd h Sum.inr_ne_inl⟩, congrArg Subtype.val he⟩
  · exact ⟨⟨.inl y, fun _ h => Sum.inl_injective h ▸ hy⟩, rfl⟩

end Double

variable {X X' X'' E E' E'' : Type} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace X''] [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace E'']
  {S : Set X} {S' : Set X'} {S'' : Set X''} {p : E → S} {p' : E' → S'} {p'' : E'' → S''}
  {Q : SO3Bundle (NonHausdorffDouble S p)} {Q' : SO3Bundle (NonHausdorffDouble S' p')}
  {Q'' : SO3Bundle (NonHausdorffDouble S'' p'')} {R : Set Q.E} {R' : Set Q'.E} {R'' : Set Q''.E}

/-- A double cover is onto. -/
theorem surjective_of_isDoubleCover (hp : IsDoubleCover p) : Function.Surjective p := fun y => by
  obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.1 (hp.card_fiber y ▸ two_pos)).1
  exact ⟨e, he⟩

/-- The part of the total space off a closed subset of the space is open. -/
theorem isOpen_off (hp : IsDoubleCover p) {x : Set X} (hx : IsClosed x) :
    IsOpen {r | (Q.proj r).proj ∉ x} :=
  hx.isOpen_compl.preimage ((NonHausdorffDouble.continuous_proj hp.isCoveringMap.continuous
    (surjective_of_isDoubleCover hp)).comp Q.continuous_proj)

/-- **Identifications compose.** -/
theorem isBundleIdentification_comp (hp : IsDoubleCover p) {f : X → X'} {f' : X' → X''}
    (hf : MapsTo f S S') {x : Set X} {x' : Set X'} (hx : IsClosed x) {Ψ : Q.E → Q'.E}
    {Ψ' : Q'.E → Q''.E} (h : IsBundleIdentification Q Q' R R' f x Ψ)
    (h' : IsBundleIdentification Q' Q'' R' R'' f' x' Ψ') :
    IsBundleIdentification Q Q'' R R'' (f' ∘ f) (x ∪ f ⁻¹' x') (Ψ' ∘ Ψ) := by
  obtain ⟨hc, hi, h⟩ := h
  obtain ⟨hc', hi', h'⟩ := h'
  have key : ∀ r, (Q.proj r).proj ∉ x ∪ f ⁻¹' x' →
      (Q.proj r).proj ∉ x ∧ (Q'.proj (Ψ r)).proj ∉ x' := fun r hr =>
    ⟨fun h1 => hr (.inl h1), fun h1 => hr (.inr (mem_preimage.2
      ((h r fun h2 => hr (.inl h2)).1 ▸ h1)))⟩
  refine ⟨hc'.comp (hc.mono fun r hr => (key r hr).1) fun r hr => (key r hr).2,
    hi'.comp (hi.mono fun r hr => (key r hr).1) fun r hr => (key r hr).2, fun r hr => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h r (key r hr).1
  obtain ⟨h1', h2', h3'⟩ := h' _ (key r hr).2
  refine ⟨h1'.trans (congrArg f' h1), fun g => (congrArg Ψ' (h2 g)).trans (h2' g), fun hS => ?_⟩
  have hcont : ContinuousAt Ψ r := hc.continuousAt ((isOpen_off hp hx).mem_nhds (key r hr).1)
  filter_upwards [h3 hS, hcont.eventually (h3' (h1 ▸ hf hS))] with r' h4 h5
  exact h5.trans h4

section Inverse

variable {x : Set X} {Ψ : Q.E → Q'.E}

/-- Frames that an identification carries over one point of the second doubled space lie over one
point of the first. -/
theorem proj_eq_of_proj_eq {f : X → X'} (h : IsBundleIdentification Q Q' R R' f x Ψ) {r₁ r₂ : Q.E}
    (h₁ : (Q.proj r₁).proj ∉ x) (h₂ : (Q.proj r₂).proj ∉ x)
    (h12 : Q'.proj (Ψ r₁) = Q'.proj (Ψ r₂)) : Q.proj r₁ = Q.proj r₂ := by
  obtain ⟨g, hg⟩ := Q'.exists_smul_eq h12
  rw [← (h.2.2 r₁ h₁).2.1 g] at hg
  have h3 : (Q.proj (op g • r₁)).proj ∉ x := by
    rw [Q.proj_smul]
    exact h₁
  rw [← h.2.1 h3 h₂ hg, Q.proj_smul]

variable (hp : IsDoubleCover p) (hp' : IsDoubleCover p') (f : X ≃ₜ X')
  (hf : ∀ y, f y ∈ S' ↔ y ∈ S) (h : IsBundleIdentification Q Q' R R' f x Ψ)
include hp hp' hf h

/-- **An identification over a homeomorphism is onto**: it reaches both sheets at a point of the
doubled subset, because it separates the two sheets at the point before. -/
theorem exists_proj_eq {b' : NonHausdorffDouble S' p'} (hb' : b'.proj ∉ f '' x) :
    ∃ r, (Q.proj r).proj ∉ x ∧ Q'.proj (Ψ r) = b' := by
  obtain ⟨b, hb⟩ := surjective_proj (surjective_of_isDoubleCover hp) (f.symm b'.proj)
  obtain ⟨r, rfl⟩ := Q.surjective_proj b
  have hrx : (Q.proj r).proj ∉ x := fun h1 => hb' ⟨_, h1, by rw [hb, f.apply_symm_apply]⟩
  have hr : (Q'.proj (Ψ r)).proj = b'.proj := by rw [(h.2.2 r hrx).1, hb, f.apply_symm_apply]
  by_cases hbS : b'.proj ∈ S'
  swap
  · exact ⟨r, hrx, (eq_of_proj_eq hr.symm hbS).symm⟩
  by_cases hrb : Q'.proj (Ψ r) = b'
  · exact ⟨r, hrx, hrb⟩
  -- otherwise the other sheet is carried to `b'`
  obtain ⟨e, he, hpe⟩ := exists_toSum_eq (a := Q.proj r) (by
    rwa [← hf, ← (h.2.2 r hrx).1, hr])
  obtain ⟨e₂, ⟨hne, hpe₂⟩, -⟩ := Set.existsUnique_ne_of_ncard_preimage_eq_two
    (fun b => (Nat.card_coe_set_eq _).symm.trans (hp.card_fiber b)) e
  obtain ⟨r₂, hr₂⟩ := Q.surjective_proj (ofCover p e₂)
  have h2 : (Q.proj r₂).proj = (Q.proj r).proj := by
    rw [hr₂, ← hpe]
    exact congrArg Subtype.val hpe₂
  have hr₂x : (Q.proj r₂).proj ∉ x := h2 ▸ hrx
  have hr₂' : (Q'.proj (Ψ r₂)).proj = b'.proj := by
    rw [(h.2.2 r₂ hr₂x).1, h2, ← (h.2.2 r hrx).1, hr]
  have h12 : Q'.proj (Ψ r₂) ≠ Q'.proj (Ψ r) := fun h12 => by
    have h3 := congrArg NonHausdorffDouble.toSum
      ((proj_eq_of_proj_eq h hr₂x hrx h12).symm.trans hr₂)
    exact hne (Sum.inr_injective (he.symm.trans h3)).symm
  exact ⟨r₂, hr₂x, eq_of_ne_of_proj_eq hp' h12 (Ne.symm hrb) (hr₂'.trans hr.symm) hr.symm⟩

/-- **The inverse of the map of the doubled spaces below an identification is continuous.** -/
theorem continuousOn_of_proj_eq (hS : IsClosed S) (hx : IsClosed x)
    {F : NonHausdorffDouble S' p' → NonHausdorffDouble S p}
    (hF : ∀ r, (Q.proj r).proj ∉ x → F (Q'.proj (Ψ r)) = Q.proj r) :
    ContinuousOn F {b' | b'.proj ∉ f '' x} := by
  have hpc' := NonHausdorffDouble.continuous_proj hp'.isCoveringMap.continuous
    (surjective_of_isDoubleCover hp')
  have hf' : ∀ y', f.symm y' ∈ S ↔ y' ∈ S' := fun y' => by rw [← hf, f.apply_symm_apply]
  have hFp : ∀ b' : NonHausdorffDouble S' p', b'.proj ∉ f '' x → (F b').proj = f.symm b'.proj :=
    fun b' hb' => by
      obtain ⟨r, hr, rfl⟩ := exists_proj_eq hp hp' f hf h hb'
      rw [hF r hr, (h.2.2 r hr).1, f.symm_apply_apply]
  intro b₀ hb₀
  obtain ⟨r₀, hr₀, hrb₀⟩ := exists_proj_eq hp hp' f hf h hb₀
  have hF₀ : F b₀ = Q.proj r₀ := hrb₀ ▸ hF r₀ hr₀
  obtain ⟨hc, -, h⟩ := h
  refine TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, hU, hV, hpV, rfl⟩ hmem
  have hoff : ∀ b' : NonHausdorffDouble S' p', b'.proj ∉ f '' x → b'.proj ∉ S' →
      f.symm b'.proj ∈ U → Sum.elim (· ∈ U) (· ∈ V) (F b').toSum := fun b' h1 h2 h3 => by
    have h4 := hFp b' h1
    rcases hb : (F b').toSum with y | e
    · have h5 : (F b').proj = y := by simp [NonHausdorffDouble.proj, hb]
      exact (h5.symm.trans h4) ▸ h3
    · have h5 : (F b').proj = p e := by simp [NonHausdorffDouble.proj, hb]
      exact absurd ((h5.symm.trans h4) ▸ (p e).2) (mt (hf' _).1 h2)
  by_cases hbS : b₀.proj ∈ S'
  swap
  · -- off the doubled subset
    have h1 : f.symm b₀.proj ∈ U := by
      rw [← hFp b₀ hb₀]
      rcases hb : (F b₀).toSum with y | e
      · have h2 : (F b₀).proj = y := by simp [NonHausdorffDouble.proj, hb]
        rw [mem_ofPred_eq, hb] at hmem
        exact h2 ▸ hmem
      · have h2 : (F b₀).proj = p e := by simp [NonHausdorffDouble.proj, hb]
        exact absurd ((h2.symm.trans (hFp b₀ hb₀)) ▸ (p e).2) (mt (hf' _).1 hbS)
    have hN : IsOpen {b' : NonHausdorffDouble S' p' | f.symm b'.proj ∈ U ∩ Sᶜ} :=
      (hU.inter hS.isOpen_compl).preimage (f.symm.continuous.comp hpc')
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hN.mem_nhds ⟨h1, mt (hf' _).1 hbS⟩)] with b' h2 h3
    exact hoff b' h2 (mt (hf' _).2 h3.2) h3.1
  · -- on it, where the covering over the target is a homeomorphism near the point
    obtain ⟨e₀', he₀', hpe₀'⟩ := exists_toSum_eq hbS
    obtain ⟨e₀, he₀, hpe₀⟩ := exists_toSum_eq (a := F b₀) (by
      rw [hFp b₀ hb₀]
      exact (hf' _).2 hbS)
    have he₀V : e₀ ∈ V := by
      rw [mem_ofPred_eq, he₀] at hmem
      exact hmem
    obtain ⟨φ, hφ, hpφ⟩ := hp'.isCoveringMap.isLocalHomeomorph e₀'
    obtain ⟨C', hC', hCφ⟩ := isOpen_induced_iff.1
      (hp'.isCoveringMap.isOpenMap _ φ.open_source)
    let O' : Set (NonHausdorffDouble S' p') := {b' | Sum.elim (· ∈ C') (· ∈ φ.source) b'.toSum}
    have hO' : IsOpen O' := isOpen_setOf_elim p' hC' φ.open_source hCφ.symm
    let W : Set Q.E := {r | (Q.proj r).proj ∉ x} ∩ (Q'.proj ∘ Ψ) ⁻¹' O'
    have hW : IsOpen W := (Q'.continuous_proj.comp_continuousOn hc).isOpen_inter_preimage
      (isOpen_off hp hx) hO'
    let V₀ : Set E := V ∩ ofCover p ⁻¹' (Q.proj '' W)
    have hV₀ : IsOpen V₀ := hV.inter ((Q.isOpenMap_proj W hW).preimage (continuous_ofCover p))
    obtain ⟨C, hC, hCV⟩ := isOpen_induced_iff.1 (hp.isCoveringMap.isOpenMap _ hV₀)
    have he₀V₀ : e₀ ∈ V₀ := by
      refine ⟨he₀V, r₀, ⟨hr₀, ?_⟩, NonHausdorffDouble.ext_toSum (hF₀ ▸ he₀)⟩
      rw [mem_preimage, Function.comp_apply, hrb₀, mem_ofPred_eq, he₀']
      exact hφ
    have hCU : ∀ y ∈ C, y ∈ S → y ∈ U := fun y hy hyS => by
      obtain ⟨e, he, hey⟩ : (⟨y, hyS⟩ : S) ∈ p '' V₀ := hCV ▸ hy
      have h1 : p e ∈ Subtype.val ⁻¹' U := hpV ▸ mem_image_of_mem p he.1
      rwa [hey] at h1
    let V' : Set E' := φ.source ∩ {e' | f.symm (p' e') ∈ C}
    have hN : IsOpen {b' : NonHausdorffDouble S' p' |
        Sum.elim (· ∈ C' ∩ f.symm ⁻¹' (C ∩ U)) (· ∈ V') b'.toSum} := by
      refine isOpen_setOf_elim p' (hC'.inter ((hC.inter hU).preimage f.symm.continuous))
        (φ.open_source.inter (hC.preimage (f.symm.continuous.comp
          (continuous_subtype_val.comp hp'.isCoveringMap.continuous)))) ?_
      ext y'
      constructor
      · rintro ⟨e', ⟨h1, h2⟩, rfl⟩
        have h3 : p' e' ∈ Subtype.val ⁻¹' C' := hCφ ▸ mem_image_of_mem p' h1
        exact ⟨h3, h2, hCU _ h2 ((hf' _).2 (p' e').2)⟩
      · rintro ⟨h1, h2, -⟩
        obtain ⟨e', he', rfl⟩ : y' ∈ p' '' φ.source := hCφ ▸ h1
        exact ⟨e', ⟨he', h2⟩, rfl⟩
    have hmemN : Sum.elim (· ∈ C' ∩ f.symm ⁻¹' (C ∩ U)) (· ∈ V') b₀.toSum := by
      rw [he₀']
      refine ⟨hφ, ?_⟩
      rw [mem_ofPred_eq, hpe₀', ← hFp b₀ hb₀, ← hpe₀]
      have h1 : p e₀ ∈ Subtype.val ⁻¹' C := hCV ▸ mem_image_of_mem p he₀V₀
      exact h1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hmemN)]
      with b' h2 h3
    by_cases hbS' : b'.proj ∈ S'
    · obtain ⟨e', he', hpe'⟩ := exists_toSum_eq hbS'
      rw [he'] at h3
      obtain ⟨e, heV, hpe⟩ : (⟨_, (hf' _).2 (p' e').2⟩ : S) ∈ p '' V₀ := hCV ▸ h3.2
      obtain ⟨r, ⟨hrx, hrO⟩, hre⟩ := heV.2
      have h4 : (Q'.proj (Ψ r)).proj = b'.proj := by
        rw [(h r hrx).1, hre, ← hpe', ← f.apply_symm_apply (p' e' : X')]
        exact congrArg (fun y : S => f y) hpe
      obtain ⟨a, ha, hpa⟩ := exists_toSum_eq (a := Q'.proj (Ψ r)) (h4 ▸ hbS')
      have h5 : a ∈ φ.source := by
        rw [mem_preimage, Function.comp_apply, mem_ofPred_eq, ha] at hrO
        exact hrO
      have h6 : a = e' := φ.injOn h5 h3.1 (by
        rw [← hpφ]
        exact Subtype.ext (hpa.trans (h4.trans hpe'.symm)))
      have h7 : Q'.proj (Ψ r) = b' := NonHausdorffDouble.ext_toSum (by rw [ha, h6, he'])
      rw [mem_preimage, ← h7, hF r hrx, hre]
      exact heV.1
    · refine hoff b' h2 hbS' ?_
      rcases hb : b'.toSum with y | e'
      · rw [hb] at h3
        have h4 : b'.proj = y := by simp [NonHausdorffDouble.proj, hb]
        rw [h4]
        exact h3.2.2
      · have h4 : b'.proj = p' e' := by simp [NonHausdorffDouble.proj, hb]
        exact absurd (h4 ▸ (p' e').2) hbS'

/-- **Identifications over a homeomorphism have inverses.** -/
theorem exists_isBundleIdentification_symm (hS : IsClosed S) (hx : IsClosed x) :
    ∃ Ψ' : Q'.E → Q.E, IsBundleIdentification Q' Q R' R f.symm (f '' x) Ψ' ∧
      ∀ r, (Q.proj r).proj ∉ x → Ψ' (Ψ r) = r := by
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  have hex : ∀ b' : NonHausdorffDouble S' p', ∃ r, b'.proj ∉ f '' x →
      (Q.proj r).proj ∉ x ∧ Q'.proj (Ψ r) = b' := fun b' => by
    by_cases hb' : b'.proj ∉ f '' x
    · obtain ⟨r, hr⟩ := exists_proj_eq hp hp' f hf h hb'
      exact ⟨r, fun _ => hr⟩
    · obtain ⟨b, -⟩ := surjective_proj (surjective_of_isDoubleCover hp) (f.symm b'.proj)
      obtain ⟨r, -⟩ := Q.surjective_proj b
      exact ⟨r, fun h => absurd h hb'⟩
  choose lift hlift using hex
  let F : NonHausdorffDouble S' p' → NonHausdorffDouble S p := fun b' => Q.proj (lift b')
  have himg : ∀ r, (Q.proj r).proj ∉ x → (Q'.proj (Ψ r)).proj ∉ f '' x := fun r hr => by
    rw [(h.2.2 r hr).1, f.injective.mem_set_image]
    exact hr
  have hF : ∀ r, (Q.proj r).proj ∉ x → F (Q'.proj (Ψ r)) = Q.proj r := fun r hr =>
    proj_eq_of_proj_eq h (hlift _ (himg r hr)).1 hr (hlift _ (himg r hr)).2
  have hFc := continuousOn_of_proj_eq hp hp' f hf h hS hx hF
  have hO := isOpen_off (Q := Q') hp' (f.isClosedMap x hx)
  have hD' : IsOpen {b' : NonHausdorffDouble S' p' | b'.proj ∉ f '' x} :=
    (f.isClosedMap x hx).isOpen_compl.preimage (NonHausdorffDouble.continuous_proj
      hp'.isCoveringMap.continuous (surjective_of_isDoubleCover hp'))
  obtain ⟨hc, hi, h⟩ := h
  obtain ⟨Ψ', hc'', hΨ'⟩ := exists_bundleMap_inverse Q Q' hD' hFc
    (D := {b | b.proj ∉ x}) (fun b' hb' => (hlift b' hb').1) hc (fun r b' hb' hr => by
      obtain ⟨g, hg⟩ := Q.exists_smul_eq hr.symm
      rw [← hg, (h _ (hlift b' hb').1).2.1, Q'.proj_smul, (hlift b' hb').2])
    fun r hr => (h r hr).2.1
  have hoff : ∀ r', (Q'.proj r').proj ∉ f '' x → (Q.proj (Ψ' r')).proj ∉ x := fun r' hr' => by
    rw [(hΨ' r' hr').1]
    exact (hlift _ hr').1
  have hpos : ∀ r', (Q'.proj r').proj ∉ f '' x →
      (Q.proj (Ψ' r')).proj = f.symm (Q'.proj r').proj := fun r' hr' => by
    have h1 := (h _ (hoff r' hr')).1
    rw [(hΨ' r' hr').2] at h1
    rw [h1, f.symm_apply_apply]
  have hinv : ∀ r, (Q.proj r).proj ∉ x → Ψ' (Ψ r) = r := fun r hr =>
    hi (hoff _ (himg r hr)) hr (hΨ' _ (himg r hr)).2
  refine ⟨Ψ', ⟨hc'', fun r' hr' r₁' hr₁' h1 => ?_, fun r' hr' => ⟨hpos r' hr', fun g => ?_,
    fun hrS => ?_⟩⟩, hinv⟩
  · rw [← (hΨ' r' hr').2, h1, (hΨ' r₁' hr₁').2]
  · have h1 := (h _ (hoff r' hr')).2.1 g
    rw [(hΨ' r' hr').2] at h1
    rw [← h1, hinv]
    rw [Q.proj_smul]
    exact hoff r' hr'
  · have h1 : (Q.proj (Ψ' r')).proj ∈ S := by
      rwa [hpos r' hr', ← hf, f.apply_symm_apply]
    filter_upwards [hO.mem_nhds hr', (hc''.continuousAt (hO.mem_nhds hr')).eventually
      ((h _ (hoff r' hr')).2.2 h1)] with s h2 h3
    rw [← h3, (hΨ' s h2).2]

end Inverse

variable {Z₁ Z₀ : SingularLink}

/-- Every cobordism with singular bundle data is equivalent to itself. -/
theorem equiv_refl (c : SingularLinkCobordism Z₁ Z₀) : c.Equiv c :=
  ⟨OrientedCobordism.Iso.refl _, image_id _, ∅, finite_empty, empty_disjoint _, id,
    ⟨continuousOn_id, injOn_id _, fun _ _ => ⟨rfl, fun _ => rfl, fun _ =>
      Filter.Eventually.of_forall fun _ => Iff.rfl⟩⟩, fun _ => rfl⟩

/-- A point of the boundary is not among interior points. -/
theorem proj_Φ_notMem (c : SingularLinkCobordism Z₁ Z₀) {x : Set c.W}
    (hx : Disjoint x ((𝓡∂ (3 + 1)).boundary c.W)) (q) :
    (c.bundleData.bundle.proj (c.bundleData.Φ q)).proj ∉ x := fun h => by
  refine disjoint_left.1 hx h ?_
  rw [← c.range_incl]
  rcases q with r | r
  · exact ⟨_, ((c.bundleData.isIdentification_inl.2.2 r (notMem_empty _)).1).symm⟩
  · exact ⟨_, ((c.bundleData.isIdentification_inr.2.2 r (notMem_empty _)).1).symm⟩

/-- **Equivalence is symmetric.** -/
theorem equiv_symm {c c' : SingularLinkCobordism Z₁ Z₀} (h : c.Equiv c') : c'.Equiv c := by
  obtain ⟨ψ, hS, x, hx, hb, Ψ, hΨ, hq⟩ := h
  obtain ⟨Ψ', hΨ', hinv⟩ := exists_isBundleIdentification_symm c.bundleData.isDoubleCover
    c'.bundleData.isDoubleCover ψ.toDiffeomorph.toHomeomorph (fun y => by
      rw [← hS]
      exact ψ.toDiffeomorph.injective.mem_set_image) hΨ c.isSmoothSubmanifold.1 hx.isClosed
  refine ⟨ψ.symm, ?_, ψ.toDiffeomorph '' x, hx.image _, ?_, Ψ', hΨ', fun q => ?_⟩
  · rw [← hS]
    exact ψ.toDiffeomorph.toEquiv.symm_image_image _
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hwb
    rw [← c'.range_incl] at hwb
    obtain ⟨y, hy⟩ := hwb
    refine disjoint_left.1 hb hw ?_
    rw [← c.range_incl]
    exact ⟨y, ψ.toDiffeomorph.injective ((ψ.comp_incl y).trans hy)⟩
  · rw [← hq, hinv _ (proj_Φ_notMem c hb q)]

/-- **Equivalence is transitive.** -/
theorem equiv_trans {c c' c'' : SingularLinkCobordism Z₁ Z₀} (h : c.Equiv c')
    (h' : c'.Equiv c'') : c.Equiv c'' := by
  obtain ⟨ψ, hS, x, hx, hb, Ψ, hΨ, hq⟩ := h
  obtain ⟨ψ', hS', x', hx', hb', Ψ', hΨ', hq'⟩ := h'
  refine ⟨ψ.trans ψ', ?_, x ∪ ψ.toDiffeomorph ⁻¹' x',
    hx.union (hx'.preimage ψ.toDiffeomorph.injective.injOn), ?_, Ψ' ∘ Ψ,
    isBundleIdentification_comp c.bundleData.isDoubleCover
      (fun y hy => hS ▸ mem_image_of_mem _ hy) hx.isClosed hΨ hΨ', fun q => ?_⟩
  · rw [← hS', ← hS, image_image]
    rfl
  · refine disjoint_union_left.2 ⟨hb, disjoint_left.2 fun w hw hwb => ?_⟩
    rw [← c.range_incl] at hwb
    obtain ⟨y, rfl⟩ := hwb
    refine disjoint_left.1 hb' hw ?_
    rw [← c'.range_incl]
    exact ⟨y, (ψ.comp_incl y).symm⟩
  · exact (congrArg Ψ' (hq q)).trans (hq' q)

/-- **Equivalence of cobordisms with singular bundle data is an equivalence relation.** -/
theorem equivalence_equiv : Equivalence fun c c' : SingularLinkCobordism Z₁ Z₀ => c.Equiv c' :=
  ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- Two cobordisms with singular bundle data give one morphism exactly when they are equivalent. -/
theorem mk_eq_mk_iff (c c' : SingularLinkCobordism Z₁ Z₀) :
    (Quot.mk _ c : SingularLinkCobordismClass Z₁ Z₀) = Quot.mk _ c' ↔ c.Equiv c' :=
  equivalence_equiv.quot_mk_eq_iff c c'

end AdditionalLemmas.SingularCobordism

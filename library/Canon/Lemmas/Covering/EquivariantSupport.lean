/-
Equivariant homeomorphisms of the total space of a quotient covering map: descent to the base,
and equivariant extension of a homeomorphism supported in a set with disjoint translates.
-/
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.UnitInterval

/-!
# Equivariant homeomorphisms of a covering space

Let `p : E → S` be a quotient covering map for the group `G`.

* A homeomorphism of `E` that commutes with `G` descends to a homeomorphism of `S`
  (`IsQuotientCoveringMap.descend`), and an isotopy through such homeomorphisms descends to an
  isotopy of `S` (`IsQuotientCoveringMap.isotopicB_descend`).
* The translates of a compact subset of `E` form a locally finite family when `S` is Hausdorff
  (`IsQuotientCoveringMap.locallyFinite_smul_of_isCompact`).
* A self-map of `E` that is the identity off a closed set `K` whose translates are pairwise
  disjoint and locally finite extends to the map which is its conjugate by `g` on the translate
  `g • K` and the identity elsewhere (`MulAction.smulExtend`).  The extension commutes with
  `G`, is continuous (also with a parameter), and is a homeomorphism when the map is.  An
  isotopy supported in `K` extends to an isotopy commuting with `G`, and so gives a
  homeomorphism of `S` isotopic to the identity
  (`IsQuotientCoveringMap.exists_homeomorph_isotopicB_of_support`).
-/

open Topology Set Filter

open scoped unitInterval

namespace MulAction

variable {E : Type*} {G : Type*} [Group G] [MulAction G E]

/-- The *equivariant extension* of a self-map `f` of `E` from a set `K`: at a point `g • x`
with `x` in `K` its value is `g • f x` (when the translates of `K` are pairwise disjoint), and
at the points that lie in no translate of `K` it is the identity. -/
noncomputable def smulExtend (G : Type*) [Group G] [MulAction G E] (K : Set E) (f : E → E)
    (x : E) : E :=
  open Classical in if h : ∃ g : G, g⁻¹ • x ∈ K then h.choose • f (h.choose⁻¹ • x) else x

/-- The equivariant extension of `f` from `K` sends `g • x` to `g • f x` for `x` in `K`, when
the translates of `K` are pairwise disjoint. -/
theorem smulExtend_smul {K : Set E} (hdisj : ∀ g : G, ((g • ·) '' K ∩ K).Nonempty → g = 1)
    (f : E → E) {x : E} (hx : x ∈ K) (g : G) : smulExtend G K f (g • x) = g • f x := by
  have h : ∃ g' : G, g'⁻¹ • g • x ∈ K := ⟨g, by rwa [inv_smul_smul]⟩
  have hg : h.choose = g := by
    have h1 : h.choose⁻¹ * g = 1 :=
      hdisj _ ⟨(h.choose⁻¹ * g) • x, ⟨x, hx, rfl⟩, by rw [mul_smul]; exact h.choose_spec⟩
    exact (inv_mul_eq_one.mp h1)
  rw [smulExtend, dif_pos h, hg, inv_smul_smul]

/-- The equivariant extension of a map from `K` fixes the points that lie in no translate of
`K`. -/
theorem smulExtend_of_forall_notMem {K : Set E} (f : E → E) {x : E}
    (hx : ∀ g : G, g • x ∉ K) : smulExtend G K f x = x := by
  rw [smulExtend, dif_neg]
  rintro ⟨g, hg⟩
  exact hx g⁻¹ hg

/-- A point lies in a translate of `K`, or in none. -/
theorem exists_smul_eq_or_forall_notMem (G : Type*) [Group G] [MulAction G E] (K : Set E)
    (x : E) : (∃ (g : G) (y : E), y ∈ K ∧ g • y = x) ∨ ∀ g : G, g • x ∉ K := by
  by_cases h : ∃ g : G, g • x ∈ K
  · obtain ⟨g, hg⟩ := h
    exact Or.inl ⟨g⁻¹, g • x, hg, inv_smul_smul g x⟩
  · exact Or.inr fun g hg => h ⟨g, hg⟩

/-- The equivariant extension of a map commutes with the group. -/
theorem smulExtend_smul_eq {K : Set E} (hdisj : ∀ g : G, ((g • ·) '' K ∩ K).Nonempty → g = 1)
    (f : E → E) (g : G) (x : E) : smulExtend G K f (g • x) = g • smulExtend G K f x := by
  rcases exists_smul_eq_or_forall_notMem G K x with ⟨h, y, hy, rfl⟩ | hx
  · rw [← mul_smul, smulExtend_smul hdisj f hy, smulExtend_smul hdisj f hy, mul_smul]
  · rw [smulExtend_of_forall_notMem f hx, smulExtend_of_forall_notMem]
    intro h
    rw [← mul_smul]
    exact hx _

/-- A bijection of `E` that fixes the points off `K` maps `K` into itself. -/
theorem apply_mem_of_forall_notMem {K : Set E} (ψ : E ≃ E) (hψ : ∀ x ∉ K, ψ x = x) {x : E}
    (hx : x ∈ K) : ψ x ∈ K := by
  by_contra h
  have h1 : ψ x = x := ψ.injective (hψ _ h)
  exact h (h1.symm ▸ hx)

/-- The inverse of a bijection of `E` that fixes the points off `K` fixes them too. -/
theorem symm_apply_of_forall_notMem {K : Set E} (ψ : E ≃ E) (hψ : ∀ x ∉ K, ψ x = x) {x : E}
    (hx : x ∉ K) : ψ.symm x = x := by
  rw [Equiv.symm_apply_eq, hψ x hx]

/-- The equivariant extensions of a bijection supported in `K` and of its inverse are inverse
to each other. -/
theorem smulExtend_symm_smulExtend {K : Set E}
    (hdisj : ∀ g : G, ((g • ·) '' K ∩ K).Nonempty → g = 1) (ψ : E ≃ E)
    (hψ : ∀ x ∉ K, ψ x = x) (x : E) : smulExtend G K ψ.symm (smulExtend G K ψ x) = x := by
  rcases exists_smul_eq_or_forall_notMem G K x with ⟨g, y, hy, rfl⟩ | hx
  · rw [smulExtend_smul hdisj _ hy,
      smulExtend_smul hdisj _ (apply_mem_of_forall_notMem ψ hψ hy), Equiv.symm_apply_apply]
  · rw [smulExtend_of_forall_notMem _ hx, smulExtend_of_forall_notMem _ hx]

variable [TopologicalSpace E]

/-- **Continuity of the equivariant extension, with a parameter.**  Let `K` be a closed subset
of a Hausdorff space `E` whose translates under `G` are pairwise disjoint and locally finite.
If `F : T × E → E` is continuous and every `F (t, ·)` fixes the points off `K`, then the
equivariant extensions of the maps `F (t, ·)` from `K` form a continuous map on `T × E`. -/
theorem continuous_smulExtend [T2Space E] [ContinuousConstSMul G E] {K : Set E}
    (hK : IsClosed K) (hdisj : ∀ g : G, ((g • ·) '' K ∩ K).Nonempty → g = 1)
    (hlf : LocallyFinite fun g : G => (g • ·) '' K) {T : Type*} [TopologicalSpace T]
    {F : T × E → E} (hF : Continuous F) (hFK : ∀ t, ∀ x ∉ K, F (t, x) = x) :
    Continuous fun q : T × E => smulExtend G K (fun x => F (q.1, x)) q.2 := by
  -- the points fixed by all the maps `F (t, ·)` contain the closure of the complement of `K`
  have hfix : ∀ t, ∀ y ∈ closure Kᶜ, F (t, y) = y := by
    intro t
    have hcl : IsClosed {y : E | F (t, y) = y} :=
      isClosed_eq (hF.comp (Continuous.prodMk_right t)) continuous_id
    exact closure_minimal (fun y hy => hFK t y hy) hcl
  -- the closed cover: the translates of `K` and the closure of the complement of their union
  let A : Option G → Set (T × E) := fun o =>
    o.elim (Prod.snd ⁻¹' closure (⋃ g : G, (g • ·) '' K)ᶜ) fun g => Prod.snd ⁻¹' ((g • ·) '' K)
  have hAlf : LocallyFinite A :=
    locallyFinite_option.mpr (hlf.preimage_continuous continuous_snd)
  have himage : ∀ g : G, (g • ·) '' K = (g⁻¹ • ·) ⁻¹' K := by
    intro g
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨g⁻¹ • x, hx, smul_inv_smul g x⟩
  have hAcl : ∀ o, IsClosed (A o) := by
    rintro (_ | g)
    · exact isClosed_closure.preimage continuous_snd
    · refine IsClosed.preimage continuous_snd ?_
      rw [himage]
      exact hK.preimage (continuous_const_smul g⁻¹)
  have hAcov : ⋃ o, A o = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases hq : q.2 ∈ ⋃ g : G, (g • ·) '' K
    · obtain ⟨g, hg⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨some g, hg⟩
    · exact mem_iUnion.mpr ⟨none, subset_closure hq⟩
  refine hAlf.continuous hAcov hAcl ?_
  rintro (_ | g)
  · -- on the closure of the complement the extension is the second projection
    refine continuous_snd.continuousOn.congr ?_
    rintro ⟨t, x⟩ hx
    change smulExtend G K (fun x => F (t, x)) x = x
    change x ∈ closure (⋃ g : G, (g • ·) '' K)ᶜ at hx
    rcases exists_smul_eq_or_forall_notMem G K x with ⟨g, y, hy, rfl⟩ | hx'
    · rw [smulExtend_smul hdisj _ hy]
      have hy' : y ∈ closure Kᶜ := by
        have hmaps : MapsTo (g⁻¹ • ·) (⋃ g : G, (g • ·) '' K)ᶜ Kᶜ := by
          intro z hz hzK
          exact hz (mem_iUnion.mpr ⟨g, g⁻¹ • z, hzK, smul_inv_smul g z⟩)
        simpa using map_mem_closure (continuous_const_smul g⁻¹) hx hmaps
      rw [hfix t y hy']
    · exact smulExtend_of_forall_notMem _ hx'
  · -- on the translate `g • K` the extension is the conjugate by `g`
    have hcont : Continuous fun q : T × E => g • F (q.1, g⁻¹ • q.2) :=
      (continuous_const_smul g).comp
        (hF.comp (continuous_fst.prodMk ((continuous_const_smul g⁻¹).comp continuous_snd)))
    refine hcont.continuousOn.congr ?_
    rintro ⟨t, x⟩ ⟨y, hy, rfl⟩
    change smulExtend G K (fun x => F (t, x)) (g • y) = g • F (t, g⁻¹ • g • y)
    rw [smulExtend_smul hdisj _ hy, inv_smul_smul]

/-- The equivariant extension of a continuous self-map of `E` that fixes the points off a
closed set `K` with pairwise disjoint, locally finite translates is continuous. -/
theorem continuous_smulExtend_of_support [T2Space E] [ContinuousConstSMul G E] {K : Set E}
    (hK : IsClosed K) (hdisj : ∀ g : G, ((g • ·) '' K ∩ K).Nonempty → g = 1)
    (hlf : LocallyFinite fun g : G => (g • ·) '' K) {f : E → E} (hf : Continuous f)
    (hfK : ∀ x ∉ K, f x = x) : Continuous (smulExtend G K f) :=
  (continuous_smulExtend (T := PUnit.{1}) (F := fun q => f q.2) hK hdisj hlf
    (hf.comp continuous_snd) fun _ => hfK).comp (Continuous.prodMk_right PUnit.unit)

/-- **Equivariant extension of a homeomorphism.**  A homeomorphism `ψ` of a Hausdorff space
`E` that fixes the points off a closed set `K` whose translates under `G` are pairwise disjoint
and locally finite extends to a homeomorphism of `E` that commutes with `G`, is the conjugate of
`ψ` by `g` on the translate `g • K`, and fixes the points outside the translates of `K`. -/
noncomputable def smulExtendHomeomorph [T2Space E] [ContinuousConstSMul G E] {K : Set E}
    (hK : IsClosed K) (hdisj : ∀ g : G, ((g • ·) '' K ∩ K).Nonempty → g = 1)
    (hlf : LocallyFinite fun g : G => (g • ·) '' K) (ψ : E ≃ₜ E) (hψ : ∀ x ∉ K, ψ x = x) :
    E ≃ₜ E where
  toFun := smulExtend G K ψ
  invFun := smulExtend G K ψ.symm
  left_inv := smulExtend_symm_smulExtend hdisj ψ.toEquiv hψ
  right_inv := smulExtend_symm_smulExtend hdisj ψ.toEquiv.symm fun _ hx =>
    symm_apply_of_forall_notMem ψ.toEquiv hψ hx
  continuous_toFun := continuous_smulExtend_of_support hK hdisj hlf ψ.continuous hψ
  continuous_invFun := continuous_smulExtend_of_support hK hdisj hlf ψ.symm.continuous
    fun _ hx => symm_apply_of_forall_notMem ψ.toEquiv hψ hx

end MulAction

namespace IsQuotientCoveringMap

variable {E S : Type*} [TopologicalSpace E] [TopologicalSpace S] {p : E → S}
  {G : Type*} [Group G] [MulAction G E]

/-- The composite of a quotient covering map with a self-map of the total space that commutes
with the group is constant on the fibres. -/
theorem factorsThrough_of_equivariant (hp : IsQuotientCoveringMap p G) {Φ : E → E}
    (hΦ : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) : Function.FactorsThrough (p ∘ Φ) p := by
  intro e₁ e₂ h
  obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp h
  change p (Φ (g • e₂)) = p (Φ e₂)
  rw [hΦ, hp.map_smul]

/-- The inverse of a homeomorphism of the total space that commutes with the group commutes
with the group. -/
theorem symm_smul_of_equivariant (Φ : E ≃ₜ E) (hΦ : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e)
    (g : G) (e : E) : Φ.symm (g • e) = g • Φ.symm e := by
  rw [Homeomorph.symm_apply_eq, hΦ, Homeomorph.apply_symm_apply]

/-- The self-map of the base induced by a self-map `Φ` of the total space of a quotient
covering map: it sends `p e` to `p (Φ e)` when `Φ` commutes with the group. -/
noncomputable def descendFun (hp : IsQuotientCoveringMap p G) (Φ : E → E) (s : S) : S :=
  p (Φ (Function.surjInv hp.surjective s))

/-- The induced map of the base sends `p e` to `p (Φ e)`. -/
theorem descendFun_apply (hp : IsQuotientCoveringMap p G) {Φ : E → E}
    (hΦ : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) (e : E) :
    hp.descendFun Φ (p e) = p (Φ e) :=
  hp.factorsThrough_of_equivariant hΦ (Function.surjInv_eq hp.surjective (p e))

/-- The map of the base induced by a continuous equivariant map is continuous. -/
theorem continuous_descendFun (hp : IsQuotientCoveringMap p G) {Φ : E → E}
    (hΦc : Continuous Φ) (hΦ : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) :
    Continuous (hp.descendFun Φ) := by
  rw [hp.toIsQuotientMap.continuous_iff]
  have h : hp.descendFun Φ ∘ p = p ∘ Φ := funext fun e => hp.descendFun_apply hΦ e
  rw [h]
  exact hp.continuous.comp hΦc

/-- **Descent of an equivariant homeomorphism.**  A homeomorphism `Φ` of the total space of a
quotient covering map `p : E → S` that commutes with the group descends to the homeomorphism
of `S` sending `p e` to `p (Φ e)`. -/
noncomputable def descend (hp : IsQuotientCoveringMap p G) (Φ : E ≃ₜ E)
    (hΦ : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) : S ≃ₜ S where
  toFun := hp.descendFun Φ
  invFun := hp.descendFun Φ.symm
  left_inv s := by
    obtain ⟨e, rfl⟩ := hp.surjective s
    rw [hp.descendFun_apply hΦ,
      hp.descendFun_apply (symm_smul_of_equivariant Φ hΦ), Homeomorph.symm_apply_apply]
  right_inv s := by
    obtain ⟨e, rfl⟩ := hp.surjective s
    rw [hp.descendFun_apply (symm_smul_of_equivariant Φ hΦ),
      hp.descendFun_apply hΦ, Homeomorph.apply_symm_apply]
  continuous_toFun := hp.continuous_descendFun Φ.continuous hΦ
  continuous_invFun := hp.continuous_descendFun Φ.symm.continuous
    (symm_smul_of_equivariant Φ hΦ)

/-- The descended homeomorphism sends `p e` to `p (Φ e)`. -/
theorem descend_apply (hp : IsQuotientCoveringMap p G) (Φ : E ≃ₜ E)
    (hΦ : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) (e : E) :
    hp.descend Φ hΦ (p e) = p (Φ e) :=
  hp.descendFun_apply hΦ e

/-- A homeomorphism of the base that is covered by `Φ` is the descended homeomorphism. -/
theorem eq_descend (hp : IsQuotientCoveringMap p G) (Φ : E ≃ₜ E)
    (hΦ : ∀ (g : G) (e : E), Φ (g • e) = g • Φ e) {φ : S ≃ₜ S}
    (hφ : ∀ e, φ (p e) = p (Φ e)) : φ = hp.descend Φ hΦ := by
  ext s
  obtain ⟨e, rfl⟩ := hp.surjective s
  rw [hφ, descend_apply]

/-- The identity descends to the identity. -/
theorem descend_refl (hp : IsQuotientCoveringMap p G) :
    hp.descend (Homeomorph.refl E) (fun _ _ => rfl) = Homeomorph.refl S :=
  (hp.eq_descend _ _ fun _ => rfl).symm

/-- **Descent of an equivariant isotopy.**  If `F` is a continuous family of homeomorphisms of
the total space, indexed by the unit interval, each commuting with the group, then the
homeomorphisms of the base covered by its two ends are isotopic. -/
theorem isotopicB_descend (hp : IsQuotientCoveringMap p G) (F : C(I × E, E))
    (hF : ∀ t, IsHomeomorph fun e => F (t, e))
    (hFG : ∀ (t : I) (g : G) (e : E), F (t, g • e) = g • F (t, e)) (Φ₀ Φ₁ : E ≃ₜ E)
    (h0 : ∀ e, F (0, e) = Φ₀ e) (h1 : ∀ e, F (1, e) = Φ₁ e) :
    (hp.descend Φ₀ fun g e => by rw [← h0, ← h0, hFG]).IsotopicB
      (hp.descend Φ₁ fun g e => by rw [← h1, ← h1, hFG]) := by
  have hq : IsQuotientMap (Prod.map id p : I × E → I × S) :=
    (IsOpenQuotientMap.prodMap IsOpenQuotientMap.id hp.isOpenQuotientMap).isQuotientMap
  have hH : ∀ (t : I) (e : E), hp.descendFun (fun x => F (t, x)) (p e) = p (F (t, e)) :=
    fun t e => hp.descendFun_apply (fun g x => hFG t g x) e
  have hcont : Continuous fun q : I × S => hp.descendFun (fun x => F (q.1, x)) q.2 := by
    rw [hq.continuous_iff]
    have h : (fun q : I × S => hp.descendFun (fun x => F (q.1, x)) q.2) ∘ Prod.map id p =
        fun q : I × E => p (F q) := funext fun q => hH q.1 q.2
    rw [h]
    exact hp.continuous.comp F.continuous
  refine Homeomorph.isotopic_iff.2 ⟨⟨_, hcont⟩, fun s => ?_, fun s => ?_, fun t => ?_⟩
  · obtain ⟨e, rfl⟩ := hp.surjective s
    change hp.descendFun (fun x => F (0, x)) (p e) = _
    rw [hH, h0, descend_apply]
  · obtain ⟨e, rfl⟩ := hp.surjective s
    change hp.descendFun (fun x => F (1, x)) (p e) = _
    rw [hH, h1, descend_apply]
  · exact (hp.descend (hF t).homeomorph fun g e => hFG t g e).isHomeomorph

/-- **Translates of a compact set are locally finite.**  For a quotient covering map onto a
Hausdorff space, every point of the total space has a neighbourhood that meets only finitely
many translates of a given compact set. -/
theorem locallyFinite_smul_of_isCompact [T2Space S] (hp : IsQuotientCoveringMap p G)
    {K : Set E} (hK : IsCompact K) : LocallyFinite fun g : G => (g • ·) '' K := by
  have := hp.toContinuousConstSMul
  intro e
  -- around each point `k` of `K` and around `e`, neighbourhoods linked by at most one `g`
  have hloc : ∀ k ∈ K, ∃ U ∈ 𝓝 k, ∃ V ∈ 𝓝 e, {g : G | ((g • ·) '' U ∩ V).Nonempty}.Finite := by
    intro k _
    by_cases hke : p k = p e
    · obtain ⟨h, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hke.symm
      obtain ⟨W, hW, hWd⟩ := hp.disjoint (h • k)
      refine ⟨(h • ·) ⁻¹' W, (continuous_const_smul h).continuousAt.preimage_mem_nhds hW, W, hW,
        (finite_singleton h).subset ?_⟩
      rintro g ⟨_, ⟨u, hu, rfl⟩, hgu⟩
      have h1 : g * h⁻¹ = 1 :=
        hWd _ ⟨g • u, ⟨h • u, hu, by simp [mul_smul]⟩, hgu⟩
      exact mul_inv_eq_one.mp h1
    · obtain ⟨A, B, hA, hB, hkA, heB, hAB⟩ := t2_separation hke
      refine ⟨p ⁻¹' A, (hA.preimage hp.continuous).mem_nhds hkA, p ⁻¹' B,
        (hB.preimage hp.continuous).mem_nhds heB, ?_⟩
      convert finite_empty
      refine eq_empty_of_forall_notMem ?_
      rintro g ⟨_, ⟨u, hu, rfl⟩, hgu⟩
      exact Set.disjoint_left.mp hAB (show p u ∈ A from hu)
        (by rw [← hp.map_smul g]; exact hgu)
  choose! U hU V hV hfin using hloc
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover U fun k hk => hU k hk
  refine ⟨⋂ k ∈ t, V k, (biInter_finset_mem t).mpr fun k hk => hV k (htK k hk), ?_⟩
  refine (t.finite_toSet.biUnion fun k hk => hfin k (htK k hk)).subset ?_
  rintro g ⟨_, ⟨y, hy, rfl⟩, hgy⟩
  obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp (hcov hy)
  exact mem_iUnion₂.mpr ⟨k, hk, g • y, ⟨y, hyk, rfl⟩, mem_iInter₂.mp hgy k hk⟩

/-- **Equivariant extension of an isotopy with small support.**  Let `p : E → S` be a quotient
covering map for `G`, with `E` Hausdorff, and let `K` be a closed subset of `E` whose
translates are pairwise disjoint and locally finite.  Let `F` be an isotopy of `E` starting at
the identity, every stage of which fixes the points off `K`.  Then there are a homeomorphism
`Ψ` of `E` commuting with `G` and the homeomorphism `ψ` of `S` that it covers, such that `Ψ` is
the conjugate by `g` of the end of the isotopy on each translate `g • K`, fixes the points
outside the translates of `K`, and `ψ` is isotopic to the identity. -/
theorem exists_homeomorph_isotopicB_of_support [T2Space E] (hp : IsQuotientCoveringMap p G)
    {K : Set E} (hK : IsClosed K) (hdisj : ∀ g : G, ((g • ·) '' K ∩ K).Nonempty → g = 1)
    (hlf : LocallyFinite fun g : G => (g • ·) '' K) (F : C(I × E, E))
    (hF : ∀ t, IsHomeomorph fun e => F (t, e)) (hFK : ∀ t, ∀ x ∉ K, F (t, x) = x)
    (hF0 : ∀ x, F (0, x) = x) :
    ∃ (Ψ : E ≃ₜ E) (ψ : S ≃ₜ S), (∀ (g : G) (e : E), Ψ (g • e) = g • Ψ e) ∧
      (∀ e, ψ (p e) = p (Ψ e)) ∧ (∀ (g : G), ∀ x ∈ K, Ψ (g • x) = g • F (1, x)) ∧
      (∀ x, (∀ g : G, g • x ∉ K) → Ψ x = x) ∧ (Homeomorph.refl S).IsotopicB ψ := by
  have := hp.toContinuousConstSMul
  -- the extended isotopy
  let F' : C(I × E, E) :=
    ⟨fun q => MulAction.smulExtend G K (fun x => F (q.1, x)) q.2,
      MulAction.continuous_smulExtend hK hdisj hlf F.continuous hFK⟩
  have hF'G : ∀ (t : I) (g : G) (e : E), F' (t, g • e) = g • F' (t, e) := fun t g e =>
    MulAction.smulExtend_smul_eq hdisj (fun x => F (t, x)) g e
  have hF' : ∀ t, IsHomeomorph fun e => F' (t, e) := fun t =>
    (MulAction.smulExtendHomeomorph hK hdisj hlf (hF t).homeomorph (hFK t)).isHomeomorph
  have hF'0 : ∀ e, F' (0, e) = Homeomorph.refl E e := by
    intro e
    change MulAction.smulExtend G K (fun x => F (0, x)) e = e
    rcases MulAction.exists_smul_eq_or_forall_notMem G K e with ⟨g, y, hy, rfl⟩ | he
    · rw [MulAction.smulExtend_smul hdisj _ hy, hF0]
    · exact MulAction.smulExtend_of_forall_notMem _ he
  let Ψ : E ≃ₜ E := (hF' 1).homeomorph
  have hΨ : ∀ e, F' (1, e) = Ψ e := fun _ => rfl
  have hiso := hp.isotopicB_descend F' hF' hF'G (Homeomorph.refl E) Ψ hF'0 hΨ
  rw [hp.descend_refl] at hiso
  refine ⟨Ψ, _, fun g e => hF'G 1 g e, fun e => hp.descend_apply Ψ _ e, fun g x hx => ?_,
    fun x hx => ?_, hiso⟩
  · exact MulAction.smulExtend_smul hdisj (fun y => F (1, y)) hx g
  · exact MulAction.smulExtend_of_forall_notMem (fun y => F (1, y)) hx

end IsQuotientCoveringMap

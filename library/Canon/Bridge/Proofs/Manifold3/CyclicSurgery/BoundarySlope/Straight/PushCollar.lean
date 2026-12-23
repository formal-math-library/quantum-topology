/-
A pair of pieces made straight in a collar of the boundary torus by pulling back along a push.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.InFilling
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Collar

/-!
# Straightening at the torus

Let two closed sets cover a manifold bounded by a torus, lie on it in the standard position and be
half spaces in charts at their common points.  A map `R` that crushes a collar onto the torus and
has a section `e`, the push into the manifold, pulls them back to a split that is straight in the
collar, still flat at its surface, and deformed to the old pair along the fibres of `R`.

## Main results

* `CyclicSurgery.exists_torusCollar`: a collar of the torus.
* `CyclicSurgery.exists_split_of_straight`: the split.
-/

open Set Metric Topology Real
open scoped unitInterval NNReal

noncomputable section

namespace CyclicSurgery

variable {M : Type*} [TopologicalSpace M]

/-- The half line as a half-open interval. -/
def squash : ℝ≥0 ≃ₜ Ico (0 : ℝ) 1 where
  toFun r := ⟨r / (1 + r), div_nonneg r.2 (by positivity),
    (div_lt_one (by positivity)).2 (by linarith [r.coe_nonneg])⟩
  invFun s := ⟨s / (1 - s), div_nonneg s.2.1 (by linarith [s.2.2])⟩
  left_inv r := by
    apply NNReal.coe_injective
    have : (1 : ℝ) + r ≠ 0 := by positivity
    show (r : ℝ) / (1 + r) / (1 - r / (1 + r)) = r
    field_simp
    ring
  right_inv s := by
    apply Subtype.ext
    have : (1 : ℝ) - s ≠ 0 := by linarith [s.2.2]
    show (s : ℝ) / (1 - s) / (1 + s / (1 - s)) = s
    field_simp
    ring
  continuous_toFun := (NNReal.continuous_coe.div (by fun_prop) fun r : ℝ≥0 => by
    positivity).subtype_mk _
  continuous_invFun := (continuous_subtype_val.div (by fun_prop)
    fun s : Ico (0 : ℝ) 1 => by linarith [s.2.2]).subtype_mk _

/-- A torus that is the boundary of a compact manifold has a collar. -/
theorem exists_torusCollar [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    {τ : Circle × Circle → M} (hτ : IsEmbedding τ) (hbd : range τ = TopManifold.boundary 3 M) :
    ∃ c : (Circle × Circle) × ℝ≥0 → M, IsOpenEmbedding c ∧ (∀ q, c (q, 0) = τ q) ∧
      ∀ q r, c (q, r) ∈ range τ → r = 0 := by
  have := hM.t2Space
  obtain ⟨U, c, -, hU, hc, hfoot, hmeet, -⟩ := hM.toOther.exists_collar isCompact_univ
  rw [hM.boundary_eq_other] at hbd
  let f : Circle × Circle → U := fun q =>
    ⟨⟨τ q, hbd ▸ mem_range_self q⟩, hU _ (mem_univ _)⟩
  have hf : Continuous f := by fun_prop
  have hfb : Function.Bijective f := by
    refine ⟨fun p q h => hτ.injective (congrArg (fun z : U => z.1.1) h), fun z => ?_⟩
    obtain ⟨q, hq⟩ : z.1.1 ∈ range τ := hbd.symm ▸ z.1.2
    exact ⟨q, Subtype.ext (Subtype.ext hq)⟩
  let F : Circle × Circle ≃ₜ U := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  refine ⟨c ∘ F.prodCongr squash, hc.comp (F.prodCongr squash).isOpenEmbedding, fun q => ?_,
    fun q r h => ?_⟩
  · have : squash 0 = ⟨0, by simp⟩ := Subtype.ext (show ((0 : ℝ≥0) : ℝ) / (1 + 0) = 0 by simp)
    show c (f q, squash 0) = τ q
    rw [this, hfoot]
  · have h0 := hmeet (f q, squash r) (hbd.subset h)
    exact NNReal.coe_eq_zero.1 ((div_eq_zero_iff.1 (show (r : ℝ) / (1 + r) = 0 from h0)).resolve_right
      (by positivity))

/-- A continuous map of the collar that at heights from two on agrees with one of the manifold
extends it continuously. -/
theorem continuous_extend_collar [T2Space M] {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {c : (Circle × Circle) × ℝ≥0 → M} (hc : IsOpenEmbedding c)
    {f : Y × (Circle × Circle) × ℝ≥0 → Z} (hf : Continuous f) {g : Y × M → Z} (hg : Continuous g)
    (heq : ∀ y q r, 2 ≤ r → f (y, q, r) = g (y, c (q, r))) :
    Continuous (Function.extend (Prod.map id c) f g) := by
  have hinj : Function.Injective (Prod.map (id : Y → Y) c) :=
    Function.injective_id.prodMap hc.injective
  have hopen : IsOpenEmbedding (Prod.map (id : Y → Y) c) := IsOpenEmbedding.id.prodMap hc
  refine continuous_iff_continuousAt.2 fun ⟨y, x⟩ => ?_
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    have he : Function.extend (Prod.map id c) f g ∘ Prod.map id c = f :=
      funext fun a => hinj.extend_apply f g a
    rw [show (y, c p) = Prod.map id c (y, p) from rfl, ← hopen.continuousAt_iff, he]
    exact hf.continuousAt
  · have hK : IsClosed (c '' (univ ×ˢ Iic 2)) :=
      ((isCompact_univ.prod (by
        rw [← Icc_bot]; exact isCompact_Icc)).image hc.continuous).isClosed
    have hmem : x ∈ (c '' (univ ×ˢ Iic 2))ᶜ := fun h => hx (image_subset_range _ _ h)
    refine hg.continuousAt.congr ?_
    filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
      (show (y, x).2 ∈ (c '' (univ ×ˢ Iic 2))ᶜ from hmem)] with ⟨y', x'⟩ hx'
    by_cases h : ∃ p, Prod.map id c p = (y', x')
    · obtain ⟨⟨y'', q, r⟩, hp⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact ((hinj.extend_apply f g (y'', q, r)).trans
        (heq _ _ _ (le_of_lt (not_le.1 fun hr => hx' ⟨(q, r), ⟨mem_univ _, hr⟩, rfl⟩)))).symm
    · rw [Function.extend_apply' _ _ _ h]

/-- A continuous injective map of an open set of interior points into space is a chart. -/
theorem exists_chart_of_injOn (hM : TopManifold.IsTopologicalManifold 3 M) {N : Set M}
    (hN : IsOpen N) (hNint : Disjoint N (TopManifold.boundary 3 M))
    {G : M → EuclideanSpace ℝ (Fin 2) × ℝ} (hG : ContinuousOn G N) (hinj : InjOn G N)
    {y₀ : M} (hy₀ : y₀ ∈ N) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), y₀ ∈ Φ.source ∧ Φ.source = N ∧
      ∀ y ∈ N, Φ y = G y := by
  have : Nonempty M := ⟨y₀⟩
  have hop : IsOpenMap (N.domRestrict G) := Brouwer.isOpenMap_of_continuous_of_injective
    (ι := id) (E := EuclideanSpace ℝ (Fin 3)) (by simp) continuous_id Function.injective_id
    (fun p => by
      obtain ⟨e, he⟩ : (p : M) ∈ Canon.manifoldInterior 3 M :=
        hM.compl_boundary_eq_other ▸ fun h => hNint.le_bot ⟨p.2, h⟩
      exact ⟨e.subtypeRestr (s := ⟨N, hN⟩) ⟨p⟩, by simpa using he⟩)
    (fun q => ⟨OpenPartialHomeomorph.refl _, trivial⟩)
    hG.domRestrict (Set.injOn_iff_injective.1 hinj)
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv G N) hG hop hN,
    hy₀, rfl, fun _ _ => rfl⟩

/-- **Straightening.** The pieces pulled back along the crushing map `R` of a collar form a flat
split; `R` has a section `e`, and `e ∘ R` is deformed to the identity along the fibres of `R`. -/
theorem exists_split_of_straight [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    {τ : Circle × Circle → M} (hτ : IsEmbedding τ) (hbd : range τ = TopManifold.boundary 3 M)
    {A₁ A₂ : Set M} (h₁ : IsClosed A₁) (h₂ : IsClosed A₂) (hu : A₁ ∪ A₂ = univ)
    {m : ℕ} (hm : 0 < m)
    (hside : ∀ q : Circle × Circle, (τ q ∈ A₁ ↔ ((q.2 : ℂ) ^ m).im ≤ 0) ∧
      (τ q ∈ A₂ ↔ 0 ≤ ((q.2 : ℂ) ^ m).im))
    (hchart : ∀ x ∈ A₁ ∩ A₂, x ∈ range τ →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧ (Φ x).1 0 = 0 ∧
        ∀ y ∈ Φ.source, (y ∈ A₁ ↔ 0 ≤ (Φ y).1 2) ∧ (y ∈ A₂ ↔ (Φ y).1 2 ≤ 0))
    (hflat : ∀ x ∈ A₁ ∩ A₂, x ∉ range τ →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ A₁ ↔ 0 ≤ Φ y 2) ∧ (y ∈ A₂ ↔ Φ y 2 ≤ 0)) :
    ∃ (S : Split M) (e R : C(M, M)) (H : C(I × M, M)), S.num = m ∧ (∀ q, S.torus q = τ q) ∧
      S.pieceOne = R ⁻¹' A₁ ∧ S.pieceTwo = R ⁻¹' A₂ ∧ (∀ x, R (e x) = x) ∧
      (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = e (R x)) ∧ (∀ t x, R (H (t, x)) = R x) ∧
      (∀ q, R (τ q) = τ q) ∧
      (∃ K : C(I × M, M), (∀ x, K (0, x) = R x) ∧ (∀ x, K (1, x) = x) ∧
        ∀ t q, K (t, τ q) = τ q) ∧ ∀ y ∈ S.surface, y ∉ range S.collar →
        ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), y ∈ Φ.source ∧
          ∀ z ∈ Φ.source, (z ∈ S.pieceOne ↔ 0 ≤ (Φ z).2) ∧ (z ∈ S.pieceTwo ↔ (Φ z).2 ≤ 0) := by
  have := hM.t2Space
  obtain ⟨c, hc, hc0, hcmeet⟩ := exists_torusCollar hM hτ hbd
  let crush : ℝ≥0 → ℝ≥0 := fun r => min r (2 * (r - 1))
  let push : ℝ≥0 → ℝ≥0 := fun r => max r (r / 2 + 1)
  have hcrush2 : ∀ r, 2 ≤ r → crush r = r := fun r hr => min_eq_left (by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub (le_trans one_le_two hr)]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    push_cast; linarith)
  have hcrush1 : ∀ r, r ≤ 1 → crush r = 0 := fun r hr => by
    simp [crush, tsub_eq_zero_of_le hr]
  have hpush2 : ∀ r, 2 ≤ r → push r = r := fun r hr => max_eq_left (by
    rw [← NNReal.coe_le_coe]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    push_cast; linarith)
  have hcp : ∀ r, crush (push r) = r := fun r => by
    rcases le_total 2 r with h | h
    · rw [hpush2 r h, hcrush2 r h]
    · have h' : (r : ℝ) ≤ 2 := by exact_mod_cast h
      have e1 : push r = r / 2 + 1 := max_eq_right (by
        rw [← NNReal.coe_le_coe]; push_cast; linarith)
      rw [e1]
      simp only [crush, add_tsub_cancel_right]
      rw [mul_div_cancel₀ _ two_ne_zero]
      exact min_eq_right (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
  have hpc : ∀ r, push (crush r) = max r 1 := fun r => by
    rcases le_total r 1 with h | h
    · simp [hcrush1 r h, push, max_eq_right h]
    rcases le_total 2 r with h2 | h2
    · rw [hcrush2 r h2, hpush2 r h2, max_eq_left h]
    · have h' : (1 : ℝ) ≤ r := by exact_mod_cast h
      have h2' : (r : ℝ) ≤ 2 := by exact_mod_cast h2
      have e1 : crush r = 2 * (r - 1) := min_eq_right (by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub h]; push_cast; linarith)
      rw [e1, max_eq_left h]
      simp only [push]
      rw [mul_div_cancel_left₀ _ two_ne_zero, tsub_add_cancel_of_le h]
      exact max_eq_right (by rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub h]
                             push_cast; linarith)
  let mix : I → ℝ≥0 → ℝ≥0 := fun t r =>
    Real.toNNReal ((1 - (t : ℝ)) * r + t * max (r : ℝ) 1)
  have hmix_le : ∀ t r, r ≤ 1 → mix t r ≤ 1 := fun t r hr => by
    have : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    rw [Real.toNNReal_le_one, max_eq_right this]
    nlinarith [t.2.1, t.2.2]
  have hmix_ge : ∀ t r, 1 ≤ r → mix t r = r := fun t r hr => by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    simp only [mix, max_eq_left this]
    rw [show (1 - (t : ℝ)) * r + t * r = r by ring, Real.toNNReal_coe]
  have hcm : ∀ t r, crush (mix t r) = crush r := fun t r => by
    rcases le_total r 1 with h | h
    · rw [hcrush1 r h, hcrush1 _ (hmix_le t r h)]
    · rw [hmix_ge t r h]
  -- the four maps
  have hinjc : ∀ Y : Type, Function.Injective (Prod.map (id : Y → Y) c) := fun _ =>
    Function.injective_id.prodMap hc.injective
  let ext : (ℝ≥0 → ℝ≥0) → Unit × M → M := fun φ =>
    Function.extend (Prod.map id c)
      (fun p : Unit × (Circle × Circle) × ℝ≥0 => c (p.2.1, φ p.2.2)) Prod.snd
  have hext : ∀ φ, Continuous φ → (∀ r, 2 ≤ r → φ r = r) → Continuous fun x => ext φ ((), x) :=
    fun φ hφ hφ2 => (continuous_extend_collar hc (hc.continuous.comp (by fun_prop)) continuous_snd
      fun _ q r hr => by simp [hφ2 r hr]).comp (Continuous.prodMk_right ())
  let R : C(M, M) := ⟨fun x => ext crush ((), x), hext _ (by fun_prop) hcrush2⟩
  let e : C(M, M) := ⟨fun x => ext push ((), x), hext _ (by fun_prop) hpush2⟩
  have hRc : ∀ p : (Circle × Circle) × ℝ≥0, R (c p) = c (p.1, crush p.2) := fun p =>
    (hinjc Unit).extend_apply (fun p => c (p.2.1, crush p.2.2)) Prod.snd ((), p)
  have hec : ∀ p : (Circle × Circle) × ℝ≥0, e (c p) = c (p.1, push p.2) := fun p =>
    (hinjc Unit).extend_apply (fun p => c (p.2.1, push p.2.2)) Prod.snd ((), p)
  have hout : ∀ φ x, x ∉ range c → ext φ ((), x) = x := fun φ x hx => by
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨⟨_, p⟩, hp⟩
    exact hx ⟨p, congrArg Prod.snd hp⟩
  let H : C(I × M, M) := ⟨Function.extend (Prod.map id c) (fun p : I × (Circle × Circle) × ℝ≥0 => c (p.2.1, mix p.1 p.2.2))
    Prod.snd, continuous_extend_collar hc (hc.continuous.comp (g := c)
        (f := fun p : I × (Circle × Circle) × ℝ≥0 => (p.2.1, mix p.1 p.2.2)) (by fun_prop))
      continuous_snd fun t q r hr => by simp [hmix_ge t r (le_trans one_le_two hr)]⟩
  have hHc : ∀ t (p : (Circle × Circle) × ℝ≥0), H (t, c p) = c (p.1, mix t p.2) := fun t p =>
    (hinjc I).extend_apply (fun p => c (p.2.1, mix p.1 p.2.2)) Prod.snd (t, p)
  have hHout : ∀ t x, x ∉ range c → H (t, x) = x := fun t x hx =>
    Function.extend_apply' (f := Prod.map (id : I → I) c)
      (fun p : I × (Circle × Circle) × ℝ≥0 => c (p.2.1, mix p.1 p.2.2)) Prod.snd (t, x)
      (by rintro ⟨⟨_, p⟩, hp⟩; exact hx ⟨p, congrArg Prod.snd hp⟩)
  let height : M → ℝ := fun x =>
    Function.extend (Prod.map (id : Unit → Unit) c) (fun p => min (p.2.2 : ℝ) 1) (fun _ => 1)
      ((), x)
  have hheight : Continuous height :=
    (continuous_extend_collar hc (by fun_prop) continuous_const fun _ q r hr => by
      have : (2 : ℝ) ≤ r := by exact_mod_cast hr
      simp only [min_eq_right (by linarith : (1 : ℝ) ≤ r)]).comp (Continuous.prodMk_right ())
  have hhc : ∀ p : (Circle × Circle) × ℝ≥0, height (c p) = min (p.2 : ℝ) 1 := fun p =>
    (hinjc Unit).extend_apply (fun p => min (p.2.2 : ℝ) 1) _ ((), p)
  -- a point is either low in the collar or fixed by the push after the crushing
  have hcase : ∀ x, (∃ q r, x = c (q, r) ∧ r < 1 ∧ height x = r) ∨
      (e (R x) = x ∧ height x = 1) := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨⟨q, r⟩, rfl⟩ := hx
      rcases lt_or_ge r 1 with h | h
      · exact .inl ⟨q, r, rfl, h, by rw [hhc]; exact min_eq_left (by exact_mod_cast h.le)⟩
      · exact .inr ⟨by rw [hRc, hec, hpc, max_eq_left h], by
          rw [hhc]; exact min_eq_right (by exact_mod_cast h)⟩
    · refine .inr ⟨?_, ?_⟩
      · show ext push ((), ext crush ((), x)) = x
        rw [hout crush x hx, hout push x hx]
      · refine Function.extend_apply' _ _ _ ?_
        rintro ⟨⟨_, p⟩, hp⟩
        exact hx ⟨p, congrArg Prod.snd hp⟩
  have hRe : ∀ x, R (e x) = x := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [hec, hRc, hcp]
    · show ext crush ((), ext push ((), x)) = x
      rw [hout push x hx, hout crush x hx]
  have hlow : ∀ q r, r ≤ 1 → R (c (q, r)) = τ q := fun q r hr => by
    rw [hRc, hcrush1 r hr, hc0]
  have hRτ : ∀ q, R (τ q) = τ q := fun q => by
    conv_lhs => rw [← hc0 q]
    exact hlow q 0 zero_le_one
  -- the straight collar
  have hval : IsOpenEmbedding fun r : ℝ≥0 => (squash r : ℝ).toNNReal := by
    refine IsOpenEmbedding.comp (g := fun s : Ico (0 : ℝ) 1 => (s : ℝ).toNNReal) ?_
      squash.isOpenEmbedding
    refine .of_continuous_injective_isOpenMap (by fun_prop) (fun a b hab => Subtype.ext ?_) ?_
    · rw [← Real.coe_toNNReal _ a.2.1, ← Real.coe_toNNReal _ b.2.1]
      exact congrArg NNReal.toReal hab
    · intro V hV
      obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hV
      have e : (fun s : Ico (0 : ℝ) 1 => (s : ℝ).toNNReal) '' (Subtype.val ⁻¹' O) =
          NNReal.toReal ⁻¹' O ∩ Iio 1 := by
        ext r
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨by simpa [Real.coe_toNNReal _ s.2.1] using hs,
            by simpa [← NNReal.coe_lt_coe, Real.coe_toNNReal _ s.2.1] using s.2.2⟩
        · rintro ⟨hr, hr1⟩
          exact ⟨⟨r, r.2, by exact_mod_cast hr1⟩, hr, Real.toNNReal_coe⟩
      rw [e]
      exact (hO.preimage NNReal.continuous_coe).inter isOpen_Iio
  let col : (Circle × Circle) × ℝ≥0 → M := fun p => c (p.1, (squash p.2 : ℝ).toNNReal)
  have hsq : ∀ r, (squash r : ℝ).toNNReal < 1 := fun r => by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (squash r).2.1]; exact (squash r).2.2
  have hRcol : ∀ p, R (col p) = τ p.1 := fun p => hlow _ _ (hsq p.2).le
  let S : Split M :=
    { pieceOne := R ⁻¹' A₁
      pieceTwo := R ⁻¹' A₂
      isClosed_pieceOne := h₁.preimage R.continuous
      isClosed_pieceTwo := h₂.preimage R.continuous
      union_eq_univ := by rw [← preimage_union, hu, preimage_univ]
      num := m
      num_pos := hm
      collar := col
      isOpenEmbedding_collar := hc.comp (IsOpenEmbedding.id.prodMap hval)
      collar_mem_pieceOne := fun p => by rw [mem_preimage, hRcol]; exact (hside p.1).1
      collar_mem_pieceTwo := fun p => by rw [mem_preimage, hRcol]; exact (hside p.1).2 }
  let fall : I → ℝ≥0 → ℝ≥0 := fun t r =>
    Real.toNNReal ((1 - (t : ℝ)) * crush r + t * r)
  let K : C(I × M, M) := ⟨Function.extend (Prod.map id c)
    (fun p : I × (Circle × Circle) × ℝ≥0 => c (p.2.1, fall p.1 p.2.2)) Prod.snd,
    continuous_extend_collar hc (hc.continuous.comp (g := c)
      (f := fun p : I × (Circle × Circle) × ℝ≥0 => (p.2.1, fall p.1 p.2.2)) (by fun_prop))
      continuous_snd fun t q r hr => by
        simp only [fall, Function.comp_apply, hcrush2 r hr]
        rw [show (1 - (t : ℝ)) * r + t * r = r by ring, Real.toNNReal_coe]⟩
  have hKc : ∀ t (p : (Circle × Circle) × ℝ≥0), K (t, c p) = c (p.1, fall t p.2) := fun t p =>
    (hinjc I).extend_apply (fun p => c (p.2.1, fall p.1 p.2.2)) Prod.snd (t, p)
  have hKout : ∀ t x, x ∉ range c → K (t, x) = x := fun t x hx =>
    Function.extend_apply' (f := Prod.map (id : I → I) c)
      (fun p : I × (Circle × Circle) × ℝ≥0 => c (p.2.1, fall p.1 p.2.2)) Prod.snd (t, x)
      (by rintro ⟨⟨_, p⟩, hp⟩; exact hx ⟨p, congrArg Prod.snd hp⟩)
  have hK : (∀ x, K (0, x) = R x) ∧ (∀ x, K (1, x) = x) ∧ ∀ t q, K (t, τ q) = τ q := by
    refine ⟨fun x => ?_, fun x => ?_, fun t q => ?_⟩
    · by_cases hx : x ∈ range c
      · obtain ⟨p, rfl⟩ := hx
        rw [hKc, hRc]
        simp [fall]
      · rw [hKout 0 x hx]
        exact (hout crush x hx).symm
    · by_cases hx : x ∈ range c
      · obtain ⟨p, rfl⟩ := hx
        rw [hKc]
        simp [fall]
      · exact hKout 1 x hx
    · rw [← hc0 q, hKc]
      simp [fall, crush]
  refine ⟨S, e, R, H, rfl, fun q => ?_, rfl, rfl, hRe, fun x => ?_, fun x => ?_, fun t x => ?_,
    hRτ, ⟨K, hK⟩, fun y hy hycol => ?_⟩
  · show c (q, (squash 0 : ℝ).toNNReal) = τ q
    rw [show (squash 0 : ℝ) = ((0 : ℝ≥0) : ℝ) / (1 + 0) from rfl]
    simp [hc0]
  · by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [hHc]
      simp [mix]
    · exact hHout 0 x hx
  · by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [hHc, hRc, hec, hpc]
      congr 2
      simp only [mix, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      rw [← NNReal.coe_one, ← NNReal.coe_max, Real.toNNReal_coe]
    · rw [hHout 1 x hx]
      show x = ext push ((), ext crush ((), x))
      rw [hout crush x hx, hout push x hx]
  · by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [hHc, hRc, hRc, hcm]
    · rw [hHout t x hx]
  -- flat charts at the surface
  have hhigh : ∀ z, R z ∉ range τ → e (R z) = z := fun z hz => by
    rcases hcase z with ⟨q, r, rfl, hr, -⟩ | ⟨h, -⟩
    · exact absurd ⟨q, (hlow q r hr.le).symm⟩ hz
    · exact h
  have hoff : ∀ z, z ∈ range τ → R z ∈ range τ := by
    rintro _ ⟨q, rfl⟩
    exact ⟨q, (hRτ q).symm⟩
  have hτcl : IsClosed (range τ) := (isCompact_range hτ.continuous).isClosed
  have hcoord : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      ((!₂[v 0, v 1], v 2) : EuclideanSpace ℝ (Fin 2) × ℝ) := by fun_prop
  by_cases hx : R y ∈ range τ
  · obtain ⟨Φ, hxΦ, -, hΦ⟩ := hchart (R y) hy hx
    let N : Set M := R ⁻¹' Φ.source ∩ (range τ)ᶜ
    have hyN : y ∈ N := by
      refine ⟨hxΦ, ?_⟩
      rintro ⟨q, rfl⟩
      refine hycol ⟨(q, 0), ?_⟩
      show c (q, (squash 0 : ℝ).toNNReal) = τ q
      rw [show (squash 0 : ℝ) = ((0 : ℝ≥0) : ℝ) / (1 + 0) from rfl]
      simp [hc0]
    let G : M → EuclideanSpace ℝ (Fin 2) × ℝ := fun z =>
      (!₂[(Φ (R z)).1 0 + (height z - 1), (Φ (R z)).1 1], (Φ (R z)).1 2)
    have hGc : ContinuousOn G N := by
      have h : ContinuousOn (fun z => (Φ (R z)).1) N := continuous_subtype_val.comp_continuousOn
        (Φ.continuousOn.comp R.continuous.continuousOn fun z hz => hz.1)
      exact (show Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
        ((!₂[p.1 0 + (p.2 - 1), p.1 1], p.1 2) : EuclideanSpace ℝ (Fin 2) × ℝ) by
          fun_prop).comp_continuousOn (h.prodMk hheight.continuousOn)
    have hbd0 : ∀ z ∈ N, R z ∈ range τ ↔ (Φ (R z)).1 0 = 0 := fun z hz => by
      rw [hbd]; exact TopManifold.mem_boundary_iff_of_mem_source Φ hz.1
    have hsign : ∀ z ∈ N,
        ((Φ (R z)).1 0 + (height z - 1) < 0 → ∃ q r, z = c (q, r) ∧ r < 1 ∧ height z = r) ∧
        (0 ≤ (Φ (R z)).1 0 + (height z - 1) → e (R z) = z ∧ height z = 1) := fun z hz => by
      rcases hcase z with ⟨q, r, rfl, hr, hh⟩ | ⟨he, hh⟩
      · have h0 := (hbd0 _ hz).1 ⟨q, (hlow q r hr.le).symm⟩
        refine ⟨fun _ => ⟨q, r, rfl, hr, hh⟩, fun h => absurd h ?_⟩
        have : (r : ℝ) < 1 := by exact_mod_cast hr
        rw [h0, hh]
        linarith
      · refine ⟨fun h => absurd h ?_, fun _ => ⟨he, hh⟩⟩
        rw [hh, sub_self, add_zero, not_lt]
        exact (Φ (R z)).2
    have hGi : InjOn G N := by
      intro z hz w hw h
      simp only [G, Prod.mk.injEq] at h
      have e0 : (Φ (R z)).1 0 + (height z - 1) = (Φ (R w)).1 0 + (height w - 1) := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h.1
      have e1 : (Φ (R z)).1 1 = (Φ (R w)).1 1 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h.1
      have hR : (Φ (R z)).1 0 = (Φ (R w)).1 0 → R z = R w := fun e00 =>
        Φ.injOn hz.1 hw.1 (Subtype.ext (PiLp.ext fun i => by
          fin_cases i
          exacts [e00, e1, h.2]))
      rcases lt_or_ge ((Φ (R z)).1 0 + (height z - 1)) 0 with hlt | hge
      · obtain ⟨q, r, rfl, hr, hh⟩ := (hsign z hz).1 hlt
        obtain ⟨q', r', rfl, hr', hh'⟩ := (hsign w hw).1 (e0 ▸ hlt)
        have hz0 := (hbd0 _ hz).1 ⟨q, (hlow q r hr.le).symm⟩
        have hw0 := (hbd0 _ hw).1 ⟨q', (hlow q' r' hr'.le).symm⟩
        have hq := hR (hz0.trans hw0.symm)
        rw [hlow q r hr.le, hlow q' r' hr'.le] at hq
        rw [hz0, hw0, hh, hh'] at e0
        rw [hτ.injective hq, show r = r' from NNReal.coe_injective (by linarith)]
      · obtain ⟨hez, hh⟩ := (hsign z hz).2 hge
        obtain ⟨hew, hh'⟩ := (hsign w hw).2 (e0 ▸ hge)
        rw [← hez, ← hew, hR (by linarith)]
    obtain ⟨Ψ, hyΨ, hΨN, hΨ⟩ := exists_chart_of_injOn hM
      ((Φ.open_source.preimage R.continuous).inter hτcl.isOpen_compl)
      (hbd ▸ disjoint_compl_left.mono_left inter_subset_right) hGc hGi hyN
    refine ⟨Ψ, hyΨ, fun z hz => ?_⟩
    rw [hΨN] at hz
    rw [hΨ z hz]
    exact hΦ (R z) hz.1
  · obtain ⟨Φ, hxΦ, hΦ⟩ := hflat (R y) hy hx
    let N : Set M := R ⁻¹' (Φ.source ∩ (range τ)ᶜ)
    let G : M → EuclideanSpace ℝ (Fin 2) × ℝ := fun z =>
      (!₂[Φ (R z) 0, Φ (R z) 1], Φ (R z) 2)
    have hGi : InjOn G N := by
      intro z hz w hw h
      simp only [G, Prod.mk.injEq] at h
      have e0 : Φ (R z) 0 = Φ (R w) 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h.1
      have e1 : Φ (R z) 1 = Φ (R w) 1 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h.1
      have hR : R z = R w := Φ.injOn hz.1 hw.1 (PiLp.ext fun i => by
        fin_cases i
        exacts [e0, e1, h.2])
      rw [← hhigh z hz.2, ← hhigh w hw.2, hR]
    obtain ⟨Ψ, hyΨ, hΨN, hΨ⟩ := exists_chart_of_injOn hM (N := N) (y₀ := y)
      ((Φ.open_source.inter hτcl.isOpen_compl).preimage R.continuous)
      (disjoint_left.2 fun z hz hzb => hz.2 (hoff z (hbd ▸ hzb)))
      (hcoord.comp_continuousOn (Φ.continuousOn.comp R.continuous.continuousOn fun z hz => hz.1))
      hGi ⟨hxΦ, hx⟩
    refine ⟨Ψ, hyΨ, fun z hz => ?_⟩
    rw [hΨN] at hz
    rw [hΨ z hz]
    exact hΦ (R z) hz.1

end CyclicSurgery

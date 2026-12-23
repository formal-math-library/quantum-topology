import Canon.Lemmas.ComplementaryLemmas.IsotopyTrace.SameImage
import Canon.Lemmas.ComplementaryLemmas.IsotopyTrace.Swept

/-!
# Two motions of the heights sweep out isotopic surfaces

The surfaces that a flat tangle sweeps out under motions of its heights are determined up to isotopy
by the two tangles at their ends: one motion is changed into the other along straight lines.

## Main result

* `ComplementaryLemmas.IsotopyTrace.isotopic_of_swept`: the isotopy.
-/

open Set Filter Topology
open scoped ContDiff unitInterval

namespace ComplementaryLemmas.IsotopyTrace

open FlatTangle

variable {m n : ℕ} {φ φ' : ℝ → ℝ → ℝ}

/-- The motion at the fraction `u` of the way from `φ` to `φ'` is a motion of the heights. -/
theorem IsHeightMotion.blend (hφ : IsHeightMotion φ) (hφ' : IsHeightMotion φ') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsHeightMotion fun t y => φ t y + u * (φ' t y - φ t y) where
  contDiff := hφ.contDiff.add (contDiff_const.mul (hφ'.contDiff.sub hφ.contDiff))
  deriv_pos t y := by
    have h₁ := (hφ.contDiff_apply t).differentiable (by simp) y |>.hasDerivAt
    have h₂ := (hφ'.contDiff_apply t).differentiable (by simp) y |>.hasDerivAt
    have h₃ : deriv (fun y => φ t y + u * (φ' t y - φ t y)) y =
        deriv (φ t) y + u * (deriv (φ' t) y - deriv (φ t) y) :=
      (h₁.add ((h₂.sub h₁).const_mul u)).deriv
    rw [h₃]
    have h₄ := hφ.deriv_pos t y
    have h₅ := hφ'.deriv_pos t y
    rcases hu.2.eq_or_lt with h₆ | h₆
    · rw [h₆]
      linarith
    · linarith [mul_pos (sub_pos.2 h₆) h₄, mul_nonneg hu.1 h₅.le]
  apply_ends t := by simp [hφ.apply_ends t, hφ'.apply_ends t]
  zero_apply y := by simp [hφ.zero_apply y, hφ'.zero_apply y]

/-- If two motions carry a flat tangle onto the same set at some time, then so do the motions
between them. -/
theorem image_blend (hφ : IsHeightMotion φ) (hφ' : IsHeightMotion φ') {a : FlatTangle m n} {t u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {T : Set (ℝ × ℝ)} (h : (fun x => (x.1, φ t x.2)) '' a.carrier = T)
    (h' : (fun x => (x.1, φ' t x.2)) '' a.carrier = T) :
    (fun x => (x.1, φ t x.2 + u * (φ' t x.2 - φ t x.2))) '' a.carrier = T := by
  refine (image_eq_of_mem_uIcc a (hφ.contDiff_apply t).continuous (hφ.strictMono t)
    (hφ.apply_ends t).1 (hφ.apply_ends t).2 (hφ'.contDiff_apply t).continuous (hφ'.strictMono t)
    (hφ'.apply_ends t).1 (hφ'.apply_ends t).2 (h.trans h'.symm)
    ((hφ.blend hφ' hu).contDiff_apply t).continuous fun y _ => ?_).trans h
  rcases le_total (φ t y) (φ' t y) with h₁ | h₁
  · have h₂ := mul_nonneg hu.1 (sub_nonneg.2 h₁)
    have h₃ := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h₁)
    exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)
  · have h₂ := mul_nonneg hu.1 (sub_nonneg.2 h₁)
    have h₃ := mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 h₁)
    exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)

/-- Near the beginning and near the end the slices of a cobordism that a motion sweeps out are the
two tangles. -/
theorem exists_forall_image_eq {a b : FlatTangle m n} {S : Cobordism a b}
    (hS : S.carrier = swept φ a.carrier) :
    ∃ δ > 0, (∀ t ∈ Icc (0 : ℝ) 1, t ≤ δ → (fun x => (x.1, φ t x.2)) '' a.carrier = a.carrier) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ ≤ t → (fun x => (x.1, φ t x.2)) '' a.carrier = b.carrier := by
  obtain ⟨δ, hδ, h⟩ := S.collar
  refine ⟨δ, hδ, fun t ht h₁ => ?_, fun t ht h₁ => ?_⟩
  · rw [← slice_swept _ ht, ← hS]
    exact Set.ext fun x => (h (x, t)).1 ⟨ht.1, h₁⟩
  · rw [← slice_swept _ ht, ← hS]
    exact Set.ext fun x => (h (x, t)).2.1 ⟨h₁, ht.2⟩

/-- **Two motions of the heights sweep out isotopic surfaces** if these surfaces join the same flat
tangles. -/
theorem isotopic_of_swept (hφ : IsHeightMotion φ) (hφ' : IsHeightMotion φ') {a b : FlatTangle m n}
    {S S' : Cobordism a b} (hS : S.carrier = swept φ a.carrier)
    (hS' : S'.carrier = swept φ' a.carrier) : Cobordism.Isotopic S S' := by
  obtain ⟨δ, hδ, h₀, h₁⟩ := exists_forall_image_eq hS
  obtain ⟨δ', hδ', h₀', h₁'⟩ := exists_forall_image_eq hS'
  let ε := min (min δ δ') 1
  have hε : 0 < ε := lt_min (lt_min hδ hδ') one_pos
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hεδ' : ε ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁ : ε ≤ 1 := min_le_right _ _
  -- the surface at the fraction `u` of the way
  have hb {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (1 - ε) 1) :
      (fun x => (x.1, φ t x.2 + u * (φ' t x.2 - φ t x.2))) '' a.carrier = b.carrier := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    exact image_blend hφ hφ' hu (h₁ t ht' (by linarith [ht.1])) (h₁' t ht' (by linarith [ht.1]))
  have hC {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ∃ S : Cobordism a b,
      S.carrier = swept (fun t y => φ t y + u * (φ' t y - φ t y)) a.carrier := by
    refine exists_cobordism_swept (hφ.blend hφ' hu) hε (fun t ht => ?_) fun t ht => hb hu ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hε₁⟩
    exact image_blend hφ hφ' hu (h₀ t ht' (ht.2.trans hεδ)) (h₀' t ht' (ht.2.trans hεδ'))
  -- the first surface is a product
  have : CompactSpace a.carrier := isCompact_iff_compactSpace.1 (isCompact_carrier a).1
  have hc : Continuous fun z : a.carrier × I => φ z.2 z.1.1.2 :=
    hφ.contDiff.continuous.comp (by fun_prop : Continuous fun z : a.carrier × I =>
      ((z.2 : ℝ), z.1.1.2))
  have hc' : Continuous fun z : a.carrier × I => φ' z.2 z.1.1.2 :=
    hφ'.contDiff.continuous.comp (by fun_prop : Continuous fun z : a.carrier × I =>
      ((z.2 : ℝ), z.1.1.2))
  let q : a.carrier × I → S.carrier := fun z =>
    ⟨((z.1.1.1, φ z.2 z.1.1.2), z.2), hS ▸ ⟨z.2.2, _, z.1.2, rfl⟩⟩
  have hq : Function.Bijective q := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, hy⟩, t, ht⟩ ⟨⟨⟨x', y'⟩, hy'⟩, t', ht'⟩ h
      simp only [q, Subtype.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, h₂⟩, rfl⟩ := h
      obtain rfl := (hφ.strictMono t).injective h₂
      rfl
    · rintro ⟨⟨⟨x, y'⟩, t⟩, h⟩
      obtain ⟨ht, y, hy, h₂⟩ := hS ▸ h
      exact ⟨⟨⟨_, hy⟩, t, ht⟩, Subtype.ext (Prod.ext (Prod.ext rfl h₂.symm) rfl)⟩
  let e : a.carrier × I ≃ₜ S.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hq) (by
      exact ((continuous_subtype_val.comp continuous_fst).fst.prodMk hc |>.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  -- the isotopy rests at the end
  let w : I → I → ℝ := fun s t => s * min 1 ((1 - t) / ε)
  have hw (s t : I) : w s t ∈ Icc (0 : ℝ) 1 := by
    have h₂ : 0 ≤ min 1 ((1 - t) / ε : ℝ) :=
      le_min zero_le_one (div_nonneg (sub_nonneg.2 t.2.2) hε.le)
    exact ⟨mul_nonneg s.2.1 h₂, mul_le_one₀ s.2.2 h₂ (min_le_left _ _)⟩
  let G : I × a.carrier × I → (ℝ × ℝ) × ℝ := fun z =>
    ((z.2.1.1.1, φ z.2.2 z.2.1.1.2 + w z.1 z.2.2 * (φ' z.2.2 z.2.1.1.2 - φ z.2.2 z.2.1.1.2)), z.2.2)
  have hG : Continuous G := by
    have h₂ : Continuous fun z : I × a.carrier × I => w z.1 z.2.2 := by fun_prop
    exact ((by fun_prop : Continuous fun z : I × a.carrier × I => z.2.1.1.1).prodMk
      ((hc.comp continuous_snd).add (h₂.mul ((hc'.comp continuous_snd).sub
        (hc.comp continuous_snd))))).prodMk (by fun_prop)
  let F : C(I × S.carrier, (ℝ × ℝ) × ℝ) := ⟨fun p => G (p.1, e.symm p.2), hG.comp (by fun_prop)⟩
  have hF (s : I) (z : a.carrier × I) : F (s, e z) = G (s, z) := by simp [F]
  have hr (s : I) : range (fun x => F (s, x)) =
      swept (fun t y => φ t y + s * (φ' t y - φ t y)) a.carrier := by
    have him (t : I) : (fun x => (x.1, φ t x.2 + w s t * (φ' t x.2 - φ t x.2))) '' a.carrier =
        (fun x => (x.1, φ t x.2 + s * (φ' t x.2 - φ t x.2))) '' a.carrier := by
      rcases le_total (t : ℝ) (1 - ε) with h | h
      · have h₂ : w s t = s := by
          simp [w, min_eq_left ((one_le_div hε).2 (by linarith : ε ≤ 1 - t))]
        rw [h₂]
      · exact (hb (hw s t) ⟨h, t.2.2⟩).trans (hb s.2 ⟨h, t.2.2⟩).symm
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨⟨x, t⟩, rfl⟩ := e.surjective x
      obtain ⟨z, hz, h⟩ := (him t).subset ⟨_, x.2, rfl⟩
      change F (s, e (x, t)) ∈ _
      rw [hF]
      refine ⟨t.2, z.2, ?_, (Prod.ext_iff.1 h).2.symm⟩
      rwa [← (Prod.ext_iff.1 h).1]
    · rintro ⟨⟨x, y'⟩, t⟩ ⟨ht, y, hy, h₂⟩
      obtain ⟨z, hz, h⟩ := (him ⟨t, ht⟩).superset ⟨_, hy, rfl⟩
      exact ⟨e (⟨z, hz⟩, ⟨t, ht⟩), (hF _ _).trans
        (Prod.ext (h.trans (Prod.ext rfl h₂.symm)) rfl)⟩
  refine ⟨F, fun x => ?_, fun s x x' h => ?_, fun s => ?_, ?_, fun s x hx => ?_⟩
  · obtain ⟨z, rfl⟩ := e.surjective x
    rw [hF]
    simp only [G, w, Icc.coe_zero, zero_mul, add_zero]
    rfl
  · obtain ⟨⟨⟨⟨x, y⟩, hy⟩, t⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨⟨⟨x', y'⟩, hy'⟩, t'⟩, rfl⟩ := e.surjective x'
    simp only [hF, G, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h₂⟩, h₃⟩ := h
    obtain rfl := Subtype.ext h₃
    obtain rfl := ((hφ.blend hφ' (hw s t)).strictMono t).injective h₂
    rfl
  · obtain ⟨S, hS⟩ := hC s.2
    exact ⟨S, (hr s).trans hS.symm⟩
  · rw [hr, hS']
    simp
  · obtain ⟨⟨⟨⟨x, y⟩, hy⟩, t⟩, rfl⟩ := e.surjective x
    rw [hF]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change φ t y + w s t * (φ' t y - φ t y) = φ t y
    have hi := (hφ.strictMono t).injective
    obtain h | h | h | h : φ t y = 0 ∨ φ t y = 1 ∨ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := hx
    · obtain rfl := hi (h.trans (hφ.apply_ends t).1.symm)
      simp [hφ.apply_ends t, hφ'.apply_ends t]
    · obtain rfl := hi (h.trans (hφ.apply_ends t).2.symm)
      simp [hφ.apply_ends t, hφ'.apply_ends t]
    · simp [h, hφ.zero_apply, hφ'.zero_apply]
    · simp [w, h]

end ComplementaryLemmas.IsotopyTrace

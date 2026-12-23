/-
The ideals of the components of the locus of a crossing.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CrossingComponents

/-!
# The ideals of the components of the locus of a crossing

Let the pairs of two chains over a ring related by a crossing be cut out by an ideal `IZ` whose
quotient is the ring of the locus, and let `ID` and `IV` consist of the functions vanishing at the
equal pairs and at those over the correspondence of the cap.  For bases of the steps with factors
`s` and `q` we show that `ID` is `IZ` with `s` and `IV` is `IZ` with `q`, that the multiples of `q`
in `IZ` are those by `ID`, that those of `s` are those by `IV`, and that either factor is regular
on the other component: what the triangles of Cautis and Kamnitzer need.

## Main definitions and results

* `CautisKamnitzer.IsCrossingIdeals`: the hypotheses.
* `CautisKamnitzer.IsCrossingIdeals.mem_diag_iff`, `.mem_cap_iff`
* `CautisKamnitzer.IsCrossingIdeals.mul_capFactor_mem_iff`, `.mul_diagonalFactor_mem_iff`
-/

noncomputable section

open Matrix

namespace CautisKamnitzer

open Chain

variable {N n a : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]

/-- The chains `U₁`, `U₂` with bases at the steps of a crossing and the three ideals of the locus
of the crossing and of its components. -/
structure IsCrossingIdeals (a : ℕ) (U₁ U₂ : Chain R N n) (IZ ID IV : Ideal R)
    (c e c' e' : Fin 2 × Fin N → R) : Prop where
  index : a + 2 ≤ n
  basis : IsStepBasis U₁ (a + 1) c e
  basis' : IsStepBasis U₂ a c' e'
  mem_cross : ∀ x, x ∈ IZ ↔ ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R →ₐ[ℂ] A),
    CrossRel a (U₁.map φ.toRingHom) (U₂.map φ.toRingHom) → φ x = 0
  mem_diag : ∀ x, x ∈ ID ↔ ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R →ₐ[ℂ] A),
    U₁.map φ.toRingHom = U₂.map φ.toRingHom → φ x = 0
  mem_cap : ∀ x, x ∈ IV ↔ ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R →ₐ[ℂ] A),
    CrossRel a (U₁.map φ.toRingHom) (U₂.map φ.toRingHom) →
    ((U₁.map φ.toRingHom).member (a + 2)).map (shift A N) ≤ (U₁.map φ.toRingHom).member a →
      φ x = 0
  exists_isLocusRing : ∃ (S T : Finset (Frame N n)) (w : ℕ → Fin 2) (hn : n ≤ N),
    stackFrame w hn ∈ S ∧ T.Nonempty ∧
      IsLocusRing (fun C _ M M' => CrossRel a (A := C) M M') S T
        (U₁.map (Ideal.Quotient.mkₐ ℂ IZ).toRingHom) (U₂.map (Ideal.Quotient.mkₐ ℂ IZ).toRingHom)

namespace IsCrossingIdeals

variable {U₁ U₂ : Chain R N n} {IZ ID IV : Ideal R} {c e c' e' : Fin 2 × Fin N → R}
  (h : IsCrossingIdeals a U₁ U₂ IZ ID IV c e c' e')
include h

/-- The factor `s` at a point. -/
theorem map_diagonalFactor {A : Type} [CommRing A] [Algebra ℂ A] (φ : R →ₐ[ℂ] A)
    (hφ : CrossRel a (U₁.map φ.toRingHom) (U₂.map φ.toRingHom)) :
    U₁.map φ.toRingHom = U₂.map φ.toRingHom ↔ φ (c ⬝ᵥ e') = 0 := by
  rw [hφ.eq_iff_dotProduct h.index (h.basis.map _) (h.basis'.map _), ← φ.toRingHom.map_dotProduct]
  rfl

/-- The factor `q` at a point. -/
theorem map_capFactor {A : Type} [CommRing A] [Algebra ℂ A] (φ : R →ₐ[ℂ] A)
    (hφ : CrossRel a (U₁.map φ.toRingHom) (U₂.map φ.toRingHom)) :
    ((U₁.map φ.toRingHom).member (a + 2)).map (shift A N) ≤ (U₁.map φ.toRingHom).member a ↔
      φ (c' ⬝ᵥ shift R N e) = 0 := by
  rw [hφ.map_shift_le_iff_dotProduct h.index (h.basis.map _) (h.basis'.map _), ← shift_comp,
    ← φ.toRingHom.map_dotProduct]
  rfl

/-- A quotient of the ring of the locus is at related pairs. -/
theorem crossRel_quotient (J : Ideal (R ⧸ IZ)) :
    CrossRel a (U₁.map ((Ideal.Quotient.mkₐ ℂ J).comp (Ideal.Quotient.mkₐ ℂ IZ)).toRingHom)
      (U₂.map ((Ideal.Quotient.mkₐ ℂ J).comp (Ideal.Quotient.mkₐ ℂ IZ)).toRingHom) := by
  obtain ⟨S, T, w, hn, hw, hT, hB⟩ := h.exists_isLocusRing
  have := hB.2.2.1.map (Ideal.Quotient.mkₐ ℂ J).toRingHom
  rwa [Chain.map_map, Chain.map_map] at this

/-- The product of the factors vanishes on the locus. -/
theorem mul_mem : (c ⬝ᵥ e') * (c' ⬝ᵥ shift R N e) ∈ IZ := by
  refine (h.mem_cross _).2 fun A _ _ φ hφ => ?_
  rw [map_mul]
  have := hφ.dotProduct_mul_dotProduct h.index (h.basis.map φ.toRingHom) (h.basis'.map φ.toRingHom)
  rwa [← shift_comp, ← φ.toRingHom.map_dotProduct, ← φ.toRingHom.map_dotProduct] at this

/-- **`s` cuts out the diagonal.** -/
theorem mem_diag_iff {x : R} : x ∈ ID ↔ ∃ y, x - y * (c ⬝ᵥ e') ∈ IZ := by
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => (h.mem_diag x).2 fun A _ _ φ hφ => ?_⟩
  · let mk := Ideal.Quotient.mkₐ ℂ IZ
    let ms := Ideal.Quotient.mkₐ ℂ (Ideal.span {mk (c ⬝ᵥ e')})
    have he := (h.map_diagonalFactor (ms.comp mk) (h.crossRel_quotient _)).2
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1
      (Ideal.Quotient.eq_zero_iff_mem.1 ((h.mem_diag x).1 hx _ (ms.comp mk) he))
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨y, Ideal.Quotient.eq.1 (hy.symm.trans (map_mul mk y _).symm)⟩
  · have hc : CrossRel a (U₁.map φ.toRingHom) (U₂.map φ.toRingHom) := hφ ▸ CrossRel.refl _ _
    have h1 := (h.mem_cross _).1 hy A φ hc
    rwa [map_sub, map_mul, (h.map_diagonalFactor φ hc).1 hφ, mul_zero, sub_zero] at h1

/-- **`q` cuts out the part over the correspondence of the cap.** -/
theorem mem_cap_iff {x : R} : x ∈ IV ↔ ∃ y, x - y * (c' ⬝ᵥ shift R N e) ∈ IZ := by
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => (h.mem_cap x).2 fun A _ _ φ hc hφ => ?_⟩
  · let mk := Ideal.Quotient.mkₐ ℂ IZ
    let mq := Ideal.Quotient.mkₐ ℂ (Ideal.span {mk (c' ⬝ᵥ shift R N e)})
    have hr := h.crossRel_quotient (Ideal.span {mk (c' ⬝ᵥ shift R N e)})
    have he := (h.map_capFactor (mq.comp mk) hr).2
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1
      (Ideal.Quotient.eq_zero_iff_mem.1 ((h.mem_cap x).1 hx _ (mq.comp mk) hr he))
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨y, Ideal.Quotient.eq.1 (hy.symm.trans (map_mul mk y _).symm)⟩
  · have h1 := (h.mem_cross _).1 hy A φ hc
    rwa [map_sub, map_mul, (h.map_capFactor φ hc).1 hφ, mul_zero, sub_zero] at h1

/-- The two factors in the ring of the locus. -/
theorem exists_bases :
    ∃ (S T : Finset (Frame N n)) (w : ℕ → Fin 2) (hn : n ≤ N) (K L : Chain (R ⧸ IZ) N n)
      (b v b' v' : Fin 2 × Fin N → R ⧸ IZ), stackFrame w hn ∈ S ∧ T.Nonempty ∧
      IsLocusRing (fun C _ M M' => CrossRel a (A := C) M M') S T K L ∧
      IsStepBasis K (a + 1) b v ∧ IsStepBasis L a b' v' ∧
      b ⬝ᵥ v' = Ideal.Quotient.mk IZ (c ⬝ᵥ e') ∧
      b' ⬝ᵥ shift _ N v = Ideal.Quotient.mk IZ (c' ⬝ᵥ shift R N e) := by
  obtain ⟨S, T, w, hn, hw, hT, hB⟩ := h.exists_isLocusRing
  refine ⟨S, T, w, hn, _, _, _, _, _, _, hw, hT, hB, h.basis.map _, h.basis'.map _,
    ((Ideal.Quotient.mk IZ).map_dotProduct c e').symm, ?_⟩
  rw [← shift_comp]
  exact ((Ideal.Quotient.mk IZ).map_dotProduct c' _).symm

/-- **The multiples of `q` vanishing on the locus.** -/
theorem mul_capFactor_mem_iff {x : R} : x * (c' ⬝ᵥ shift R N e) ∈ IZ ↔ x ∈ ID := by
  rw [h.mem_diag_iff]
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => ?_⟩
  · obtain ⟨S, T, w, hn, K, L, b, v, b', v', hw, hT, hB, hb, hb', hs, hq⟩ := h.exists_bases
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (mem_span_of_capFactor_mul_eq_zero hB h.index hb
      hb' hn (Finset.mem_union_left _ hw) (x := Ideal.Quotient.mk IZ x)
      (by rw [hq, ← map_mul, mul_comm]; exact Ideal.Quotient.eq_zero_iff_mem.2 hx))
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hs, ← map_mul] at hy
    exact ⟨y, Ideal.Quotient.eq.1 hy.symm⟩
  · convert add_mem (IZ.mul_mem_right (c' ⬝ᵥ shift R N e) hy) (IZ.mul_mem_left y h.mul_mem) using 1
    ring

/-- **The multiples of `s` vanishing on the locus.** -/
theorem mul_diagonalFactor_mem_iff {x : R} : x * (c ⬝ᵥ e') ∈ IZ ↔ x ∈ IV := by
  rw [h.mem_cap_iff]
  refine ⟨fun hx => ?_, fun ⟨y, hy⟩ => ?_⟩
  · obtain ⟨S, T, w, hn, K, L, b, v, b', v', hw, hT, hB, hb, hb', hs, hq⟩ := h.exists_bases
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (mem_span_of_diagonalFactor_mul_eq_zero hB h.index
      hb hb' hn ⟨_, hw⟩ hT (x := Ideal.Quotient.mk IZ x)
      (by rw [hs, ← map_mul, mul_comm]; exact Ideal.Quotient.eq_zero_iff_mem.2 hx))
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hq, ← map_mul] at hy
    exact ⟨y, Ideal.Quotient.eq.1 hy.symm⟩
  · convert add_mem (IZ.mul_mem_right (c ⬝ᵥ e') hy) (IZ.mul_mem_left y h.mul_mem) using 1
    ring

/-- **`q` is regular on the diagonal.** -/
theorem mem_diag_of_mul_capFactor {x : R} (hx : x * (c' ⬝ᵥ shift R N e) ∈ ID) : x ∈ ID := by
  obtain ⟨S, T, w, hn, K, L, b, v, b', v', hw, hT, hB, hb, hb', hs, hq⟩ := h.exists_bases
  obtain ⟨z, hz⟩ := h.mem_diag_iff.1 hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (mem_span_of_capFactor_mul_mem hB h.index hb hb' hn
    (Finset.mem_union_left _ hw) (x := Ideal.Quotient.mk IZ x) (by
      rw [hq, hs, ← map_mul, mul_comm, Ideal.Quotient.eq.2 hz, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [hs, ← map_mul] at hy
  exact h.mem_diag_iff.2 ⟨y, Ideal.Quotient.eq.1 hy.symm⟩

/-- **`s` is regular on the part over the correspondence of the cap.** -/
theorem mem_cap_of_mul_diagonalFactor {x : R} (hx : x * (c ⬝ᵥ e') ∈ IV) : x ∈ IV := by
  obtain ⟨S, T, w, hn, K, L, b, v, b', v', hw, hT, hB, hb, hb', hs, hq⟩ := h.exists_bases
  obtain ⟨z, hz⟩ := h.mem_cap_iff.1 hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (mem_span_of_diagonalFactor_mul_mem hB h.index hb hb'
    hn ⟨_, hw⟩ hT (Finset.mem_union_left _ hw) (x := Ideal.Quotient.mk IZ x) (by
      rw [hs, hq, ← map_mul, mul_comm, Ideal.Quotient.eq.2 hz, map_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [hq, ← map_mul] at hy
  exact h.mem_cap_iff.2 ⟨y, Ideal.Quotient.eq.1 hy.symm⟩

/-- **The section `q (c ⊗ e')` does not depend on the bases.** -/
theorem capFactor_eq {c₁ e₁ c₁' e₁' : Fin 2 × Fin N → R}
    (h₁ : IsStepBasis U₁ (a + 1) c₁ e₁) (h₁' : IsStepBasis U₂ a c₁' e₁') :
    (c₁ ⬝ᵥ e) * ((c' ⬝ᵥ e₁') * (c₁' ⬝ᵥ shift R N e₁)) - c' ⬝ᵥ shift R N e ∈ IZ := by
  refine (h.mem_cross _).2 fun A _ _ φ hφ => ?_
  have := hφ.dotProduct_shift_eq h.index (h.basis.map φ.toRingHom) (h.basis'.map φ.toRingHom)
    (h₁.map _) (h₁'.map _)
  simp only [← shift_comp, ← φ.toRingHom.map_dotProduct] at this
  rw [map_sub, map_mul, map_mul, sub_eq_zero]
  exact this.symm

section Divisor

variable {E : R} (hE : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (φ : R →ₐ[ℂ] A),
  ((U₁.map φ.toRingHom).member (a + 2)).map (shift A N) ≤ (U₁.map φ.toRingHom).member a ↔
    φ E = 0)
include hE

/-- A function of the first chain cutting out the correspondence of the cap lies in the ideal of
that component. -/
theorem divisor_mem_cap : E ∈ IV :=
  (h.mem_cap E).2 fun A _ _ φ _ hφ => (hE A φ).1 hφ

/-- Such a function divides `q` on the locus. -/
theorem exists_capFactor_sub_mem : ∃ z, c' ⬝ᵥ shift R N e - z * E ∈ IZ := by
  let mk := Ideal.Quotient.mkₐ ℂ IZ
  let m := Ideal.Quotient.mkₐ ℂ (Ideal.span {mk E})
  have hq := (h.map_capFactor (m.comp mk) (h.crossRel_quotient _)).1 ((hE _ _).2
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hq)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨y, Ideal.Quotient.eq.1 (hy.symm.trans (map_mul mk y _).symm)⟩

/-- The function and the locus cut out the component over the correspondence of the cap. -/
theorem cap_eq_sup_span : IV = IZ ⊔ Ideal.span {E} := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_)
    ((Ideal.span_singleton_le_iff_mem _).2 (h.divisor_mem_cap hE)))
  · obtain ⟨y, hy⟩ := h.mem_cap_iff.1 hx
    obtain ⟨z, hz⟩ := h.exists_capFactor_sub_mem hE
    exact Submodule.mem_sup.2 ⟨_, add_mem hy (IZ.mul_mem_left y hz), y * z * E,
      Ideal.mem_span_singleton'.2 ⟨_, rfl⟩, by ring⟩
  · exact (h.mem_cap x).2 fun A _ _ φ hc _ => (h.mem_cross x).1 hx A φ hc

/-- **The colon of the locus by the function** is generated by `s`. -/
theorem mem_span_sup_of_divisor_mul_mem {x : R} (hx : E * x ∈ IZ) :
    x ∈ Ideal.span {c ⬝ᵥ e'} ⊔ IZ := by
  obtain ⟨z, hz⟩ := h.exists_capFactor_sub_mem hE
  have hq : x * (c' ⬝ᵥ shift R N e) ∈ IZ := by
    convert add_mem (IZ.mul_mem_left x hz) (IZ.mul_mem_left z hx) using 1
    ring
  obtain ⟨y, hy⟩ := h.mem_diag_iff.1 (h.mul_capFactor_mem_iff.1 hq)
  exact Submodule.mem_sup.2 ⟨_, Ideal.mem_span_singleton'.2 ⟨y, rfl⟩, _, hy, by ring⟩

/-- **`s` is regular modulo the locus and the function.** -/
theorem mem_sup_span_of_diagonalFactor_mul_mem {x : R}
    (hx : c ⬝ᵥ e' * x ∈ IZ ⊔ Ideal.span {E}) : x ∈ IZ ⊔ Ideal.span {E} := by
  rw [← h.cap_eq_sup_span hE] at hx ⊢
  exact h.mem_cap_of_mul_diagonalFactor (mul_comm x _ ▸ hx)

/-- The function times `s` vanishes on the locus. -/
theorem divisor_mul_diagonalFactor_mem : E * (c ⬝ᵥ e') ∈ IZ :=
  h.mul_diagonalFactor_mem_iff.2 (h.divisor_mem_cap hE)

end Divisor

end IsCrossingIdeals

end CautisKamnitzer

/-
Spheres with two dots vanish when two dots on a sheet do.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.OddFamily

/-!
# Spheres with two dots

Let every surface of a local theory that has two dots on one sheet have the class zero.  Then a
surface with a sphere beside it that carries two dots or more has the class zero.

## Main results

* `ComparisonTheorems.WehrliEmbedded.LocalTheory.AddsSphere.cls_eq_zero_of_two_le`
-/

open Set Function Metric FurtherNotions.AnnularCobordism

namespace ComparisonTheorems.WehrliEmbedded

/-- The lower half of the sphere has infinitely many points. -/
theorem infinite_sphere_inter_nonpos :
    (FurtherNotions.AnnularCobordism.sphere ∩ {q | q.2 ≤ 0}).Infinite := fun h => by
  refine infinite_sphere ((h.union (h.image Neg.neg)).subset fun q hq => ?_)
  rcases le_total q.2 0 with h0 | h0
  · exact Or.inl ⟨hq, h0⟩
  · refine Or.inr ⟨-q, ⟨?_, neg_nonpos.2 h0⟩, neg_neg q⟩
    simpa [FurtherNotions.AnnularCobordism.sphere] using hq

namespace LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] {L : LocalTheory Ω S V} {W W' : S}
  {e : ℂ × ℝ → ℂ × ℝ} {n : ℕ}

/-- **A sphere with two dots or more vanishes** if two dots on one sheet do. -/
theorem AddsSphere.cls_eq_zero_of_two_le
    (h2 : ∀ {W : S} {e : ℂ × ℝ → ℂ × ℝ} {p q : ℂ × ℝ}, IsWindow Ω e → p ≠ q →
      L.LooksLike e {q | q.2 = 0} {p, q} W → L.cls W = 0)
    (h : L.AddsSphere W e n W') (hn : 2 ≤ n) : L.cls W' = 0 := by
  -- a window in which the sphere is a plane
  have hx : ((0 : ℂ), (1 : ℝ)) ∈ FurtherNotions.AnnularCobordism.sphere := by
    simp [FurtherNotions.AnnularCobordism.sphere]
  obtain ⟨κ, hκ, -, hκs⟩ := exists_planeWindow (isSurfaceAt_sphere hx) hx
    (isOpen_lt continuous_const continuous_snd : IsOpen {q : ℂ × ℝ | 0 < q.2})
    (zero_lt_one' ℝ)
  obtain ⟨P, hP, hf, hPn⟩ := infinite_sphere_inter_nonpos.exists_subset_ncard_eq (n - 2)
  have hne : ((0 : ℂ), (0 : ℝ)) ≠ (1, 0) := fun h => by norm_num at h
  have hκ0 : ∀ q, 0 < (κ q).2 := fun q => hκ.range_subset (mem_range_self q)
  have hPκ : ∀ q, κ q ∉ P := fun q hq => (hκ0 q).not_ge (hP hq).2
  set Q : Set (ℂ × ℝ) := κ '' {(0, 0), (1, 0)} ∪ P
  have hQ : Q ⊆ FurtherNotions.AnnularCobordism.sphere := by
    rintro _ (⟨q, rfl | rfl, rfl⟩ | hq)
    exacts [(hκs _).2 rfl, (hκs _).2 rfl, (hP hq).1]
  have hQf : Q.Finite := ((toFinite _).image κ).union hf
  have hQn : Q.ncard = n := by
    rw [ncard_union_eq (disjoint_left.2 ?_) ((toFinite _).image κ) hf,
      ncard_image_of_injective _ hκ.injective, ncard_pair hne, hPn]
    · omega
    · rintro _ ⟨q, -, rfl⟩
      exact hPκ q
  -- two of the dots in this window
  obtain ⟨X, hX, hXd⟩ := exists_addSphere (L := L) h.isWindow h.disjoint hQ hQf
  rw [h.cls_eq_cls ⟨h.isWindow, h.disjoint, hX, Q, hQ, hQn, hXd⟩]
  have hd : ∀ q, e q ∉ L.carrier W := fun q hq => disjoint_left.1 h.disjoint hq (mem_range_self q)
  refine h2 (e := e ∘ κ) (h.isWindow.precomp ⟨hκ.contDiff, hκ.injective, hκ.bijective_fderiv,
    subset_univ _⟩) hne ⟨?_, ?_⟩
  · ext q
    rw [mem_preimage, hX, comp_apply, mem_union, or_iff_right (hd _),
      h.isWindow.injective.mem_set_image, hκs, mem_ofPred_eq]
  · ext q
    rw [mem_preimage, hXd, comp_apply, mem_union,
      or_iff_right fun hq => hd _ (L.dots_subset W hq).1, h.isWindow.injective.mem_set_image,
      mem_union, or_iff_left (hPκ q), hκ.injective.mem_set_image]

end LocalTheory

end ComparisonTheorems.WehrliEmbedded

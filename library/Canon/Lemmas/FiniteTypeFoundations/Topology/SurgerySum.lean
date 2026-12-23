/-
Successive regluings are one regluing.
-/
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Lemmas.Clasper.GraphTransport

/-!
# Successive regluings

Regluing along solid tori `κ` and then along the images of solid tori `κ'` disjoint from them is
regluing along both families at once.

## Main results

* `FiniteTypeFoundations.IsTopologicalRegluing.sum`: two steps in one.
-/

open Set Metric Topology Clasper

noncomputable section

namespace FiniteTypeFoundations

variable {ι ι' M R N : Type*} [TopologicalSpace M] [TopologicalSpace R] [TopologicalSpace N]
  {κ : ι → ℝ × ℂ → M} {κ' : ι' → ℝ × ℂ → M} {μ' : ι' → ℝ × ℂ → R}

omit [TopologicalSpace M] in
/-- The cores of the two families together. -/
theorem tubeCores_sumElim (κ : ι → ℝ × ℂ → M) (κ' : ι' → ℝ × ℂ → M) :
    GraphClasper.tubeCores (Sum.elim κ κ') =
      GraphClasper.tubeCores κ ∪ GraphClasper.tubeCores κ' := by
  simp only [GraphClasper.tubeCores, iUnion_sum, Sum.elim_inl, Sum.elim_inr]

/-- **Two regluings in succession are one.** -/
theorem IsTopologicalRegluing.sum {φ : M → R} {ν : ι → ℝ × ℂ → R} {φ' : R → N}
    {ν' : ι' → ℝ × ℂ → N} (h : IsTopologicalRegluing κ φ ν)
    (hκ : ∀ x t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → κ x (t, w) ∉ GraphClasper.tubeCores κ)
    (hκ' : ∀ y t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → κ' y (t, w) ∉ GraphClasper.tubeCores κ')
    (hdisj : ∀ x y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q ≠ κ' y q')
    (hlam : ∀ y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, μ' y q = φ (κ' y q))
    (h' : IsTopologicalRegluing μ' φ' ν') :
    IsTopologicalRegluing (Sum.elim κ κ') (φ' ∘ φ) (Sum.elim (fun x => φ' ∘ ν x) ν') := by
  obtain ⟨hemb, ⟨hc, hinj⟩, hcore, hcov, hglue⟩ := h
  obtain ⟨hemb', ⟨hc', hinj'⟩, hcore', hcov', hglue'⟩ := h'
  set C := (GraphClasper.tubeCores κ)ᶜ
  set C' := (GraphClasper.tubeCores μ')ᶜ
  have hφ : InjOn φ C := injOn_iff_injective.2 hemb.injective
  have hφ' : InjOn φ' C' := injOn_iff_injective.2 hemb'.injective
  have h0 : ∀ s : ℝ, ((s, 0) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := fun s =>
    ⟨trivial, mem_ball_self one_pos⟩
  have hκ'C : ∀ y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ' y q ∈ C := fun y q hq hm => by
    obtain ⟨x, t, e⟩ : ∃ x t, κ x (t, 0) = κ' y q := by simpa [GraphClasper.tubeCores] using hm
    exact hdisj x y _ (h0 t) q hq e
  have hC' : ∀ p ∈ C, (φ p ∈ C' ↔ p ∉ GraphClasper.tubeCores κ') := fun p hp => by
    simp only [C', GraphClasper.tubeCores, mem_compl_iff, mem_iUnion, mem_range]
    refine not_congr ⟨fun ⟨y, t, e⟩ => ⟨y, t, hφ (hκ'C y _ (h0 t)) hp ?_⟩, fun ⟨y, t, e⟩ => ?_⟩
    · rw [← hlam y _ (h0 t)]
      exact e
    · exact ⟨y, t, (hlam y _ (h0 t)).trans (congrArg φ e)⟩
  -- a point of a punctured new solid torus
  have polar : ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, q.2 ≠ 0 →
      ∃ t : ℝ, ∃ r ∈ Ioo (0 : ℝ) 1,
        q = (-(-q.1), (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∧
        ‖(r : ℂ) * Complex.exp (((-q.1 : ℝ) : ℂ) * Complex.I)‖ = r := by
    rintro ⟨s, v⟩ hq hv
    refine ⟨v.arg, ‖v‖, ⟨norm_pos_iff.2 hv, mem_ball_zero_iff.1 hq.2⟩, ?_, ?_⟩
    · rw [neg_neg, Complex.norm_mul_exp_arg_mul_I]
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
  -- the new solid tori of the first step miss the solid tori of the second
  have hνκ : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, ∀ y,
      ∀ p ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, ν x q ≠ φ (κ' y p) := by
    intro x q hq y p hp e
    by_cases hv : q.2 = 0
    · exact hcore x q.1 ⟨κ' y p, hκ'C y p hp, e.symm.trans (congrArg (ν x) (Prod.ext rfl hv))⟩
    · obtain ⟨t, r, hr, hqe, hn⟩ := polar q hq hv
      rw [hqe, ← hglue x t (-q.1) r hr] at e
      refine hdisj x y _ ⟨trivial, mem_ball_zero_iff.2 (hn.trans_lt hr.2)⟩ p hp
        (hφ (hκ x t _ ?_ (hn.trans_lt hr.2)) (hκ'C y p hp) e)
      rw [← norm_pos_iff, hn]
      exact hr.1
  have hνC' : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, ν x q ∈ C' := fun x q hq hm => by
    obtain ⟨y, t, e⟩ : ∃ y t, μ' y (t, 0) = ν x q := by simpa [GraphClasper.tubeCores] using hm
    exact hνκ x q hq y _ (h0 t) (e.symm.trans (hlam y _ (h0 t)))
  have hmix : ∀ x y, ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, φ' (ν x q) ≠ ν' y q' := by
    intro x y q hq q' hq' e
    by_cases hv : q'.2 = 0
    · exact hcore' y q'.1 ⟨ν x q, hνC' x q hq, e.trans (congrArg (ν' y) (Prod.ext rfl hv))⟩
    · obtain ⟨t, r, hr, hqe, hn⟩ := polar q' hq' hv
      have hmem : ((t, (r : ℂ) * Complex.exp (((-q'.1 : ℝ) : ℂ) * Complex.I)) : ℝ × ℂ) ∈
          (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := ⟨trivial, mem_ball_zero_iff.2 (hn.trans_lt hr.2)⟩
      rw [hqe, ← hglue' y t (-q'.1) r hr, hlam y _ hmem] at e
      refine hνκ x q hq y _ hmem (hφ' (hνC' x q hq) ((hC' _ (hκ'C y _ hmem)).2
        (hκ' y t _ ?_ (hn.trans_lt hr.2))) e)
      rw [← norm_pos_iff, hn]
      exact hr.1
  have hcores := tubeCores_sumElim κ κ'
  have hsub : ∀ p ∈ (GraphClasper.tubeCores (Sum.elim κ κ'))ᶜ, p ∈ C ∧ φ p ∈ C' := fun p hp => by
    rw [hcores, compl_union] at hp
    exact ⟨hp.1, (hC' p hp.1).2 hp.2⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · let P : Set C := {p | φ p ∈ C'}
    have hiP : IsOpenEmbedding fun p : P => (⟨φ p.1.1, p.2⟩ : C') := by
      have e : IsEmbedding fun p : P => (⟨φ p.1.1, p.2⟩ : C') :=
        (hemb.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict C' fun p => p.2
      refine ⟨e, ?_⟩
      have : range (fun p : P => (⟨φ p.1.1, p.2⟩ : C')) =
          (Subtype.val : C' → R) ⁻¹' range (C.domRestrict φ) := by
        ext z
        exact ⟨fun ⟨p, hp⟩ => ⟨p.1, congrArg Subtype.val hp⟩,
          fun ⟨p, hp⟩ => ⟨⟨p, by show φ p ∈ C'; rw [show φ p = z from hp]; exact z.2⟩,
            Subtype.ext hp⟩⟩
      rw [this]
      exact hemb.isOpen_range.preimage continuous_subtype_val
    let ψ : ↥(GraphClasper.tubeCores (Sum.elim κ κ'))ᶜ ≃ₜ P :=
      { toFun := fun p => ⟨⟨p, (hsub p p.2).1⟩, (hsub p p.2).2⟩
        invFun := fun p => ⟨p.1, by
          rw [hcores, compl_union]
          exact ⟨p.1.2, (hC' _ p.1.2).1 p.2⟩⟩
        left_inv := fun p => rfl
        right_inv := fun p => rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.subtype_mk fun p => (hsub p p.2).1) fun p => (hsub p p.2).2
        continuous_invFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) fun p => by
            rw [hcores, compl_union]
            exact ⟨p.1.2, (hC' _ p.1.2).1 p.2⟩ }
    exact hemb'.comp (hiP.comp ψ.isOpenEmbedding)
  · rintro (x | y)
    · refine ⟨(continuousOn_iff_continuous_domRestrict.2 hemb'.continuous).comp (hc x).1
        (hνC' x), ?_⟩
      intro W hW
      have h := hemb'.isOpenMap _ (((hc x).2 W hW).preimage continuous_subtype_val)
      convert h using 1
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨ν x q, hνC' x q q.2⟩, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨⟨w, hw⟩, ⟨q, hq, e⟩, rfl⟩
        exact ⟨q, hq, congrArg φ' e⟩
    · exact hc' y
  · rintro (x | y) (x' | y') q hq q' hq' <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    · rw [hφ'.eq_iff (hνC' x q hq) (hνC' x' q' hq'), hinj x x' q hq q' hq', Sum.inl.injEq]
    · exact iff_of_false (hmix x y' q hq q' hq') fun e => Sum.inl_ne_inr e.1
    · exact iff_of_false (fun e => hmix x' y q' hq' q hq e.symm) fun e => Sum.inr_ne_inl e.1
    · rw [hinj' y y' q hq q' hq', Sum.inr.injEq]
  · rintro (x | y) s ⟨p, hp, e⟩
    · exact hcore x s ⟨p, (hsub p hp).1,
        hφ' (hsub p hp).2 (hνC' x _ (h0 s)) e⟩
    · exact hcore' y s ⟨φ p, (hsub p hp).2, e⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases hcov'.ge (mem_univ z) with ⟨r, hr, rfl⟩ | hz
    · rcases hcov.ge (mem_univ r) with ⟨p, hp, rfl⟩ | hr'
      · refine Or.inl ⟨p, ?_, rfl⟩
        rw [hcores, compl_union]
        exact ⟨hp, (hC' p hp).1 hr⟩
      · obtain ⟨x, q, hq, rfl⟩ := mem_iUnion.1 hr'
        exact Or.inr (mem_iUnion.2 ⟨Sum.inl x, q, hq, rfl⟩)
    · obtain ⟨y, q, hq, rfl⟩ := mem_iUnion.1 hz
      exact Or.inr (mem_iUnion.2 ⟨Sum.inr y, q, hq, rfl⟩)
  · rintro (x | y) t θ r hr
    · exact congrArg φ' (hglue x t θ r hr)
    · have hq : ((t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) : ℝ × ℂ) ∈
          (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 := ⟨trivial, by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact hr.2⟩
      show φ' (φ (κ' y _)) = ν' y _
      rw [← hlam y _ hq]
      exact hglue' y t θ r hr

end FiniteTypeFoundations

end

/-
Bases adapted to a subspace with forms and a Lagrangian of its orthogonal.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Bases
import Canon.Lemmas.FieldTheory.BVBFV.SymplecticComplex

/-!
# Adapted bases

Let `Φ` preserve odd symplectic forms and let `L` be Lagrangian in the orthogonal of its image.
Every graded basis of the source extends to a graded basis of the target by a basis `e` of `L` and
vectors `f` of the orthogonal dual to it; these are the coordinates of a fibre BV integral.

## Main results

* `BVBFV.IsOddSymplectic.exists_adapted_basis`: adapted bases exist.
-/

open Module

noncomputable section

namespace BVBFV

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}

/-- **Adapted bases exist.** -/
theorem IsOddSymplectic.exists_adapted_basis (hb : IsOddSymplectic b)
    {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ} (hb₀ : IsOddSymplectic b₀)
    {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    {L : ∀ g, Submodule ℝ (V g)}
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)))
    (u : GradedBasis V₀) :
    ∃ (m : ℕ) (e f : Fin m → Σ g, V g) (v : GradedBasis V), IsAdapted b Φ L u e f v := by
  classical
  have hfd : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  set W := orthogonal b fun k => LinearMap.range (Φ k) with hWdef
  have hW : ∀ g v, v ∈ W g ↔ ∀ h y, b g h v (Φ h y) = 0 := fun g v => by
    rw [hWdef, mem_orthogonal_iff]
    exact ⟨fun h k y => h k _ ⟨y, rfl⟩, fun h k w ⟨y, hy⟩ => hy ▸ h k y⟩
  have hsplit := isCompl_orthogonal_range hb hb₀ hΦ hW
  have hiso : ∀ g h, ∀ v ∈ L g, ∀ w ∈ L h, b g h v w = 0 := fun g h v hv w hw =>
    mem_orthogonal_iff.1 (((hL g).2.symm.le hv).1) h w hw
  have hperp : ∀ g h, ∀ v ∈ L g, ∀ y, b g h v (Φ h y) = 0 := fun g h v hv =>
    (hW g v).1 ((hL g).1 hv) h
  let ε := fun g => finBasis ℝ (L g)
  have hexF : ∀ k (j : Fin (finrank ℝ (L (-1 - k)))), ∃ w ∈ W k, ∀ i,
      b (-1 - k) k (ε (-1 - k) i).1 w = if i = j then 1 else 0 := by
    intro k j
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend ((ε (-1 - k)).coord j)
    obtain ⟨w, hw⟩ := hb.exists_pairing_eq (g := -1 - k) (h := k) (by ring)
      (ψ.comp ((W (-1 - k)).subtype.comp
        ((W (-1 - k)).projectionOnto (LinearMap.range (Φ (-1 - k))) (hsplit _).symm)))
    refine ⟨w, (hW k w).2 fun h y => ?_, fun i => ?_⟩
    · by_cases hh : k + h = -1
      · obtain rfl : h = -1 - k := by omega
        rw [hb.2.2.2.1, hw, LinearMap.comp_apply, LinearMap.comp_apply,
          Submodule.projectionOnto_apply_of_mem_right (hsplit _).symm ⟨y, rfl⟩, map_zero, map_zero]
      · rw [hb.2.2.1 k h hh]
        rfl
    · rw [hw, LinearMap.comp_apply, LinearMap.comp_apply,
        Submodule.projectionOnto_apply_of_mem_left (hsplit _).symm ((hL _).1 (ε (-1 - k) i).2)]
      have h1 := LinearMap.congr_fun hψ (ε (-1 - k) i)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, Basis.coord_apply,
        Basis.repr_self] at h1 ⊢
      rw [h1, Finsupp.single_apply]
  choose F hFW hFd using hexF
  let S : Finset ℤ := hb.2.1.toFinset.image fun g => -1 - g
  have hS : ∀ k, finrank ℝ (L (-1 - k)) ≠ 0 → k ∈ S := fun k hk => by
    refine Finset.mem_image.2 ⟨-1 - k, hb.2.1.mem_toFinset.2 ?_, by ring⟩
    have : Nontrivial (L (-1 - k)) := Module.nontrivial_of_finrank_pos (R := ℝ)
      (Nat.pos_of_ne_zero hk)
    exact (L (-1 - k)).subtype_injective.nontrivial
  let κ := Σ k : S, Fin (finrank ℝ (L (-1 - k.1)))
  let η := Fintype.equivFin κ
  let eκ : κ → Σ g, V g := fun p => ⟨-1 - p.1.1, (ε _ p.2).1⟩
  let fκ : κ → Σ g, V g := fun p => ⟨p.1.1, F _ p.2⟩
  have hemem : ∀ g x, (∃ r, eκ (η.symm r) = ⟨g, x⟩) ↔ ∃ j, (ε g j).1 = x := fun g x => by
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨⟨⟨k, hk⟩, j⟩, hp⟩ : ∃ p, η.symm r = p := ⟨_, rfl⟩
      rw [hp] at hr
      simp only [eκ, Sigma.mk.injEq] at hr
      obtain ⟨rfl, hx⟩ := hr
      exact ⟨j, eq_of_heq hx⟩
    · rintro ⟨j, rfl⟩
      have h : ∀ g' (hg : g' = g), ∃ j', (⟨g', (ε g' j').1⟩ : Σ g, V g) = ⟨g, (ε g j).1⟩ := by
        rintro g' rfl
        exact ⟨j, rfl⟩
      obtain ⟨j', hj'⟩ := h (-1 - (-1 - g)) (by ring)
      exact ⟨η ⟨⟨-1 - g, hS _ (j'.pos.ne')⟩, j'⟩, by rw [Equiv.symm_apply_apply]; exact hj'⟩
  have hfmem : ∀ k x, (∃ r, fκ (η.symm r) = ⟨k, x⟩) ↔ ∃ j, F k j = x := fun k x => by
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨⟨⟨k', hk⟩, j⟩, hp⟩ : ∃ p, η.symm r = p := ⟨_, rfl⟩
      rw [hp] at hr
      simp only [fκ, Sigma.mk.injEq] at hr
      obtain ⟨rfl, hx⟩ := hr
      exact ⟨j, eq_of_heq hx⟩
    · rintro ⟨j, rfl⟩
      exact ⟨η ⟨⟨k, hS _ j.pos.ne'⟩, j⟩, by rw [Equiv.symm_apply_apply]⟩
  -- the three families form a basis in every degree
  let T : ∀ k, (Fin (finrank ℝ (V₀ k)) ⊕ Fin (finrank ℝ (L k))) ⊕
      Fin (finrank ℝ (L (-1 - k))) → V k :=
    fun k => Sum.elim (Sum.elim (fun i => Φ k (u k i)) fun j => (ε k j).1) (F k)
  have hli : ∀ k, LinearIndependent ℝ (T k) := fun k => by
    refine Fintype.linearIndependent_iff.2 fun a ha => ?_
    simp only [T, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at ha
    have hd : ∀ j, a (Sum.inr j) = 0 := fun j => by
      have h := congrArg (b (-1 - k) k (ε (-1 - k) j).1) ha
      simpa [hFd, hperp _ _ _ (ε (-1 - k) j).2, hiso _ _ _ (ε (-1 - k) j).2 _ (ε k _).2] using h
    simp only [hd, zero_smul, Finset.sum_const_zero, add_zero] at ha
    have hA : (∑ i, a (Sum.inl (Sum.inl i)) • Φ k (u k i)) ∈ LinearMap.range (Φ k) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨_, rfl⟩
    have hB : (∑ j, a (Sum.inl (Sum.inr j)) • (ε k j).1) ∈ W k :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ((hL k).1 (ε k j).2)
    have hAB := eq_neg_of_add_eq_zero_left ha
    have hA0 : (∑ i, a (Sum.inl (Sum.inl i)) • Φ k (u k i)) = 0 :=
      Submodule.disjoint_def.1 (hsplit k).disjoint _ hA (by rw [hAB]; exact neg_mem hB)
    have hu0 : ∑ i, a (Sum.inl (Sum.inl i)) • u k i = 0 :=
      injective_of_preserves hb₀ hΦ k (by simpa using hA0)
    have he0 : ∑ j, a (Sum.inl (Sum.inr j)) • ε k j = 0 :=
      Subtype.ext (by rw [hA0, zero_eq_neg] at hAB; simpa using hAB)
    rintro ((i | j) | j)
    · exact Fintype.linearIndependent_iff.1 (u k).linearIndependent _ hu0 i
    · exact Fintype.linearIndependent_iff.1 (ε k).linearIndependent _ he0 j
    · exact hd j
  have hspan : ∀ k, ⊤ ≤ Submodule.span ℝ (Set.range (T k)) := fun k x _ => by
    have hx := (hsplit k).sup_eq_top.symm ▸ Submodule.mem_top (x := x)
    obtain ⟨_, ⟨y, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
    refine add_mem ?_ ?_
    · rw [← (u k).sum_repr y, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (Sum.inl i), rfl⟩)
    · set w' := w - ∑ j, b (-1 - k) k (ε (-1 - k) j).1 w • F k j with hw'
      have hw'L : w' ∈ L k := (hL k).2.le ⟨mem_orthogonal_iff.2 fun h z hz => ?_,
        sub_mem hw (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hFW k j))⟩
      · have hsum : (∑ j, b (-1 - k) k (ε (-1 - k) j).1 w • F k j) ∈
            Submodule.span ℝ (Set.range (T k)) :=
          Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
        have hmem : w' ∈ Submodule.span ℝ (Set.range (T k)) := by
          have hc : w' = ∑ j, (ε k).repr ⟨w', hw'L⟩ j • (ε k j).1 := by
            have h := congrArg (L k).subtype ((ε k).sum_repr ⟨w', hw'L⟩)
            simp only [map_sum, map_smul] at h
            exact h.symm
          rw [hc]
          exact Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (Sum.inr j), rfl⟩)
        simpa [hw'] using add_mem hmem hsum
      · by_cases hh : k + h = -1
        · obtain rfl : h = -1 - k := by omega
          rw [hb.2.2.2.1]
          have h0 : ((b (-1 - k) k).flip w').comp (L (-1 - k)).subtype = 0 :=
            (ε (-1 - k)).ext fun i => by simp [hw', hFd]
          exact LinearMap.congr_fun h0 ⟨z, hz⟩
        · rw [hb.2.2.1 k h hh]
          rfl
  let B := fun k => Basis.mk (hli k) (hspan k)
  refine ⟨_, eκ ∘ η.symm, fκ ∘ η.symm,
    fun k => (B k).reindex ((B k).indexEquiv (finBasis ℝ (V k))),
    ⟨fun r => (ε _ (η.symm r).2).2, fun k => ?_, fun r => hFW _ (η.symm r).2, fun r s => ?_,
    fun k x => ?_⟩⟩
  · rw [show {x : V k | ∃ r, (eκ ∘ η.symm) r = ⟨k, x⟩} = (L k).subtype '' Set.range (ε k) from
      Set.ext fun x => (hemem k x).trans (by simp), Submodule.span_image, (ε k).span_eq,
      Submodule.map_top, Submodule.range_subtype]
  · suffices key : ∀ p p' : κ, b (eκ p).1 (fκ p').1 (eκ p).2 (fκ p').2 = if p = p' then 1 else 0
      from (key _ _).trans (if_congr η.symm.injective.eq_iff rfl rfl)
    rintro ⟨⟨k, hk⟩, j⟩ ⟨⟨k', hk'⟩, j'⟩
    simp only [eκ, fκ]
    by_cases hkk : k = k'
    · subst hkk
      rw [hFd]
      exact if_congr ⟨fun h => h ▸ rfl, fun h => eq_of_heq (Sigma.mk.inj h).2⟩ rfl rfl
    · rw [hb.2.2.1 _ _ (show -1 - k + k' ≠ -1 by omega), if_neg fun h => hkk (congrArg (fun p : κ => p.1.1) h)]
      rfl
  · simp only [Function.comp_apply, hemem, hfmem, Basis.coe_reindex, EquivLike.range_comp,
      B, Basis.coe_mk, T, Set.Sum.elim_range, Set.mem_union, Set.mem_range]
    constructor
    · rintro ((⟨i, rfl⟩ | h) | h)
      exacts [Or.inl ⟨i, rfl⟩, Or.inr (Or.inl h), Or.inr (Or.inr h)]
    · rintro (⟨i, rfl⟩ | h | h)
      exacts [Or.inl (Or.inl ⟨i, rfl⟩), Or.inl (Or.inr h), Or.inr h]

end BVBFV

/-
The circles of a flat split bound its surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Injective
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.BandSide
import Canon.Lemmas.GroupTheory.TreeAction.SurfaceIndecomposable

/-!
# The circles bound the surface

Off two neighbouring circles the group of the surface is free with one of them as a generator, and
in the surface tubed between them they are conjugate.  So a relation of the circles in the
abelianised group of the surface has opposite coefficients at neighbours, and there is one with
coefficient `1` at the first circle: the alternating product of all the circles is a product of
commutators.

## Main results

* `CyclicSurgery.prod_ofFn_mem_commutator_of_neighbours`: the group theory.
* `CyclicSurgery.Split.prod_loop_mem_commutator`: the circles of a flat split.
-/

open Set Function FundamentalGroup Surface
open Manifold3.CyclicSurgery
open scoped commutatorElement

noncomputable section

namespace CyclicSurgery

/-- A homomorphism takes commutators to commutators. -/
private theorem map_mem_commutator {G G' : Type*} [Group G] [Group G'] (f : G →* G') {a : G}
    (ha : a ∈ commutator G) : f a ∈ commutator G' :=
  (Subgroup.map_commutator ⊤ ⊤ f).le.trans (Subgroup.commutator_mono le_top le_top) ⟨a, ha, rfl⟩

/-- Let `y 0` and `y 1` agree modulo commutators and the other `y j`, and let for each pair of
neighbours a homomorphism to `ℤ` take one nonzero value on both and kill the others.  Then the
alternating product of the `y j` is a product of commutators. -/
theorem prod_ofFn_mem_commutator_of_neighbours {D : Type*} [Group D] (y : ℕ → D) {n : ℕ}
    (hn : 0 < n)
    (h0 : y 0 * (y 1)⁻¹ ∈ commutator D ⊔ Subgroup.normalClosure (y '' Ico 2 (2 * n)))
    (hχ : ∀ k, k + 1 < 2 * n → ∃ χ : D →* Multiplicative ℤ, χ (y k) = χ (y (k + 1)) ∧
      χ (y k) ≠ 1 ∧ ∀ j < 2 * n, j ≠ k → j ≠ k + 1 → χ (y j) = 1) :
    (List.ofFn fun j : Fin n => y (2 * (j : ℕ)) * (y (2 * (j : ℕ) + 1))⁻¹).prod ∈ commutator D := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 2 := ⟨2 * n - 2, by omega⟩
  set π := Abelianization.of (G := D)
  let z : Fin m → Abelianization D := fun i => π (y (i + 2))
  have hmem : π (y 0 * (y 1)⁻¹) ∈ Subgroup.closure (range z) := by
    refine (show commutator D ⊔ Subgroup.normalClosure (y '' Ico 2 (2 * n)) ≤
      (Subgroup.closure (range z)).comap π from sup_le ?_ ?_) h0
    · exact le_trans (Abelianization.commutator_subset_ker π) (π.ker_le_comap _)
    · refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨j, ⟨hj, hj'⟩, rfl⟩
      exact Subgroup.subset_closure ⟨⟨j - 2, by omega⟩, by simp [z, Nat.sub_add_cancel hj]⟩
  obtain ⟨c, hc⟩ := Subgroup.exists_of_mem_closure_range z _ hmem
  let a : ℕ → ℤ := fun j =>
    if j = 0 then 1 else if j = 1 then -1 else
      if h : j - 2 < m then -c ⟨j - 2, h⟩ else 0
  have hrel : ∏ j ∈ Finset.range (2 * n), π (y j) ^ a j = 1 := by
    rw [hm, Finset.prod_range_succ', Finset.prod_range_succ', mul_assoc,
      ← Fin.prod_univ_eq_prod_range (fun j => π (y (j + 1 + 1)) ^ a (j + 1 + 1))]
    have : ∀ i : Fin m, π (y ((i : ℕ) + 1 + 1)) ^ a ((i : ℕ) + 1 + 1) = (z i ^ c i)⁻¹ :=
      fun i => by simp [a, z, i.2]
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_inv_distrib, ← hc]
    simp [a, mul_comm]
  have ha : ∀ k, k + 1 < 2 * n → a k + a (k + 1) = 0 := fun k hk => by
    obtain ⟨χ, h1, h2, h3⟩ := hχ k hk
    have h := congrArg (Abelianization.lift χ) hrel
    simp only [map_prod, map_zpow, map_one, π, Abelianization.lift_apply_of] at h
    rw [Finset.prod_eq_mul k (k + 1) (by omega)
      (fun j hj hne => by simp [h3 j (Finset.mem_range.1 hj) hne.1 hne.2])
      (fun hk' => absurd (Finset.mem_range.2 (by omega)) hk')
      (fun hk' => absurd (Finset.mem_range.2 hk) hk'), ← h1, ← zpow_add] at h
    have h' := congrArg Multiplicative.toAdd h
    simp only [toAdd_zpow, toAdd_one, smul_eq_mul, mul_eq_zero] at h'
    exact h'.resolve_right fun e => h2 (Multiplicative.toAdd.injective e)
  have haj : ∀ j < 2 * n, a j = (-1) ^ j := by
    intro j hj
    induction j with
    | zero => simp [a]
    | succ j ih =>
      have := ha j hj
      rw [ih (by omega)] at this
      rw [pow_succ]
      omega
  have hpair : ∀ p : ℕ, ∏ j ∈ Finset.range (2 * p), π (y j) ^ ((-1 : ℤ) ^ j) =
      ∏ j ∈ Finset.range p, π (y (2 * j) * (y (2 * j + 1))⁻¹) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Finset.prod_range_succ, mul_assoc]
      simp [pow_succ, pow_mul]
  refine (QuotientGroup.eq_one_iff _).1 (show π _ = 1 from ?_)
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_def]
  rw [Fin.prod_univ_eq_prod_range (fun j => π (y (2 * j) * (y (2 * j + 1))⁻¹)), ← hpair, ← hrel]
  exact Finset.prod_congr rfl fun j hj => by rw [haj j (Finset.mem_range.1 hj)]

namespace Split

variable {M : Type} [TopologicalSpace M] [CompactSpace M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  [PathConnectedSpace S.surface] (x₀ : S.surface)

include hor hbd hflat in
/-- **The circles bound the surface.** The product of the circles at the lower ends of the strands
of the first piece, each times the inverse of the circle at the upper end, is a product of
commutators. -/
theorem prod_loop_mem_commutator :
    (List.ofFn fun j : Fin S.num =>
      S.loop x₀ (2 * (j : ℕ)) * (S.loop x₀ (2 * (j : ℕ) + 1))⁻¹).prod ∈
      commutator (FundamentalGroup S.surface x₀) := by
  obtain ⟨g, -, hgen⟩ := S.exists_pairGenerators hor hbd
    (isPathConnected_iff_pathConnectedSpace.2 ‹_›) hflat
  have key : ∀ k,
      ∃ (θ₀ : FreeGroup ((Fin g × Fin 2) ⊕ Unit) →* FundamentalGroup S.surface x₀),
      θ₀.range ⊔ S.circleKernel x₀ (S.otherCircles (k + 1)) = ⊤ ∧
      (∀ a, S.toBand (k + 1) x₀ (θ₀ a) ∈ commutator _ → a ∈ commutator _) ∧
      IsConj (S.toBand (k + 1) x₀ (S.loop x₀ k)) (S.toBand (k + 1) x₀ (S.loop x₀ (k + 1))) ∧
      ∃ χ : (FundamentalGroup (S.tubedAt (k + 1)) (S.intoTubed (k + 1) x₀) ⧸
          S.circleKernel (S.intoTubed (k + 1) x₀) (S.otherCircles (k + 1))) →* Multiplicative ℤ,
        χ (S.toBand (k + 1) x₀ (S.loop x₀ k)) ≠ 1 := by
    intro k
    obtain ⟨θ₀, θ, -, htop₀, -, -, ⟨e, he⟩, hoff, hker, htop⟩ := hgen (k + 1) x₀
    set KB := S.circleKernel (S.intoTubed (k + 1) x₀) (S.otherCircles (k + 1))
    let θB : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →* _ ⧸ KB := (QuotientGroup.mk' KB).comp θ
    have hB : Surjective θB := fun q => by
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨_, ⟨c, rfl⟩, d, hd, rfl⟩ :=
        Subgroup.mem_sup_of_normal_right.1 (show b ∈ θ.range ⊔ KB from htop ▸ trivial)
      exact ⟨c, (QuotientGroup.mk_mul_of_mem _ hd).symm⟩
    have hrel : tubedRelator (Port.SurfaceWord.orientableWord g) ∈
        commutator (FreeGroup ((Fin g × Fin 2) ⊕ Fin 2)) := by
      refine mul_mem ?_ ?_
      · exact map_mem_commutator _ (SurfaceDegree.orientableWord_mem_commutator g)
      · exact Subgroup.commutator_mem_commutator trivial trivial
    have hkerB : θB.ker ≤ commutator _ := by
      rw [← MonoidHom.comap_ker (QuotientGroup.mk' KB), QuotientGroup.ker_mk', hker]
      exact Subgroup.normalClosure_le_normal (singleton_subset_iff.2 hrel)
    have hθ₀ : ∀ a, S.toBand (k + 1) x₀ (θ₀ a) = θB (offCircle a) := fun a => by
      show QuotientGroup.mk' KB _ = QuotientGroup.mk' KB (θ (offCircle a))
      rw [← MonoidHom.comp_apply θ, hoff]
      rfl
    let ν : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift (Sum.elim 1 ![Multiplicative.ofAdd 1, 1])
    have hν : θB.ker ≤ ν.ker := hkerB.trans (Abelianization.commutator_subset_ker ν)
    refine ⟨θ₀, htop₀, fun a ha => ?_, ?_, θB.liftOfSurjective hB ⟨ν, hν⟩, ?_⟩
    · let r : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →* FreeGroup ((Fin g × Fin 2) ⊕ Unit) :=
        FreeGroup.lift (Sum.elim (FreeGroup.of ∘ Sum.inl) ![FreeGroup.of (Sum.inr ()), 1])
      have hr : r.comp offCircle = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun b => by
        rcases b with b | u <;> simp [r, offCircle]
      rw [hθ₀] at ha
      obtain ⟨b, hb, hb'⟩ : θB (offCircle a) ∈
          (commutator (FreeGroup ((Fin g × Fin 2) ⊕ Fin 2))).map θB := by
        rwa [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ hB,
          ← commutator_def]
      have hoffa : offCircle a ∈ commutator (FreeGroup ((Fin g × Fin 2) ⊕ Fin 2)) := by
        have h := mul_mem hb (hkerB (show b⁻¹ * offCircle a ∈ θB.ker by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hb', inv_mul_cancel]))
        rwa [mul_inv_cancel_left] at h
      rw [← MonoidHom.id_apply _ a, ← hr]
      exact map_mem_commutator r hoffa
    · refine isConj_iff.2 ⟨QuotientGroup.mk' KB (S.strand x₀ (A := S.tubedAt (k + 1))
        subset_union_left (k + 1) subset_union_right), ?_⟩
      exact (congrArg (QuotientGroup.mk' KB) (S.strand_mul_loop_mul_inv x₀ (A := S.tubedAt (k + 1))
        subset_union_left k subset_union_right))
    · have hc : RepresentsLoop (S.loop x₀ k) (S.surfaceCircle (k + 1)) :=
        S.representsLoop_loop x₀ k
      obtain ⟨d, hd⟩ := isConj_iff.1 (he.isConj hc)
      rw [← hd, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow, hθ₀, map_zpow,
        mul_inv_cancel_comm]
      erw [MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨ν, hν⟩]
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp [ν, offCircle]
  refine prod_ofFn_mem_commutator_of_neighbours _ S.num_pos ?_ fun k hk => ?_
  · obtain ⟨θ₀, htop₀, hcomm, hconj, -⟩ := key 0
    obtain ⟨_, ⟨a, rfl⟩, c, hc, hac⟩ := Subgroup.mem_sup_of_normal_right.1
      (show S.loop x₀ 0 * (S.loop x₀ 1)⁻¹ ∈
        θ₀.range ⊔ S.circleKernel x₀ (S.otherCircles (0 + 1)) from htop₀ ▸ trivial)
    rw [← hac]
    refine mul_mem (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right ?_)
    · refine map_mem_commutator θ₀ (hcomm a ?_)
      have h := congrArg (S.toBand (0 + 1) x₀) hac
      rw [map_mul, show S.toBand (0 + 1) x₀ c = 1 from
        (QuotientGroup.eq_one_iff _).2 (S.map_circleKernel_le (0 + 1) _ x₀ hc), mul_one,
        map_mul, map_inv] at h
      rw [h]
      obtain ⟨d, hd⟩ := isConj_iff.1 hconj
      rw [← hd]
      have he : ∀ u : _ ⧸ S.circleKernel (S.intoTubed (0 + 1) x₀) (S.otherCircles (0 + 1)),
          u * (d * u * d⁻¹)⁻¹ = ⁅u, d⁆ := fun u => by rw [commutatorElement_def]; group
      rw [he]
      exact Subgroup.commutator_mem_commutator trivial trivial
    · have e := S.circleKernel_eq_normalClosure x₀ (Ico 2 (2 * S.num))
      refine e.le ((S.circleKernel_le_of_modEq x₀ fun l hl => ?_) hc)
      obtain ⟨l', ⟨i, hi, hl'⟩, hmod⟩ :=
        S.exists_filledCircles_erase_modEq (i := 0) (by simpa using hl)
      obtain ⟨hi0, hin⟩ := Finset.mem_erase.1 hi
      have := Finset.mem_range.1 hin
      rcases hl' with rfl | rfl
      exacts [⟨_, ⟨2 * i, ⟨by omega, by omega⟩, rfl⟩, hmod⟩,
        ⟨_, ⟨2 * i + 1, ⟨by omega, by omega⟩, rfl⟩, hmod⟩]
  · obtain ⟨-, -, -, hconj, χ, hχ⟩ := key k
    refine ⟨χ.comp (S.toBand (k + 1) x₀), ?_, hχ, fun j hj h1 h2 => ?_⟩
    · exact isConj_iff_eq.1 (χ.map_isConj hconj)
    · rw [MonoidHom.comp_apply, show S.toBand (k + 1) x₀ (S.loop x₀ j) = 1 from
        (QuotientGroup.eq_one_iff _).2 (S.map_circleKernel_le (k + 1) _ x₀
          (S.mem_circleKernel_of_representsLoop (l := j + 1)
            (show j + 1 ∈ S.otherCircles (k + 1) from ⟨fun h => h1 ?_, fun h => h2 ?_⟩)
            (S.circleMap j) (fun _ => rfl) (S.representsLoop_loop x₀ j))), map_one]
      · exact (Nat.ModEq.add_right_cancel' 1 h).eq_of_lt_of_lt hj (by omega)
      · exact (Nat.ModEq.add_right_cancel' 1 h).eq_of_lt_of_lt hj (by omega)

end Split

end CyclicSurgery

end

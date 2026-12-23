/-
Separately built discs as one family, and one disc of a family by itself.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Storey
import Canon.Lemmas.DiscEmbedding.Plumbing.Thin

/-!
# A union of disjoint discs

Finitely many plumbed discs with disjoint cores, each built by itself, are one family of plumbed
discs with thinner fibres, whose double points are those of the single discs.  Conversely each disc
of a family is a plumbed disc by itself.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_iUnion`.
* `DiscEmbedding.PlumbedDiscs.exists_single`.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]

/-- **A union of disjoint discs.** Plumbed discs with disjoint cores form one family. -/
theorem PlumbedDiscs.exists_iUnion {κ : Type*} [Finite κ] (D : κ → PlumbedDiscs J M PUnit)
    (hd : Pairwise fun k l => Disjoint (D k).support (D l).support) :
    ∃ E : PlumbedDiscs J M κ, (∀ k, E.toFun k = (D k).toFun ()) ∧
      (∀ k, E.radius ≤ (D k).radius) ∧ E.support = ⋃ k, (D k).support ∧ ((∀ k, (D k).IsBalancedSelf) → E.IsBalancedSelf) := by
  classical
  have := Fintype.ofFinite κ
  let P : Finset ((κ × ℂ) × (κ × ℂ)) := Finset.univ.biUnion fun k =>
    (D k).pairs.image fun z => ((k, z.1.2), (k, z.2.2))
  have hP : ∀ {z}, z ∈ P ↔ z.1.1 = z.2.1 ∧ (((), z.1.2), ((), z.2.2)) ∈ (D z.1.1).pairs := by
    rintro ⟨⟨i, x⟩, ⟨j, y⟩⟩
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, ⟨⟨⟨⟩, a⟩, ⟨⟨⟩, b⟩⟩, hw, ⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨rfl, hw⟩
    · rintro ⟨rfl, hw⟩
      exact ⟨i, _, hw, ⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨ρ, hρ, -, hρD⟩ := Plumbing.exists_radius_le (fun k => (D k).radius)
    (fun k => (D k).radius_pos) one_pos
  have hsub : ∀ k, ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) ρ ⊆
      ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (D k).radius := fun k =>
    prod_mono Subset.rfl (ball_subset_ball (hρD k))
  have hnorm : ∀ z ∈ P, ‖z.1.2‖ < 1 ∧ ‖z.2.2‖ < 1 := fun z hz => by
    obtain ⟨-, hz⟩ := hP.1 hz
    constructor <;> linarith [((D z.1.1).norm_pairs _ hz).1, ((D z.1.1).norm_pairs _ hz).2,
      (D z.1.1).radius_pos]
  have hdist : Injective fun s : P × Bool => if s.2 then s.1.1.1 else s.1.1.2 := by
    rintro ⟨⟨⟨⟨i, x⟩, ⟨j, y⟩⟩, hz⟩, b⟩ ⟨⟨⟨⟨i', x'⟩, ⟨j', y'⟩⟩, hz'⟩, b'⟩ h
    obtain ⟨rfl, hw⟩ : i = j ∧ _ := hP.1 hz
    obtain ⟨rfl, hw'⟩ : i' = j' ∧ _ := hP.1 hz'
    cases b <;> cases b' <;> simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · by_contra hne
      have := ((D i).separated _ hw _ hw').2.1 rfl fun he => hne (by simp_all)
      simp at this
      linarith [(D i).radius_pos]
    · have := ((D i).separated _ hw' _ hw).2.2 rfl
      simp at this
      linarith [(D i).radius_pos]
    · have := ((D i).separated _ hw _ hw').2.2 rfl
      simp at this
      linarith [(D i).radius_pos]
    · by_contra hne
      have := ((D i).separated _ hw _ hw').1 rfl fun he => hne (by simp_all)
      simp at this
      linarith [(D i).radius_pos]
  have hplumb : ∀ z ∈ P, ∀ᶠ p : ℂ × ℂ in 𝓝 0, (D z.1.1).toFun () (z.1.2 + p.1, p.2) =
      (D z.2.1).toFun () (z.2.2 + sheetFlip ((D z.1.1).sign (((), z.1.2), ((), z.2.2))) p.2,
        sheetFlip ((D z.1.1).sign (((), z.1.2), ((), z.2.2))) p.1) := fun z hz => by
    obtain ⟨he, hz⟩ := hP.1 hz
    rw [← he]
    filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) (D z.1.1).radius_pos] with p hp
    rw [mem_ball_zero_iff] at hp
    exact (D z.1.1).plumbed _ hz _ _ ((norm_fst_le p).trans_lt hp) ((norm_snd_le p).trans_lt hp)
  have hcore : ∀ i j, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      (D i).toFun () (x, 0) = (D j).toFun () (y, 0) → (i = j ∧ x = y) ∨
        ∃ z ∈ P, (z.1 = (i, x) ∧ z.2 = (j, y)) ∨ (z.1 = (j, y) ∧ z.2 = (i, x)) := by
    intro i j x hx y hy he
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (hd hne) (mem_iUnion.2 ⟨(), x, hx, rfl⟩)
        (mem_iUnion.2 ⟨(), y, hy, he.symm⟩)
    have h0 : ‖(0 : ℂ)‖ < (D i).radius := by simpa using (D i).radius_pos
    rcases PlumbedDiscs.eq_cases hx hy h0 h0 he with ⟨-, h, -⟩ | ⟨⟨⟨⟨⟩, a⟩, ⟨⟨⟩, c⟩⟩, hpq, h⟩
    · exact Or.inl ⟨rfl, h⟩
    · refine Or.inr ⟨((i, a), (i, c)), hP.2 ⟨rfl, hpq⟩, ?_⟩
      simp only [sheetFlip_zero, add_zero] at h
      rcases h with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  obtain ⟨E, hEρ, hE, hEP, hEs⟩ := Plumbing.exists_plumbedDiscs_of_core (J := J)
    (fun k => (D k).toFun ()) hρ P (fun z => (D z.1.1).sign (((), z.1.2), ((), z.2.2)))
    (fun k => ((D k).contMDiffOn ()).mono (hsub k))
    (fun k p hp => (D k).bijective_mfderiv () p (hsub k hp))
    (fun k p hp => (D k).mem_interior () p (hsub k hp)) hnorm hdist hplumb hcore
  refine ⟨E, congrFun hE, fun k => hEρ.trans (hρD k), ?_, fun hb => ⟨fun pq hpq => (hP.1 (hEP ▸ hpq)).1, fun i => ?_⟩⟩
  · refine subset_antisymm (iUnion_subset fun k => ?_) (iUnion_subset fun k => iUnion_subset ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨(), x, hx, by rw [hE]⟩⟩
    · rintro ⟨⟩ _ ⟨x, hx, rfl⟩
      exact mem_iUnion.2 ⟨k, x, hx, by rw [hE]⟩
  · have key : ∀ b, {pq ∈ (E.pairs : Set ((κ × ℂ) × (κ × ℂ))) |
        pq.1.1 = i ∧ E.sign pq = b}.ncard =
        {pq ∈ ((D i).pairs : Set ((PUnit × ℂ) × (PUnit × ℂ))) |
          pq.1.1 = () ∧ (D i).sign pq = b}.ncard := fun b => by
      rw [← ncard_image_of_injective _ (show Injective fun z : (PUnit × ℂ) × (PUnit × ℂ) =>
        (((i, z.1.2), (i, z.2.2)) : (κ × ℂ) × (κ × ℂ)) from by
          rintro ⟨⟨⟨⟩, a⟩, ⟨⟨⟩, c⟩⟩ ⟨⟨⟨⟩, a'⟩, ⟨⟨⟩, c'⟩⟩ h
          simpa using h)]
      congr 1
      ext ⟨⟨j, x⟩, ⟨j', y⟩⟩
      simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, hEP, hEs, hP, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨rfl, hw⟩, rfl, hs⟩
        exact ⟨_, ⟨hw, trivial, hs⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨⟨⟨⟨⟩, a⟩, ⟨⟨⟩, c⟩⟩, ⟨hw, -, hs⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨⟨rfl, hw⟩, rfl, hs⟩
    rw [key, key]
    exact (hb i).2 ()

omit [T2Space M] in
/-- **A disc by itself.** A disc of a family is a plumbed disc, with the pairs on it alone. -/
theorem PlumbedDiscs.exists_single {ι : Type*} (D : PlumbedDiscs J M ι) (i : ι) :
    ∃ E : PlumbedDiscs J M Unit, E.radius = D.radius ∧ (∀ j, E.toFun j = D.toFun i) ∧
      E.support = D.disc i ∧ (D.IsBalancedSelf → E.IsBalancedSelf) := by
  classical
  let P : Finset ((Unit × ℂ) × (Unit × ℂ)) :=
    (D.pairs.filter fun z => z.1.1 = i ∧ z.2.1 = i).image fun z => (((), z.1.2), ((), z.2.2))
  have hP : ∀ {z}, z ∈ P ↔ ((i, z.1.2), (i, z.2.2)) ∈ D.pairs := by
    rintro ⟨⟨⟨⟩, x⟩, ⟨⟨⟩, y⟩⟩
    simp only [P, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq, true_and]
    refine ⟨?_, fun h => ⟨_, ⟨h, rfl, rfl⟩, rfl, rfl⟩⟩
    rintro ⟨⟨⟨j, a⟩, ⟨l, b⟩⟩, ⟨hz, hj, hl⟩, rfl, rfl⟩
    dsimp only at hj hl
    subst hj hl
    exact hz
  have hinj : ∀ {z z' : (Unit × ℂ) × (Unit × ℂ)},
      ((i, z.1.2), (i, z.2.2)) = ((i, z'.1.2), (i, z'.2.2)) → z = z' := fun {z z'} h => by
    simp only [Prod.mk.injEq, true_and] at h
    exact Prod.ext (Prod.ext rfl h.1) (Prod.ext rfl h.2)
  refine ⟨{
    toFun := fun _ => D.toFun i
    radius := D.radius
    pairs := P
    sign := fun z => D.sign ((i, z.1.2), (i, z.2.2))
    radius_pos := D.radius_pos
    contMDiffOn := fun _ => D.contMDiffOn i
    bijective_mfderiv := fun _ => D.bijective_mfderiv i
    mem_interior := fun _ => D.mem_interior i
    norm_pairs := fun z hz => D.norm_pairs _ (hP.1 hz)
    separated := fun z hz z' hz' =>
      have h := D.separated _ (hP.1 hz) _ (hP.1 hz')
      ⟨fun _ hne => h.1 rfl fun e => hne (hinj e),
        fun _ hne => h.2.1 rfl fun e => hne (hinj e), fun _ => h.2.2 rfl⟩
    plumbed := fun z hz => D.plumbed _ (hP.1 hz)
    eq_imp := fun _ _ x hx y hy v w hv hw he => by
      obtain ⟨-, hxy⟩ | ⟨⟨⟨j, a⟩, ⟨l, b⟩⟩, hz, ⟨hj, hl, h⟩ | ⟨hl, hj, h⟩⟩ :=
        D.eq_imp i i x hx y hy v w hv hw he
      · exact Or.inl ⟨Subsingleton.elim _ _, hxy⟩
      all_goals dsimp only at hj hl; subst hj; obtain rfl : l = j := hl
      · exact Or.inr ⟨(((), a), ((), b)), hP.2 hz, Or.inl ⟨rfl, rfl, h⟩⟩
      · exact Or.inr ⟨(((), a), ((), b)), hP.2 hz, Or.inr ⟨rfl, rfl, h⟩⟩ },
    rfl, fun _ => rfl, iUnion_const (D.disc i), fun hb => ⟨fun _ _ => rfl, fun j => ?_⟩⟩
  have key : ∀ s, {z ∈ (P : Set ((Unit × ℂ) × (Unit × ℂ))) |
      z.1.1 = j ∧ D.sign ((i, z.1.2), (i, z.2.2)) = s}.ncard =
      {z ∈ (D.pairs : Set ((ι × ℂ) × (ι × ℂ))) | z.1.1 = i ∧ D.sign z = s}.ncard := fun s => by
    rw [← ncard_image_of_injective _ (show Injective fun z : (Unit × ℂ) × (Unit × ℂ) =>
      ((i, z.1.2), (i, z.2.2)) from fun _ _ h => hinj h)]
    congr 1
    ext ⟨⟨a, x⟩, ⟨b, y⟩⟩
    simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, hP, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, ⟨hz, -, hs⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨hz, rfl, hs⟩
    · rintro ⟨hz, rfl, hs⟩
      obtain rfl : a = b := hb.1 _ hz
      exact ⟨(((), x), ((), y)), ⟨hz, trivial, hs⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  exact (key true).trans ((hb.2 i).trans (key false).symm)

end DiscEmbedding

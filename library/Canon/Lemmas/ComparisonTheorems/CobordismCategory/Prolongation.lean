import Canon.Lemmas.ComparisonTheorems.CobordismCategory.CompactFamilies
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Parameters

/-!
# Morphisms of the cobordism category without walls

A morphism of `C_θ` continues beyond its walls as a product with a line. For a cobordism this is a
submanifold of `ℝ × ℝ^N` without boundary, for every large `N`.

## Main definitions

* `ComparisonTheorems.CobordismCategory.prolongation N f`: the points of `ℝ × ℝ^N` on the prolongation.
-/

open CategoryTheory CobordismProgram.Topological Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d N : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

/-- The points of `ℝ × ℝ^N` on a morphism, continued beyond the walls as a product with a line. -/
def prolongation (N : ℕ) (f : Arrow (Obj θ)) : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
  {e | atTime (max f.left.time (min f.right.time (e 0)))
    (TopCat.finiteCoordinates N (forgetTime N e)) ∈ Prod.fst '' Hom.graph f.hom}

/-- Between the walls the prolongation is the morphism. -/
theorem mem_prolongation_iff {f : Arrow (Obj θ)} {e : EuclideanSpace ℝ (Fin (N + 1))}
    (he : e 0 ∈ Icc f.left.time f.right.time) :
    e ∈ prolongation N f ↔ TopCat.finiteCoordinates (N + 1) e ∈ Prod.fst '' Hom.graph f.hom := by
  rw [prolongation, mem_ofPred_eq, min_eq_right he.2, max_eq_right he.1, atTime_forgetTime rfl]

/-- A morphism is the part of its prolongation between the walls. -/
theorem mem_image_graph_iff {f : Arrow (Obj θ)} {e : EuclideanSpace ℝ (Fin (N + 1))} :
    TopCat.finiteCoordinates (N + 1) e ∈ Prod.fst '' Hom.graph f.hom ↔
      e ∈ prolongation N f ∧ e 0 ∈ Icc f.left.time f.right.time := by
  refine ⟨fun h ↦ ?_, fun h ↦ (mem_prolongation_iff h.2).1 h.1⟩
  have ht : e 0 ∈ Icc f.left.time f.right.time := by
    obtain ⟨z, hz, hz'⟩ := h
    rw [← finiteCoordinates_succ_zero, ← hz']
    exact Hom.time_mem f.hom hz
  exact ⟨(mem_prolongation_iff ht).2 h, ht⟩

/-- Before the incoming collar ends the prolongation is a product. -/
theorem mem_prolongation_iff_left {f : Arrow (Obj θ)} {ε : ℝ}
    (hf : HasCollars f.left.time f.right.time ε (Prod.fst '' Hom.graph f.hom)) (hε : 0 < ε)
    {e : EuclideanSpace ℝ (Fin (N + 1))} (he : e 0 < f.left.time + ε) : e ∈ prolongation N f ↔
      atTime f.left.time (TopCat.finiteCoordinates N (forgetTime N e)) ∈
        Prod.fst '' Hom.graph f.hom :=
  (hf _).1 _ ⟨le_max_left _ _, max_lt (lt_add_of_pos_right _ hε) ((min_le_right _ _).trans_lt he)⟩

/-- After the outgoing collar begins the prolongation is a product. -/
theorem mem_prolongation_iff_right {f : Arrow (Obj θ)} {ε : ℝ}
    (hf : HasCollars f.left.time f.right.time ε (Prod.fst '' Hom.graph f.hom)) (hε : 0 < ε)
    {e : EuclideanSpace ℝ (Fin (N + 1))} (he : f.right.time - ε < e 0) : e ∈ prolongation N f ↔
      atTime f.right.time (TopCat.finiteCoordinates N (forgetTime N e)) ∈
        Prod.fst '' Hom.graph f.hom :=
  (hf _).2 _ ⟨lt_max_of_lt_right (lt_min (sub_lt_self _ hε) he),
    max_le (Hom.time_le f.hom) (min_le_left _ _)⟩

/-- A shift in time does not change the other coordinates. -/
theorem forgetTime_add_single (e : EuclideanSpace ℝ (Fin (N + 1))) (c : ℝ) :
    forgetTime N (e + EuclideanSpace.single 0 c) = forgetTime N e := by
  ext i
  simp [forgetTime_apply]

variable (θ) in
/-- Each point can be moved in time between the walls, in such a way that nearby points stay on the
prolongation of a morphism with nearby times, or outside. -/
theorem exists_translate {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (e : EuclideanSpace ℝ (Fin (N + 1))) : ∃ c : ℝ, e 0 + c ∈ Ioo a b ∧
      ∀ᶠ z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (N + 1)) in 𝓝 ((a, b), e), ∀ f : Arrow (Obj θ),
        f.left.time = z.1.1 → f.right.time = z.1.2 →
          HasCollars z.1.1 z.1.2 ε (Prod.fst '' Hom.graph f.hom) →
            (z.2 ∈ prolongation N f ↔ z.2 + EuclideanSpace.single 0 c ∈ prolongation N f) := by
  have h₀ : Continuous fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (N + 1)) ↦ z.2 0 := by fun_prop
  rcases le_or_gt (e 0) a with h | h
  · have hm : 0 < min ε (b - a) := lt_min hε (sub_pos.2 hab)
    refine ⟨a + min ε (b - a) / 2 - e 0, ⟨by linarith, by linarith [min_le_right ε (b - a)]⟩, ?_⟩
    filter_upwards [(isOpen_lt h₀ (continuous_fst.fst.add continuous_const)).mem_nhds
      (show e 0 < a + ε by linarith), (isOpen_lt (h₀.add continuous_const)
        (continuous_fst.fst.add continuous_const)).mem_nhds
          (show e 0 + (a + min ε (b - a) / 2 - e 0) < a + ε by linarith [min_le_left ε (b - a)])]
      with z h₁ h₂ f ha hb hf
    rw [← ha, ← hb] at hf
    rw [mem_prolongation_iff_left hf hε (ha ▸ h₁), mem_prolongation_iff_left hf hε
      (by simpa [ha] using h₂), forgetTime_add_single]
  rcases le_or_gt b (e 0) with h' | h'
  · have hm : 0 < min ε (b - a) := lt_min hε (sub_pos.2 hab)
    refine ⟨b - min ε (b - a) / 2 - e 0, ⟨by linarith [min_le_right ε (b - a)], by linarith⟩, ?_⟩
    filter_upwards [(isOpen_lt (continuous_fst.snd.sub continuous_const) h₀).mem_nhds
      (show b - ε < e 0 by linarith), (isOpen_lt (continuous_fst.snd.sub continuous_const)
        (h₀.add continuous_const)).mem_nhds
          (show b - ε < e 0 + (b - min ε (b - a) / 2 - e 0) by linarith [min_le_left ε (b - a)])]
      with z h₁ h₂ f ha hb hf
    rw [← ha, ← hb] at hf
    rw [mem_prolongation_iff_right hf hε (hb ▸ h₁), mem_prolongation_iff_right hf hε
      (by simpa [hb] using h₂), forgetTime_add_single]
  · refine ⟨0, by simpa using ⟨h, h'⟩, .of_forall fun z f _ _ _ ↦ ?_⟩
    have h0 : (EuclideanSpace.single 0 0 : EuclideanSpace ℝ (Fin (N + 1))) = 0 := by simp
    rw [h0, add_zero]

/-- The prolongation of a cobordism is a submanifold of `ℝ × ℝ^N` for every large `N`. -/
theorem exists_isSubmanifold_prolongation {f : Arrow (Obj θ)} (hf : f.left.time < f.right.time) :
    ∃ N₀, ∀ N ≥ N₀, IsSubmanifold d (prolongation N f) := by
  obtain ⟨x, y, f⟩ := f
  change Hom x y at f
  cases f with
  | id => exact absurd hf (lt_irrefl _)
  | cobordism f =>
    obtain ⟨N₀, h₀⟩ := f.exists_stage
    obtain ⟨ε, hε, hc⟩ := f.exists_collars
    refine ⟨N₀, fun N hN e he ↦ ?_⟩
    obtain ⟨W, l, -, hs, hG⟩ := h₀ N hN
    obtain ⟨c, hc', h⟩ := exists_translate θ hf hε e
    have hp : ∀ᶠ e' in 𝓝 e, e' ∈ prolongation N (Arrow.mk (Hom.cobordism f : x ⟶ y)) ↔
        e' + EuclideanSpace.single 0 c ∈ W := by
      have h₀ : Continuous fun e' : EuclideanSpace ℝ (Fin (N + 1)) ↦ ((x.time, y.time), e') := by
        fun_prop
      have h₁ : Continuous fun e' : EuclideanSpace ℝ (Fin (N + 1)) ↦ e' 0 + c := by fun_prop
      filter_upwards [h₀.continuousAt.eventually h,
        (isOpen_Ioo.preimage h₁).mem_nhds hc'] with e' h₂ h₃
      rw [h₂ (Arrow.mk (Hom.cobordism f : x ⟶ y)) rfl rfl hc, mem_prolongation_iff]
      · change _ ∈ Prod.fst '' f.graph ↔ _
        rw [hG, mem_image_fst_range_iff (TopCat.finiteCoordinates_injective _)]
      · simpa using Ioo_subset_Icc_self h₃
    obtain ⟨-, k, F, hk, ⟨hF, hF', U, hU, heU, hWU⟩, -⟩ :=
      hs ⟨_, hp.self_of_nhds.1 he⟩ (by simpa using hc')
    obtain ⟨O, hO, hOo, heO⟩ := eventually_nhds_iff.1 hp
    have hv : Continuous fun e' : EuclideanSpace ℝ (Fin (N + 1)) ↦
      e' + EuclideanSpace.single 0 c := by fun_prop
    refine ⟨k, fun e' ↦ F (e' + EuclideanSpace.single 0 c), hk, hF.comp (by fun_prop), ?_,
      O ∩ _, hOo.inter (hU.preimage hv), ⟨heO, heU⟩, ?_⟩
    · rwa [fderiv_comp_add_right]
    · refine Set.ext fun e' ↦ and_congr_left fun he' ↦ ?_
      have := Set.ext_iff.1 hWU (e' + EuclideanSpace.single 0 c)
      have heU' : e' + EuclideanSpace.single 0 c ∈ U := he'.2
      rw [mem_inter_iff, mem_inter_iff, and_iff_left heU', and_iff_left heU'] at this
      exact (hO e' he'.1).trans this

/-- The prolongation of a morphism is closed. -/
theorem isClosed_prolongation (N : ℕ) (f : Arrow (Obj θ)) : IsClosed (prolongation N f) := by
  have h := isClosed_graph (N := N + 1) (P := Unit) (φ := fun _ ↦ f) isClosed_univ
    (@continuous_const _ _ _ (arrowTopology θ) _)
  let c (e : EuclideanSpace ℝ (Fin (N + 1))) : ℝ := max f.left.time (min f.right.time (e 0)) - e 0
  have hc : Continuous fun e ↦ (e + c e • EuclideanSpace.single 0 (1 : ℝ), ()) := by fun_prop
  refine (congrArg IsClosed (Set.ext fun e ↦ ?_)).mp (h.preimage hc)
  have h₁ : c e • EuclideanSpace.single (0 : Fin (N + 1)) (1 : ℝ) =
      EuclideanSpace.single 0 (c e) := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  rw [prolongation, mem_ofPred_eq, mem_preimage, h₁, mem_ofPred_eq, ← forgetTime_add_single e (c e),
    atTime_forgetTime (by simp [c])]
  exact ⟨fun ⟨y, _, h⟩ ↦ ⟨_, h, rfl⟩, fun ⟨p, h, h'⟩ ↦ ⟨p.2, trivial, h' ▸ h⟩⟩

end ComparisonTheorems.CobordismCategory

import Canon.CobordismProgram.CobordismCategory.Proofs.Arrows.Collars
import Canon.CobordismProgram.CobordismCategory.Proofs.Arrows.Space
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Lengthen
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Translates
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.FreeIdentities

/-!
# Continuous strings of the cobordism category as long manifolds

A continuous family of strings of composable morphisms of the cobordism category over a compact
space lies in one euclidean space, and its cobordisms have collars of one width.  So the unions of
the strings, continued as products beyond the outer walls, are a family of long manifolds, and the
lifts are continuous on the whole family.

## Main results

* `ComparisonTheorems.CobordismCategory.isFamily_lengthen`
* `ComparisonTheorems.CobordismCategory.isMember_stringData`
-/

open Set Filter CobordismProgram.Submanifolds CobordismProgram.Topological CobordismProgram.Stages
open CobordismProgram.CutsResolution FurtherTheorems.TangentialFibration Manifold CategoryTheory
open ComparisonTheorems.StringFamilies
open TopCat hiding carrier
open scoped Topology ContDiff

noncomputable section

namespace ComparisonTheorems.StringFamilies

variable {p d N : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- The long manifold of a graph that is a product near the times is collared. -/
theorem IsProductNear.isCollared_lengthen {ε : ℝ}
    {x : (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × FrameSpace θ)} (h : IsProductNear ε x)
    (hm : Monotone x.1) : IsCollared ε (lengthen N x) := by
  set σ : ℝ → ℝ := fun t ↦ max (x.1 0) (min (x.1 (Fin.last p)) t) with hσ
  have key : ∀ i (e : EuclideanSpace ℝ (Fin (N + 1))) (c : ℝ), |e 0 - x.1 i| < ε →
      |e 0 + c - x.1 i| < ε → ∀ y, (finiteCoordinates (N + 1) (timeMap σ e), y) ∈ x.2 →
        (finiteCoordinates (N + 1) (timeMap σ (e + EuclideanSpace.single 0 c)), y) ∈ x.2 := by
    intro i e c h₁ h₂ y hy
    have hi := And.intro (hm (Fin.zero_le i)) (hm (Fin.le_last i))
    have hd : ∀ t, |t - x.1 i| < ε → |σ t - x.1 i| < ε := by grind
    have ht : GMTW.time (finiteCoordinates (N + 1) (timeMap σ e)) = σ (e 0) := by
      rw [time_finiteCoordinates, timeMap_apply_zero]
    have e₁ : timeMap σ (e + EuclideanSpace.single 0 c) =
        timeMap σ e + EuclideanSpace.single 0 (σ (e 0 + c) - σ (e 0)) := by
      ext j
      by_cases hj : j = 0 <;> simp [hj, timeMap]
    have h₄ := h i _ hy (σ (e 0 + c) - σ (e 0))
    rw [ht, add_sub_cancel] at h₄
    rw [e₁, map_add, finiteCoordinates_single_zero]
    exact h₄ (hd _ h₁) (hd _ h₂) ⟨le_max_left _ _, max_le (hm (Fin.zero_le _)) (min_le_left _ _)⟩
  intro i e c h₁ h₂
  replace h₁ : |e 0 - x.1 i| < ε := h₁
  replace h₂ : |e 0 + c - x.1 i| < ε := h₂
  refine graphMember_congr fun y ↦ ⟨fun hy ↦ ?_, key i e c h₁ h₂ y⟩
  have h₅ := key i (e + EuclideanSpace.single 0 c) (-c) (by simpa using h₂) (by simpa using h₁) y hy
  have e₀ : e + EuclideanSpace.single 0 c + EuclideanSpace.single 0 (-c) = e := by
    ext j
    by_cases hj : j = 0 <;> simp [hj]
  rwa [e₀] at h₅

variable {P : Type} [TopologicalSpace P]
  {x : P → (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × FrameSpace θ)}

/-- A family of long manifolds of graphs that is collared at the cuts is straight beyond the outer
ones. -/
theorem isMember_straightClass_lengthen (ht : Continuous fun s ↦ (x s).1)
    (hm : ∀ s, Monotone (x s).1) (ho : ∀ i j, IsOpen {s | (x s).1 i = (x s).1 j})
    (hx : ∀ s₀ (j : ℕ), ∃ C, ∀ᶠ s in 𝓝 s₀, ∀ z ∈ (x s).2, |z.1 j| < C)
    (hε : ∀ s₀, ∃ ε > 0, ∀ᶠ s in 𝓝 s₀, IsCollared ε (lengthen N (x s)))
    (hv : IsFamily (kind θ (N + 1)) d univ fun s ↦ (lengthen N (x s)).2) :
    (straightClass (kind θ (N + 1)) d p).IsMember fun s ↦ lengthen N (x s) := by
  refine ⟨⟨⟨ht, ho, fun s ↦ ⟨hm s, fun i ↦ ?_⟩, hv, isConfined_lengthen hx⟩,
    hε⟩, fun s ↦ isStraight_lengthen (hm s)⟩
  obtain ⟨ε, hε₀, h⟩ := hε s
  exact hasRegularLevel_of_invariantIn Metric.isOpen_ball (Metric.mem_ball_self hε₀)
    fun e c h₁ h₂ ↦ h.self_of_nhds i e c h₁ h₂

end ComparisonTheorems.StringFamilies

namespace ComparisonTheorems.CobordismCategory

variable {d N p : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}

/-- A morphism in `ℝ^(N+1)` lies there with its planes. -/
theorem liesIn_planeGraph (f : Arrow (Obj θ)) (hN : IsInStage N (Hom.graph f.hom)) :
    LiesIn (frames (ContinuousMap.id (infiniteGrassmannian d))) N
      (planeGraph θ (Hom.graph f.hom)) := by
  rintro ⟨v, y⟩ hz
  obtain ⟨b, hb, rfl⟩ := mem_planeGraph_iff.1 hz
  refine ⟨hN _ hb, ?_⟩
  show (θ b).1 ≤ _
  have ht := Hom.time_mem f.hom hb
  rcases ht.1.eq_or_lt with h₁ | h₁
  · exact f.left.plane_le (fun z hz ↦ hN z ((Hom.graph_source f.hom).ge.trans inter_subset_left hz))
      ((Hom.graph_source f.hom).le ⟨hb, h₁.symm⟩)
  rcases ht.2.eq_or_lt with h₂ | h₂
  · exact f.right.plane_le
      (fun z hz ↦ hN z ((Hom.graph_target f.hom).ge.trans inter_subset_left hz))
      ((Hom.graph_target f.hom).le ⟨hb, h₂⟩)
  obtain ⟨x, y, f⟩ := f
  change Hom x y at f
  cases f with
  | id => exact absurd (h₁.trans h₂) (lt_irrefl _)
  | cobordism f =>
    obtain ⟨e, he⟩ := hN _ hb
    have he₀ : e 0 = v 0 := by
      rw [← finiteCoordinates_succ_zero, he]
    rw [f.plane_eq hN (e := e) (b := b) (by rw [he]; exact hb) (he₀ ▸ ⟨h₁, h₂⟩)]
    exact LinearMap.map_le_range

/-- The long manifold of an identity is a product with the line of the times. -/
theorem arrowMember_add_single {f : Arrow (Obj θ)} (h : f.left.time = f.right.time)
    (e : EuclideanSpace ℝ (Fin (N + 1))) (c : ℝ) :
    arrowMember N f (e + EuclideanSpace.single 0 c) = arrowMember N f e := by
  have hc : ∀ t, clampTime f.left.time f.right.time t = f.left.time := fun t ↦ by
    rw [clampTime, ← h]
    exact max_eq_left (min_le_left _ _)
  refine congrArg (graphMember _ (N + 1) (planeGraph θ (Hom.graph f.hom))) ?_
  ext j
  by_cases hj : j = 0 <;> simp [hj, timeMap, hc]

attribute [local instance] arrowTopology

variable {P : Type} [TopologicalSpace P]

/-- **The long manifolds of a continuous family of strings** in `ℝ^(N+1)` form a family. -/
theorem isFamily_lengthen {φ : P → TopologicalCategory.Strings (arrowTopology θ) p}
    (hφ : Continuous φ) (hN : ∀ s, IsInStage N (stringData (φ s)).2) {ε : ℝ} (hε : 0 < ε)
    (hcol : ∀ s, IsCollared ε
      (lengthen N ((stringData (φ s)).1, planeGraph θ (stringData (φ s)).2))) :
    IsFamily (kind (ContinuousMap.id (infiniteGrassmannian d)) (N + 1)) d univ
      fun s ↦ (lengthen N ((stringData (φ s)).1, planeGraph θ (stringData (φ s)).2)).2 := by
  have hf : Continuous fun s ↦ (φ s).composite (Fin.zero_le (Fin.last p)) :=
    (TopologicalCategory.continuous_composite _ _).comp hφ
  let f : P → {f : Arrow (Obj θ) | IsInStage N (Hom.graph f.hom)} := fun s ↦
    ⟨(φ s).composite (Fin.zero_le (Fin.last p)), hN s⟩
  refine isFamily_of_translates (isOpen_near θ N) (isFamilyOn_arrowMember θ N) fun e s ↦ ?_
  have h0 : ∀ (e : EuclideanSpace ℝ (Fin (N + 1))) (c : ℝ),
      (e + EuclideanSpace.single 0 c : EuclideanSpace ℝ (Fin (N + 1))) 0 = e 0 + c := by simp
  set a : P → ℝ := fun s ↦ (f s).1.left.time
  set b : P → ℝ := fun s ↦ (f s).1.right.time
  have ha : Continuous a := continuous_time_left.comp hf
  have hb : Continuous b := continuous_time_right.comp hf
  have hab : ∀ s, a s ≤ b s := fun s ↦ Hom.time_le (f s).1.hom
  rcases (hab s).eq_or_lt with h | h
  · refine ⟨f, EuclideanSpace.single 0 (a s - e 0), hf.subtype_mk _, .inr ⟨h, ?_⟩, ?_⟩
    · show |_ - a s| < 1
      rw [h0, add_sub_cancel, sub_self, abs_zero]
      exact one_pos
    · filter_upwards [((isOpen_identities.preimage hf).preimage continuous_snd).mem_nhds h]
        with q hq
      exact (arrowMember_add_single hq _ _).symm
  set x : P → (Fin (p + 1) → ℝ) × Set ((ℕ →₀ ℝ) × _) := fun s ↦
    ((stringData (φ s)).1, planeGraph θ (stringData (φ s)).2)
  obtain ⟨c, hc, hev⟩ : ∃ c, e 0 + c ∈ Ioo (a s) (b s) ∧
      ∀ᶠ q in 𝓝 (e, s), (lengthen N (x q.2)).2 (q.1 + EuclideanSpace.single 0 c) =
        (lengthen N (x q.2)).2 q.1 := by
    by_cases hin : e 0 ∈ Ioo (a s) (b s)
    · refine ⟨0, by rwa [add_zero], .of_forall fun q ↦ ?_⟩
      rw [show EuclideanSpace.single 0 (0 : ℝ) = (0 : EuclideanSpace ℝ (Fin (N + 1))) by simp,
        add_zero]
    obtain ⟨k, u, hck, hk, hu, hku⟩ : ∃ k u, Continuous (fun s ↦ (x s).1 k) ∧
        max (a s) (min (b s) (e 0)) = (x s).1 k ∧ u ∈ Ioo (a s) (b s) ∧ |u - (x s).1 k| < ε := by
      rcases le_or_gt (e 0) (a s) with h' | h'
      · obtain ⟨u, h₁, h₂⟩ := exists_between (lt_min h (lt_add_of_pos_right _ hε))
        refine ⟨0, u, ha, max_eq_left ((min_le_right _ _).trans h'),
          ⟨h₁, h₂.trans_le (min_le_left _ _)⟩, ?_⟩
        show |u - a s| < ε
        grind
      · obtain ⟨u, h₁, h₂⟩ := exists_between (max_lt h (sub_lt_self _ hε))
        have h'' : b s ≤ e 0 := not_lt.1 fun h'' ↦ hin ⟨h', h''⟩
        refine ⟨Fin.last p, u, hb, (congrArg _ (min_eq_left h'')).trans (max_eq_right h.le),
          ⟨(le_max_left _ _).trans_lt h₁, h₂⟩, ?_⟩
        show |u - b s| < ε
        grind
    refine ⟨u - e 0, by rwa [add_sub_cancel], ?_⟩
    have hz : Continuous fun q : EuclideanSpace ℝ (Fin (N + 1)) × P ↦ q.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    have hcl : ∀ c : ℝ, Continuous fun q : EuclideanSpace ℝ (Fin (N + 1)) × P ↦
        |max (a q.2) (min (b q.2) (q.1 0 + c)) - (x q.2).1 k| := fun c ↦
      (((ha.comp continuous_snd).max ((hb.comp continuous_snd).min
        (hz.add continuous_const))).sub (hck.comp continuous_snd)).abs
    filter_upwards [(hcl 0).continuousAt.eventually_lt_const (by simpa [hk] using hε),
      (hcl (u - e 0)).continuousAt.eventually_lt_const (u := ε) (by
        simpa [hu.1.le, hu.2.le] using hku)] with q h₂ h₃
    rw [add_zero] at h₂
    exact lengthen_add_single (hcol q.2) h₂ h₃
  exact ⟨f, EuclideanSpace.single 0 c, hf.subtype_mk _, .inl (by rwa [h0]),
    hev.mono fun q hq ↦ hq.symm⟩

/-- **Continuous strings of the cobordism category** over a compact space are families of strings
that come from long manifolds, with their tangent planes. -/
theorem isMember_stringClass_planeGraph [CompactSpace P]
    {φ : P → TopologicalCategory.Strings (arrowTopology θ) p} (hφ : Continuous φ) :
    (stringClass (ContinuousMap.id (infiniteGrassmannian d)) p).IsMember fun s ↦
      ((stringData (φ s)).1, planeGraph θ (stringData (φ s)).2) := by
  have hf : ∀ {i j : Fin (p + 1)} (h : i ≤ j), Continuous fun s ↦ (φ s).composite h := fun h ↦
    (TopologicalCategory.continuous_composite _ _).comp hφ
  have ht : ∀ i, Continuous fun s ↦ (stringData (φ s)).1 i := fun i ↦
    continuous_time_left.comp (hf (le_refl i))
  have hm : ∀ s, Monotone (stringData (φ s)).1 := fun s i j h ↦
    Hom.time_le ((φ s).composite h).hom
  obtain ⟨N₀, hN₀⟩ := exists_forall_mem_range (hf (Fin.zero_le (Fin.last p)))
  obtain ⟨ε, hε, hcol⟩ : ∃ ε > 0, ∀ s, IsProductNear ε
      ((stringData (φ s)).1, planeGraph θ (stringData (φ s)).2) := by
    choose ε hε hcol using fun q : {q : Fin (p + 1) × Fin (p + 1) // q.1 ≤ q.2} ↦
      exists_forall_hasCollars (hf q.2)
    have : Nonempty {q : Fin (p + 1) × Fin (p + 1) // q.1 ≤ q.2} := ⟨(0, 0), le_rfl⟩
    obtain ⟨q₀, hq₀⟩ := Finite.exists_min ε
    exact ⟨ε q₀, hε q₀, fun s ↦ isProductNear_planeGraph (φ s) fun {i j} h ht ↦
      HasCollars.anti (hcol ⟨(i, j), leOfHom h⟩ s ht) (hq₀ _)⟩
  refine ⟨N₀, fun N hN ↦ ⟨fun s ↦
    lengthen N ((stringData (φ s)).1, planeGraph θ (stringData (φ s)).2), ?_⟩⟩
  have hN' : ∀ s, IsInStage N (stringData (φ s)).2 := fun s z hz ↦
    mem_range_finiteCoordinates_iff.2 fun i hi ↦
      mem_range_finiteCoordinates_iff.1 (hN₀ s z hz) i (by omega)
  have hc : ∀ s, IsCollared ε
      (lengthen N ((stringData (φ s)).1, planeGraph θ (stringData (φ s)).2)) := fun s ↦
    (hcol s).isCollared_lengthen (hm s)
  have hv := isFamily_lengthen hφ hN' hε hc
  refine ⟨isMember_straightClass_lengthen (continuous_pi ht) hm (fun i j ↦ ?_) (fun s₀ j ↦ ?_)
    (fun s₀ ↦ ⟨ε, hε, .of_forall hc⟩) hv, fun s ↦ cutGraph_lengthen hv
      (fun s ↦ liesIn_planeGraph ((φ s).composite (Fin.zero_le (Fin.last p))) (hN' s)) ?_ ?_⟩
  · rcases le_total i j with h | h
    · exact isOpen_identities.preimage (hf h)
    · have e : {s | (stringData (φ s)).1 i = (stringData (φ s)).1 j} =
          {s | (stringData (φ s)).1 j = (stringData (φ s)).1 i} := Set.ext fun s ↦ eq_comm
      exact e ▸ isOpen_identities.preimage (hf h)
  · obtain ⟨C, hC⟩ := exists_eventually_abs_lt_arrow
      ((φ s₀).composite (Fin.zero_le (Fin.last p))) j
    refine ⟨C, ((hf _).continuousAt.eventually hC).mono fun s hs ↦ ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hs z hz
  · rintro ⟨v, y⟩ hz ⟨_, y'⟩ hz' rfl
    obtain ⟨b, hb, rfl⟩ := mem_planeGraph_iff.1 hz
    obtain ⟨b', hb', rfl⟩ := mem_planeGraph_iff.1 hz'
    obtain rfl : b = b' := (Prod.ext_iff.1 (Hom.injOn_graph _ hb hb' rfl)).2
    rfl
  · rintro _ ⟨z, hz, rfl⟩
    exact Hom.time_mem ((φ s).composite (Fin.zero_le (Fin.last p))).hom hz

/-- **Continuous strings of the cobordism category** over a compact space are families of strings
that come from long manifolds, with continuous lifts. -/
theorem isMember_stringData [CompactSpace P]
    {φ : P → TopologicalCategory.Strings (arrowTopology θ) p} (hφ : Continuous φ) :
    (freeClass θ p).IsMember fun s ↦ stringData (φ s) :=
  ⟨isMember_stringClass_planeGraph hφ, fun _ ↦ Hom.injOn_graph _, fun _ _ hC ↦ isClosed_graph hC
    ((TopologicalCategory.continuous_composite _ (Fin.zero_le (Fin.last p))).comp hφ)⟩

end ComparisonTheorems.CobordismCategory

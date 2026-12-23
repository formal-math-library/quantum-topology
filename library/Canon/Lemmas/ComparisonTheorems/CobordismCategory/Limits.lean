import Canon.Lemmas.ComparisonTheorems.CobordismCategory.NearbyCobordisms
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.NearbyEmbeddings
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Prolongation
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Push

/-!
# Limits of cobordisms

If morphisms of `C_θ` tend to a cobordism, then their manifolds tend to its manifold with all
derivatives. Conversely this suffices, if the morphisms lie in a ball of `ℝ × ℝ^N`, have collars of
one width, and the structures tend to that of the cobordism.

## Main results

* `ComparisonTheorems.CobordismCategory.tendstoAt_prolongation`: the manifolds.
* `ComparisonTheorems.CobordismCategory.continuousAt_arrow`: the criterion.
-/

open CategoryTheory CobordismProgram.Topological Filter HigherBord Manifold Set Topology
open Published2.ManifoldSpace
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.CobordismCategory

section Limits

variable {P P' V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {l' : Filter P'}
  {M M' : P → Set V} {M₀ M₀' : Set V} {x : V}

/-- Limits of sets near a point depend only on the sets near this point. -/
theorem tendstoAt_congr (h : TendstoAt l M M₀ x)
    (hM : ∀ᶠ z : P × V in l ×ˢ 𝓝 x, z.2 ∈ M' z.1 ↔ z.2 ∈ M z.1)
    (hM₀ : ∀ᶠ y in 𝓝 x, y ∈ M₀ ↔ y ∈ M₀') : TendstoAt l M' M₀' x := by
  obtain ⟨Θ, hΘ, h⟩ := h
  refine ⟨Θ, hΘ, ?_⟩
  filter_upwards [h, hM, hΘ.tendsto_apply.eventually hM₀] with z h₁ h₂ h₃
  rw [h₂, h₁, h₃]

/-- Limits of sets along a change of parameters. -/
theorem tendstoAt_comp (h : TendstoAt l M M₀ x) {u : P' → P} (hu : Tendsto u l' l) :
    TendstoAt l' (fun s ↦ M (u s)) M₀ x := by
  obtain ⟨Θ, hΘ, h⟩ := h
  have hu' : Tendsto (fun z : P' × V ↦ (u z.1, z.2)) (l' ×ˢ 𝓝 x) (l ×ˢ 𝓝 x) :=
    (hu.comp tendsto_fst).prodMk tendsto_snd
  exact ⟨fun s ↦ Θ (u s), ⟨hΘ.contDiffAt, hu'.eventually hΘ.eventually_contDiffAt,
    fun k hk ↦ (hΘ.tendsto k hk).comp hu'⟩, hu'.eventually h⟩

/-- Sets that do not change when the points near `x` move by `v` have a limit near `x` when they
have one near `x + v`. -/
theorem tendstoAt_of_translate {v : V} (h : TendstoAt l M M₀ (x + v))
    (hM : ∀ᶠ z : P × V in l ×ˢ 𝓝 x, z.2 ∈ M z.1 ↔ z.2 + v ∈ M z.1)
    (hM₀ : ∀ᶠ y in 𝓝 x, y ∈ M₀ ↔ y + v ∈ M₀) : TendstoAt l M M₀ x := by
  obtain ⟨Θ, hΘ, h⟩ := h
  have hv (w : V) (y : V) : TendstoJets ⊤ l (fun _ y ↦ y + w) (fun y ↦ y + w) y :=
    .const (by fun_prop) y
  have hΘ' : TendstoJets ⊤ l (fun s y ↦ Θ s (y + v) + -v) id x :=
    (TendstoJets.comp (hv (-v) _) (TendstoJets.comp (g := fun y ↦ y + v) hΘ (hv v x))).congr
      (.of_forall fun _ ↦ rfl) (.of_forall fun y ↦ by simp)
  refine ⟨_, hΘ', ?_⟩
  have hx : Tendsto (fun z : P × V ↦ (z.1, z.2 + v)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (x + v)) :=
    (hv v x).tendsto_mk
  filter_upwards [hM, hx.eventually h, hΘ'.tendsto_apply.eventually hM₀] with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, neg_add_cancel_right]

end Limits

variable {d N : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, TopCat.infiniteGrassmannian d)}
  {P : Type*}

section Prolongation

variable {l : Filter P} {φ : P → Arrow (Obj θ)} {f : Arrow (Obj θ)}

/-- The times of the walls tend to those of the limit. -/
theorem tendsto_times (hφ : Tendsto φ l (@nhds _ (arrowTopology θ) f)) :
    Tendsto (fun s ↦ ((φ s).left.time, (φ s).right.time)) l (𝓝 (f.left.time, f.right.time)) := by
  let _ := arrowTopology θ
  exact ((continuous_time_left.prodMk continuous_time_right).tendsto _).comp hφ

/-- The points near one between the walls of the limit are between the walls in the end. -/
theorem eventually_mem_Icc {a b : ℝ}
    (ht : Tendsto (fun s ↦ ((φ s).left.time, (φ s).right.time)) l (𝓝 (a, b)))
    {e : EuclideanSpace ℝ (Fin (N + 1))} (he : e 0 ∈ Ioo a b) :
    ∀ᶠ z : P × EuclideanSpace ℝ (Fin (N + 1)) in l ×ˢ 𝓝 e,
      z.2 0 ∈ Icc (φ z.1).left.time (φ z.1).right.time := by
  have h₀ : Tendsto (fun z : P × EuclideanSpace ℝ (Fin (N + 1)) ↦ z.2 0) (l ×ˢ 𝓝 e) (𝓝 (e 0)) :=
    ((PiLp.continuous_apply 2 _ 0).tendsto e).comp tendsto_snd
  have ht' := ht.comp (tendsto_fst (f := l) (g := 𝓝 e))
  filter_upwards [(continuous_fst.tendsto _ |>.comp ht').eventually_lt h₀ he.1,
    h₀.eventually_lt (continuous_snd.tendsto _ |>.comp ht') he.2] with z h₁ h₂ using ⟨h₁.le, h₂.le⟩

/-- **The manifolds of morphisms that tend to a cobordism tend to its manifold**, with all
derivatives, between the walls. -/
theorem tendstoAt_prolongation (hd : d ≤ N + 1) (hφ : Tendsto φ l (@nhds _ (arrowTopology θ) f))
    (hN : ∀ᶠ s in l, ∀ z ∈ Hom.graph (φ s).hom,
      z.1 ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1)))
    (hf : ∀ z ∈ Hom.graph f.hom, z.1 ∈ LinearMap.range (TopCat.finiteCoordinates (N + 1)))
    (hs : IsSubmanifold d (prolongation N f))
    {e : EuclideanSpace ℝ (Fin (N + 1))} (he : e 0 ∈ Ioo f.left.time f.right.time) :
    TendstoAt l (fun s ↦ prolongation N (φ s)) (prolongation N f) e := by
  let _ := arrowTopology θ
  have ht := eventually_mem_Icc (tendsto_times hφ) he
  have he' : ∀ᶠ e' : EuclideanSpace ℝ (Fin (N + 1)) in 𝓝 e, e' ∈ prolongation N f ↔
      TopCat.finiteCoordinates (N + 1) e' ∈ Prod.fst '' Hom.graph f.hom := by
    filter_upwards [(isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).mem_nhds he] with e' h
    exact mem_prolongation_iff (Ioo_subset_Icc_self h)
  by_cases hm : e ∈ prolongation N f
  · obtain ⟨M, _, _, _, _, j, L, hj, hb⟩ := exists_emb hd (he.1.trans he.2) hf
    have hj' : (range fun m ↦ TopCat.finiteCoordinates (N + 1) (j.1 m)) =
        Prod.fst '' Hom.graph f.hom := by
      rw [← hj, ← range_comp]
      rfl
    obtain ⟨m₀, rfl⟩ : ∃ m₀, j.1 m₀ = e := (hj'.ge (he'.self_of_nhds.1 hm)).imp fun m hm ↦
      TopCat.finiteCoordinates_injective _ hm
    have hi : (boundaryModel d).IsInteriorPoint m₀ :=
      ((boundaryModel d).isInteriorPoint_iff_not_isBoundaryPoint m₀).2 fun h ↦
        ((hb m₀).1 h).elim he.1.ne' he.2.ne
    have h₁ : TendstoAt (𝓝 j) (fun j' ↦ range j'.1) (prolongation N f) (j.1 m₀) := by
      refine tendstoAt_congr (tendstoAt_range_emb j hi) (.of_forall fun _ ↦ Iff.rfl) ?_
      filter_upwards [he'] with e' h
      rw [h, ← hj']
      exact exists_congr fun m ↦ (TopCat.finiteCoordinates_injective _).eq_iff.symm
    have hl : l.map (fun s ↦ {e | TopCat.finiteCoordinates (N + 1) e ∈
        Prod.fst '' Hom.graph (φ s).hom}) ≤ (𝓝 j).map fun j' ↦ range j'.1 := by
      refine fun A hA ↦ mem_map.2 ?_
      filter_upwards [hφ.eventually (eventually_exists_emb hd (he.1.trans he.2) hj' hA), hN]
        with s hs hs'
      obtain ⟨j', hA', hj'⟩ := hs hs'
      refine (congrArg (· ∈ A) (Set.ext fun e' ↦ ?_)).mpr hA'
      rw [mem_ofPred_eq, ← hj']
      exact exists_congr fun m ↦ (TopCat.finiteCoordinates_injective _).eq_iff
    exact tendstoAt_congr (tendstoAt_comp (TendstoAt.of_map (M := id) hs hm hl h₁) tendsto_map)
      (ht.mono fun z hz ↦ mem_prolongation_iff hz) (.of_forall fun _ ↦ Iff.rfl)
  · have hC := (isClosed_graph (N := N + 1) (P := Arrow (Obj θ)) (φ := id) isClosed_univ
      continuous_id).isOpen_compl.mem_nhds (x := (e, f)) fun ⟨b, _, hb⟩ ↦
        hm (he'.self_of_nhds.2 ⟨_, hb, rfl⟩)
    have hφ' : Tendsto (fun z : P × EuclideanSpace ℝ (Fin (N + 1)) ↦ (z.2, φ z.1)) (l ×ˢ 𝓝 e)
        (𝓝 (e, f)) := by
      rw [nhds_prod_eq]
      exact tendsto_snd.prodMk (hφ.comp tendsto_fst)
    refine tendstoAt_of_eventually_notMem ?_ fun h ↦ ?_
    · filter_upwards [hφ'.eventually hC, ht] with z hz hz' h
      obtain ⟨p, hp, hp'⟩ := (mem_prolongation_iff hz').1 h
      exact hz ⟨p.2, trivial, hp' ▸ hp⟩
    · have hc : Continuous fun e' : EuclideanSpace ℝ (Fin (N + 1)) ↦ (e', f) := by fun_prop
      obtain ⟨e', h₁, h₂⟩ := mem_closure_iff_nhds.1 h _ (inter_mem (hc.continuousAt hC) he')
      obtain ⟨p, hp, hp'⟩ := h₁.2.1 h₂
      exact h₁.1 ⟨p.2, trivial, hp' ▸ hp⟩

end Prolongation

variable [TopologicalSpace P] {φ : P → Arrow (Obj θ)} {s₀ : P}

/-- **A criterion for continuous families of cobordisms**. The cobordisms lie in a ball of
`ℝ × ℝ^N` and have collars of one width, the manifolds tend to that of `φ s₀` with all derivatives
between the walls, and the structures form a closed set. -/
theorem continuousAt_arrow (hd : d ≤ N + 1) (hφ : (φ s₀).left.time < (φ s₀).right.time)
    (ht : ContinuousAt (fun s ↦ ((φ s).left.time, (φ s).right.time)) s₀) {R ε : ℝ} (hε : 0 < ε)
    (hR : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Hom.graph (φ s).hom,
      z.1 ∈ TopCat.finiteCoordinates (N + 1) '' Metric.closedBall 0 R)
    (hc : ∀ᶠ s in 𝓝 s₀, HasCollars (φ s).left.time (φ s).right.time ε
      (Prod.fst '' Hom.graph (φ s).hom))
    (hs : IsSubmanifold d (prolongation N (φ s₀)))
    (hp : ∀ e, e 0 ∈ Ioo (φ s₀).left.time (φ s₀).right.time →
      TendstoAt (𝓝 s₀) (fun s ↦ prolongation N (φ s)) (prolongation N (φ s₀)) e)
    (hB : ∀ C : Set B, IsClosed C → IsClosed {q : EuclideanSpace ℝ (Fin (N + 1)) × P |
      ∃ y ∈ C, (TopCat.finiteCoordinates (N + 1) q.1, y) ∈ Hom.graph (φ q.2).hom}) :
    @ContinuousAt _ _ _ (arrowTopology θ) φ s₀ := by
  have hp' (e : EuclideanSpace ℝ (Fin (N + 1))) :
      TendstoAt (𝓝 s₀) (fun s ↦ prolongation N (φ s)) (prolongation N (φ s₀)) e := by
    obtain ⟨c, hc', h⟩ := exists_translate θ hφ hε e
    have h₁ : Tendsto (fun z : P × EuclideanSpace ℝ (Fin (N + 1)) ↦
        (((φ z.1).left.time, (φ z.1).right.time), z.2)) (𝓝 s₀ ×ˢ 𝓝 e)
        (𝓝 (((φ s₀).left.time, (φ s₀).right.time), e)) := by
      rw [nhds_prod_eq]
      exact (ht.tendsto.comp tendsto_fst).prodMk tendsto_snd
    have h₂ : ∀ᶠ z : P × EuclideanSpace ℝ (Fin (N + 1)) in 𝓝 s₀ ×ˢ 𝓝 e,
        z.2 ∈ prolongation N (φ z.1) ↔
          z.2 + EuclideanSpace.single 0 c ∈ prolongation N (φ z.1) := by
      filter_upwards [h₁.eventually h, tendsto_fst.eventually hc] with z h₃ h₄ using h₃ _ rfl rfl h₄
    exact tendstoAt_of_translate (hp _ (by simpa using hc')) h₂ (eventually_of_eventually_prod h₂)
  have hS : ∀ᶠ s in 𝓝 s₀, ∀ (e : EuclideanSpace ℝ (Fin (N + 1))) (r : ℝ),
      (e 0 < (φ s).left.time + ε ∧ e 0 + r < (φ s).left.time + ε ∨
        (φ s).right.time - ε < e 0 ∧ (φ s).right.time - ε < e 0 + r) →
      (e + EuclideanSpace.single 0 r ∈ prolongation N (φ s) ↔ e ∈ prolongation N (φ s)) := by
    filter_upwards [hc] with s hc e r
    rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · rw [mem_prolongation_iff_left hc hε h, mem_prolongation_iff_left hc hε (by simpa using h'),
        forgetTime_add_single]
    · rw [mem_prolongation_iff_right hc hε h, mem_prolongation_iff_right hc hε (by simpa using h'),
        forgetTime_add_single]
  obtain ⟨K, Ψ, hK, hΨ, h⟩ :=
    exists_push_slab hs (isClosed_prolongation N _) hp' hφ ht hε hS (R + 1)
  have hR₀ := hR.self_of_nhds
  obtain ⟨M, _, _, _, _, j₀, L₀, hj₀, -⟩ := exists_emb hd hφ fun z hz ↦
    (hR₀ z hz).imp fun e he ↦ he.2
  have hj₀' : (range fun m ↦ TopCat.finiteCoordinates (N + 1) (j₀.1 m)) =
      Prod.fst '' Hom.graph (φ s₀).hom := by
    rw [← hj₀, ← range_comp]
    rfl
  have hjR (m : M) : ‖j₀.1 m‖ ≤ R := by
    obtain ⟨z, hz, hz'⟩ := hj₀'.le ⟨m, rfl⟩
    obtain ⟨e, he, he'⟩ := hR₀ z hz
    rw [← TopCat.finiteCoordinates_injective _ (he'.trans hz')]
    exact mem_closedBall_zero_iff.1 he
  have hj : ∀ᶠ s in 𝓝 s₀, ∃ q : CobordismParam θ N ε M,
      Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶ q.target) = φ s ∧
        ∀ m, q.embedding.1 m = Ψ s (j₀.1 m) := by
    filter_upwards [h, hR, hc, hΨ.eventually_isAmbient isOpen_univ hK (subset_univ K),
      eventually_surjective hΨ hK, eventually_norm_sub_lt hΨ hK one_pos,
      (continuous_fst.continuousAt.comp ht).eventually_lt (continuous_snd.continuousAt.comp ht) hφ]
      with s h hR hc hs hs' hn ht
    obtain ⟨j, hj⟩ := exists_emb_ambient hd j₀ hs
    have hjr : (range fun m ↦ TopCat.finiteCoordinates (N + 1) (Ψ s (j₀.1 m))) =
        Prod.fst '' Hom.graph (φ s).hom := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨m, rfl⟩
        refine mem_image_graph_iff.2 ((h _ ?_).2 (mem_image_graph_iff.1 (hj₀'.le ⟨m, rfl⟩)))
        exact (hjR m).trans (le_add_of_nonneg_right zero_le_one)
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw, hwz⟩ := hR z hz
        obtain ⟨e, rfl⟩ := hs' w
        have he : ‖e‖ ≤ R + 1 := by
          have h₁ := norm_le_norm_add_norm_sub (Ψ s e) e
          linarith [mem_closedBall_zero_iff.1 hw, hn e]
        obtain ⟨m, hm⟩ := hj₀'.ge (mem_image_graph_iff.2
          ((h e he).1 (mem_image_graph_iff.1 ⟨z, hz, hwz.symm⟩)))
        exact ⟨m, hwz ▸ congrArg (fun e ↦ TopCat.finiteCoordinates (N + 1) (Ψ s e))
          (TopCat.finiteCoordinates_injective _ hm)⟩
    obtain ⟨q, hq, hqj⟩ := exists_param hd ht hc j
      ((congrArg range (funext fun m ↦ congrArg _ (hj m))).trans hjr)
    exact ⟨q, hq, fun m ↦ hqj ▸ hj m⟩
  obtain ⟨q₀, hq₀, rfl⟩ := exists_param hd hφ hc.self_of_nhds j₀ hj₀'
  have : Nonempty (CobordismParam θ N ε M) := ⟨q₀⟩
  obtain ⟨q, hq⟩ := hj.choice
  have hg {g : Arrow (Obj θ)} {q' : CobordismParam θ N ε M}
      (h : Arrow.mk (Hom.cobordism q'.cobordism : q'.source ⟶ q'.target) = g) (m : M) :
      (TopCat.finiteCoordinates (N + 1) (q'.embedding.1 m), q'.lift m) ∈ Hom.graph g.hom := by
    subst h
    exact q'.range_eq.le ⟨m, rfl⟩
  have hqt : Tendsto q (𝓝 s₀) (𝓝 q₀) := by
    rw [nhds_induced, tendsto_comap_iff]
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (tendsto_continuousMap fun m O hO ↦ ?_))
    · have h₁ : (q₀.source.time, q₀.target.time) = ((φ s₀).left.time, (φ s₀).right.time) := by
        rw [← hq₀]
        rfl
      rw [h₁]
      exact ht.tendsto.congr' (hq.mono fun s hs ↦ by rw [← hs.1]; rfl)
    · exact tendsto_emb (fun m ↦ hΨ.tendstoJets _) (hq.mono fun s hs ↦ hs.2)
    · obtain ⟨O', hO', hOo, hm⟩ := mem_nhds_iff.1 hO
      have h₁ := (hB _ hOo.isClosed_compl).isOpen_compl.mem_nhds (x := (q₀.embedding.1 m, s₀))
        fun ⟨y, hy, h⟩ ↦ by
          obtain rfl : y = q₀.lift m := congrArg Prod.snd (Hom.injOn_graph _ h (hg hq₀ m) rfl)
          exact hy hm
      have h₂ : Tendsto (fun z : P × M ↦ (Ψ z.1 (q₀.embedding.1 z.2), z.1)) (𝓝 s₀ ×ˢ 𝓝 m)
          (𝓝 (q₀.embedding.1 m, s₀)) := by
        rw [nhds_prod_eq]
        exact ((hΨ.tendstoJets _).tendsto_apply.comp (tendsto_fst.prodMk
          ((q₀.embedding.1.contMDiff.continuous.tendsto m).comp tendsto_snd))).prodMk tendsto_fst
      refine mem_map.2 ?_
      filter_upwards [h₂.eventually h₁, tendsto_fst.eventually hq] with z h₃ h₄
      by_contra h₅
      exact h₃ ⟨_, fun h ↦ h₅ (hO' h), h₄.2 z.2 ▸ hg h₄.1 z.2⟩
  let _ := arrowTopology θ
  have h₁ := ((continuous_mk_cobordism hε).tendsto q₀).comp hqt
  rw [hq₀] at h₁
  exact h₁.congr' (hq.mono fun s hs ↦ hs.1)

end ComparisonTheorems.CobordismCategory

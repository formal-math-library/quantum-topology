import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Order.CompletePartialOrder

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Stars

attribute [local instance] contractibleSpace_unitInterval

lemma hcast {X : Type} [TopologicalSpace X] {x y x' y' : X} {p q : Path x y} (hx : x' = x)
    (hy : y' = y) (hpq : p.Homotopic q) : (p.cast hx hy).Homotopic (q.cast hx hy) := by
  subst hx hy; exact hpq

/-- the identity path of the unit interval -/
def idP : Path (0 : unitInterval) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

lemma idP_apply (t : unitInterval) : idP t = t := rfl

/-- the bottom edge of the square I × I -/
def bot : Path ((0 : unitInterval), (0 : unitInterval)) (0, 1) := (Path.refl 0).prod idP
/-- the other three edges of the square -/
def around : Path ((0 : unitInterval), (0 : unitInterval)) (0, 1) :=
  ((idP.prod (Path.refl 0)).trans ((Path.refl 1).prod idP)).trans (idP.prod (Path.refl 1)).symm

lemma bot_around : bot.Homotopic around := SimplyConnectedSpace.paths_homotopic _ _

section Star
variable {N : ℕ} (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))

/-- the points of the ambient space lying in no closed face that misses v. This set contains all
of the complement of |K|; only its intersection `StE K v ∩ K.space` is the open star of v. -/
def StE (v : EuclideanSpace ℝ (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ t ∈ K.faces, v ∉ t → x ∉ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))}

variable {K}

lemma face_of_StE {v x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ K.space) (hS : x ∈ StE K v) :
    ∃ t ∈ K.faces, v ∈ t ∧ x ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) := by
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
  by_cases hv : v ∈ t
  · exact ⟨t, ht, hv, hxt⟩
  · exact absurd hxt (hS t ht hv)

lemma seg_sub {v y : EuclideanSpace ℝ (Fin N)} {t : Finset (EuclideanSpace ℝ (Fin N))}
    (hv : v ∈ t) (hy : y ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))) :
    segment ℝ y v ⊆ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) :=
  (convex_convexHull ℝ _).segment_subset hy (subset_convexHull ℝ _ (Finset.mem_coe.2 hv))

lemma seg_space {v y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ K.space) (hS : y ∈ StE K v) :
    segment ℝ y v ⊆ K.space := by
  obtain ⟨t, ht, hv, hyt⟩ := face_of_StE hy hS
  exact (seg_sub hv hyt).trans (K.convexHull_subset_space ht)

lemma cone_StE {v y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ K.space) (hS : y ∈ StE K v) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : (1 - u) • y + u • v ∈ StE K v := by
  intro t' ht' hvt' hz
  obtain ⟨t, ht, hvt, hyt⟩ := face_of_StE hy hS
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simp only [sub_zero, one_smul, zero_smul, add_zero] at hz
    exact hS t' ht' hvt' hz
  have hzt : (1 - u) • y + u • v ∈ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) :=
    convex_convexHull ℝ _ hyt (subset_convexHull ℝ _ (Finset.mem_coe.2 hvt)) (by linarith) hu0
      (by ring)
  have hr := K.inter_subset_convexHull ht ht' ⟨hzt, hz⟩
  rw [← Finset.coe_inter] at hr
  obtain ⟨ν, -, hν1, hνz⟩ := Finset.mem_convexHull'.1 hr
  obtain ⟨l, hl0, hl1, hly⟩ := Finset.mem_convexHull'.1 hyt
  have key := (K.indep ht).eq_of_sum_eq_sum_subtype
    (w₁ := fun p => (1 - u) * l p + u * (if p = v then 1 else 0))
    (w₂ := fun p => if p ∈ t' then ν p else 0) ?_ ?_ v hvt
  · simp only [if_neg hvt', ite_true, mul_one] at key
    nlinarith [hl0 v hvt]
  · rw [Finset.sum_ite_mem, hν1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hl1, Finset.sum_ite_eq' t v (fun _ => (1 : ℝ)), if_pos hvt]
    ring
  · simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, hνz]
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hly, ite_smul,
      zero_smul, one_smul, Finset.sum_ite_eq', if_pos hvt]

variable {Y : Type} [TopologicalSpace Y] (h : K.space ≃ₜ Y)

/-- the cone on a path towards c -/
def cone (c : EuclideanSpace ℝ (Fin N)) (S : Set (EuclideanSpace ℝ (Fin N)))
    (hS : ∀ y ∈ S, segment ℝ y c ⊆ K.space) {a b : Y} (γ : Path a b)
    (hγ : ∀ t, (h.symm (γ t) : EuclideanSpace ℝ (Fin N)) ∈ S) :
    C(unitInterval × unitInterval, Y) where
  toFun p := h ⟨(1 - (p.1 : ℝ)) • (h.symm (γ p.2) : EuclideanSpace ℝ (Fin N)) + (p.1 : ℝ) • c,
    hS _ (hγ p.2) ⟨1 - p.1, p.1, by linarith [p.1.2.2], p.1.2.1, by ring, rfl⟩⟩
  continuous_toFun := h.continuous.comp (Continuous.subtype_mk (by
    have : Continuous fun p : unitInterval × unitInterval =>
        (h.symm (γ p.2) : EuclideanSpace ℝ (Fin N)) :=
      continuous_subtype_val.comp (h.symm.continuous.comp (γ.continuous.comp continuous_snd))
    fun_prop) _)

variable {h}
variable {c : EuclideanSpace ℝ (Fin N)} {S : Set (EuclideanSpace ℝ (Fin N))}
  {hS : ∀ y ∈ S, segment ℝ y c ⊆ K.space}

lemma cone_zero {a b : Y} (γ : Path a b) (hγ) (t : unitInterval) :
    cone h c S hS γ hγ (0, t) = γ t := by
  conv_rhs => rw [← h.apply_symm_apply (γ t)]
  show h _ = _
  congr 1; ext1; simp

lemma cone_one {a b : Y} (γ δ : Path a b) (hγ hδ) (t : unitInterval) :
    cone h c S hS γ hγ (1, t) = cone h c S hS δ hδ (1, t) := by
  show h _ = h _
  congr 1; ext1; simp

lemma cone_src {a b : Y} (γ δ : Path a b) (hγ hδ) (u : unitInterval) :
    cone h c S hS γ hγ (u, 0) = cone h c S hS δ hδ (u, 0) := by
  show h _ = h _
  congr 1; ext1; simp

lemma cone_tgt {a b : Y} (γ δ : Path a b) (hγ hδ) (u : unitInterval) :
    cone h c S hS γ hγ (u, 1) = cone h c S hS δ hδ (u, 1) := by
  show h _ = h _
  congr 1; ext1; simp

/-- paths in a region all of whose points see c through |K| are homotopic -/
lemma star_htpy (hS : ∀ y ∈ S, segment ℝ y c ⊆ K.space) {a b : Y} (γ δ : Path a b)
    (hγ : ∀ t, (h.symm (γ t) : EuclideanSpace ℝ (Fin N)) ∈ S)
    (hδ : ∀ t, (h.symm (δ t) : EuclideanSpace ℝ (Fin N)) ∈ S) : γ.Homotopic δ := by
  have e0 : ∀ (γ : Path a b) hγ, a = cone h c S hS γ hγ (0, 0) := fun γ hγ => by
    rw [cone_zero, γ.source]
  have e1 : ∀ (γ : Path a b) hγ, b = cone h c S hS γ hγ (0, 1) := fun γ hγ => by
    rw [cone_zero, γ.target]
  have hb : ∀ (γ : Path a b) hγ,
      γ = (bot.map (cone h c S hS γ hγ).continuous).cast (e0 γ hγ) (e1 γ hγ) := fun γ hγ => by
    ext t
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply]
    exact (cone_zero γ hγ t).symm
  have hr : ∀ (γ : Path a b) hγ, γ.Homotopic
      ((around.map (cone h c S hS γ hγ).continuous).cast (e0 γ hγ) (e1 γ hγ)) := fun γ hγ => by
    conv_lhs => rw [hb γ hγ]
    exact hcast _ _ (bot_around.map _)
  have heq : (around.map (cone h c S hS γ hγ).continuous).cast (e0 γ hγ) (e1 γ hγ) =
      (around.map (cone h c S hS δ hδ).continuous).cast (e0 δ hδ) (e1 δ hδ) := by
    ext t
    simp only [around, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply,
      Path.symm_apply, Path.prod_coe, Path.refl_apply, idP_apply]
    split_ifs
    · exact cone_src _ _ _ _ _
    · exact cone_one _ _ _ _ _
    · exact cone_tgt _ _ _ _ _
  have h1 := hr γ hγ
  rw [heq] at h1
  exact h1.trans (hr δ hδ).symm

variable (h) in
/-- the straight path from p to q -/
def segP (p q : Y) (hpq : segment ℝ (h.symm p : EuclideanSpace ℝ (Fin N)) (h.symm q) ⊆ K.space) :
    Path p q where
  toFun t := h ⟨(1 - (t : ℝ)) • (h.symm p : EuclideanSpace ℝ (Fin N)) + (t : ℝ) • h.symm q,
    hpq ⟨1 - t, t, by linarith [t.2.2], t.2.1, by ring, rfl⟩⟩
  continuous_toFun := h.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by
    conv_rhs => rw [← h.apply_symm_apply p]
    congr 1; ext1; simp
  target' := by
    conv_rhs => rw [← h.apply_symm_apply q]
    congr 1; ext1; simp

lemma segP_symm (p q : Y) (hpq) (t : unitInterval) :
    (h.symm (segP h p q hpq t) : EuclideanSpace ℝ (Fin N)) =
      (1 - (t : ℝ)) • (h.symm p : EuclideanSpace ℝ (Fin N)) + (t : ℝ) • h.symm q := by
  show (h.symm (h _) : EuclideanSpace ℝ (Fin N)) = _
  rw [h.symm_apply_apply]

lemma segP_mem {C : Set (EuclideanSpace ℝ (Fin N))} (hC : Convex ℝ C) (p q : Y) (hpq)
    (hp : (h.symm p : EuclideanSpace ℝ (Fin N)) ∈ C)
    (hq : (h.symm q : EuclideanSpace ℝ (Fin N)) ∈ C)
    (t : unitInterval) : (h.symm (segP h p q hpq t) : EuclideanSpace ℝ (Fin N)) ∈ C := by
  rw [segP_symm]
  exact hC hp hq (by linarith [t.2.2]) t.2.1 (by ring)

end Star

section Cover
variable {N : ℕ} {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}

lemma isOpen_StE (hfin : K.faces.Finite) (v : EuclideanSpace ℝ (Fin N)) : IsOpen (StE K v) := by
  have : StE K v = ⋂ t ∈ {t | t ∈ K.faces ∧ v ∉ t},
      (convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))))ᶜ := by
    ext x; simp [StE]
  rw [this]
  exact (hfin.subset fun t ht => ht.1).isOpen_biInter fun t _ =>
    ((t.finite_toSet.isCompact_convexHull ℝ).isClosed).isOpen_compl

lemma cover (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ K.space) :
    ∃ v ∈ K.vertices, x ∈ StE K v := by
  classical
  have hP : ∃ k, ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∧
      s.card = k := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    exact ⟨_, s, hs, hxs, rfl⟩
  obtain ⟨s, hs, hxs, hcard⟩ := Nat.find_spec hP
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  refine ⟨v, K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v),
    fun t ht hvt hxt => ?_⟩
  have hr := K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
  rw [← Finset.coe_inter] at hr
  have hne : (s ∩ t).Nonempty :=
    Finset.coe_nonempty.1 ((convexHull_nonempty_iff (𝕜 := ℝ)).1 ⟨x, hr⟩)
  have hlt : (s ∩ t).card < s.card :=
    Finset.card_lt_card ⟨Finset.inter_subset_left, fun h => hvt (Finset.mem_inter.1 (h hv)).2⟩
  have := Nat.find_min' hP ⟨s ∩ t, K.down_closed hs Finset.inter_subset_left hne, hr, rfl⟩
  omega

end Cover

section Main
variable {N : ℕ} {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
  {Y : Type} [TopologicalSpace Y] (h : K.space ≃ₜ Y)

lemma vert_space {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ K.vertices) : v ∈ K.space :=
  K.vertices_subset_space hv

lemma symm_pt {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ K.vertices) :
    (h.symm (h ⟨v, vert_space hv⟩) : EuclideanSpace ℝ (Fin N)) = v := by
  rw [h.symm_apply_apply]

/-- the straight path from the centre of the star to one of its points stays in the star -/
lemma segC_mem {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ K.vertices) (x : Y)
    (hx : (h.symm x : EuclideanSpace ℝ (Fin N)) ∈ StE K v) (hpq) (t : unitInterval) :
    (h.symm (segP h (h ⟨v, vert_space hv⟩) x hpq t) : EuclideanSpace ℝ (Fin N)) ∈ StE K v := by
  rw [segP_symm, symm_pt h hv]
  have := cone_StE (h.symm x).2 hx (u := 1 - t) (by linarith [t.2.2]) (by linarith [t.2.1])
  convert this using 1
  rw [sub_sub_cancel, add_comm]

lemma segC_sub {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ K.vertices) (x : Y)
    (hx : (h.symm x : EuclideanSpace ℝ (Fin N)) ∈ StE K v) :
    segment ℝ (h.symm (h ⟨v, vert_space hv⟩) : EuclideanSpace ℝ (Fin N)) (h.symm x) ⊆
      K.space := by
  rw [symm_pt h hv, segment_symm]
  exact seg_space (h.symm x).2 hx

lemma in_star {v : EuclideanSpace ℝ (Fin N)} {a b : Y} (γ δ : Path a b)
    (hγ : ∀ t, (h.symm (γ t) : EuclideanSpace ℝ (Fin N)) ∈ StE K v)
    (hδ : ∀ t, (h.symm (δ t) : EuclideanSpace ℝ (Fin N)) ∈ StE K v) : γ.Homotopic δ :=
  star_htpy (c := v) (S := StE K v ∩ K.space) (fun _ hy => seg_space hy.2 hy.1) γ δ
    (fun t => ⟨hγ t, (h.symm (γ t)).2⟩) (fun t => ⟨hδ t, (h.symm (δ t)).2⟩)

include h in
theorem stars_of (hfin : K.faces.Finite) : ∃ (V : Type) (_ : Finite V) (pt : V → Y)
    (St : V → Set Y), (∀ v, IsOpen (St v)) ∧ (⋃ v, St v) = univ ∧
  (∀ i, ∀ y ∈ St i, ∃ γ : Path (pt i) y, range γ ⊆ St i) ∧
  (∀ v (a b : Y) (γ δ : Path a b), range γ ⊆ St v → range δ ⊆ St v → γ.Homotopic δ) ∧
  ∀ i j, (St i ∩ St j).Nonempty → ∃ ε : Path (pt i) (pt j), ∀ y ∈ St i ∩ St j,
    ∀ (α : Path (pt i) y) (β : Path (pt j) y), range α ⊆ St i → range β ⊆ St j →
      α.Homotopic (ε.trans β) := by
  have hV : Finite K.vertices := by
    rw [vertices_eq]
    exact (hfin.biUnion fun k _ => k.finite_toSet).to_subtype
  refine ⟨K.vertices, hV, fun v => h ⟨v, vert_space v.2⟩,
    fun v => {y | (h.symm y : EuclideanSpace ℝ (Fin N)) ∈ StE K v}, fun v => ?_, ?_,
    fun v x hx => ⟨segP h _ x (segC_sub h v.2 x hx), ?_⟩, fun v a b γ δ hγ hδ => ?_, ?_⟩
  · exact ((isOpen_StE hfin v).preimage continuous_subtype_val).preimage h.symm.continuous
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨v, hv, hy⟩ := cover _ (h.symm y).2
    exact mem_iUnion.2 ⟨⟨v, hv⟩, hy⟩
  · rintro _ ⟨t, rfl⟩
    exact segC_mem h v.2 x hx _ t
  · exact in_star h γ δ (fun t => hγ ⟨t, rfl⟩) (fun t => hδ ⟨t, rfl⟩)
  · rintro ⟨v, hv⟩ ⟨w, hw⟩ ⟨x₀, hxv, hxw⟩
    have key : ∀ x : Y, (h.symm x : EuclideanSpace ℝ (Fin N)) ∈ StE K v →
        (h.symm x : EuclideanSpace ℝ (Fin N)) ∈ StE K w → ∃ t ∈ K.faces, v ∈ t ∧ w ∈ t ∧
          (h.symm x : EuclideanSpace ℝ (Fin N)) ∈ convexHull ℝ (t : Set _) := by
      intro x hxv hxw
      obtain ⟨t, ht, hvt, hxt⟩ := face_of_StE (h.symm x).2 hxv
      by_cases hwt : w ∈ t
      · exact ⟨t, ht, hvt, hwt, hxt⟩
      · exact absurd hxt (hxw t ht hwt)
    obtain ⟨t₀, ht₀, hvt₀, hwt₀, -⟩ := key x₀ hxv hxw
    have hε : segment ℝ (h.symm (h ⟨v, vert_space hv⟩) : EuclideanSpace ℝ (Fin N))
        (h.symm (h ⟨w, vert_space hw⟩)) ⊆ K.space := by
      rw [symm_pt h hv, symm_pt h hw]
      exact (seg_sub hwt₀ (subset_convexHull ℝ _ (Finset.mem_coe.2 hvt₀))).trans
        (K.convexHull_subset_space ht₀)
    refine ⟨segP h _ _ hε, fun x ⟨hxv, hxw⟩ α β hα hβ => ?_⟩
    obtain ⟨t, ht, hvt, hwt, hxt⟩ := key x hxv hxw
    have hC := convex_convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N)))
    have hvC : (h.symm (h ⟨v, vert_space hv⟩) : EuclideanSpace ℝ (Fin N)) ∈
        convexHull ℝ (t : Set _) := by
      rw [symm_pt h hv]; exact subset_convexHull ℝ _ (Finset.mem_coe.2 hvt)
    have hwC : (h.symm (h ⟨w, vert_space hw⟩) : EuclideanSpace ℝ (Fin N)) ∈
        convexHull ℝ (t : Set _) := by
      rw [symm_pt h hw]; exact subset_convexHull ℝ _ (Finset.mem_coe.2 hwt)
    have h1 : α.Homotopic (segP h _ x (segC_sub h hv x hxv)) :=
      in_star h α _ (fun s => hα ⟨s, rfl⟩) (segC_mem h hv x hxv _)
    have h2 : β.Homotopic (segP h _ x (segC_sub h hw x hxw)) :=
      in_star h β _ (fun s => hβ ⟨s, rfl⟩) (segC_mem h hw x hxw _)
    have h3 : (segP h _ x (segC_sub h hv x hxv)).Homotopic
        ((segP h _ _ hε).trans (segP h _ x (segC_sub h hw x hxw))) := by
      refine star_htpy (c := v) (S := convexHull ℝ (t : Set _))
        (fun y hy => (seg_sub hvt hy).trans (K.convexHull_subset_space ht)) _ _
        (segP_mem hC _ _ _ hvC hxt) fun s => ?_
      have hm : ((segP h _ _ hε).trans (segP h _ x (segC_sub h hw x hxw))) s ∈
          range ((segP h _ _ hε).trans (segP h _ x (segC_sub h hw x hxw))) := mem_range_self s
      rw [Path.trans_range] at hm
      rcases hm with ⟨s', hs'⟩ | ⟨s', hs'⟩
      · rw [← hs']; exact segP_mem hC _ _ _ hvC hwC s'
      · rw [← hs']; exact segP_mem hC _ _ _ hwC hxt s'
    exact h1.trans (h3.trans (Path.Homotopic.hcomp (Path.Homotopic.refl _) h2.symm))

end Main
end Stars

/-- the open stars of the vertices of the triangulation -/
theorem stars : Stars := fun Y =>
  Stars.stars_of Y.pl.homeo Y.pl.isCombinatorialManifoldWithBoundary.1

namespace Stars
/-- every point lies in an open set in which paths with common end points are homotopic -/
theorem locSimple (h : Stars) : LocSimple := fun Y y => by
  obtain ⟨V, _, pt, St, hO, hU, -, h4, -⟩ := h Y
  obtain ⟨v, hv⟩ := mem_iUnion.1 (hU ▸ mem_univ y : y ∈ ⋃ v, St v)
  exact ⟨St v, hO v, hv, h4 v⟩

end Stars

end DijkgraafWitten

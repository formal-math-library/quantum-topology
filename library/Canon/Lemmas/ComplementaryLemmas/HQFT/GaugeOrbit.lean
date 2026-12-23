import Canon.AlgebraicTopology.HQFT.PiSystem
import Canon.Lemmas.ComplementaryLemmas.CWExtension
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The systems of homotopic maps form one orbit of the gauge group

A map `f` from a CW complex to a space that sends all vertices to the point `x` gives a system of
elements of the fundamental group, the classes of the images of the edges. The systems of two maps
that are homotopic relative to the base vertices differ by a gauge transformation, given by the
tracks of the vertices (`isHomotopic_of_isAssociatedMap`). Conversely every gauge transformation of
the system of `f` comes from such a homotopy, which can be chosen constant on every subcomplex on
whose vertices the gauge transformation is trivial (`exists_homotopicRel_of_smul`). If every
component of the complex contains a base vertex, the gauge group acts freely
(`eq_one_of_smul_eq_self`).
-/

noncomputable section

open Set Metric unitInterval
open Topology Topology.CWComplex

namespace ComplementaryLemmas.GaugeOrbit

section Loops

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The class of a path whose two ends are the point `x`. In this group the product of two classes
is the class of the first path followed by the second. -/
def loopClass {a b : X} (p : Path a b) (ha : a = x) (hb : b = x) : (FundamentalGroup X x)ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (p.cast ha.symm hb.symm)))

theorem loopClass_trans {a b c : X} (p : Path a b) (q : Path b c) (ha : a = x) (hb : b = x)
    (hc : c = x) : loopClass (p.trans q) ha hc = loopClass p ha hb * loopClass q hb hc := by
  subst ha hb hc
  rfl

theorem loopClass_congr {a b : X} {p q : Path a b} (h : p.Homotopic q) (ha : a = x) (hb : b = x) :
    loopClass p ha hb = loopClass q ha hb := by
  subst ha hb
  exact congrArg (fun r => MulOpposite.op (FundamentalGroup.fromPath r))
    (Path.Homotopic.Quotient.eq.2 h)

theorem loopClass_eq_of_forall_eq {a b a' b' : X} {p : Path a b} {q : Path a' b'}
    (h : ∀ t, p t = q t) (ha : a = x) (hb : b = x) (ha' : a' = x) (hb' : b' = x) :
    loopClass p ha hb = loopClass q ha' hb' :=
  congrArg (fun r => MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r)))
    (Path.ext (funext h))

/-- Every element of the group is the class of a loop. -/
theorem exists_loopClass_eq (c : (FundamentalGroup X x)ᵐᵒᵖ) :
    ∃ p : Path x x, loopClass p rfl rfl = c := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective c.unop
  exact ⟨p, congrArg MulOpposite.op hp⟩

end Loops

section Systems

variable {T : Type*} [TopologicalSpace T] [CWComplex (univ : Set T)] {X : Type*}
  [TopologicalSpace X] {x : X} {f f' : C(T, X)}

/-- The classes of an edge under two homotopic maps differ by the tracks of its ends. -/
theorem loopClass_map_eq (F : f.Homotopy f') (hv : ∀ v : vertices (univ : Set T), f v = x)
    (hv' : ∀ v : vertices (univ : Set T), f' v = x) (ε : OrientedEdge (univ : Set T)) :
    loopClass (ε.path.map f'.continuous) (hv' ε.src) (hv' ε.tgt) =
      (loopClass (F.evalAt ε.src) (hv _) (hv' _))⁻¹ *
        loopClass (ε.path.map f.continuous) (hv ε.src) (hv ε.tgt) *
        loopClass (F.evalAt ε.tgt) (hv _) (hv' _) := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← loopClass_trans, ← loopClass_trans]
  exact (loopClass_congr (Path.Homotopic.map_trans_evalAt F ε.path) _ _).symm

/-- The systems of two maps that are homotopic relative to the base vertices are in one orbit of the
gauge group. -/
theorem isHomotopic_of_isAssociatedMap {S : Set T} (h : f.HomotopicRel f' S)
    {B : BaseVertices (univ : Set T)} (hB : ∀ v ∈ B, (v : T) ∈ S)
    {g g' : PiSystem (univ : Set T) (FundamentalGroup X x)ᵐᵒᵖ} (hg : g.IsAssociatedMap f)
    (hg' : g'.IsAssociatedMap f') : g.IsHomotopic B g' := by
  obtain ⟨F⟩ := h
  obtain ⟨hv, hg⟩ := hg
  obtain ⟨hv', hg'⟩ := hg'
  refine ⟨⟨fun v => (loopClass (F.evalAt v) (hv v) (hv' v))⁻¹, fun v hvB => ?_⟩, funext fun ε => ?_⟩
  · exact Subgroup.mem_bot.2 (inv_eq_one.2 (loopClass_eq_of_forall_eq (q := Path.refl x)
      (fun t => (F.eq_fst t (hB v hvB)).trans (hv v)) _ _ rfl rfl))
  · change (loopClass (F.evalAt ε.src) (hv _) (hv' _))⁻¹ * g ε *
      (loopClass (F.evalAt ε.tgt) (hv _) (hv' _))⁻¹⁻¹ = g' ε
    rw [hg ε, hg' ε, inv_inv]
    exact (loopClass_map_eq F.toHomotopy hv hv' ε).symm

end Systems

section Gauge

variable {T : Type*} [TopologicalSpace T] [T2Space T] {C : Set T} [CWComplex C] {G : Type*}
  [Group G]

omit [CWComplex C] in
/-- A path that runs monotonically through a parametrised arc starts at the start of the arc. -/
theorem source_eq_of_monotoneOn {x y : T} (δ : Path x y) {Φ : ℝ → T}
    (hΦ : ContinuousOn Φ (Icc (-1) 1)) {c : I → ℝ} (hc : MonotoneOn c (Ioo 0 1))
    (him : c '' Ioo 0 1 = Ioo (-1) 1) (h : ∀ s ∈ Ioo (0 : I) 1, δ s = Φ (c s)) : Φ (-1) = x := by
  have h01 : (0 : I) < 1 := zero_lt_one
  have hne : (Ioo (0 : I) 1).Nonempty := nonempty_Ioo.2 h01
  have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, h01⟩
  have hI := Ioo_mem_nhdsGT h01
  have ht := hc.tendsto_nhdsWithin_Ioo_right hne (him ▸ bddBelow_Ioo)
  rw [him, csInf_Ioo (by norm_num)] at ht
  refine tendsto_nhds_unique (f := δ) (l := 𝓝[>] (0 : I)) ?_ ?_
  · refine ((hΦ (-1) (by norm_num)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht, ?_⟩)).congr' ?_
    · filter_upwards [hI] with s hs
      exact Ioo_subset_Icc_self (him ▸ mem_image_of_mem c hs)
    · filter_upwards [hI] with s hs
      exact (h s hs).symm
  · have := (δ.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [δ.source] at this

/-- A path that traverses an edge monotonically runs from the source of the edge to its target. -/
theorem endpoints_of_traversesEdge {x y : T} {δ : Path x y} {e : cell C 1} {up : Bool}
    (h : TraversesEdge δ e up) :
    (OrientedEdge.src (e, up) : T) = x ∧ (OrientedEdge.tgt (e, up) : T) = y := by
  let Φ (u : ℝ) : T := map 1 e fun _ => u
  let c (s : I) : ℝ := (map 1 e).symm (δ s) 0
  have hball (u : ℝ) : (fun _ : Fin 1 => u) ∈ ball (0 : Fin 1 → ℝ) 1 ↔ u ∈ Ioo (-1) 1 := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact (forall_const _).trans abs_lt
  have hΦ : ContinuousOn Φ (Icc (-1) 1) := (RelCWComplex.continuousOn 1 e).comp (by fun_prop)
    fun u hu => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2
      fun _ => abs_le.2 hu)
  have hsymm {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : (map 1 e).symm (Φ u) 0 = u :=
    congrFun ((map 1 e).left_inv (by rw [source_eq]; exact (hball u).2 hu)) 0
  have hδ : ∀ s ∈ Ioo (0 : I) 1, c s ∈ Ioo (-1) 1 ∧ δ s = Φ (c s) := by
    intro s hs
    obtain ⟨v, hv, hvs⟩ : δ s ∈ openCell 1 e := h.1 ▸ mem_image_of_mem δ hs
    obtain ⟨u, rfl⟩ : ∃ u, v = fun _ => u := ⟨v 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
    have hu : c s = u := by
      change (map 1 e).symm (δ s) 0 = u
      rw [← hvs]
      exact hsymm ((hball u).1 hv)
    exact ⟨hu ▸ (hball u).1 hv, hu ▸ hvs.symm⟩
  have him : c '' Ioo 0 1 = Ioo (-1) 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun s hs => (hδ s hs).1) fun u hu => ?_
    obtain ⟨s, hs, hsu⟩ : Φ u ∈ δ '' Ioo 0 1 := h.1 ▸ mem_image_of_mem _ ((hball u).2 hu)
    refine ⟨s, hs, ?_⟩
    change (map 1 e).symm (δ s) 0 = u
    rw [hsu, hsymm hu]
  have hΦ' : ContinuousOn (fun u => Φ (-u)) (Icc (-1) 1) :=
    hΦ.comp (by fun_prop) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hσ {s : I} (hs : s ∈ Ioo (0 : I) 1) : σ s ∈ Ioo (0 : I) 1 :=
    ⟨symm_one ▸ symm_lt_symm.2 hs.2, symm_zero ▸ symm_lt_symm.2 hs.1⟩
  have himσ : (fun s => c (σ s)) '' Ioo 0 1 = Ioo (-1) 1 := by
    rw [← him]
    exact Subset.antisymm (image_subset_iff.2 fun s hs => mem_image_of_mem c (hσ hs))
      (image_subset_iff.2 fun s hs => ⟨σ s, hσ hs, congrArg c (symm_symm s)⟩)
  have hneg {d : I → ℝ} (hd : d '' Ioo 0 1 = Ioo (-1) 1) :
      (fun s => -d s) '' Ioo 0 1 = Ioo (-1) 1 := by
    rw [← image_image (fun u => -u) d, hd]
    simp
  have hrev {s : I} (hs : s ∈ Ioo (0 : I) 1) : δ.symm s = Φ (c (σ s)) := (hδ _ (hσ hs)).2
  cases up
  · have hc : AntitoneOn c (Ioo 0 1) := (h.2 : StrictAntiOn c (Ioo 0 1)).antitoneOn
    refine ⟨?_, source_eq_of_monotoneOn δ.symm hΦ (c := fun s => c (σ s))
      (fun s hs t ht hst => hc (hσ ht) (hσ hs) (symm_le_symm.2 hst)) himσ fun s hs => hrev hs⟩
    have := source_eq_of_monotoneOn δ hΦ' (c := fun s => -c s) hc.neg (hneg him)
      fun s hs => by rw [neg_neg]; exact (hδ s hs).2
    rwa [neg_neg] at this
  · have hc : MonotoneOn c (Ioo 0 1) := (h.2 : StrictMonoOn c (Ioo 0 1)).monotoneOn
    refine ⟨source_eq_of_monotoneOn δ hΦ hc him fun s hs => (hδ s hs).2, ?_⟩
    have := source_eq_of_monotoneOn δ.symm hΦ' (c := fun s => -c (σ s))
      (fun s hs t ht hst => neg_le_neg (hc (hσ ht) (hσ hs) (symm_le_symm.2 hst))) (hneg himσ)
      fun s hs => by rw [neg_neg]; exact hrev hs
    rwa [neg_neg] at this

/-- A gauge transformation multiplies the product of a system along an edgepath by its values at the
two ends. -/
theorem prod_map_smul {B : BaseVertices C} (γ : gaugeGroup C G B) (g : OrientedEdge C → G) {a b : T}
    (P : Edgepath C a b) (ha : a ∈ vertices C) (hb : b ∈ vertices C) :
    (P.steps.map (γ • g)).prod =
      (γ : vertices C → G) ⟨a, ha⟩ * (P.steps.map g).prod * ((γ : vertices C → G) ⟨b, hb⟩)⁻¹ := by
  induction P with
  | nil a _ => simp [Edgepath.steps]
  | @cons a c b δ e up h P ih =>
    obtain ⟨h1, h2⟩ := endpoints_of_traversesEdge h
    have hc : c ∈ vertices C := h2 ▸ (OrientedEdge.tgt (e, up)).2
    have h1' : OrientedEdge.src (e, up) = ⟨a, ha⟩ := Subtype.ext h1
    have h2' : OrientedEdge.tgt (e, up) = ⟨c, hc⟩ := Subtype.ext h2
    have hs : (γ • g) (e, up) =
        (γ : vertices C → G) ⟨a, ha⟩ * g (e, up) * ((γ : vertices C → G) ⟨c, hc⟩)⁻¹ :=
      h1' ▸ h2' ▸ rfl
    simp only [Edgepath.steps, List.map_cons, List.prod_cons, ih hc hb, hs]
    group

/-- The transform of a system under a gauge transformation. -/
def transform {B : BaseVertices C} (γ : gaugeGroup C G B) (g : PiSystem C G) : PiSystem C G where
  toFun := γ • ⇑g
  map_rev := by
    rintro ⟨e, b⟩
    change (γ : vertices C → G) (OrientedEdge.src (e, !b)) * g (e, !b) *
        ((γ : vertices C → G) (OrientedEdge.src (e, !!b)))⁻¹ =
      ((γ : vertices C → G) (OrientedEdge.src (e, b)) * g (e, b) *
        ((γ : vertices C → G) (OrientedEdge.src (e, !b)))⁻¹)⁻¹
    rw [Bool.not_not, show g (e, !b) = (g (e, b))⁻¹ from g.map_rev (e, b)]
    group
  prod_boundary Δ w hw := by
    have h1 := g.prod_boundary Δ w hw
    obtain ⟨-, p, P, -, -, -, -, -, rfl⟩ := hw
    have hp : p ∈ vertices C := by
      cases P with
      | nil _ h => exact h
      | cons δ e up h P => exact (endpoints_of_traversesEdge h).1 ▸ (OrientedEdge.src (e, up)).2
    change (P.steps.map g).prod = 1 at h1
    rw [prod_map_smul γ g P hp hp, h1, mul_one, mul_inv_cancel]

/-- A vertex does not lie in an open cell of positive dimension. -/
theorem mem_sphere_of_map_eq_vertex {T : Type*} [TopologicalSpace T] [CWComplex (univ : Set T)]
    {n : ℕ} (hn : n ≠ 0) {i : cell (univ : Set T) n} {w : Fin n → ℝ}
    (hw : w ∈ closedBall (0 : Fin n → ℝ) 1) {v : vertices (univ : Set T)}
    (hv : (v : T) = map n i w) : w ∈ sphere (0 : Fin n → ℝ) 1 := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 v.2
  by_contra h
  have hb : w ∈ ball (0 : Fin n → ℝ) 1 :=
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne fun h' =>
      h (mem_sphere_zero_iff_norm.2 h'))
  have h1 := dimAt_eq (mem_image_of_mem (map n i) hb)
  rw [← hv] at h1
  exact hn (Nat.le_zero.1 (h1 ▸ dimAt_le hj))

/-- If every component contains a base vertex, the gauge group acts freely. -/
theorem eq_one_of_smul_eq_self {T : Type*} [TopologicalSpace T] [T2Space T]
    [CWComplex (univ : Set T)] {B : BaseVertices (univ : Set T)}
    (hB : ∀ v : vertices (univ : Set T), ∃ b ∈ B, (v : T) ∈ connectedComponent (b : T))
    {γ : gaugeGroup (univ : Set T) G B} {g : OrientedEdge (univ : Set T) → G} (h : γ • g = g) :
    γ = 1 := by
  classical
  let γ' : vertices (univ : Set T) → G := γ
  -- the two ends of an edge are both in the kernel of the gauge transformation or both outside
  have hedge (ε : OrientedEdge (univ : Set T)) : γ' ε.src = 1 ↔ γ' ε.tgt = 1 := by
    have h1 : γ' ε.src * g ε * (γ' ε.tgt)⁻¹ = g ε := congrFun h ε
    rw [mul_inv_eq_iff_eq_mul] at h1
    constructor <;> intro h2
    · rwa [h2, one_mul, eq_comm, mul_eq_left] at h1
    · rwa [h2, mul_one, mul_eq_right] at h1
  -- so there is a locally constant function that tells the vertices in the kernel
  let R (y : T) (b : Bool) : Prop := ∀ v : vertices (univ : Set T), (v : T) = y → (b ↔ γ' v = 1)
  obtain ⟨χ, -, hχ⟩ := exists_extension_of_cells R (CWComplex.skeletonLT (univ : Set T) 0)
    (fun _ => true) continuousOn_const (fun y hy => by
      have : y ∈ (CWComplex.skeletonLT (univ : Set T) 0 : Set T) := hy
      rw [CWComplex.skeletonLT_zero_eq_empty] at this
      exact this.elim) fun n i _ k hk hkR => by
      rcases eq_or_ne n 0 with rfl | hn
      · refine ⟨fun _ => decide (γ' ⟨map 0 i 0, mem_iUnion.2 ⟨i, map_zero_mem_closedCell 0 i⟩⟩ = 1),
          continuousOn_const, fun w hw => ?_, fun w _ v hv => ?_⟩
        · rw [mem_sphere_zero_iff_norm, Subsingleton.elim w 0, norm_zero] at hw
          exact absurd hw zero_ne_one
        · rw [decide_eq_true_iff, ← show v = ⟨map 0 i 0, mem_iUnion.2 ⟨i,
            map_zero_mem_closedCell 0 i⟩⟩ from Subtype.ext (Subsingleton.elim w 0 ▸ hv)]
      · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
        have hone : (1 : Fin n → ℝ) ∈ sphere (0 : Fin n → ℝ) 1 :=
          mem_sphere_zero_iff_norm.2 norm_one
        have hconst : EqOn (fun _ => k 1) k (sphere 0 1) := by
          intro w hw
          rcases (Nat.one_le_iff_ne_zero.2 hn).lt_or_eq with h1 | rfl
          · exact (isPreconnected_sphere (by rw [rank_fin_fun]; exact_mod_cast h1) 0 1).constant hk
              hone hw
          · obtain ⟨u, rfl⟩ : ∃ u, w = fun _ => u :=
              ⟨w 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
            have hu : |u| = 1 := by
              rw [← Real.norm_eq_abs, ← mem_sphere_zero_iff_norm.1 hw, pi_norm_const]
            rcases eq_or_eq_neg_of_abs_eq hu with rfl | rfl
            · rfl
            · exact Bool.eq_iff_iff.2 ((hkR _ hone (OrientedEdge.tgt (i, true)) rfl).trans
                ((hedge (i, true)).symm.trans (hkR _ hw (OrientedEdge.src (i, true)) rfl).symm))
        exact ⟨fun _ => k 1, continuousOn_const, hconst, fun w hw v hv => by
          have hs := mem_sphere_of_map_eq_vertex hn hw hv
          exact (hconst hs).symm ▸ hkR w hs v hv⟩
  refine Subtype.ext (funext fun v => ?_)
  obtain ⟨b, hb, hv⟩ := hB v
  have h1 : χ b = true := (hχ b b rfl).2 (γ.2 b hb)
  have h2 : χ v = χ b := isPreconnected_connectedComponent.constant χ.continuous.continuousOn hv
    mem_connectedComponent
  exact (hχ v v rfl).1 (h2.trans h1)

end Gauge

section Extension

variable {T : Type*} [TopologicalSpace T] [T2Space T] [CWComplex (univ : Set T)] {X : Type*}
  [TopologicalSpace X] {x : X} {f : C(T, X)}

/-- Every gauge transformation of the system of a map comes from a homotopy, which is constant on a
given subcomplex if the gauge transformation is trivial at its vertices. -/
theorem exists_homotopicRel_of_smul {B : BaseVertices (univ : Set T)}
    {g : PiSystem (univ : Set T) (FundamentalGroup X x)ᵐᵒᵖ} (hg : g.IsAssociatedMap f)
    (γ : gaugeGroup (univ : Set T) (FundamentalGroup X x)ᵐᵒᵖ B)
    (S : RelCWComplex.Subcomplex (univ : Set T))
    (hS : ∀ v : vertices (univ : Set T), (v : T) ∈ S → γ.1 v = 1) :
    ∃ f' : C(T, X), f.HomotopicRel f' (S ∪ Subtype.val '' B) ∧
      ∃ g' : PiSystem (univ : Set T) (FundamentalGroup X x)ᵐᵒᵖ, g'.IsAssociatedMap f' ∧
        ⇑g' = γ • ⇑g := by
  classical
  obtain ⟨hv, hg⟩ := hg
  -- the loops along which the vertices move
  have hl (v : vertices (univ : Set T)) : ∃ p : Path x x, loopClass p rfl rfl = (γ.1 v)⁻¹ ∧
      (γ.1 v = 1 → p = Path.refl x) := by
    by_cases h : γ.1 v = 1
    · exact ⟨Path.refl x, by rw [h, inv_one]; rfl, fun _ => rfl⟩
    · obtain ⟨p, hp⟩ := exists_loopClass_eq (γ.1 v)⁻¹
      exact ⟨p, hp, fun h' => absurd h' h⟩
  choose l hl hl1 using hl
  let R (y : T) (e : C(I, X)) : Prop :=
    e 0 = f y ∧ ∀ v : vertices (univ : Set T), (v : T) = y → ∀ t, e t = l v t
  obtain ⟨G, hGS, hG⟩ := exists_extension_of_cells R S (fun y => ContinuousMap.const I (f y))
    (by fun_prop) (fun y hy => ⟨rfl, fun v hvy t => by
      rw [hl1 v (hS v (hvy ▸ hy)), ← hvy]
      exact hv v⟩) fun n i _ k hk hkR => by
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : map 0 i 0 ∈ vertices (univ : Set T) :=
        mem_iUnion.2 ⟨i, map_zero_mem_closedCell 0 i⟩
      refine ⟨fun _ => l ⟨map 0 i 0, h0⟩, continuousOn_const, fun w hw => ?_,
        fun w _ => ⟨?_, fun v hvw t => ?_⟩⟩
      · rw [mem_sphere_zero_iff_norm, Subsingleton.elim w 0, norm_zero] at hw
        exact absurd hw zero_ne_one
      · rw [Subsingleton.elim w 0]
        exact (l _).source.trans (hv ⟨_, h0⟩).symm
      · rw [show v = ⟨map 0 i 0, h0⟩ from Subtype.ext (Subsingleton.elim w 0 ▸ hvw)]
        rfl
    · obtain ⟨K, hK, hKk, hKf⟩ := exists_homotopy_extension_ball
        (f.continuous.comp_continuousOn (continuousOn n i)) hk fun w hw => (hkR w hw).1
      refine ⟨K, hK, hKk, fun w hw => ⟨(hKf w hw).1, fun v hvw t => ?_⟩⟩
      have hs := mem_sphere_of_map_eq_vertex hn hw hvw
      rw [hKk hs]
      exact (hkR w hs).2 v hvw t
  have hG1 (v : vertices (univ : Set T)) (t : I) : G v t = l v t := (hG v).2 v rfl t
  let f' : C(T, X) := ⟨fun y => G y 1, by fun_prop⟩
  have hv' (v : vertices (univ : Set T)) : f' v = x := (hG1 v 1).trans (l v).target
  let F : f.HomotopyRel f' (S ∪ Subtype.val '' B) := {
    toContinuousMap := G.uncurry.comp ContinuousMap.prodSwap
    map_zero_left := fun y => (hG y).1
    map_one_left := fun y => rfl
    prop' := by
      rintro t y (hy | ⟨b, hb, rfl⟩)
      · exact congrArg (fun e : C(I, X) => e t) (hGS hy)
      · refine (hG1 b t).trans ?_
        rw [hl1 b (γ.2 b hb)]
        exact (hv b).symm }
  have hF (v : vertices (univ : Set T)) :
      loopClass (F.toHomotopy.evalAt v) (hv v) (hv' v) = (γ.1 v)⁻¹ :=
    (loopClass_eq_of_forall_eq (q := l v) (hG1 v) _ _ rfl rfl).trans (hl v)
  refine ⟨f', ⟨F⟩, transform γ g, ⟨hv', fun ε => ?_⟩, rfl⟩
  have h := loopClass_map_eq F.toHomotopy hv hv' ε
  rw [hF, hF, inv_inv] at h
  refine Eq.trans ?_ h.symm
  rw [loopClass, ← hg ε]
  rfl

end Extension

end ComplementaryLemmas.GaugeOrbit

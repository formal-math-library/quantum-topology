import Canon.Lemmas.ComparisonTheorems.CobordismCategory.ArrowSpace
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Embeddings
import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Graphs

/-!
# Compact families of morphisms of the cobordism category

A morphism of the cobordism category lies in a finite-dimensional euclidean space, and all morphisms
of a compact family lie in one such space.  The cobordisms of a compact family have collars of one
width.  The points of a continuous family of morphisms whose structures lie in a closed set form a
closed set.

## Main results

* `ComparisonTheorems.CobordismCategory.exists_forall_mem_range`
* `ComparisonTheorems.CobordismCategory.exists_forall_hasCollars`
* `ComparisonTheorems.CobordismCategory.isClosed_graph`
-/

open CategoryTheory CobordismProgram.Topological Set
open TopCat hiding carrier
open scoped ContDiff Manifold Topology

noncomputable section

namespace ComparisonTheorems.CobordismCategory

variable {d : ℕ} {B : Type} [TopologicalSpace B] {θ : C(B, infiniteGrassmannian d)}

/-- A morphism lies in all large euclidean spaces. -/
theorem exists_forall_ge_mem_range (f : Arrow (Obj θ)) : ∃ N₀, ∀ N ≥ N₀, ∀ z ∈ Hom.graph f.hom,
    z.1 ∈ LinearMap.range (finiteCoordinates (N + 1)) := by
  obtain ⟨x, y, f⟩ := f
  change Hom x y at f
  cases f with
  | id =>
    obtain ⟨N₀, h⟩ := x.exists_stage
    refine ⟨N₀, fun N hN z hz ↦ ?_⟩
    obtain ⟨M, l, -, hG⟩ := h N hN
    obtain ⟨p, rfl⟩ := hG.le hz
    refine mem_range_finiteCoordinates_iff.2 fun i hi ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact (atTime_succ _ _ _).trans (mem_range_finiteCoordinates_iff.1 ⟨_, rfl⟩ j (by omega))
  | cobordism f =>
    obtain ⟨N₀, h⟩ := f.exists_stage
    refine ⟨N₀, fun N hN z hz ↦ ?_⟩
    obtain ⟨W, l, -, -, hG⟩ := h N hN
    obtain ⟨p, rfl⟩ := hG.le hz
    exact ⟨_, rfl⟩

/-- In a compact family of points of `ℝ^(N+1)` bounds on coordinates beyond the first ones are an
open condition. -/
theorem isOpen_forall_abs_lt {Q M : Type*} [TopologicalSpace Q] [TopologicalSpace M]
    [CompactSpace M] {N : ℕ} {e : Q × M → EuclideanSpace ℝ (Fin (N + 1))} (he : Continuous e)
    {k : ℕ → ℕ} {c : ℕ → ℝ} (hk : ∀ n, n + 1 ≤ k n) (hc : ∀ n, 0 < c n) (j : ℕ) :
    IsOpen {q | ∀ n ≥ j, ∀ m, |finiteCoordinates (N + 1) (e (q, m)) (k n)| < c n} := by
  have h : {q | ∀ n ≥ j, ∀ m, |finiteCoordinates (N + 1) (e (q, m)) (k n)| < c n} =
      ⋂ n ∈ Iio N ∩ Ici j,
        (Prod.fst '' {r | c n ≤ |finiteCoordinates (N + 1) (e r) (k n)|})ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_image, Prod.exists, exists_and_right,
      exists_eq_right, not_exists, not_le]
    refine ⟨fun h n hn ↦ h n hn.2, fun h n hn m ↦ ?_⟩
    rcases lt_or_ge n N with hnN | hnN
    · exact h n ⟨hnN, hn⟩ m
    · rw [finiteCoordinates_apply, dif_neg (by have := hk n; omega), abs_zero]
      exact hc n
  rw [h]
  refine ((finite_Iio N).inter_of_left _).isOpen_biInter fun n _ ↦
    (isClosedMap_fst_of_compactSpace _ (isClosed_le continuous_const ?_)).isOpen_compl
  simp only [finiteCoordinates_apply]
  split
  · exact ((PiLp.continuous_apply 2 _ _).comp he).abs
  · exact continuous_const.abs

/-- **Compact families of morphisms lie in one euclidean space.** -/
theorem exists_forall_mem_range {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {φ : P → Arrow (Obj θ)} (hφ : Continuous[_, arrowTopology θ] φ) :
    ∃ N, ∀ s, ∀ z ∈ Hom.graph (φ s).hom,
      z.1 ∈ LinearMap.range (finiteCoordinates (N + 1)) := by
  let _ : TopologicalSpace (Arrow (Obj θ)) := arrowTopology θ
  by_contra! h
  choose s z hz hzN using h
  have hk : ∀ N, ∃ k, N + 1 ≤ k ∧ (z N).1 k ≠ 0 := fun N ↦ by
    simpa using mt mem_range_finiteCoordinates_iff.2 (hzN N)
  choose k hk hk0 using hk
  let U (j : ℕ) : Set (Arrow (Obj θ)) :=
    {f | ∀ n ≥ j, ∀ w ∈ Hom.graph f.hom, |w.1 (k n)| < |(z n).1 (k n)|}
  have hr : ∀ {M : Type} {N : ℕ} {e : M → EuclideanSpace ℝ (Fin (N + 1))} {l : M → B} {G}
      (_ : (range fun m ↦ (finiteCoordinates (N + 1) (e m), l m)) = G) (n : ℕ),
      (∀ w ∈ G, |w.1 (k n)| < |(z n).1 (k n)|) ↔
        ∀ m, |finiteCoordinates (N + 1) (e m) (k n)| < |(z n).1 (k n)| := by
    rintro M N e l _ rfl n
    exact forall_mem_range
  have hc : ∀ n, 0 < |(z n).1 (k n)| := fun n ↦ abs_pos.2 (hk0 n)
  have hU : ∀ j, IsOpen (U j) := fun j ↦ by
    refine isOpen_arrow_iff.2 ⟨fun N M _ _ _ _ ↦ ?_, fun N ε _ M _ _ _ _ ↦ ?_⟩
    · rw [show {q : ObjectParam θ N M | Arrow.mk (𝟙 q.object) ∈ U j} = {q | ∀ n ≥ j, ∀ m,
          |finiteCoordinates (N + 1) (q.embedding.1 m) (k n)| < |(z n).1 (k n)|} from
        ext fun q ↦ forall₂_congr fun n _ ↦ hr q.range_eq n]
      exact isOpen_forall_abs_lt (continuous_eval_emb continuous_objectParam.snd.fst) hk hc j
    · rw [show {q : CobordismParam θ N ε M | Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶
          q.target) ∈ U j} = {q | ∀ n ≥ j, ∀ m,
          |finiteCoordinates (N + 1) (q.embedding.1 m) (k n)| < |(z n).1 (k n)|} from
        ext fun q ↦ forall₂_congr fun n _ ↦ hr q.range_eq n]
      exact isOpen_forall_abs_lt (continuous_eval_emb continuous_cobordismParam.snd.fst) hk hc j
  have hcov : ∀ t, ∃ j, φ t ∈ U j := fun t ↦ by
    obtain ⟨N, hN⟩ := exists_forall_ge_mem_range (φ t)
    refine ⟨N, fun n hn w hw ↦ ?_⟩
    rw [mem_range_finiteCoordinates_iff.1 (hN n hn w hw) _ (hk n), abs_zero]
    exact hc n
  have hmono : Monotone fun j ↦ φ ⁻¹' U j := fun i j hij _ ht n hn ↦ ht n (hij.trans hn)
  obtain ⟨j, hj⟩ := isCompact_univ.elim_directed_cover _ (fun j ↦ (hU j).preimage hφ)
    (fun t _ ↦ mem_iUnion.2 (hcov t)) hmono.directed_le
  exact (hj (mem_univ (s j)) j le_rfl (z j) (hz j)).ne rfl

/-- A cobordism with collars has narrower collars. -/
theorem HasCollars.anti {a b ε ε' : ℝ} {W : Set (ℕ →₀ ℝ)} (h : HasCollars a b ε' W)
    (hε : ε ≤ ε') : HasCollars a b ε W :=
  fun v ↦ ⟨fun t ht ↦ (h v).1 t ⟨ht.1, ht.2.trans_le (by linarith)⟩,
    fun t ht ↦ (h v).2 t ⟨(sub_le_sub_left hε b).trans_lt ht.1, ht.2⟩⟩

/-- The coordinates in `ℝ^∞` are continuous. -/
theorem continuous_coe_finiteCoordinates (N : ℕ) :
    Continuous fun e : EuclideanSpace ℝ (Fin N) ↦ (⇑(finiteCoordinates N e) : ℕ → ℝ) :=
  LinearMap.continuous_of_finiteDimensional (Finsupp.lcoeFun ∘ₗ finiteCoordinates N)

/-- A morphism is the graph of a continuous map on a compact subset of `ℝ^∞`. -/
theorem exists_graph_eq_range (f : Arrow (Obj θ)) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (i : K → ℕ →₀ ℝ) (l : C(K, B)),
      (Continuous fun k ↦ (⇑(i k) : ℕ → ℝ)) ∧ Hom.graph f.hom = range fun k ↦ (i k, l k) := by
  obtain ⟨x, y, f⟩ := f
  change Hom x y at f
  cases f with
  | id =>
    obtain ⟨N, M, l, hM, -, -, -, hG⟩ := x.exists_lift
    refine ⟨M, _, isCompact_iff_compactSpace.1 hM, _, l, continuous_pi fun n ↦ ?_, hG⟩
    cases n with
    | zero =>
      simp only [atTime_zero]
      exact continuous_const
    | succ n =>
      simp only [atTime_succ]
      exact (continuous_apply n).comp
        ((continuous_coe_finiteCoordinates N).comp continuous_subtype_val)
  | cobordism f =>
    obtain ⟨N, W, l, hW, -, -, -, hG⟩ := f.exists_lift
    exact ⟨W, _, isCompact_iff_compactSpace.1 hW, _, l,
      (continuous_coe_finiteCoordinates _).comp continuous_subtype_val, hG⟩

/-- The cobordisms with the manifold of a given morphism are given by a closed set of parameters. -/
theorem isClosed_setOf_image_graph_eq {N : ℕ} {ε : ℝ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (BoundaryModel d) M] [IsManifold (boundaryModel d) ∞ M] [CompactSpace M]
    (f : Arrow (Obj θ)) : IsClosed {q : CobordismParam θ N ε M |
      Prod.fst '' q.cobordism.graph = Prod.fst '' Hom.graph f.hom} := by
  obtain ⟨K, _, _, i, l, hi, hf⟩ := exists_graph_eq_range f
  convert isClosed_setOf_range_eq (Q := CobordismParam θ N ε M)
    ((continuous_coe_finiteCoordinates (N + 1)).comp
      (continuous_eval_emb continuous_cobordismParam.snd.fst)) hi using 1
  ext q
  rw [mem_ofPred_eq, mem_ofPred_eq, hf, ← q.range_eq, ← range_comp, ← range_comp,
    ← (DFunLike.coe_injective (F := ℕ →₀ ℝ)).image_injective.eq_iff, ← range_comp, ← range_comp]
  rfl

/-- **The cobordisms of a compact family have collars of one width.** -/
theorem exists_forall_hasCollars {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {φ : P → Arrow (Obj θ)} (hφ : Continuous[_, arrowTopology θ] φ) :
    ∃ ε > 0, ∀ s, (φ s).left.time < (φ s).right.time →
      HasCollars (φ s).left.time (φ s).right.time ε (Prod.fst '' Hom.graph (φ s).hom) := by
  let _ : TopologicalSpace (Arrow (Obj θ)) := arrowTopology θ
  by_contra! h
  choose s hs hsc using fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  let E (n : ℕ) : Set (Arrow (Obj θ)) := {f | f.left.time = (φ (s n)).left.time ∧
    f.right.time = (φ (s n)).right.time ∧
      Prod.fst '' Hom.graph f.hom = Prod.fst '' Hom.graph (φ (s n)).hom}
  let U (j : ℕ) : Set (Arrow (Obj θ)) := {f | ∀ n ≥ j, f ∉ E n}
  have hE : ∀ {x y : Obj θ} (f : Cobordism x y) {ε : ℝ} {n₀ n : ℕ}, 1 / ((n₀ : ℝ) + 1) < ε →
      HasCollars x.time y.time ε (Prod.fst '' f.graph) → n₀ ≤ n →
        Arrow.mk (Hom.cobordism f : x ⟶ y) ∉ E n := fun f ε n₀ n h₀ hf hn ⟨h₁, h₂, h₃⟩ ↦ by
    refine hsc n ?_
    rw [← h₁, ← h₂, ← h₃]
    exact HasCollars.anti hf ((Nat.one_div_le_one_div hn).trans h₀.le)
  have hid : ∀ (x : Obj θ) n, Arrow.mk (𝟙 x) ∉ E n := fun x n ⟨h₁, h₂, _⟩ ↦
    (hs n).ne (h₁.symm.trans h₂)
  have hU : ∀ j, IsOpen (U j) := fun j ↦ by
    refine isOpen_arrow_iff.2 ⟨fun N M _ _ _ _ ↦ ?_, fun N ε hε M _ _ _ _ ↦ ?_⟩
    · convert isOpen_univ
      exact eq_univ_of_forall fun q n _ ↦ hid _ n
    · obtain ⟨n₀, h₀⟩ := exists_nat_one_div_lt hε
      have h : {q : CobordismParam θ N ε M |
          Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶ q.target) ∈ U j} =
          ⋂ n ∈ Iio n₀ ∩ Ici j, {q : CobordismParam θ N ε M |
            Arrow.mk (Hom.cobordism q.cobordism : q.source ⟶ q.target) ∈ E n}ᶜ := by
        ext q
        simp only [mem_iInter]
        refine ⟨fun h n hn ↦ h n hn.2, fun h n hn ↦ ?_⟩
        rcases lt_or_ge n n₀ with hn₀ | hn₀
        · exact h n ⟨hn₀, hn⟩
        · exact hE q.cobordism h₀ q.2.2.2.2.2.2 hn₀
      rw [h]
      exact ((finite_Iio n₀).inter_of_left _).isOpen_biInter fun n _ ↦ IsClosed.isOpen_compl
        (self := (isClosed_eq continuous_cobordismParam.fst.fst continuous_const).inter
          ((isClosed_eq continuous_cobordismParam.fst.snd continuous_const).inter
            (isClosed_setOf_image_graph_eq (φ (s n)))))
  have hcov : ∀ t, ∃ j, φ t ∈ U j := fun t ↦ by
    obtain ⟨x, y, f⟩ := φ t
    change Hom x y at f
    cases f with
    | id => exact ⟨0, fun n _ ↦ hid x n⟩
    | cobordism f =>
      obtain ⟨ε, hε, hf⟩ := f.exists_collars
      exact (exists_nat_one_div_lt hε).imp fun n₀ h₀ n hn ↦ hE f h₀ hf hn
  have hmono : Monotone fun j ↦ φ ⁻¹' U j := fun i j hij _ ht n hn ↦ ht n (hij.trans hn)
  obtain ⟨j, hj⟩ := isCompact_univ.elim_directed_cover _ (fun j ↦ (hU j).preimage hφ)
    (fun t _ ↦ mem_iUnion.2 (hcov t)) hmono.directed_le
  exact hj (mem_univ (s j)) j le_rfl ⟨rfl, rfl, rfl⟩

/-- The parameters for which a point has a structure in a closed set, in compact families of points
with structures, form a closed set. -/
theorem isClosed_setOf_mem_range {Q M : Type*} [TopologicalSpace Q] [TopologicalSpace M]
    [CompactSpace M] {N : ℕ} {e : Q → EuclideanSpace ℝ (Fin N)} (he : Continuous e) {C : Set B}
    (hC : IsClosed C) {F : Q × M → ℕ →₀ ℝ} (hF : Continuous fun r ↦ (⇑(F r) : ℕ → ℝ))
    {L : Q × M → B} (hL : Continuous L) : IsClosed {q | ∃ y ∈ C,
      (finiteCoordinates N (e q), y) ∈ range fun m ↦ (F (q, m), L (q, m))} := by
  have h : {q | ∃ y ∈ C, (finiteCoordinates N (e q), y) ∈ range fun m ↦ (F (q, m), L (q, m))} =
      Prod.fst '' {r : Q × M | L r ∈ C ∧ (⇑(F r) : ℕ → ℝ) = ⇑(finiteCoordinates N (e r.1))} := by
    ext q
    constructor
    · rintro ⟨_, hy, m, hm⟩
      obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 hm
      exact ⟨(q, m), ⟨hy, congrArg _ h₁⟩, rfl⟩
    · rintro ⟨⟨q, m⟩, ⟨hm, he⟩, rfl⟩
      exact ⟨_, hm, m, Prod.ext (DFunLike.coe_injective he) rfl⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ ((hC.preimage hL).inter (isClosed_eq hF
    ((continuous_coe_finiteCoordinates N).comp (he.comp continuous_fst))))

/-- **The structures of a continuous family of morphisms are continuous**: the points with
structures in a closed set form a closed set. -/
theorem isClosed_graph {N : ℕ} {C : Set B} (hC : IsClosed C) {P : Type*} [TopologicalSpace P]
    {φ : P → Arrow (Obj θ)} (hφ : Continuous[_, arrowTopology θ] φ) :
    IsClosed {q : EuclideanSpace ℝ (Fin N) × P |
      ∃ y ∈ C, (finiteCoordinates N q.1, y) ∈ Hom.graph (φ q.2).hom} := by
  let _ : TopologicalSpace (Arrow (Obj θ)) := arrowTopology θ
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ⟨e₀, s₀⟩ h₀ ↦ ?_)
  obtain ⟨M, _, _, i, l, hi, hf⟩ := exists_graph_eq_range (φ s₀)
  have hcl := isClosed_setOf_mem_range continuous_id hC (hi.comp continuous_snd)
    (l.continuous.comp (continuous_snd (X := EuclideanSpace ℝ (Fin N))))
  obtain ⟨K, hK, heK, hKs⟩ := exists_compact_subset hcl.isOpen_compl (x := e₀)
    fun ⟨y, hy, h⟩ ↦ h₀ ⟨y, hy, hf.ge h⟩
  have := isCompact_iff_compactSpace.1 hK
  let V : Set (Arrow (Obj θ)) :=
    {f | ∀ e : K, ¬ ∃ y ∈ C, (finiteCoordinates N e, y) ∈ Hom.graph f.hom}
  have hV : IsOpen V := by
    have key : ∀ {Q M : Type} [TopologicalSpace Q] [TopologicalSpace M] [CompactSpace M]
        {F : Q × M → ℕ →₀ ℝ} (_ : Continuous fun r ↦ (⇑(F r) : ℕ → ℝ)) {L : Q × M → B}
        (_ : Continuous L), IsOpen {q | ∀ e : K, ¬ ∃ y ∈ C, (finiteCoordinates N e, y) ∈
          range fun m ↦ (F (q, m), L (q, m))} := fun {Q M} _ _ _ F hF L hL ↦ by
      let G : (Q × K) × M → Q × M := fun r ↦ (r.1.1, r.2)
      have hG : Continuous G := (continuous_fst.comp continuous_fst).prodMk continuous_snd
      have he : Continuous fun r : Q × K ↦ (r.2 : EuclideanSpace ℝ (Fin N)) :=
        continuous_subtype_val.comp continuous_snd
      convert (isClosedMap_fst_of_compactSpace _ (isClosed_setOf_mem_range he hC (hF.comp hG)
        (hL.comp hG))).isOpen_compl
      ext q
      simp [G]
    refine isOpen_arrow_iff.2 ⟨fun N' M _ _ _ _ ↦ ?_, fun N' ε _ M _ _ _ _ ↦ ?_⟩
    · have := Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 (d - 1))
      convert key (Q := ObjectParam θ N' M) (M := M)
        ((continuous_coe_finiteCoordinates (N' + 1)).comp
          (continuous_eval_emb continuous_objectParam.snd.fst))
        (continuous_eval.comp ((continuous_objectParam.snd.snd.comp continuous_fst).prodMk
          continuous_snd)) using 1
      exact Set.ext fun q ↦ forall_congr' fun e ↦ not_congr <| exists_congr fun y ↦
        and_congr_right fun _ ↦ (Set.ext_iff.1 q.range_eq _).symm
    · have := Manifold.locallyCompact_of_finiteDimensional (M := M) (boundaryModel d)
      convert key (Q := CobordismParam θ N' ε M) (M := M)
        ((continuous_coe_finiteCoordinates (N' + 1)).comp
          (continuous_eval_emb continuous_cobordismParam.snd.fst))
        (continuous_eval.comp ((continuous_cobordismParam.snd.snd.comp continuous_fst).prodMk
          continuous_snd)) using 1
      exact Set.ext fun q ↦ forall_congr' fun e ↦ not_congr <| exists_congr fun y ↦
        and_congr_right fun _ ↦ (Set.ext_iff.1 q.range_eq _).symm
  exact Filter.mem_of_superset (prod_mem_nhds (mem_interior_iff_mem_nhds.1 heK)
    ((hV.preimage hφ).mem_nhds fun e he ↦ hKs e.2 (by rwa [hf] at he)))
      fun q hq h ↦ hq.2 ⟨q.1, hq.1⟩ h

end ComparisonTheorems.CobordismCategory

/-
Walks of a placed surface that are null in the space of the list around it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Linear
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.SurfaceLoops
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapseFilling

/-!
# Null in the space, null in a placed surface

Discs retreat from the space of a list into a set covered by placed triangles.  The vertices of the
triangles are numbered, so that the triangles form a list with the linear extension of the numbers
as inverse of the placing.  A closed walk of the triangles whose labels beside it make a null walk
is then null through the triangles.

## Main results

* `LowDimensionalTopology.Tower.exists_movesWithin_of_null_in_space`.
-/

open Set Function Manifold3 NormalSurfaces.Conjugacy Canon Canon.TriangleSurface Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The linear extension is continuous on the triangles. -/
theorem continuousOn_linearExtend {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {T : Finset (Finset V)} (hT : HasUniqueWeights T) (h : V → W) :
    ContinuousOn (linearExtend T h) (⋃ t ∈ T, convexHull ℝ (t : Set V)) := by
  classical
  suffices ∀ U : Finset (Finset V), U ⊆ T →
      ContinuousOn (linearExtend T h) (⋃ t ∈ U, convexHull ℝ (t : Set V)) from this T subset_rfl
  intro U
  induction U using Finset.induction_on with
  | empty => simp
  | insert t U ht ih =>
    intro hU
    obtain ⟨A, hA⟩ := hT.exists_affineMap (hU (Finset.mem_insert_self t U)) h
    rw [Finset.set_biUnion_insert]
    exact (A.continuous_of_finiteDimensional.continuousOn.congr hA).union_of_isClosed
      (ih ((Finset.subset_insert t U).trans hU)) (t.finite_toSet.isClosed_convexHull (𝕜 := ℝ))
      (isClosed_biUnion_finset fun s _ => (s.finite_toSet.isClosed_convexHull (𝕜 := ℝ)))

/-- **Null in the space around is null through the triangles.** -/
theorem exists_movesWithin_of_null_in_space {c : ℕ × List (List ℕ)}
    {S : Set (Fin (c.1 + 1) → ℝ)} (hS : S ⊆ tetrahedraSpace c)
    (hr : DiscsRetreat (tetrahedraSpace c) S) {T : Finset (Finset (Fin (c.1 + 1) → ℝ))}
    (hT : HasUniqueWeights T) (hcover : (⋃ t ∈ T, convexHull ℝ (t : Set _)) = S)
    (σ : (Fin (c.1 + 1) → ℝ) → Fin (c.1 + 1)) (hσ : ∀ t ∈ T, ∀ z ∈ t, z (σ z) ≠ 0)
    (hmem : ∀ t ∈ T, ∃ m ∈ c.2, ∀ z ∈ t, ∀ i, z i ≠ 0 → (i : ℕ) ∈ m)
    {w : List (Fin (c.1 + 1) → ℝ)} {z : Fin (c.1 + 1) → ℝ} (hz : triangleFill T z z z)
    (h₀ : w.head? = some z) (h₁ : w.getLast? = some z)
    (hw : w.IsChain fun p q => triangleFill T p p q)
    (hnull : ∃ n, MovesWithin (listFace c) n (w.map σ) [σ z]) :
    ∃ n, MovesWithin (triangleFill T) n w [z] := by
  classical
  -- the numbers of the vertices
  set M : Finset (Fin (c.1 + 1) → ℝ) := T.biUnion id
  let e : M ≃ Fin M.card := M.equivFin
  let idx : (Fin (c.1 + 1) → ℝ) → Fin (M.card + 1) := fun x =>
    if hx : x ∈ M then (e ⟨x, hx⟩).castSucc else Fin.last _
  let p : Fin (M.card + 1) → Fin (c.1 + 1) → ℝ := fun i =>
    if hi : (i : ℕ) < M.card then e.symm ⟨i, hi⟩ else z
  have hM : ∀ {t x}, t ∈ T → x ∈ t → x ∈ M := fun ht hx => Finset.mem_biUnion.2 ⟨_, ht, hx⟩
  have hp : ∀ x ∈ M, p (idx x) = x := fun x hx => by simp [p, idx, hx]
  let d : ℕ × List (List ℕ) :=
    (M.card, T.toList.map fun t => t.toList.map fun x => (idx x : ℕ))
  have hd : ∀ {m}, m ∈ d.2 → ∃ t ∈ T,
      ∀ i : Fin (M.card + 1), (i : ℕ) ∈ m ↔ ∃ x ∈ t, idx x = i := fun {m} hm => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
    exact ⟨t, Finset.mem_toList.1 ht, fun i => by simp [Fin.val_inj]⟩
  have hfill : ∀ {a b q}, triangleFill T a b q → listFace d (idx a) (idx b) (idx q) :=
    fun {a b q} ⟨t, ht, ha, hb, hq⟩ =>
      ⟨_, List.mem_map.2 ⟨t, Finset.mem_toList.2 ht, rfl⟩,
        List.mem_map.2 ⟨a, Finset.mem_toList.2 ha, rfl⟩,
        List.mem_map.2 ⟨b, Finset.mem_toList.2 hb, rfl⟩,
        List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩⟩
  have hback : ∀ a b q, listFace d a b q → triangleFill T (p a) (p b) (p q) :=
    fun a b q ⟨m, hm, ha, hb, hq⟩ => by
      obtain ⟨t, ht, hti⟩ := hd hm
      obtain ⟨x, hx, rfl⟩ := (hti a).1 ha
      obtain ⟨y, hy, rfl⟩ := (hti b).1 hb
      obtain ⟨r, hr, rfl⟩ := (hti q).1 hq
      rw [hp x (hM ht hx), hp y (hM ht hy), hp r (hM ht hr)]
      exact ⟨t, ht, hx, hy, hr⟩
  -- supports
  have hsupp : ∀ {t}, t ∈ T → ∃ m ∈ c.2, (∀ x ∈ t, (σ x : ℕ) ∈ m) ∧
      convexHull ℝ (t : Set (Fin (c.1 + 1) → ℝ)) ⊆ faceSet c.1 m := fun {t} ht => by
    obtain ⟨m, hm, hzm⟩ := hmem t ht
    refine ⟨m, hm, fun x hx => hzm x hx _ (hσ t ht x hx),
      convexHull_min (fun x hx => ?_) (convex_faceSet c.1 m)⟩
    obtain ⟨l, -, hxl, -⟩ := mem_tetrahedraSpace.1
      (hS (hcover ▸ Set.mem_biUnion ht (subset_convexHull ℝ _ hx)))
    exact mem_faceSet.2 ⟨hxl, fun i hi => by_contra fun h => hi (hzm x hx i h)⟩
  -- the inverse of the placing
  set G₀ := linearExtend T fun x => (Pi.single (idx x) 1 : Fin (M.card + 1) → ℝ) with hG₀
  have hclosed : IsClosed S := hcover ▸
    isClosed_biUnion_finset fun s _ => (s.finite_toSet.isClosed_convexHull (𝕜 := ℝ))
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hclosed
    ⟨S.domRestrict G₀, (hcover ▸ continuousOn_linearExtend hT _).domRestrict⟩
  have hGeq : ∀ x ∈ S, G x = G₀ x := fun x hx => congrArg (fun F : C(S, _) => F ⟨x, hx⟩) hG
  have hGt : ∀ {t}, t ∈ T → ∀ x ∈ convexHull ℝ (t : Set (Fin (c.1 + 1) → ℝ)),
      G x ∈ faceSet d.1 (t.toList.map fun x => (idx x : ℕ)) := fun {t} ht x hx => by
    obtain ⟨u, hu, rfl⟩ := mem_convexHull_iff_exists_weight.1 hx
    rw [hGeq _ (hcover ▸ Set.mem_biUnion ht hx), hG₀, linearExtend_sum hT ht hu]
    refine (convex_faceSet _ _).sum_mem (fun y _ => hu.nonneg y) hu.sum fun y hy =>
      mem_faceSet.2 ⟨single_mem_stdSimplex ℝ _, fun i hi => Pi.single_eq_of_ne (fun e => hi ?_) _⟩
    exact List.mem_map.2 ⟨y, Finset.mem_toList.2 hy, by rw [e]⟩
  -- the walk in numbers
  have hwM : ∀ x ∈ w, x ∈ M := by
    have key : ∀ (l : List (Fin (c.1 + 1) → ℝ)) x, triangleFill T x x x →
        (x :: l).IsChain (fun p q => triangleFill T p p q) → ∀ y ∈ x :: l, y ∈ M := by
      intro l
      induction l with
      | nil =>
        rintro x ⟨t, ht, hx, -⟩ - y hy
        exact List.mem_singleton.1 hy ▸ hM ht hx
      | cons b l ih =>
        rintro x ⟨t, ht, hx, -⟩ hc y hy
        obtain ⟨⟨t', ht', -, -, hb⟩, hl⟩ := List.isChain_cons_cons.1 hc
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [hM ht hx, ih b ⟨t', ht', hb, hb, hb⟩ hl y hy]
    obtain ⟨l, rfl⟩ := exists_eq_cons h₀
    exact key l z hz hw
  have hzM : z ∈ M := let ⟨_, ht, hzt, _⟩ := hz; hM ht hzt
  have hwp : ∀ l : List (Fin (c.1 + 1) → ℝ), (∀ x ∈ l, x ∈ M) → (l.map idx).map p = l :=
    fun l hl => by
      rw [List.map_map]
      exact (List.map_congr_left fun x hx => hp x (hl x hx)).trans (List.map_id' l)
  have hnull' : ∃ n, MovesWithin (listFace c) n ((w.map idx).map (σ ∘ p)) [(σ ∘ p) (idx z)] := by
    rw [← List.map_map, hwp w hwM, Function.comp_apply, hp z hzM]
    exact hnull
  refine (exists_movesWithin_of_discsRetreat (c := d) (f := σ ∘ p) hr
    (Ψ := fun u : Fin (M.card + 1) → ℝ => ∑ i, u i • p i) (G := G)
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const)
    (fun m hm u hu => ?_) hS G.continuous (fun x hx => ?_) (fun a b h => ?_)
    (by rw [List.head?_map, h₀]; rfl) (by rw [List.getLast?_map, h₁]; rfl)
    ((List.isChain_map idx).2 (hw.imp fun a b h => hfill h)) (hfill hz) hnull').imp
      fun n hn => by simpa [hwp w hwM, hp z hzM] using hn.map hback
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hm
    rw [Finset.mem_toList] at ht
    have hu' := mem_faceSet.1 hu
    have hout : ∀ i, u i ≠ 0 → ∃ x ∈ t, idx x = i := fun i hi => by
      simpa [Fin.val_inj] using not_imp_comm.1 (hu'.2 i) hi
    have hΨ : ∑ i, u i • p i ∈ convexHull ℝ (t : Set (Fin (c.1 + 1) → ℝ)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (t.image idx)) fun i _ hi => by
        rw [by_contra fun h => hi (Finset.mem_image.2 (hout i h)), zero_smul]]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => hu'.1.1 i) ?_ fun i hi => ?_
      · rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by_contra fun h =>
          hi (Finset.mem_image.2 (hout i h))]
        exact hu'.1.2
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
        rw [hp x (hM ht hx)]
        exact subset_convexHull ℝ _ hx
    obtain ⟨l, hl, hσl, hhull⟩ := hsupp ht
    refine ⟨hcover ▸ Set.mem_biUnion ht hΨ, hGt ht _ hΨ, l, hl, hhull hΨ, fun i hi => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hout i hi
    simpa [hp x (hM ht hx)] using hσl x hx
  · obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (hcover.symm ▸ hx)
    exact faceSet_subset (c := d) (List.mem_map.2 ⟨t, Finset.mem_toList.2 ht, rfl⟩)
      (List.Subset.refl _) (hGt ht x hxt)
  · obtain ⟨t, ht, hat, -, hbt⟩ := hback a a b h
    obtain ⟨m, hm, hσm, -⟩ := hsupp ht
    exact ⟨m, hm, hσm _ hat, hσm _ hat, hσm _ hbt⟩

end LowDimensionalTopology.Tower

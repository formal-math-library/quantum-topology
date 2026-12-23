import Canon.Lemmas.AdditionalLemmas.PBordSegal.Straighten
import Canon.Lemmas.AdditionalLemmas.PlanePullback.PlaneGraph
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Paths of pullbacks of structured bordisms

Families of maps of the plane over an interval give paths between the pullbacks of a structured
bordism along their ends.

## Main definitions

* `AdditionalLemmas.IsPlaneVertex`: the pullbacks of a bordism along maps of the plane.
* `AdditionalLemmas.pathInt`: intervals that move.

## Main results

* `AdditionalLemmas.IsPlanePull.exists_vertex`: the path given by a family of maps.
* `AdditionalLemmas.exists_intervals`: the path given by moving intervals.
-/

open Set Function HigherBord Bundle AdditionalLemmas.PBordSegal CategoryTheory Simplicial Opposite
open scoped ContDiff

namespace AdditionalLemmas

variable {n d : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The ends of a family over the interval are in the same component. -/
theorem mk_eq_mk_of_family (e : StableStrSimplex F E n d (fun i => (K.unop i).len) 1)
    {v w : ((PBordStr F E n d).obj K) _⦋0⦌} (hv : e.spatial (fun _ : Fin 1 => 0) = v)
    (hw : e.spatial (fun _ : Fin 1 => 1) = w) : SSet.π₀.mk v = SSet.π₀.mk w := by
  have h₀ : ⇑(SimplexCategory.δ (1 : Fin 2)).toOrderHom = fun _ : Fin 1 => (0 : Fin 2) := by
    funext x
    fin_cases x
    rfl
  have h₁ : ⇑(SimplexCategory.δ (0 : Fin 2)).toOrderHom = fun _ : Fin 1 => (1 : Fin 2) := by
    funext x
    fin_cases x
    rfl
  exact SSet.π₀.sound (SSet.Edge.mk (X := (PBordStr F E n d).obj K) e
    ((congrArg (fun f => StableStrSimplex.spatial f e) h₀).trans hv)
    ((congrArg (fun f => StableStrSimplex.spatial f e) h₁).trans hw))

variable {k : Fin d → ℕ} {p q : Fin d} {ε : (ℕ → ℝ) × (Fin d → ℝ) → (ℕ → ℝ) × (Fin d → ℝ)}

/-- The bordism `v` is the pullback of `f`, with the intervals `I` and `J`, along the map
`(x, y) ↦ (G x y, H y)` of the plane of the coordinates `p` and `q`, corrected by `N`. -/
structure IsPlaneVertex (p q : Fin d) (ε : (ℕ → ℝ) × (Fin d → ℝ) → (ℕ → ℝ) × (Fin d → ℝ))
    (f v : StableStrSimplex F E n d k 0) (I : IntSimplex (k p) 0) (J : IntSimplex (k q) 0)
    (G : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (N : ℝ → ℝ → ℝ × ℝ) : Prop where
  fst : v.1.1 p = I
  snd : v.1.1 q = J
  others : ∀ j, j ≠ p → j ≠ q → v.1.1 j = f.1.1 j
  graph : v.1.2 = planeGraph p q ε f.1.2 v.1.1 (fun x y _ => G x y) (fun y _ => H y)
    fun x y _ => N x y

/-- Intervals without parameters are constant. -/
theorem still_zero {k : ℕ} (I : IntSimplex k 0) : still I 0 = I :=
  (congrArg (fun θ => I.spatial θ)
    (show _ = id from funext fun x => Subsingleton.elim (α := Fin 1) _ x)).trans
      (IntSimplex.spatial_id I)

/-- The members of a constant family of intervals. -/
theorem spatial_still {k : ℕ} (I : IntSimplex k 0) (i : Fin 2) :
    (still I 1).spatial (fun _ : Fin 1 => i) = I :=
  (IntSimplex.spatial_comp _ _ I).symm.trans (still_zero I)

/-- A family of pullbacks over the interval has pullbacks as its members. -/
theorem IsPlanePull.exists_family (hpq : (q : ℕ) = p + 1) (hq : k q = 0)
    {f : StableStrSimplex F E n d k 0} (hε : IsField f q ε) {I : IntSimplex (k p) 1}
    {J : IntSimplex (k q) 1} {G : ℝ → ℝ → ExtSimplex 1 → ℝ} {H : ℝ → ExtSimplex 1 → ℝ}
    {N : ℝ → ℝ → ExtSimplex 1 → ℝ × ℝ} (h : IsPlanePull (f.1.1 p) (f.1.1 q) I J G H N) :
    ∃ e : StableStrSimplex F E n d k 1, ∀ i, IsPlaneVertex p q ε f (e.spatial fun _ : Fin 1 => i)
      (I.spatial fun _ => i) (J.spatial fun _ => i) (fun x y => G x y (ExtSimplex.vertex i))
      (H · (ExtSimplex.vertex i)) fun x y => N x y (ExtSimplex.vertex i) := by
  have hne : p ≠ q := fun h => by simp [h] at hpq
  let K : ∀ j, IntSimplex (k j) 1 := update (update (fun j => still (f.1.1 j) 1) p I) q J
  have hp' : K p = I := by simp [K, hne]
  have hq' : K q = J := by simp [K]
  have hK : ∀ j, j ≠ p → j ≠ q → K j = still (f.1.1 j) 1 := fun j hj hj' => by simp [K, hj, hj']
  obtain ⟨r, τ, hI, hG⟩ := IsPlanePull.exists_eq (G := G) (H := H) (N := N) hpq hq hε (K := K)
    hK (by rwa [hp', hq'])
  refine ⟨⟨(K, planeGraph p q ε f.1.2 K G H N), r, τ, hI, hG⟩, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact congrArg (IntSimplex.spatial _) hp'
  · exact congrArg (IntSimplex.spatial _) hq'
  · exact fun j hj hj' => (congrArg (IntSimplex.spatial _) (hK j hj hj')).trans (spatial_still _ i)
  · have hs : ∀ s : ExtSimplex 0, ExtSimplex.map (fun _ : Fin 1 => i) s = ExtSimplex.vertex i :=
      fun s => (congrArg _ (Subsingleton.elim s (ExtSimplex.vertex 0))).trans
        (ExtSimplex.map_vertex _ _)
    refine (preimage_planeGraph p q ε f.1.2 K G H N fun _ : Fin 1 => i).trans ?_
    simp only [hs]
    rfl

/-- A pullback is determined by its intervals and the map of the plane. -/
theorem IsPlaneVertex.eq {f v w : StableStrSimplex F E n d k 0} {I : IntSimplex (k p) 0}
    {J : IntSimplex (k q) 0} {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {N : ℝ → ℝ → ℝ × ℝ}
    (hv : IsPlaneVertex p q ε f v I J G H N) (hw : IsPlaneVertex p q ε f w I J G H N) : v = w := by
  have h : v.1.1 = w.1.1 := by
    funext j
    by_cases hj : j = p
    · subst hj
      exact hv.fst.trans hw.fst.symm
    · by_cases hj' : j = q
      · subst hj'
        exact hv.snd.trans hw.snd.symm
      · exact (hv.others j hj hj').trans (hw.others j hj hj').symm
  exact Subtype.ext (Prod.ext h (hv.graph.trans (h ▸ hw.graph.symm)))

/-- The weight of the second end along a path. -/
noncomputable def weight (s : ExtSimplex 1) : ℝ := Real.smoothTransition (s.1 1)

theorem weight_mem (s : ExtSimplex 1) : weight s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem continuous_weight : Continuous weight :=
  Real.smoothTransition.continuous.comp ((continuous_apply 1).comp continuous_subtype_val)

theorem weight_zero : weight (ExtSimplex.vertex 0) = 0 := by
  simp [weight, ExtSimplex.vertex]

theorem weight_one : weight (ExtSimplex.vertex 1) = 1 := by
  simp [weight, ExtSimplex.vertex]

section Intervals

variable {k : ℕ} (I J : IntSimplex k 0)

/-- Intervals that move from `I` to `J`. -/
noncomputable def pathInt : IntSimplex k 1 :=
  mix (fun s => s.1 1) (ExtSimplex.isSmooth_coord 1) (still I 1) (still J 1)

theorem pathInt_a (c : Fin (k + 1)) (s : ExtSimplex 1) :
    (pathInt I J).a c s = (1 - weight s) * I.a c pt + weight s * J.a c pt := by
  rw [← still_a I c s, ← still_a J c s]
  rfl

theorem pathInt_b (c : Fin (k + 1)) (s : ExtSimplex 1) :
    (pathInt I J).b c s = (1 - weight s) * I.b c pt + weight s * J.b c pt := by
  rw [← still_b I c s, ← still_b J c s]
  rfl

theorem spatial_pathInt_zero : (pathInt I J).spatial (fun _ : Fin 1 => 0) = I := by
  have hs : ∀ s : ExtSimplex 0, ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) s =
      ExtSimplex.vertex 0 := fun s => (congrArg _ (Subsingleton.elim s pt)).trans
        (ExtSimplex.map_vertex _ _)
  ext c s
  · rw [IntSimplex.spatial_a, hs, pathInt_a, weight_zero, Subsingleton.elim s pt]
    ring
  · rw [IntSimplex.spatial_b, hs, pathInt_b, weight_zero, Subsingleton.elim s pt]
    ring

theorem spatial_pathInt_one : (pathInt I J).spatial (fun _ : Fin 1 => 1) = J := by
  have hs : ∀ s : ExtSimplex 0, ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) s =
      ExtSimplex.vertex 1 := fun s => (congrArg _ (Subsingleton.elim s pt)).trans
        (ExtSimplex.map_vertex _ _)
  ext c s
  · rw [IntSimplex.spatial_a, hs, pathInt_a, weight_one, Subsingleton.elim s pt]
    ring
  · rw [IntSimplex.spatial_b, hs, pathInt_b, weight_one, Subsingleton.elim s pt]
    ring

variable {I J}

/-- The moving intervals stay in all intervals that contain both ends. -/
theorem pathInt_mem {Î : IntSimplex k 0}
    (hI : ∀ c, Icc (I.a c pt) (I.b c pt) ⊆ Icc (Î.a c pt) (Î.b c pt))
    (hJ : ∀ c, Icc (J.a c pt) (J.b c pt) ⊆ Icc (Î.a c pt) (Î.b c pt)) (c : Fin (k + 1))
    (s : ExtSimplex 1) : Î.a c pt ≤ (pathInt I J).a c s ∧ (pathInt I J).b c s ≤ Î.b c pt := by
  have hI := (Icc_subset_Icc_iff (I.lt c pt).le).1 (hI c)
  have hJ := (Icc_subset_Icc_iff (J.lt c pt).le).1 (hJ c)
  have hs := weight_mem s
  rw [pathInt_a, pathInt_b]
  constructor <;> nlinarith [hs.1, sub_nonneg.2 hs.2]

end Intervals

section Steps

variable {f v : ((PBordStr F E n d).obj K) _⦋0⦌}

/-- A family of pullbacks over the interval joins its ends. -/
theorem IsPlanePull.exists_vertex (hpq : (q : ℕ) = p + 1) (hq : (K.unop q).len = 0)
    (hε : IsField f q ε) {I : IntSimplex (K.unop p).len 1} {J : IntSimplex (K.unop q).len 1}
    {G : ℝ → ℝ → ExtSimplex 1 → ℝ} {H : ℝ → ExtSimplex 1 → ℝ} {N : ℝ → ℝ → ExtSimplex 1 → ℝ × ℝ}
    (h : IsPlanePull (f.1.1 p) (f.1.1 q) I J G H N)
    (hv : IsPlaneVertex p q ε f v (I.spatial fun _ => 0) (J.spatial fun _ => 0)
      (fun x y => G x y (ExtSimplex.vertex 0)) (H · (ExtSimplex.vertex 0))
      fun x y => N x y (ExtSimplex.vertex 0)) :
    ∃ w : ((PBordStr F E n d).obj K) _⦋0⦌, IsPlaneVertex p q ε f w (I.spatial fun _ => 1)
      (J.spatial fun _ => 1) (fun x y => G x y (ExtSimplex.vertex 1)) (H · (ExtSimplex.vertex 1))
        (fun x y => N x y (ExtSimplex.vertex 1)) ∧ SSet.π₀.mk v = SSet.π₀.mk w := by
  obtain ⟨e, he⟩ := h.exists_family hpq hq hε
  exact ⟨_, he 1, mk_eq_mk_of_family e ((he 0).eq hv) rfl⟩

/-- **Moving intervals**: the pullbacks along the same map of the plane, with different intervals,
are in one component if the map pulls back to larger intervals too. -/
theorem exists_intervals (hpq : (q : ℕ) = p + 1) (hq : (K.unop q).len = 0) (hε : IsField f q ε)
    {Î I I' : IntSimplex (K.unop p).len 0} {Ĵ J J' : IntSimplex (K.unop q).len 0}
    {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {N : ℝ → ℝ → ℝ × ℝ}
    (h : IsPlanePull (f.1.1 p) (f.1.1 q) Î Ĵ (fun x y _ => G x y) (fun y _ => H y)
      fun x y _ => N x y)
    (hI : ∀ c, Icc (I.a c pt) (I.b c pt) ⊆ Icc (Î.a c pt) (Î.b c pt))
    (hI' : ∀ c, Icc (I'.a c pt) (I'.b c pt) ⊆ Icc (Î.a c pt) (Î.b c pt))
    (hJ : ∀ c, Icc (J.a c pt) (J.b c pt) ⊆ Icc (Ĵ.a c pt) (Ĵ.b c pt))
    (hJ' : ∀ c, Icc (J'.a c pt) (J'.b c pt) ⊆ Icc (Ĵ.a c pt) (Ĵ.b c pt))
    (hv : IsPlaneVertex p q ε f v I J G H N) :
    ∃ w : ((PBordStr F E n d).obj K) _⦋0⦌, IsPlaneVertex p q ε f w I' J' G H N ∧
      SSet.π₀.mk v = SSet.π₀.mk w := by
  have hbox : ∀ s, ∀ z ∈ planarBox (pathInt I I') (pathInt J J') s, z ∈ planarBox Î Ĵ pt :=
    fun s z hz => ⟨⟨(pathInt_mem hI hI' 0 s).1.trans_lt hz.1.1,
      hz.1.2.trans_le (pathInt_mem hI hI' _ s).2⟩, ⟨(pathInt_mem hJ hJ' 0 s).1.trans_lt hz.2.1,
      hz.2.2.trans_le (pathInt_mem hJ hJ' _ s).2⟩⟩
  have hcut : ∀ {k : ℕ} {Î I I' : IntSimplex k 0},
      (∀ c, Icc (I.a c pt) (I.b c pt) ⊆ Icc (Î.a c pt) (Î.b c pt)) →
      (∀ c, Icc (I'.a c pt) (I'.b c pt) ⊆ Icc (Î.a c pt) (Î.b c pt)) →
      ∀ s, cuts (pathInt I I') s ⊆ cuts Î pt := fun hI hI' s => iUnion_mono fun c =>
    Icc_subset_Icc (pathInt_mem hI hI' c s).1 (pathInt_mem hI hI' c s).2
  have h' : IsPlanePull (f.1.1 p) (f.1.1 q) (pathInt I I') (pathInt J J') (fun x y _ => G x y)
      (fun y _ => H y) fun x y _ => N x y := by
    refine ⟨?_, ?_, ?_, fun s z hz => h.box pt z (hbox s z hz), fun s z hz hz' =>
      h.cut pt z (hbox s z hz) (hcut hI hI' s hz'), fun s z hz => (h.move pt z (hbox s z hz)).imp id
        fun h => h.imp id fun h => ⟨fun h' => h.1 (hcut hJ hJ' s h'), h.2⟩,
      fun s z hz => h.injective pt z (hbox s z hz)⟩
    · obtain ⟨g, hg, hgG⟩ := h.smooth_fst
      exact ⟨fun e => g (e.1, e.2.1, pt.1), hg.comp (by fun_prop), fun x y _ => hgG x y pt⟩
    · obtain ⟨g, hg, hgH⟩ := h.smooth_snd
      exact ⟨fun e => g (e.1, pt.1), hg.comp (by fun_prop), fun y _ => hgH y pt⟩
    · exact h.continuous.comp (f := fun z : ℝ × ℝ × ExtSimplex 1 => (z.1, z.2.1, pt)) (by fun_prop)
  have := h'.exists_vertex (v := v) hpq hq hε
  simp only [spatial_pathInt_zero, spatial_pathInt_one] at this
  exact this hv

end Steps

end AdditionalLemmas

/-
The compatibility condition on the labels of an orbifold datum.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.MirrorDual
import Canon.Lemmas.OrientedStratified.LineProduct
import Canon.Lemmas.OrientedStratified.MarkedCircle

/-!
# Compatible labels

The labels `A_n, …, A_1` and `A_0^+`, `A_0^-` of an orbifold datum have to be compatible with the
adjacency maps: the sphere that these assign to a label is the dual of the boundary of a simplex,
decorated by the labels of the higher dimensions. For the two labels of points the simplices have
the two orientations. Then `A` decorates the duals of all triangulations with smooth strata.

## Main definition

* `DefectTQFT.DualLabels.IsCompatible`

## Main result

* `DefectTQFT.DualLabels.IsCompatible.hasDualModels`
-/

open Set Topology OrientedStratified SignedModel

noncomputable section

universe u v

namespace DefectTQFT

/-- The sphere that the adjacency maps `F` assign to each of the labels `a` is the dual of the
boundary of a simplex, decorated by the labels of the higher dimensions. -/
def HasDualSpheres (s : ℤˣ) : (n : ℕ) → {L : Fin (n + 1) → Type u} →
    (adjacencyLevel.{u} n).Maps L → (∀ i, L i) → Prop
  | 0, _, _, _ => True
  | n + 1, _, F, a => HasDualSpheres s n F.1 (fun i => a i.succ) ∧
      (F.2.1 (a 0) 1).IsDual s (fun i => a i.succ) 1

/-- Some neighbourhood in `N` with labels in `Λ` is isomorphic to the one around the origin in the
strata `S` of `ℝ^n`. -/
def IsModelledWith {n : ℕ} {L : Fin (n + 1) → Type v} (N : Set (Decorated fullSpace L (Euc n)))
    (Λ : Set (Σ i, L i)) (S : Stratification fullSpace n (Euc n)) : Prop :=
  ∃ T ∈ N, (∀ y, T.label y ∈ Λ) ∧ ∃ f : Euc n → Euc n, IsOpenEmbedding f ∧ 0 ∈ range f ∧
    ∀ y, T.IsOrientedIsoAt S f y

section

variable {n : ℕ} {s : ℤˣ} {L : Fin (n + 2) → Type u} {F : (adjacencyLevel.{u} (n + 1)).Maps L}
  {a : ∀ i : Fin (n + 1), L i.succ}

/-- The cone over the dual of the boundary of a simplex. -/
theorem isModelledWith_of_isDual {x : L 0} {ε : ℤˣ} (h : (F.2.1 x ε).IsDual s a ε) :
    IsModelledWith ((adjacencyLevel (n + 1)).models F)
      (insert ⟨0, x⟩ (range fun i => ⟨i.succ, a i⟩)) (fanStrata s le_rfl ε) := by
  obtain ⟨p, hp, hS, hc, hε⟩ := h
  obtain ⟨B, hB⟩ := isOrientedIsoAt_cone_fan hp hε
  refine ⟨(dualSphere s a hp).cone x ε, Or.inr ⟨x, ε, ⟨_, hS⟩, hc, rfl⟩, fun y => ?_, B,
    B.toHomeomorph.isOpenEmbedding, ⟨0, map_zero B⟩, hB⟩
  by_cases hy : y = 0
  · exact Or.inl (dif_pos hy)
  · have h1 : ((dualSphere s a hp).cone x ε).label y =
        Decorated.raise ((dualSphere s a hp).label (direction y hy)) := dif_neg hy
    exact Or.inr ⟨_, h1.symm⟩

/-- The product with the line. -/
theorem IsModelledWith.lineCylinder {k : ℕ} {hk : k ≤ n} {σ : ℤˣ}
    (h : IsModelledWith ((adjacencyLevel n).models F.1) (range fun i => ⟨i, a i⟩)
      (fanStrata s hk σ)) :
    IsModelledWith ((adjacencyLevel (n + 1)).models F) (range fun i => ⟨i.succ, a i⟩)
      (fanStrata s (hk.trans n.le_succ) σ) := by
  obtain ⟨T, hT, ha, f, hf, ⟨z, hz⟩, hi⟩ := h
  refine ⟨T.lineCylinder, Or.inl ⟨T, hT, rfl⟩, fun y => ?_, fun y =>
    Manifold.Orientation.snocEuclidean n (f (eucProdHomeomorph n y).1, (eucProdHomeomorph n y).2),
    ?_, ⟨(eucProdHomeomorph n).symm (z, ⟨0, trivial⟩), ?_⟩, fun y => ?_⟩
  · obtain ⟨i, hi⟩ := ha (eucProdHomeomorph n y).1
    exact ⟨i, congrArg Decorated.raise hi⟩
  · exact (Manifold.Orientation.snocEuclidean n).toHomeomorph.isOpenEmbedding.comp
      ((hf.prodMap (Homeomorph.Set.univ ℝ).isOpenEmbedding).comp
        (eucProdHomeomorph n).isOpenEmbedding)
  · simp only [Homeomorph.apply_symm_apply, hz]
    exact map_zero (Manifold.Orientation.snocEuclidean n)
  · exact ((Stratification.isOrientedIsoAt_comap T.prodLine _
      (eucProdHomeomorph n).isOpenEmbedding y).comp (Stratification.IsOrientedIsoAt.prodLine
        (hi (eucProdHomeomorph n y).1) (eucProdHomeomorph n y).2)).comp
          (isOrientedIsoAt_fan_prodLine hk σ _)

end

/-- The neighbourhoods in duals of triangulations are models. -/
theorem HasDualSpheres.isModelledWith {n : ℕ} {s : ℤˣ} {L : Fin (n + 1) → Type u}
    {F : (adjacencyLevel.{u} n).Maps L} {a : ∀ i, L i} (h : HasDualSpheres s n F a) {k : ℕ}
    (hk : k ≤ n) (σ : ℤˣ) :
    IsModelledWith ((adjacencyLevel n).models F) (range fun i => ⟨i, a i⟩) (fanStrata s hk σ) := by
  induction n generalizing k with
  | zero =>
    exact ⟨(fanStrata s hk σ).decorate a, isTopOriented_ofLargest (isTransverseAt_fan hk _),
      fun y => ⟨_, rfl⟩, id, .id, ⟨0, rfl⟩, fun y => Stratification.isOrientedIsoAt_id _ y⟩
  | succ n ih =>
    rcases hk.lt_or_eq with hk' | rfl
    · obtain ⟨T, hT, ha, hf⟩ := (ih h.1 (Nat.le_of_lt_succ hk')).lineCylinder
      exact ⟨T, hT, fun y => let ⟨i, hi⟩ := ha y; ⟨i.succ, hi⟩, hf⟩
    · have h2 : (F.2.1 (a 0) σ).IsDual s (fun i => a i.succ) σ := by
        rcases Int.units_eq_one_or σ with rfl | rfl
        exacts [h.2, h.2.of_isReverse (F.2.2 _)]
      obtain ⟨T, hT, ha, hf⟩ := isModelledWith_of_isDual h2
      exact ⟨T, hT, fun y => (ha y).elim (fun h => ⟨0, h.symm⟩) fun ⟨i, h⟩ => ⟨i.succ, h⟩, hf⟩

variable {m : ℕ} {L : Fin (m + 2) → Type u}

/-- **Compatibility** of the labels of an orbifold datum with the adjacency maps `F`: the sphere
that `F` assigns to `A_j` is the dual of the boundary of a simplex, its `i`-strata having the label
`A_(i+j+1)`; for `A_0^+` the simplex has the positive orientation, for `A_0^-` the negative one. The
strata of the duals are oriented by the rule that first the stratum, then the simplex have the
orientation of the manifold. -/
def DualLabels.IsCompatible (A : DualLabels L)
    (F : (adjacencyLevel.{u} (m + 1)).Maps L) : Prop :=
  HasDualSpheres ((-1) ^ m) m F.1 A.label ∧ (F.2.1 A.pos 1).IsDual ((-1) ^ m) A.label 1 ∧
    (F.2.1 A.neg (-1)).IsDual ((-1) ^ m) A.label (-1)

theorem DualLabels.labelAt_eq_succ (A : DualLabels L) {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ}
    {X : Type v} [TopologicalSpace X] {S : Stratification C n X} {x : X} {j : ℕ}
    (hx : x ∈ S.stratum j) {i : Fin (m + 1)} (h : j + (m + 1 - n) = i + 1) :
    A.labelAt S x = ⟨i.succ, A.label i⟩ := by
  rw [labelAt, S.stratum_unique (S.mem_stratum_dimAt x) hx, h]
  exact dif_pos i.2

theorem DualLabels.labelAt_eq_zero (A : DualLabels L) {C : ∀ j, Set (Fin j → ℝ)}
    {X : Type v} [TopologicalSpace X] {S : Stratification C (m + 1) X} {x : X}
    (hx : x ∈ S.stratum 0) :
    A.labelAt S x = ⟨0, if S.pointSign x = 1 then A.pos else A.neg⟩ := by
  rw [labelAt, S.stratum_unique (S.mem_stratum_dimAt x) hx, Nat.sub_self]
  rfl

theorem DualLabels.isLabelledAt_toHalf {A : DualLabels L}
    {F : (adjacencyLevel.{u} (m + 1)).Maps L} {Λ : Set (Σ i, L i)}
    {S : Stratification fullSpace (m + 1) (Euc (m + 1))}
    (h : IsModelledWith ((adjacencyLevel (m + 1)).models F) Λ S)
    (hΛ : ∀ c ∈ Λ, ∀ y ∈ S.stratum c.1, A.labelAt S.toHalf y = c) :
    S.toHalf.IsLabelledAt (bordModels F) (A.labelAt S.toHalf) 0 := by
  obtain ⟨T, hT, ha, f, hf, h0, hi⟩ := h
  exact ⟨_, ⟨T, hT, rfl⟩, f, hf, h0, fun y => ⟨(hi y).toHalf, hΛ _ (ha y) _
    ((Stratification.mem_stratum_iff (hi y).2.1.self_of_nhds _).2 (T.mem_stratum y))⟩⟩

/-- Compatible labels decorate the duals of triangulations. -/
theorem DualLabels.IsCompatible.hasDualModels {A : DualLabels L}
    {F : (adjacencyLevel.{u} (m + 1)).Maps L} (h : A.IsCompatible F) : A.HasDualModels F where
  closed {k} hk σ := by
    obtain ⟨T, hT, ha, f, hf, h0, hi⟩ := h.1.isModelledWith hk σ
    refine ⟨_, ⟨T, hT, rfl⟩, f, hf, h0, fun y => ⟨hi y, ?_⟩⟩
    obtain ⟨i, hy⟩ := ha y
    have h1 := (Stratification.mem_stratum_iff (hi y).2.1.self_of_nhds i).2 (by
      have := T.mem_stratum y
      rwa [← hy] at this)
    exact (A.labelAt_eq_succ h1 (by simp)).trans (congrArg Decorated.raise hy)
  bord {k} hk σ := by
    have h1 {k : ℕ} {hk : k ≤ m + 1} (i : Fin (m + 1)) (y)
        (hy : y ∈ (fanStrata ((-1) ^ m) hk σ).stratum i.succ) :
        A.labelAt (fanStrata ((-1) ^ m) hk σ).toHalf y = ⟨i.succ, A.label i⟩ :=
      A.labelAt_eq_succ (S := (fanStrata _ hk σ).toHalf) hy (by simp)
    rcases hk.lt_or_eq with hk' | rfl
    · refine DualLabels.isLabelledAt_toHalf
        (h.1.isModelledWith (Nat.le_of_lt_succ hk') σ).lineCylinder ?_
      rintro _ ⟨i, rfl⟩ y hy
      exact h1 i y hy
    · have h2 : (F.2.1 (if σ = 1 then A.pos else A.neg) σ).IsDual ((-1) ^ m) A.label σ := by
        rcases Int.units_eq_one_or σ with rfl | rfl
        exacts [h.2.1, h.2.2]
      refine DualLabels.isLabelledAt_toHalf (isModelledWith_of_isDual h2) ?_
      rintro _ (rfl | ⟨i, rfl⟩) y hy
      · refine (A.labelAt_eq_zero (S := (fanStrata _ le_rfl σ).toHalf) hy).trans ?_
        rw [Stratification.pointSign_toHalf, pointSign_fanStrata hy]
      · exact h1 i y hy

end DefectTQFT

end

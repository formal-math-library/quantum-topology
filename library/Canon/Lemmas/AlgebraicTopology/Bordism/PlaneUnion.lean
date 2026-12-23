import Canon.AlgebraicTopology.Bordism.Unoriented
import Canon.Geometry.Manifold.Instances.Grassmannian.StableTopology.DirectLimit
import Canon.Lemmas.AlgebraicTopology.Bordism.PlaneProjection

/-!
# `BO` as the union of the half-dimensional planes

The planes of dimension `m` in `ℝ^{m ⊕ m}`, each extended by a new direction of the first summand,
exhaust `BO`, with its topology.  The additive inverse of `BO` takes each of them to its orthogonal
complement, the summands exchanged.

## Main results

* `HalfGrassmannian.isSeqUnion_toBO`: `BO` is the increasing union of the half-dimensional planes.
* `HalfGrassmannian.exists_neg`: the additive inverse `BO → BO`.
-/

open Matrix Topology Set Function

noncomputable section

namespace Topology.IsSeqUnion

variable {X : Type*} [TopologicalSpace X] {Xs : ℕ → Type*} [∀ n, TopologicalSpace (Xs n)]
  {ι : ∀ n, Xs n → X} (h : IsSeqUnion Xs ι)

include h

theorem exists_comp_le {m n : ℕ} (hmn : m ≤ n) :
    ∃ u : Xs m → Xs n, Continuous u ∧ ι n ∘ u = ι m := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨id, continuous_id, rfl⟩
  | succ n _ ih =>
    obtain ⟨u, hu, e⟩ := ih
    obtain ⟨v, hv, f⟩ := h.exists_comp n
    exact ⟨v ∘ u, hv.comp hu, by rw [← comp_assoc, f, e]⟩

/-- In an increasing union of compact Hausdorff spaces, these spaces are closed subspaces. -/
theorem isClosedEmbedding [∀ n, CompactSpace (Xs n)] [∀ n, T2Space (Xs n)] (n : ℕ) :
    IsClosedEmbedding (ι n) := by
  refine .of_continuous_injective_isClosedMap (h.continuous n) (h.injective n) fun C hC =>
    ⟨(h.isOpen_iff _).2 fun m => ?_⟩
  obtain ⟨u, hu, e⟩ := h.exists_comp_le (le_max_left m n)
  obtain ⟨v, hv, f⟩ := h.exists_comp_le (le_max_right m n)
  have : ι m ⁻¹' (ι n '' C)ᶜ = (u ⁻¹' (v '' C))ᶜ := by
    rw [← e, ← f, image_comp, preimage_compl, preimage_comp, (h.injective _).preimage_image]
  exact this ▸ ((hC.isCompact.image hv).isClosed.preimage hu).isOpen_compl

end Topology.IsSeqUnion

namespace HalfGrassmannian

variable {m : ℕ}

theorem ofEuclidean_eq_sum (k : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    RealInfinity.ofEuclidean k x = ∑ i : Fin k, x i • RealInfinity.unitVector i :=
  (Finsupp.sum_fintype _ _ fun _ => Finsupp.single_zero _).trans
    (Finset.sum_congr rfl fun _ _ => (Finsupp.smul_single_one _ _).symm)

theorem shift_unitVector (i : ℕ) :
    RealInfinity.shift (RealInfinity.unitVector i) = RealInfinity.unitVector (i + 1) :=
  Finsupp.mapDomain_single

theorem ofEuclidean_snocSum (v : EuclideanSpace ℝ (Fin (m + m))) (s : ℝ) :
    RealInfinity.ofEuclidean (m + 1 + (m + 1))
        (WithLp.toLp 2 (snocSum (v ∘ rowEquiv m) s 0 ∘ (rowEquiv (m + 1)).symm)) =
      s • RealInfinity.unitVector 0 + RealInfinity.shift (RealInfinity.ofEuclidean (m + m) v) := by
  have h (i : Fin m) : m - (i + 1 : ℕ) + 1 = m - i := by omega
  rw [ofEuclidean_eq_sum, ofEuclidean_eq_sum, ← (rowEquiv (m + 1)).sum_comp,
    ← (rowEquiv m).sum_comp, map_sum]
  simp [Fin.sum_univ_castSucc, snocSum, shift_unitVector, rowEquiv, h, add_assoc, add_left_comm]

theorem toBO_symm_stab (B : StableBO) (P : HalfGrassmannian m) :
    Grassmannian.toBO ((planeHomeomorph (m + 1)).symm (stab m P)) =
      B.stab m (Grassmannian.toBO ((planeHomeomorph m).symm P)) := by
  obtain ⟨X, rfl⟩ := (planeHomeomorph m).surjective P
  obtain ⟨Y, hY⟩ := (planeHomeomorph (m + 1)).surjective (stab m (planeHomeomorph m X))
  rw [← hY, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  have key (v : EuclideanSpace ℝ (Fin (m + m))) (hv : v ∈ X.1) (s : ℝ) :
      s • RealInfinity.unitVector 0 + RealInfinity.shift (RealInfinity.ofEuclidean (m + m) v) ∈
        (Grassmannian.toBO Y).1 := by
    refine ⟨_, (mem_iff_ofPlane_mulVec Y _).2 ?_, ofEuclidean_snocSum v s⟩
    have e : (ofPlane Y).1 = stabMatrix (ofPlane X).1 := congrArg Subtype.val hY
    have e' : (snocSum (v ∘ rowEquiv m) s 0 ∘ (rowEquiv (m + 1)).symm) ∘ rowEquiv (m + 1) =
        snocSum (v ∘ rowEquiv m) s 0 := funext fun i => by simp
    rw [e, e', stabMatrix_mulVec, (mem_iff_ofPlane_mulVec X v).1 hv]
  have hfin (n : ℕ) (Z : Grassmannian ℝ RealInfinity n) : Module.finrank ℝ Z.1 = n :=
    Module.finrank_eq_of_rank_eq Z.2
  have : FiniteDimensional ℝ (Grassmannian.toBO Y).1 :=
    .of_finrank_pos ((hfin _ _).trans_gt m.succ_pos)
  refine Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_ ((hfin _ _).trans (hfin _ _).symm)).symm
  rw [B.stab_apply]
  refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) ?_
  · have h := key 0 X.1.zero_mem 1
    rwa [one_smul, map_zero, map_zero, add_zero] at h
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h := key v hv 0
    rwa [zero_smul, zero_add] at h

theorem unitVector_mem_range {i k : ℕ} (h : i < k) :
    RealInfinity.unitVector i ∈ LinearMap.range (RealInfinity.ofEuclidean k) :=
  ⟨EuclideanSpace.single ⟨i, h⟩ 1, by simp [ofEuclidean_eq_sum]⟩

theorem shift_mem_range {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    RealInfinity.shift (RealInfinity.ofEuclidean k x) ∈
      LinearMap.range (RealInfinity.ofEuclidean (k + 1)) := by
  rw [ofEuclidean_eq_sum, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul, shift_unitVector]
  exact Submodule.smul_mem _ _ (unitVector_mem_range (by omega))

/-- The map `BO(n) → BO(n + j)`, which takes planes in `ℝ^k` to planes in `ℝ^{k + j}`. -/
theorem exists_stab (B : StableBO) (n j : ℕ) :
    ∃ s : C(Grassmannian ℝ RealInfinity n, Grassmannian ℝ RealInfinity (n + j)),
      (∀ X, B.incl (n + j) (s X) = B.incl n X) ∧
      ∀ X k, X.1 ≤ LinearMap.range (RealInfinity.ofEuclidean k) →
        (s X).1 ≤ LinearMap.range (RealInfinity.ofEuclidean (k + j)) := by
  induction j with
  | zero => exact ⟨.id _, fun _ => rfl, fun _ _ h => h⟩
  | succ j ih =>
    obtain ⟨s, h₁, h₂⟩ := ih
    refine ⟨(B.stab (n + j)).comp s, fun X => (B.incl_stab _ _).trans (h₁ X), fun X k h => ?_⟩
    refine (B.stab_apply _ _).trans_le
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (unitVector_mem_range (by omega))) ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := h₂ X k h hx
    exact shift_mem_range y

/-- The half-dimensional planes in `BO`. -/
def toBO (B : StableBO) (m : ℕ) : C(HalfGrassmannian m, B.space) :=
  (B.incl m).comp ⟨fun P => Grassmannian.toBO ((planeHomeomorph m).symm P),
    ((Grassmannian.isSeqColimit_toBO m).continuous _).comp (planeHomeomorph m).symm.continuous⟩

theorem toBO_stab (B : StableBO) (P : HalfGrassmannian m) :
    toBO B (m + 1) (stab m P) = toBO B m P :=
  (congrArg (B.incl (m + 1)) (toBO_symm_stab B P)).trans (B.incl_stab m _)

/-- `BO` is the increasing union of the half-dimensional planes. -/
theorem isSeqUnion_toBO (B : StableBO) : IsSeqUnion HalfGrassmannian fun m => toBO B m := by
  have key (n k : ℕ) :
      ∃ g : C(Grassmannian ℝ (EuclideanSpace ℝ (Fin k)) n, HalfGrassmannian (n + k)),
        ∀ X, toBO B (n + k) (g X) = B.incl n (Grassmannian.toBO X) := by
    obtain ⟨s, h₁, h₂⟩ := exists_stab B n k
    have h (X : Grassmannian ℝ (EuclideanSpace ℝ (Fin k)) n) :
        ∃ Y : Grassmannian ℝ (EuclideanSpace ℝ (Fin (n + k + (n + k)))) (n + k),
          Grassmannian.toBO Y = s (Grassmannian.toBO X) :=
      Grassmannian.range_toBO_mono (by omega) ((Grassmannian.mem_range_toBO_iff _).2
        (h₂ _ k ((Grassmannian.mem_range_toBO_iff _).1 (mem_range_self X))))
    choose g hg using h
    have h' := Grassmannian.isSeqColimit_toBO (n + k)
    have (l : ℕ) := Grassmannian.compactSpace_of_finiteDimensional
      (W := EuclideanSpace ℝ (Fin l)) (n + k)
    have (l : ℕ) := Grassmannian.t2Space_of_finiteDimensional
      (W := EuclideanSpace ℝ (Fin l)) (n + k)
    have hc : Continuous g := (h'.isClosedEmbedding _).continuous_iff.2 <|
      (s.continuous.comp ((Grassmannian.isSeqColimit_toBO n).continuous k)).congr fun X =>
        (hg X).symm
    refine ⟨⟨fun X => planeHomeomorph _ (g X), (planeHomeomorph _).continuous.comp hc⟩, fun X => ?_⟩
    refine (congrArg (fun Y => B.incl (n + k) (Grassmannian.toBO Y))
      ((planeHomeomorph _).symm_apply_apply (g X))).trans ?_
    exact (congrArg (B.incl (n + k)) (hg X)).trans (h₁ _)
  refine ⟨fun m => (B.incl_injective m).comp ((Grassmannian.toBO_injective _ _).comp
    (planeHomeomorph m).symm.injective), fun m => ⟨stab m, (stab m).continuous,
      funext fun P => toBO_stab B P⟩, fun y => ?_, fun U => ⟨fun hU m =>
      hU.preimage (toBO B m).continuous, fun hU => (B.isOpen_iff U).2 fun n =>
        ((Grassmannian.isSeqColimit_toBO n).isOpen_iff _).2 fun k => ?_⟩⟩
  · obtain ⟨n, L, rfl⟩ := B.exhaustive y
    obtain ⟨k, X, rfl⟩ := (Grassmannian.isSeqColimit_toBO n).exists_eq L
    exact ⟨n + k, _, (key n k).choose_spec X⟩
  · obtain ⟨g, hg⟩ := key n k
    have : Grassmannian.toBO (k := k) ⁻¹' (B.incl n ⁻¹' U) = g ⁻¹' (toBO B (n + k) ⁻¹' U) := by
      ext X
      rw [mem_preimage, mem_preimage, mem_preimage, mem_preimage, hg]
    exact this ▸ (hU _).preimage g.continuous

theorem exists_toBO_eq (B : StableBO) {m n : ℕ} (h : m ≤ n) (P : HalfGrassmannian m) :
    ∃ Q : HalfGrassmannian n, toBO B n Q = toBO B m P ∧
      toBO B n (compl n Q) = toBO B m (compl m P) := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨P, rfl, rfl⟩
  | succ n _ ih =>
    obtain ⟨Q, h₁, h₂⟩ := ih
    exact ⟨stab n Q, (toBO_stab B Q).trans h₁, by rw [compl_stab, toBO_stab, h₂]⟩

/-- The additive inverse `BO → BO`, `[P] ↦ [P^⊥]`, the summands of `ℝ^{m ⊕ m}` exchanged. -/
theorem exists_neg (B : StableBO) :
    ∃ ν : C(B.space, B.space), ∀ m P, ν (toBO B m P) = toBO B m (compl m P) := by
  have h := isSeqUnion_toBO B
  choose m P hP using h.exists_eq
  have key (n : ℕ) (Q : HalfGrassmannian n) :
      toBO B _ (compl _ (P (toBO B n Q))) = toBO B n (compl n Q) := by
    obtain ⟨P', h₁, h₂⟩ := exists_toBO_eq B (le_max_left _ n) (P (toBO B n Q))
    obtain ⟨Q', h₃, h₄⟩ := exists_toBO_eq B (le_max_right (m (toBO B n Q)) n) Q
    rw [← h₂, ← h₄, h.injective _ ((h₁.trans (hP _)).trans h₃.symm)]
  exact ⟨⟨fun y => toBO B (m y) (compl _ (P y)), h.continuous_iff.2 fun n =>
    ((toBO B n).continuous.comp (compl n).continuous).congr fun Q => (key n Q).symm⟩, key⟩

end HalfGrassmannian

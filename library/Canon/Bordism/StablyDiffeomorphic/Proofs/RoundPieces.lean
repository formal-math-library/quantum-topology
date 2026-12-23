/-
Bordisms realised over regions of Euclidean space in a round model.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.RoundBalls

/-!
# Pieces of a round model

A bordism is realised over a region of `ℝⁿ` when it is a domain of the round model with image the
part over the region and with given parametrisations of its ends.  Such bordisms are determined
up to equivalence, are carried along by maps of `ℝⁿ`, and compose by union of the regions.

## Main definitions

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.Realises M W S a b`.
* `BordismB.HandleCalculus.RoundAlgebra.annulus c r R`.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.Realises.mk_eq_mk`, `map`, `map_neg`, `sum`,
  `relabelIn`,
  `comp`: the calculus.
* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.realises_cylinder_pos`, `realises_cylinder_neg`:
  shells are
  cylinders.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

/-- The closed shell of radii `r` and `R` about `c`. -/
def annulus {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | r ≤ dist x c ∧ dist x c ≤ R}

variable {m n : ℕ} {Y : ClosedOrientedManifold m} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}

namespace RoundModel

/-- The bordism `W` is realised over the region `S`, with ends parametrised by `a` and `b`. -/
def Realises (M : RoundModel n Y o) {A B : ClosedOrientedManifold m} (W : BordismB A B)
    (S : Set (EuclideanSpace ℝ (Fin n))) (a : A.carrier → X) (b : B.carrier → X) : Prop :=
  ∃ ι : W.carrier → X, IsDomain o W ι ∧ range ι = M.proj ⁻¹' S ∧
    (∀ x, ι (W.inEnd x) = a x) ∧ ∀ y, ι (W.outEnd y) = b y

variable {M : RoundModel n Y o} {A B C A' B' : ClosedOrientedManifold m} {W W' : BordismB A B}
  {S S' : Set (EuclideanSpace ℝ (Fin n))} {a : A.carrier → X} {b : B.carrier → X}

/-- Bordisms realised alike are equal in the bordism category. -/
theorem Realises.mk_eq_mk (h : M.Realises W S a b) (h' : M.Realises W' S a b) :
    Hom.mk W = Hom.mk W' := by
  obtain ⟨ι, hι, hr, ha, hb⟩ := h
  obtain ⟨ι', hι', hr', ha', hb'⟩ := h'
  exact Hom.mk_eq_mk (hι.equiv hι' (hr.trans hr'.symm) (fun x => (ha x).trans (ha' x).symm)
    fun y => (hb y).trans (hb' y).symm)

/-- Equal data realise the same. -/
theorem Realises.congr (h : M.Realises W S a b) (hS : S = S') {a' : A.carrier → X}
    {b' : B.carrier → X} (ha : a = a') (hb : b = b') : M.Realises W S' a' b' := by
  subst hS ha hb
  exact h

/-- A map of `ℝⁿ` which is an orientation-preserving open embedding near the region carries it
along. -/
theorem Realises.map (h : M.Realises W S a b)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hS : S ⊆ U)
    (hfi : InjOn f U) (hf : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f v ∧
      (Manifold.Orientation.euclidean n).PreservesAt (Manifold.Orientation.euclidean n) f v) :
    M.Realises W (f '' S) (M.lift f ∘ a) (M.lift f ∘ b) := by
  obtain ⟨ι, hι, hr, ha, hb⟩ := h
  refine ⟨M.lift f ∘ ι, hι.comp_left_on (hU.preimage M.continuous_proj) ?_ (M.injOn_lift hfi)
    fun x hx => ?_, ?_, fun x => congrArg (M.lift f) (ha x), fun y => congrArg (M.lift f) (hb y)⟩
  · rw [hr]
    exact preimage_mono hS
  · exact ⟨M.isLocalDiffeomorphAt_lift (hf _ hx).1,
      M.preservesAt_lift ((hf _ hx).1.mdifferentiableAt (by simp)) (hf _ hx).2⟩
  · rw [range_comp, hr, M.image_lift_preimage hfi hS]

/-- An orientation-reversing open embedding near the region carries the bordism to its
reverse. -/
theorem Realises.map_neg (h : M.Realises W S a b)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hS : S ⊆ U)
    (hfi : InjOn f U) (hf : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f v ∧
      (Manifold.Orientation.euclidean n).PreservesAt (-Manifold.Orientation.euclidean n) f v) :
    M.Realises W.reverse (f '' S) (M.lift f ∘ b) (M.lift f ∘ a) := by
  obtain ⟨ι, hι, hr, ha, hb⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hι.comp_left_on (o₂ := -o) (F := M.lift f)
    (hU.preimage M.continuous_proj) (by rw [hr]; exact preimage_mono hS) (M.injOn_lift hfi)
    fun x hx => ⟨M.isLocalDiffeomorphAt_lift (hf _ hx).1,
        M.preservesAt_neg_lift ((hf _ hx).1.mdifferentiableAt (by simp)) (hf _ hx).2⟩
  refine ⟨M.lift f ∘ ι, ⟨h1, h2, h3, fun w => ?_⟩, ?_, fun y => congrArg (M.lift f) (hb y),
    fun x => congrArg (M.lift f) (ha x)⟩
  · exact Manifold.Orientation.preservesAt_neg_left_iff.2 (h4 w)
  · exact (range_comp (M.lift f) ι).trans (by rw [hr, M.image_lift_preimage hfi hS])

/-- A positive embedding of `ℝⁿ` carries a bordism along. -/
theorem Realises.map_emb (h : M.Realises W S a b)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsEmb (Manifold.Orientation.euclidean n) f) :
    M.Realises W (f '' S) (M.lift f ∘ a) (M.lift f ∘ b) :=
  h.map isOpen_univ (subset_univ _) hf.2.1.injOn fun v _ => ⟨hf.1 v, hf.2.2 v⟩

/-- Bordisms over disjoint regions realise their disjoint union. -/
theorem Realises.sum [T2Space X] {V : BordismB A' B'} {a' : A'.carrier → X}
    {b' : B'.carrier → X} (h : M.Realises W S a b) (h' : M.Realises V S' a' b')
    (hd : Disjoint S S') :
    M.Realises (W.sum V) (S ∪ S') (Sum.elim a a') (Sum.elim b b') := by
  obtain ⟨ι, hι, hr, ha, hb⟩ := h
  obtain ⟨κ, hκ, hr', ha', hb'⟩ := h'
  refine ⟨Sum.elim ι κ, hι.sum hκ (by rw [hr, hr']; exact hd.preimage _),
    (Set.Sum.elim_range _ _).trans (by rw [hr, hr', preimage_union]), fun x => ?_, fun y => ?_⟩
  · rw [inEnd_sum]
    rcases x with x | x
    exacts [ha x, ha' x]
  · rw [outEnd_sum]
    rcases y with y | y
    exacts [hb y, hb' y]

/-- Relabelling the incoming end. -/
theorem Realises.relabelIn (h : M.Realises W S a b)
    (φ : A'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ A.carrier) (hφ : A'.orientation.Preserves A.orientation φ) :
    M.Realises (W.relabelIn φ hφ) S (a ∘ φ) b := by
  obtain ⟨ι, hι, hr, ha, hb⟩ := h
  exact ⟨ι, hι, hr, fun x => ha (φ x), hb⟩

/-- **Realised bordisms compose to the union of the regions.** -/
theorem Realises.comp [T2Space X] [BoundarylessManifold I X] {V : BordismB B C}
    {c : C.carrier → X} (h : M.Realises W S a b) (h' : M.Realises V S' b c)
    {β : ℝ × B.carrier → X} (hβ : IsBand o β) (h0 : ∀ y, β (0, y) = b y)
    (hs : ∀ p, M.proj (β p) ∈ S ↔ p.1 ≤ 0) (hs' : ∀ p, M.proj (β p) ∈ S' ↔ 0 ≤ p.1)
    (hmeet : M.proj ⁻¹' (S ∩ S') ⊆ range b) :
    ∃ U : BordismB A C, (Hom.mk W).comp (Hom.mk V) = Hom.mk U ∧ M.Realises U (S ∪ S') a c := by
  obtain ⟨ι, hι, hr, ha, hb⟩ := h
  obtain ⟨κ, hκ, hr', hb', hc⟩ := h'
  obtain ⟨U, η, hU, hη, hηr, hηi, hηo⟩ := exists_isDomain_comp hι hκ hβ.1 hβ.2.1 hβ.2.2
    (fun p => by rw [hr]; exact hs p) (fun p => by rw [hr']; exact hs' p)
    (fun y => (hb y).trans (h0 y).symm) (fun y => (hb' y).trans (h0 y).symm)
    (by
      rw [hr, hr', ← preimage_inter]
      refine hmeet.trans ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨y, h0 y⟩)
  exact ⟨U, hU, η, hη, by rw [hηr, hr, hr', preimage_union], fun x => (hηi x).trans (ha x),
    fun y => (hηo y).trans (hc y)⟩

variable (M) {γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c : EuclideanSpace ℝ (Fin n)} {s : ℝ}

/-- The place of a band point relative to a round ball. -/
theorem dist_proj_band (hγ : IsRound γ c s) {τ : ℝ} (y : Y.carrier) (hτ : |τ| < 1 / 2) :
    dist (M.proj (M.lift γ (M.collar (τ, y)))) c = s * (1 + τ) := by
  rw [M.proj_lift, hγ.2.1, M.norm_proj_collar (p := (τ, y)) hτ]

/-- The part over a round sphere. -/
theorem range_boundary_round (hγ : IsRound γ c s) (hi : Injective γ) :
    range (M.boundary γ) = M.proj ⁻¹' Metric.sphere c s := by
  rw [M.range_boundary hi, hγ.image_sphere]

/-- The shell between radius `2 s / 3` and `s` is a cylinder, inside first. -/
theorem realises_cylinder_pos (hγe : IsEmb (Manifold.Orientation.euclidean n) γ)
    (hγ : IsRound γ c s) :
    M.Realises (cylinder Y) (annulus c (s * (2 / 3)) s)
      (M.boundary (γ ∘ fun v => (2 / 3 : ℝ) • v)) (M.boundary γ) := by
  let τ : ℝ → ℝ := fun t => (t - 1) / 3
  have hτd : ∀ t, HasDerivAt τ (1 / 3) t := fun t => ((hasDerivAt_id t).sub_const 1).div_const 3
  have hτ : ∀ t ∈ Ioo (-(1 / 4) : ℝ) (5 / 4), |τ t| < 1 / 2 := fun t ht => by
    rw [abs_lt]
    constructor <;> simp only [τ] <;> linarith [ht.1, ht.2]
  obtain ⟨ι, hι, hr, hi, ho⟩ := exists_isDomain_cylinder (L := Y) (o := o)
    (β := fun p : ℝ × Y.carrier => M.lift γ (M.collar (τ p.1, p.2))) (a := -(1 / 4)) (b := 5 / 4)
    (by norm_num) (by norm_num)
    (fun p hp => M.isLocalDiffeomorphAt_band hγe.1 ((contDiff_id.sub contDiff_const).div_const 3)
      (hτd _) (by norm_num) (hτ _ hp))
    (M.injOn_band hγe.2.1 (J := Ioo (-(1 / 4) : ℝ) (5 / 4))
      (fun a _ b _ e => by simp only [τ] at e; linarith) hτ)
    (fun p hp => M.preservesAt_band_pos hγe (hτd _) (by norm_num) (hτ _ hp))
  refine ⟨ι, hι, ?_, fun y => ?_, fun y => ?_⟩
  · rw [hr, M.image_band_eq hγe.2.1 fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
      hτ t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    congr 1
    rw [show {v : EuclideanSpace ℝ (Fin n) | ‖v‖ - 1 ∈ τ '' Icc (0 : ℝ) 1} =
      {v | ‖v‖ ∈ Icc (2 / 3 : ℝ) 1} from ?_, hγ.image_setOf]
    · ext x
      simp only [annulus, mem_ofPred_eq, mem_Icc, le_div_iff₀ hγ.1, div_le_one hγ.1,
        mul_comm s]
    · ext v
      simp only [τ, Set.mem_image, mem_Icc, mem_ofPred_eq]
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, e⟩
        constructor <;> linarith
      · rintro ⟨h0, h1⟩
        exact ⟨3 * ‖v‖ - 2, ⟨by linarith, by linarith⟩, by ring⟩
  · rw [hi, M.collar_eq_boundary _ (by norm_num [τ]), M.lift_boundary]
    norm_num [τ]
  · rw [ho]
    simp only [τ, sub_self, zero_div]
    rfl

/-- The shell between radius `2 s / 3` and `s` of a negative ball is a cylinder, outside
first. -/
theorem realises_cylinder_neg (hγe : IsEmb (-Manifold.Orientation.euclidean n) γ)
    (hγ : IsRound γ c s) :
    M.Realises (cylinder Y) (annulus c (s * (2 / 3)) s) (M.boundary γ)
      (M.boundary (γ ∘ fun v => (2 / 3 : ℝ) • v)) := by
  let τ : ℝ → ℝ := fun t => -t / 3
  have hτd : ∀ t, HasDerivAt τ (-1 / 3) t := fun t => (hasDerivAt_id t).neg.div_const 3
  have hτ : ∀ t ∈ Ioo (-(1 / 4) : ℝ) (5 / 4), |τ t| < 1 / 2 := fun t ht => by
    rw [abs_lt]
    constructor <;> simp only [τ] <;> linarith [ht.1, ht.2]
  obtain ⟨ι, hι, hr, hi, ho⟩ := exists_isDomain_cylinder (L := Y) (o := o)
    (β := fun p : ℝ × Y.carrier => M.lift γ (M.collar (τ p.1, p.2))) (a := -(1 / 4)) (b := 5 / 4)
    (by norm_num) (by norm_num)
    (fun p hp => M.isLocalDiffeomorphAt_band hγe.1 (contDiff_id.neg.div_const 3)
      (hτd _) (by norm_num) (hτ _ hp))
    (M.injOn_band hγe.2.1 (J := Ioo (-(1 / 4) : ℝ) (5 / 4))
      (fun a _ b _ e => by simp only [τ] at e; linarith) hτ)
    (fun p hp => M.preservesAt_band_neg hγe (hτd _) (by norm_num) (hτ _ hp))
  refine ⟨ι, hι, ?_, fun y => ?_, fun y => ?_⟩
  · rw [hr, M.image_band_eq hγe.2.1 fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
      hτ t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    congr 1
    rw [show {v : EuclideanSpace ℝ (Fin n) | ‖v‖ - 1 ∈ τ '' Icc (0 : ℝ) 1} =
      {v | ‖v‖ ∈ Icc (2 / 3 : ℝ) 1} from ?_, hγ.image_setOf]
    · ext x
      simp only [annulus, mem_ofPred_eq, mem_Icc, le_div_iff₀ hγ.1, div_le_one hγ.1,
        mul_comm s]
    · ext v
      simp only [τ, Set.mem_image, mem_Icc, mem_ofPred_eq]
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, e⟩
        constructor <;> linarith
      · rintro ⟨h0, h1⟩
        exact ⟨3 * (1 - ‖v‖), ⟨by linarith, by linarith⟩, by ring⟩
  · rw [hi]
    simp only [τ, neg_zero, zero_div]
    rfl
  · rw [ho, M.collar_eq_boundary _ (by norm_num [τ]), M.lift_boundary]
    norm_num [τ]

end RoundModel

end HandleCalculus.RoundAlgebra

end BordismB

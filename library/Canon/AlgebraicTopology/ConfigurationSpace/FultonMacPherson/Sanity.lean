import Canon.AlgebraicTopology.ConfigurationSpace.FultonMacPherson
import Canon.Models.DiskTwist

open Set Filter Metric Topology Manifold EuclideanSpace
open scoped ENNReal

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝕊" d:max => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

attribute [local instance] Manifold.RealBlowUp.topologicalSpace Manifold.RealBlowUp.chartedSpace

namespace SphereConfigurationSpace

variable {d n : ℕ}

private theorem stereo_left_inv (y : 𝔼 d) : stereoEquator d (stereoEquatorSymm d y) = y :=
  DiskTwist.stereoEquator_stereoEquatorSymm y

private theorem stereo_last_neg {y : 𝔼 d} (hy : ‖y‖ < 1) :
    (stereoEquatorSymm d y : 𝔼 (d + 1)) (Fin.last d) < 0 := by
  simp only [stereoEquatorSymm, PiLp.toLp_apply, Fin.snoc_last]
  exact div_neg_of_neg_of_pos (by nlinarith [norm_nonneg y]) (by positivity)

private theorem stereo_ne_northPole (y : 𝔼 d) : stereoEquatorSymm d y ≠ northPole d :=
  DiskTwist.stereoEquatorSymm_ne_northPole y

/-- The positions `(x_1, …, x_n, ∞)` of a configuration are pairwise distinct (`∞` included). -/
theorem withInfty_injective (c : SphereConfigurationSpace d n) :
    Function.Injective (withInfty c) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact absurd h.symm (c.1 j).2
  · exact absurd h (c.1 i).2
  · exact congrArg some (c.2 (Subtype.ext h))

private theorem eq_neg_one_of_ne_northPole (x : 𝕊 0) (hx : x ≠ northPole 0) :
    (x : 𝔼 1) 0 = -1 := by
  have h1 : ‖(x : 𝔼 1)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_eq_one, Real.norm_eq_abs, sq_abs] at h1
  have hne : (x : 𝔼 1) 0 ≠ 1 := by
    intro h
    apply hx
    apply Subtype.ext
    ext i
    fin_cases i
    simp [northPole, h]
  rcases mul_self_eq_one_iff.1 (show (x : 𝔼 1) 0 * (x : 𝔼 1) 0 = 1 by rw [← pow_two]; exact h1)
    with h | h
  · exact absurd h hne
  · exact h

/-- `S^0 ∖ {∞}` is a single point, so `C_2(S^0, ∞)` is empty. -/
theorem isEmpty_zero_two : IsEmpty (SphereConfigurationSpace 0 2) := by
  refine ⟨fun c => ?_⟩
  have : c.1 0 = c.1 1 := Subtype.ext (Subtype.ext (by
    ext i
    fin_cases i
    exact (eq_neg_one_of_ne_northPole _ (c.1 0).2).trans
      (eq_neg_one_of_ne_northPole _ (c.1 1).2).symm))
  exact absurd (c.2 this) (by decide)

/-- The interior point of `C̄_n(S^d, ∞)` of a configuration. -/
def ofConf (c : SphereConfigurationSpace d n) : FultonMacPherson d n :=
  ⟨fmCoord (withInfty c), subset_closure ⟨c, rfl⟩⟩

/-- In `C̄_n(S^d, ∞)` the label `∞` always sits at the north pole. -/
theorem position_none (p : FultonMacPherson d n) : p.1.1 none = northPole d := by
  have : closure (range fun c : SphereConfigurationSpace d n => fmCoord (withInfty c)) ⊆
      {q | q.1 none = northPole d} :=
    closure_minimal (by rintro _ ⟨c, rfl⟩; exact rfl)
      (isClosed_eq ((continuous_apply none).comp continuous_fst) continuous_const)
  exact this p.2

/-- The direction coordinates of `C̄_n(S^d, ∞)` between distinct labels are unit vectors. -/
theorem norm_direction (p : FultonMacPherson d n) {i j : Option (Fin n)} (hij : i ≠ j) :
    ‖p.1.2.1 i j‖ = 1 := by
  have : closure (range fun c : SphereConfigurationSpace d n => fmCoord (withInfty c)) ⊆
      {q | ‖q.2.1 i j‖ = 1} := by
    refine closure_minimal ?_ (isClosed_eq (by fun_prop) continuous_const)
    rintro _ ⟨c, rfl⟩
    have hne : ((withInfty c j : 𝔼 (d + 1)) - withInfty c i) ≠ 0 :=
      sub_ne_zero.2 fun h => hij (withInfty_injective c (Subtype.ext h)).symm
    simp only [mem_ofPred_eq, fmCoord]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  exact this p.2

/-- `C̄_n(S^d, ∞)` is compact. -/
theorem compactSpace_fultonMacPherson : CompactSpace (FultonMacPherson d n) := by
  have hb : ∀ v : 𝔼 (d + 1), ‖‖v‖⁻¹ • v‖ ≤ 1 := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  let K : Set ((Option (Fin n) → 𝕊 d) × (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
      (Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ≥0∞)) :=
    univ ×ˢ (univ.pi (fun _ => univ.pi fun _ => closedBall 0 1) ×ˢ univ)
  have hK : IsCompact K := isCompact_univ.prod
    ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1).prod
      isCompact_univ)
  have hKc : IsClosed K := isClosed_univ.prod
    ((isClosed_set_pi fun _ _ => isClosed_set_pi fun _ _ => isClosed_closedBall).prod isClosed_univ)
  refine isCompact_iff_compactSpace.1 (hK.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ hKc))
  rintro _ ⟨c, rfl⟩
  exact ⟨trivial, fun i _ j _ => mem_closedBall_zero_iff.2 (hb _), trivial⟩

/-- The degenerate case `d = 0`, `n = 2`: `C̄_2(S^0, ∞)` is empty (`S^0 ∖ {∞}` is a point). -/
theorem isEmpty_fultonMacPherson_zero_two : IsEmpty (FultonMacPherson 0 2) := by
  have := isEmpty_zero_two
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  rw [range_eq_empty, closure_empty] at hx
  exact hx

private theorem isClosed_boundary :
    IsClosed (FultonMacPherson.boundary : Set (FultonMacPherson d n)) := by
  have : (FultonMacPherson.boundary : Set (FultonMacPherson d n)) =
      ⋃ i : Option (Fin n), ⋃ j : {j // j ≠ i}, {p | p.1.1 i = p.1.1 j} := by
    ext p
    simp only [FultonMacPherson.boundary, mem_ofPred_eq, Function.not_injective_iff, mem_iUnion]
    constructor
    · rintro ⟨i, j, h, hij⟩
      exact ⟨i, ⟨j, Ne.symm hij⟩, h⟩
    · rintro ⟨i, ⟨j, hij⟩, h⟩
      exact ⟨i, j, h, Ne.symm hij⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_eq ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))
      ((continuous_apply j.1).comp (continuous_fst.comp continuous_subtype_val))

/-- A face `∂_A` with `|A| ≥ 2` lies in the boundary. -/
theorem face_subset_boundary (A : Finset (Option (Fin n))) (hA : 2 ≤ A.card) :
    FultonMacPherson.face (d := d) A ⊆ FultonMacPherson.boundary :=
  closure_minimal (fun p hp => by
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hA
    exact Function.not_injective_iff.2 ⟨i, j, (hp i j).2 (Or.inr ⟨hi, hj⟩), hij⟩)
    isClosed_boundary

/-- The ambient space of Sinha's coordinates. -/
private abbrev Amb (d n : ℕ) : Type :=
  (Option (Fin n) → 𝕊 d) × (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
    (Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ≥0∞)

/-- Positions: the labels in `A` from `Y'`, the others from `Y`. -/
private def mixPos (A : Finset (Option (Fin n))) (Y Y' : Amb d n) (i : Option (Fin n)) : 𝕊 d :=
  if i ∈ A then Y'.1 i else Y.1 i

/-- Coordinates inside `A` from `Y'`, outside `A` from `Y`, mixed ones from the positions. -/
private def mixCoord (A : Finset (Option (Fin n))) (Y Y' : Amb d n) : Amb d n :=
  (mixPos A Y Y',
    fun i j => if i ∈ A ∧ j ∈ A then Y'.2.1 i j else if i ∉ A ∧ j ∉ A then Y.2.1 i j else
      (fmCoord (mixPos A Y Y')).2.1 i j,
    fun i j k => if i ∈ A ∧ j ∈ A ∧ k ∈ A then Y'.2.2 i j k else
      if i ∉ A ∧ j ∉ A ∧ k ∉ A then Y.2.2 i j k else (fmCoord (mixPos A Y Y')).2.2 i j k)

private theorem mixCoord_fmCoord (A : Finset (Option (Fin n))) (x x' : Option (Fin n) → 𝕊 d) :
    mixCoord A (fmCoord x) (fmCoord x') = fmCoord (fun i => if i ∈ A then x' i else x i) := by
  simp only [mixCoord, mixPos, fmCoord]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i j
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi, hj]
  · funext i j k
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> by_cases hk : k ∈ A <;> simp [hi, hj, hk]

private theorem continuous_mixPos (A : Finset (Option (Fin n))) (i : Option (Fin n)) :
    Continuous fun Z : Amb d n × Amb d n => mixPos A Z.1 Z.2 i := by
  by_cases hi : i ∈ A <;> simp only [mixPos, hi, if_true, if_false] <;> fun_prop

private theorem continuousAt_mixCoord (A : Finset (Option (Fin n))) (Z : Amb d n × Amb d n)
    (hZ : ∀ i k, i ∈ A → k ∉ A → Z.2.1 i ≠ Z.1.1 k) :
    ContinuousAt (fun Z : Amb d n × Amb d n => mixCoord A Z.1 Z.2) Z := by
  have hsep : ∀ i j, i ∈ A → j ∉ A → mixPos A Z.1 Z.2 i ≠ mixPos A Z.1 Z.2 j := by
    intro i j hi hj
    simp only [mixPos, if_pos hi, if_neg hj]
    exact hZ i j hi hj
  have hcv : ∀ i, ContinuousAt (fun Z : Amb d n × Amb d n => (mixPos A Z.1 Z.2 i : 𝔼 (d + 1))) Z :=
    fun i => (continuous_subtype_val.comp (continuous_mixPos A i)).continuousAt
  refine ContinuousAt.prodMk (continuousAt_pi.2 fun i => (continuous_mixPos A i).continuousAt)
    (ContinuousAt.prodMk ?_ ?_)
  · refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    by_cases h1 : i ∈ A ∧ j ∈ A
    · simp only [if_pos h1]
      fun_prop
    by_cases h2 : i ∉ A ∧ j ∉ A
    · simp only [if_neg h1, if_pos h2]
      fun_prop
    simp only [if_neg h1, if_neg h2, fmCoord]
    have hne : mixPos A Z.1 Z.2 j ≠ mixPos A Z.1 Z.2 i := by
      by_cases hi : i ∈ A
      · exact (hsep i j hi fun hj => h1 ⟨hi, hj⟩).symm
      · exact hsep j i (by_contra fun hj => h2 ⟨hi, hj⟩) hi
    have hv : ((mixPos A Z.1 Z.2 j : 𝔼 (d + 1)) - mixPos A Z.1 Z.2 i) ≠ 0 :=
      sub_ne_zero.2 fun h => hne (Subtype.ext h)
    have hc := (hcv j).sub (hcv i)
    exact (hc.norm.inv₀ (norm_ne_zero_iff.2 hv)).smul hc
  · refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ?_
    by_cases h1 : i ∈ A ∧ j ∈ A ∧ k ∈ A
    · simp only [if_pos h1]
      fun_prop
    by_cases h2 : i ∉ A ∧ j ∉ A ∧ k ∉ A
    · simp only [if_neg h1, if_pos h2]
      fun_prop
    simp only [if_neg h1, if_neg h2, fmCoord]
    have hne : mixPos A Z.1 Z.2 i ≠ mixPos A Z.1 Z.2 j ∨
        mixPos A Z.1 Z.2 i ≠ mixPos A Z.1 Z.2 k := by
      by_cases hi : i ∈ A
      · by_cases hj : j ∈ A
        · exact Or.inr (hsep i k hi fun hk => h1 ⟨hi, hj, hk⟩)
        · exact Or.inl (hsep i j hi hj)
      · by_cases hj : j ∈ A
        · exact Or.inl (hsep j i hj hi).symm
        · exact Or.inr (hsep k i (by_contra fun hk => h2 ⟨hi, hj, hk⟩) hi).symm
    have he : ∀ a b, ContinuousAt
        (fun Z : Amb d n × Amb d n => edist (mixPos A Z.1 Z.2 a) (mixPos A Z.1 Z.2 b)) Z :=
      fun a b => ((continuous_mixPos A a).edist (continuous_mixPos A b)).continuousAt
    exact ENNReal.Tendsto.div (he i j)
      (hne.imp (fun h => (edist_pos.2 h).ne') fun h => (edist_pos.2 h).ne') (he i k)
      (Or.inl (edist_ne_top _ _))

private theorem mixCoord_mem_range (A : Finset (Option (Fin n)))
    (c c' : SphereConfigurationSpace d n)
    (h : ∀ i k, i ∈ A → k ∉ A → withInfty c' i ≠ withInfty c k) :
    mixCoord A (fmCoord (withInfty c)) (fmCoord (withInfty c')) ∈
      range fun c : SphereConfigurationSpace d n => fmCoord (withInfty c) := by
  rw [mixCoord_fmCoord]
  set m : Option (Fin n) → 𝕊 d := fun i => if i ∈ A then withInfty c' i else withInfty c i
  have hm : Function.Injective m := by
    intro i j hij
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
      simp only [m, hi, hj, if_true, if_false] at hij
    · exact withInfty_injective c' hij
    · exact absurd hij (h i j hi hj)
    · exact absurd hij.symm (h j i hj hi)
    · exact withInfty_injective c hij
  have hm_none : m none = northPole d := by
    by_cases h : none ∈ A <;> simp only [m, h, if_true, if_false] <;> rfl
  have hm_some : ∀ k, m (some k) ≠ northPole d := fun k =>
    hm_none ▸ hm.ne (Option.some_ne_none k)
  refine ⟨⟨fun k => ⟨m (some k), hm_some k⟩, fun k l hkl =>
    Option.some_injective _ (hm (congrArg Subtype.val hkl))⟩, ?_⟩
  show fmCoord (withInfty _) = fmCoord m
  congr 1
  funext o
  rcases o with _ | k
  · exact hm_none.symm
  · rfl

/-- A point of `C̄_n(S^d, ∞)` whose positions collide on a block `A` lies in the closure of the
points whose positions coincide exactly on `A`: keep `A` from `p`, take the rest from nearby
interior points. -/
private theorem mem_closure_pattern {A : Finset (Option (Fin n))} {p : Amb d n}
    (hp : p ∈ closure (range fun c : SphereConfigurationSpace d n => fmCoord (withInfty c)))
    (hin : ∀ i j, i ∈ A → j ∈ A → p.1 i = p.1 j) (hout : ∀ i k, i ∈ A → k ∉ A → p.1 i ≠ p.1 k) :
    p ∈ closure (closure (range fun c : SphereConfigurationSpace d n => fmCoord (withInfty c)) ∩
      {q : Amb d n | ∀ i j, q.1 i = q.1 j ↔ i = j ∨ (i ∈ A ∧ j ∈ A)}) := by
  set S := range fun c : SphereConfigurationSpace d n => fmCoord (withInfty c)
  have hne : (𝓝[S] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  set F : Amb d n × Amb d n → Amb d n := fun Z => mixCoord A Z.1 Z.2
  have hFpp : F (p, p) = p := by
    have hc : ContinuousAt (fun Y : Amb d n => F (Y, Y)) p :=
      (continuousAt_mixCoord A (p, p) hout).comp (f := fun Y : Amb d n => (Y, Y))
        (continuousAt_id.prodMk continuousAt_id)
    have h1 : Tendsto (fun Y => F (Y, Y)) (𝓝[S] p) (𝓝 (F (p, p))) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun Y => F (Y, Y)) (𝓝[S] p) (𝓝 p) := by
      refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
      refine eventually_nhdsWithin_of_forall ?_
      rintro _ ⟨c, rfl⟩
      simp only [F, id, mixCoord_fmCoord, ite_self]
    exact tendsto_nhds_unique h1 h2
  have hY : ∀ Y ∈ S, (∀ i k, i ∈ A → k ∉ A → p.1 i ≠ Y.1 k) →
      F (Y, p) ∈ closure S ∩ {q : Amb d n | ∀ i j, q.1 i = q.1 j ↔ i = j ∨ (i ∈ A ∧ j ∈ A)} := by
    rintro _ ⟨c, rfl⟩ hsep
    refine ⟨?_, fun i j => ?_⟩
    · have hc : ContinuousAt (fun Y' : Amb d n => F (fmCoord (withInfty c), Y')) p :=
        (continuousAt_mixCoord A (fmCoord (withInfty c), p) hsep).comp
          (f := fun Y' : Amb d n => (fmCoord (withInfty c), Y'))
          (continuousAt_const.prodMk continuousAt_id)
      have h1 : Tendsto (fun Y' => F (fmCoord (withInfty c), Y')) (𝓝[S] p)
          (𝓝 (F (fmCoord (withInfty c), p))) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h1 ?_
      have hev : ∀ᶠ Y' in 𝓝 p, ∀ i k, i ∈ A → k ∉ A → Y'.1 i ≠ withInfty c k := by
        refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => ?_
        by_cases hik : i ∈ A ∧ k ∉ A
        · exact (((continuous_apply i).comp continuous_fst).continuousAt.eventually_ne
            (hsep i k hik.1 hik.2)).mono fun _ h _ _ => h
        · exact Filter.Eventually.of_forall fun _ hi hk => absurd ⟨hi, hk⟩ hik
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with Y' hY'S hY'sep
      obtain ⟨c', rfl⟩ := hY'S
      exact mixCoord_mem_range A c c' hY'sep
    · show mixPos A _ p i = mixPos A _ p j ↔ _
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
      · simp only [mixPos, if_pos hi, if_pos hj]
        exact iff_of_true (hin i j hi hj) (Or.inr ⟨hi, hj⟩)
      · simp only [mixPos, if_pos hi, if_neg hj]
        exact iff_of_false (hsep i j hi hj) (by rintro (rfl | ⟨_, h⟩) <;> contradiction)
      · simp only [mixPos, if_neg hi, if_pos hj]
        exact iff_of_false (fun h => hsep j i hj hi h.symm)
          (by rintro (rfl | ⟨h, _⟩) <;> contradiction)
      · simp only [mixPos, if_neg hi, if_neg hj]
        exact ⟨fun h => Or.inl (withInfty_injective c h),
          by rintro (rfl | ⟨h, _⟩); exacts [rfl, absurd h hi]⟩
  rw [← hFpp]
  have hc : ContinuousAt (fun Y : Amb d n => F (Y, p)) p :=
    (continuousAt_mixCoord A (p, p) hout).comp (f := fun Y : Amb d n => (Y, p))
      (continuousAt_id.prodMk continuousAt_const)
  have h3 : Tendsto (fun Y => F (Y, p)) (𝓝[S] p) (𝓝 (F (p, p))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h3 ?_
  have hev : ∀ᶠ Y in 𝓝 p, ∀ i k, i ∈ A → k ∉ A → p.1 i ≠ Y.1 k := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => ?_
    by_cases hik : i ∈ A ∧ k ∉ A
    · exact (((continuous_apply k).comp continuous_fst).continuousAt.eventually_ne
        (hout i k hik.1 hik.2).symm).mono fun _ h _ _ => Ne.symm h
    · exact Filter.Eventually.of_forall fun _ hi hk => absurd ⟨hi, hk⟩ hik
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev] with Y hYS hYsep
  exact hY Y hYS hYsep

/-- `∂C̄_n(S^d, ∞)` is the union of the faces `∂_A`, `|A| ≥ 2`: a point whose positions collide lies
in the face of one of its collision blocks. -/
theorem boundary_eq_iUnion_face :
    (FultonMacPherson.boundary : Set (FultonMacPherson d n)) =
      ⋃ (A : Finset (Option (Fin n))) (_ : 2 ≤ A.card), FultonMacPherson.face A := by
  refine Subset.antisymm (fun p hp => ?_) (iUnion₂_subset fun A hA => face_subset_boundary A hA)
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hp
  let A := Finset.univ.filter fun k => p.1.1 k = p.1.1 i
  refine mem_iUnion₂.2 ⟨A, ?_, ?_⟩
  · have : 1 < A.card :=
      Finset.one_lt_card.2 ⟨i, by simp [A], j, by simp [A, hij], hne⟩
    omega
  · rw [FultonMacPherson.face, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      mem_preimage]
    refine closure_mono ?_
      (mem_closure_pattern (A := A) p.2 (fun a b ha hb => ?_) (fun a b ha hb => ?_))
    · rintro x ⟨hx, hpat⟩
      exact ⟨⟨x, hx⟩, hpat, rfl⟩
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [ha, hb]
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [ha]
      exact fun h => hb h.symm

/-- At every point of the anomalous face, the positions of `1, …, n` coincide. -/
theorem anomalousFace_position (p : FultonMacPherson d n)
    (hp : p ∈ FultonMacPherson.anomalousFace d n) (i j : Fin n) :
    p.1.1 (some i) = p.1.1 (some j) := by
  have hc :
      IsClosed {q : FultonMacPherson d n | ∀ i j : Fin n, q.1.1 (some i) = q.1.1 (some j)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply _).comp (continuous_fst.comp continuous_subtype_val))
        ((continuous_apply _).comp (continuous_fst.comp continuous_subtype_val))
  have hsub : {q : FultonMacPherson d n | ∀ i j, q.1.1 i = q.1.1 j ↔
      i = j ∨ (i ∈ Finset.univ.map Function.Embedding.some ∧
        j ∈ Finset.univ.map Function.Embedding.some)} ⊆
      {q | ∀ i j : Fin n, q.1.1 (some i) = q.1.1 (some j)} := fun q hq i j =>
    (hq (some i) (some j)).2 (Or.inr ⟨by simp, by simp⟩)
  exact closure_minimal hsub hc hp i j

/-- Off the collision `x_i = x_k`, the ratio coordinate of `C̄_n(S^d, ∞)` is computed from the
positions: `|x_i - x_j|/|x_i - x_k|` (a closed condition containing the range). -/
private theorem ratio_eq (p : FultonMacPherson d n) {i j k : Option (Fin n)}
    (hik : p.1.1 i ≠ p.1.1 k) :
    p.1.2.2 i j k = edist (p.1.1 i) (p.1.1 j) / edist (p.1.1 i) (p.1.1 k) := by
  let f : Amb d n → ℝ≥0∞ := fun q => edist (q.1 i) (q.1 j) / edist (q.1 i) (q.1 k)
  have hC : IsClosed {q : Amb d n | q.1 i = q.1 k ∨ q.2.2 i j k = f q} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro q hq
    simp only [mem_compl_iff, mem_ofPred_eq, not_or] at hq
    have ce : ∀ a b : Option (Fin n), Continuous fun q : Amb d n => edist (q.1 a) (q.1 b) :=
      fun a b => Continuous.edist ((continuous_apply a).comp continuous_fst)
        ((continuous_apply b).comp continuous_fst)
    have hf : Tendsto f (𝓝 q) (𝓝 (f q)) :=
      ENNReal.Tendsto.div ((ce i j).tendsto q) (Or.inr (edist_pos.2 hq.1).ne')
        ((ce i k).tendsto q) (Or.inl (edist_ne_top _ _))
    have hr : Continuous fun q : Amb d n => q.2.2 i j k :=
      (continuous_apply k).comp ((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_snd.comp continuous_snd)))
    have h1 : ∀ᶠ q' in 𝓝 q, q'.1 i ≠ q'.1 k :=
      (isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
        ((continuous_apply k).comp continuous_fst)).mem_nhds hq.1
    have h2 : ∀ᶠ q' in 𝓝 q, q'.2.2 i j k ≠ f q' :=
      ((hr.tendsto q).prodMk_nhds hf).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hq.2)
    filter_upwards [h1, h2] with q' h1 h2
    simp only [mem_compl_iff, mem_ofPred_eq, not_or]
    exact ⟨h1, h2⟩
  have := closure_minimal (fun q hq => by obtain ⟨c, rfl⟩ := hq; exact Or.inr rfl) hC p.2
  exact this.resolve_left hik

/-- On the face `∂_A`, the ratio `|x_i - x_j|/|x_i - x_k|` vanishes for `i, j ∈ A`, `k ∉ A`: the
block `A` collides infinitely faster than it approaches any other label. -/
theorem face_ratio (A : Finset (Option (Fin n))) (p : FultonMacPherson d n)
    (hp : p ∈ FultonMacPherson.face A) {i j k : Option (Fin n)} (hi : i ∈ A) (hj : j ∈ A)
    (hk : k ∉ A) : p.1.2.2 i j k = 0 := by
  have hc : IsClosed {q : FultonMacPherson d n | q.1.2.2 i j k = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal (fun q hq => ?_) hc hp
  have hij : q.1.1 i = q.1.1 j := (hq i j).2 (Or.inr ⟨hi, hj⟩)
  have hik : q.1.1 i ≠ q.1.1 k := fun h => by
    rcases (hq i k).1 h with rfl | ⟨_, hk'⟩
    · exact hk hi
    · exact hk hk'
  change q.1.2.2 i j k = 0
  rw [ratio_eq q hik, hij, edist_self, ENNReal.zero_div]

/-- On the anomalous face, `|x_i - x_j|/|x_i - ∞| = 0`: the points `1, …, n` collide at a point
of `S^d - ∞`, infinitely faster than they approach `∞`. -/
theorem anomalousFace_ratio_none (p : FultonMacPherson d n)
    (hp : p ∈ FultonMacPherson.anomalousFace d n) (i j : Fin n) :
    p.1.2.2 (some i) (some j) none = 0 := by
  unfold FultonMacPherson.anomalousFace at hp
  exact face_ratio _ p hp (by simp) (by simp) (by simp)

private theorem injective_option_two {α : Type*} (f : Option (Fin 2) → α) :
    Function.Injective f ↔ f (some 0) ≠ f (some 1) ∧ f (some 1) ≠ f none ∧ f (some 0) ≠ f none := by
  refine ⟨fun h => ⟨fun e => by simpa using h e, fun e => by simpa using h e,
    fun e => by simpa using h e⟩, ?_⟩
  rintro ⟨h1, h2, h3⟩ (_ | a) (_ | b) e
  · rfl
  · fin_cases b
    · exact absurd e.symm h3
    · exact absurd e.symm h2
  · fin_cases a
    · exact absurd e h3
    · exact absurd e h2
  · fin_cases a <;> fin_cases b
    · rfl
    · exact absurd e h1
    · exact absurd e.symm h1
    · rfl

/-- `Σ₀ ⊆ Σ₁`. -/
theorem sigmaZero_subset_sigmaOne : sigmaZero d ⊆ sigmaOne d := by
  rintro _ rfl
  exact Or.inl rfl

/-- The diagonal of `S^d × S^d` lies in `Σ₁`. -/
theorem mem_sigmaOne_diag (x : 𝕊 d) : (x, x) ∈ sigmaOne d := Or.inl rfl

/-- `(x, y) ∉ Σ₁` iff `(x, y, ∞)` are pairwise distinct: `S^d × S^d − Σ₁ = C_2(S^d, ∞)`. -/
theorem not_mem_sigmaOne_iff (x y : 𝕊 d) :
    (x, y) ∉ sigmaOne d ↔
      Function.Injective fun o : Option (Fin 2) => o.elim (northPole d) ![x, y] := by
  rw [injective_option_two]
  simp only [sigmaOne, mem_ofPred_eq, not_or, Option.elim_some, Option.elim_none,
    Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq]

/-- The configuration `(0, v)` of `S^{d+1} ∖ {∞}` in stereographic coordinates, `|v| = 1`. -/
def pairConf (v : 𝔼 (d + 1)) (hv : ‖v‖ = 1) : SphereConfigurationSpace (d + 1) 2 :=
  ⟨![⟨stereoEquatorSymm (d + 1) 0, stereo_ne_northPole 0⟩,
    ⟨stereoEquatorSymm (d + 1) v, stereo_ne_northPole v⟩], by
    have hne : stereoEquatorSymm (d + 1) 0 ≠ stereoEquatorSymm (d + 1) v := fun h => by
      have := congrArg (stereoEquator (d + 1) ∘ Subtype.val) h
      simp only [Function.comp_apply, stereo_left_inv] at this
      rw [← this, norm_zero] at hv
      exact zero_ne_one hv
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Subtype.val h) hne
    · exact absurd (congrArg Subtype.val h).symm hne
    · rfl⟩

/-- The Gauss map on the open stratum sends `(0, v)` to `v` (direction from `y_1` to `y_2`). -/
theorem gauss_pairConf (v : 𝔼 (d + 1)) (hv : ‖v‖ = 1) :
    (FultonMacPherson.gauss (ofConf (pairConf v hv)) : 𝔼 (d + 1)) = v := by
  have h1 : stereoEquator (d + 1) ((ofConf (pairConf v hv)).1.1 (some 1)) = v :=
    stereo_left_inv v
  have h0 : stereoEquator (d + 1) ((ofConf (pairConf v hv)).1.1 (some 0)) = 0 :=
    stereo_left_inv 0
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  unfold FultonMacPherson.gauss
  simp only [h1, h0, sub_zero]
  rw [dif_neg hv0]
  simp [hv]

private theorem mem_closure_compl_boundary (q : FultonMacPherson d n) :
    q ∈ closure (FultonMacPherson.boundary : Set (FultonMacPherson d n))ᶜ := by
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  refine closure_mono ?_ q.2
  rintro _ ⟨c, rfl⟩
  exact ⟨ofConf c, not_not.2 (withInfty_injective c), rfl⟩

/-- `φ₀` at a boundary point is the limit of the open-stratum Gauss map, when it exists. -/
theorem gaussMap_eq_of_tendsto
    (p : (FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))) (w : 𝕊 d)
    (h : Tendsto FultonMacPherson.gauss
      (𝓝[(FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ] p.1) (𝓝 w)) :
    FultonMacPherson.gaussMap p = w :=
  extendFrom_eq (mem_closure_compl_boundary p.1) h

namespace GaussDictionary

/-- The horizontal part `(x_1, …, x_d)` of `x ∈ ℝ^{d+1}` (the last coordinate dropped). -/
def horiz (x : 𝔼 (d + 1)) : 𝔼 d := WithLp.toLp 2 fun i => x (Fin.castSucc i)

theorem horiz_sub (x y : 𝔼 (d + 1)) : horiz (x - y) = horiz x - horiz y := by
  ext i
  simp [horiz]

theorem horiz_smul (c : ℝ) (x : 𝔼 (d + 1)) : horiz (c • x) = c • horiz x := by
  ext i
  simp [horiz]

theorem horiz_add (x y : 𝔼 (d + 1)) : horiz (x + y) = horiz x + horiz y := by
  ext i
  simp [horiz]

theorem horiz_northPole : horiz ((northPole d : 𝕊 d) : 𝔼 (d + 1)) = 0 := by
  ext i
  simp [horiz, northPole, Fin.castSucc_ne_last]

theorem continuous_horiz : Continuous (horiz : 𝔼 (d + 1) → 𝔼 d) := by
  unfold horiz
  fun_prop

theorem norm_sq_eq_horiz (x : 𝔼 (d + 1)) : ‖x‖ ^ 2 = ‖horiz x‖ ^ 2 + x (Fin.last d) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [horiz]

/-- `horiz` as a continuous linear map. -/
def horizCLM : 𝔼 (d + 1) →L[ℝ] 𝔼 d :=
  LinearMap.toContinuousLinearMap
    { toFun := horiz
      map_add' := fun x y => by ext i; simp [horiz]
      map_smul' := fun c x => by ext i; simp [horiz] }

theorem horizCLM_apply (x : 𝔼 (d + 1)) : horizCLM x = horiz x := rfl

theorem inner_eq_horiz (x y : 𝔼 (d + 1)) :
    inner ℝ x y = inner ℝ (horiz x) (horiz y) + x (Fin.last d) * y (Fin.last d) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_castSucc, horiz, RCLike.inner_apply, conj_trivial]
  ring

/-- Two functions continuous on an open `U` that agree on `U ∩ S` agree on `U ∩ closure S`. -/
theorem eqOn_inter_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {S U : Set X} (hU : IsOpen U) {f g : X → Y} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : EqOn f g (U ∩ S)) : EqOn f g (U ∩ closure S) :=
  h.of_subset_closure (hf.mono inter_subset_left) (hg.mono inter_subset_left)
    (fun _ hx => ⟨hx.1, subset_closure hx.2⟩) hU.inter_closure

theorem sub_smul_eq_one {E : Type*} [AddCommGroup E] [Module ℝ E] {t₀ t₁ : ℝ} (h₀ : t₀ ≠ 0)
    (h₁ : t₁ ≠ 0) (H₀ H₁ : E) :
    (2 / t₁) • H₁ - (2 / t₀) • H₀ = (2 / t₁) • (H₁ - (t₁ / t₀) • H₀) := by
  rw [smul_sub, smul_smul]
  congr 2
  field_simp

theorem sub_smul_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {t₀ t₁ : ℝ} (h₀ : t₀ ≠ 0)
    (h₁ : t₁ ≠ 0) (H₀ H₁ : E) :
    (2 / t₁) • H₁ - (2 / t₀) • H₀ = (2 / t₀) • ((t₀ / t₁) • H₁ - H₀) := by
  rw [smul_sub, smul_smul]
  congr 2
  field_simp

theorem sub_smul_eq_some {F : Type*} [AddCommGroup F] [Module ℝ F] {t₀ t₁ s P : ℝ} (h₀ : t₀ ≠ 0)
    (h₁ : t₁ ≠ 0) (hs : s ≠ 0) (ht : t₁ ^ 2 = t₀ ^ 2 + 2 * P + s ^ 2) (A B : F) :
    (2 / t₁) • (t₁⁻¹ • (A + B)) - (2 / t₀) • (t₀⁻¹ • A) =
      (2 * s / t₁ ^ 2) • (s⁻¹ • B - (2 * (t₀⁻¹ * (s⁻¹ * P)) + s / t₀) • (t₀⁻¹ • A)) := by
  have cB : 2 / t₁ * t₁⁻¹ - 2 * s / t₁ ^ 2 * s⁻¹ = 0 := by field_simp; ring
  have cA : 2 / t₁ * t₁⁻¹ - 2 / t₀ * t₀⁻¹ +
      2 * s / t₁ ^ 2 * ((2 * (t₀⁻¹ * (s⁻¹ * P)) + s / t₀) * t₀⁻¹) = 0 := by
    field_simp
    linear_combination (-2) * ht
  linear_combination (norm := module) cB • B + cA • A

/-- If `f = o(g)`, then `|g|⁻¹ f → 0`. -/
theorem tendsto_inv_norm_smul_of_isLittleO {α E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] {l : Filter α} {f : α → E} {g : α → F}
    (h : f =o[l] g) : Tendsto (fun a => ‖g a‖⁻¹ • f a) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.def (half_pos hε)] with a ha
  rw [dist_zero_right, norm_smul, norm_inv, norm_norm]
  rcases eq_or_lt_of_le (norm_nonneg (g a)) with hg | hg
  · rw [← hg, inv_zero, zero_mul]
    exact hε
  · calc ‖g a‖⁻¹ * ‖f a‖ ≤ ‖g a‖⁻¹ * (ε / 2 * ‖g a‖) :=
          mul_le_mul_of_nonneg_left ha (inv_nonneg.2 hg.le)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

theorem norm_inv_smul_self {v : 𝔼 (d + 1)} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem norm_sub_northPole_sq (x : 𝕊 d) :
    ‖(x : 𝔼 (d + 1)) - ((northPole d : 𝕊 d) : 𝔼 (d + 1))‖ ^ 2 =
      2 * (1 - (x : 𝔼 (d + 1)) (Fin.last d)) := by
  have hx : ‖(x : 𝔼 (d + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hN : ‖((northPole d : 𝕊 d) : 𝔼 (d + 1))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (northPole d).2
  rw [norm_sub_sq_real, hx, hN]
  simp [northPole, EuclideanSpace.inner_single_right]
  ring

theorem one_sub_last_pos (x : 𝕊 d) (hx : x ≠ northPole d) :
    0 < 1 - (x : 𝔼 (d + 1)) (Fin.last d) := by
  have ht : 0 < ‖(x : 𝔼 (d + 1)) - ((northPole d : 𝕊 d) : 𝔼 (d + 1))‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hx (Subtype.ext h))
  nlinarith [norm_sub_northPole_sq x]

/-- Stereographic coordinates from the direction out of `∞`: `y = (2/t) · u'` where
`t = |x - ∞|` and `u'` is the horizontal part of `u = (x - ∞)/t`. -/
theorem stereoEquator_eq (x : 𝕊 d) (hx : x ≠ northPole d) :
    stereoEquator d x = (2 / ‖(x : 𝔼 (d + 1)) - ((northPole d : 𝕊 d) : 𝔼 (d + 1))‖) •
      horiz (‖(x : 𝔼 (d + 1)) - ((northPole d : 𝕊 d) : 𝔼 (d + 1))‖⁻¹ •
        ((x : 𝔼 (d + 1)) - ((northPole d : 𝕊 d) : 𝔼 (d + 1)))) := by
  have ht : 0 < ‖(x : 𝔼 (d + 1)) - ((northPole d : 𝕊 d) : 𝔼 (d + 1))‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hx (Subtype.ext h))
  have hsq := norm_sub_northPole_sq x
  have h1 : 1 - (x : 𝔼 (d + 1)) (Fin.last d) =
      ‖(x : 𝔼 (d + 1)) - ((northPole d : 𝕊 d) : 𝔼 (d + 1))‖ ^ 2 / 2 := by
    linarith
  rw [horiz_smul, horiz_sub, horiz_northPole, sub_zero, smul_smul]
  change (1 - (x : 𝔼 (d + 1)) (Fin.last d))⁻¹ • horiz (x : 𝔼 (d + 1)) = _
  rw [h1]
  congr 1
  field_simp

theorem stereoEquator_eq_fun :
    stereoEquator d = fun z : 𝔼 (d + 1) => (1 - z (Fin.last d))⁻¹ • horizCLM z := rfl

/-- `stereoEquator` is `C¹` off the hyperplane `x_{d+1} = 1`. -/
theorem contDiffAt_stereoEquator {x : 𝔼 (d + 1)} (hx : 1 - x (Fin.last d) ≠ 0) :
    ContDiffAt ℝ 1 (stereoEquator d) x := by
  rw [stereoEquator_eq_fun]
  exact ((contDiff_const.sub (EuclideanSpace.proj (Fin.last d) :
    𝔼 (d + 1) →L[ℝ] ℝ).contDiff).contDiffAt.inv hx).smul horizCLM.contDiff.contDiffAt

/-- The derivative of `stereoEquator`:
`v ↦ v'/(1 - x_{d+1}) + v_{d+1} x'/(1 - x_{d+1})²` (primes: horizontal parts). -/
theorem fderiv_stereoEquator_apply {x : 𝔼 (d + 1)} (hx : 1 - x (Fin.last d) ≠ 0) (v : 𝔼 (d + 1)) :
    fderiv ℝ (stereoEquator d) x v = (1 - x (Fin.last d))⁻¹ • horiz v +
      (v (Fin.last d) / (1 - x (Fin.last d)) ^ 2) • horiz x := by
  have h1 : HasFDerivAt (fun z : 𝔼 (d + 1) => 1 - z (Fin.last d))
      (0 - (EuclideanSpace.proj (Fin.last d) : 𝔼 (d + 1) →L[ℝ] ℝ)) x :=
    (hasFDerivAt_const 1 x).sub (EuclideanSpace.proj (Fin.last d) :
      𝔼 (d + 1) →L[ℝ] ℝ).hasFDerivAt
  have h2 := ((hasFDerivAt_inv hx).comp x h1).smul horizCLM.hasFDerivAt
  have h3 : HasFDerivAt (stereoEquator d) _ x := h2
  rw [h3.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, _root_.sub_apply,
    _root_.zero_apply, horizCLM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply]
  congr 1
  simp [EuclideanSpace.proj]
  field_simp

/-- The derivative of `stereoEquator` at `x ∈ S^{d+1} ∖ ∞` does not kill a unit vector tangent
at `x`. -/
theorem fderiv_stereoEquator_ne_zero (x : 𝕊 d) (hx : x ≠ northPole d) {w : 𝔼 (d + 1)}
    (hw : ‖w‖ = 1) (hwx : inner ℝ w (x : 𝔼 (d + 1)) = 0) :
    fderiv ℝ (stereoEquator d) x w ≠ 0 := by
  have hu := one_sub_last_pos x hx
  rw [fderiv_stereoEquator_apply hu.ne']
  intro h0
  have hn : ‖horiz (x : 𝔼 (d + 1))‖ ^ 2 + (x : 𝔼 (d + 1)) (Fin.last d) ^ 2 = 1 := by
    rw [← norm_sq_eq_horiz, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  have hi := inner_eq_horiz w (x : 𝔼 (d + 1))
  rw [hwx] at hi
  have e1 := congrArg (fun v => inner ℝ v (horiz (x : 𝔼 (d + 1)))) h0
  have e2 := congrArg (fun v => inner ℝ v (horiz w)) h0
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
    real_inner_self_eq_norm_sq] at e1 e2
  set u := 1 - (x : 𝔼 (d + 1)) (Fin.last d)
  have hwl : w (Fin.last d) = 0 := by
    have hx2 : ‖horiz (x : 𝔼 (d + 1))‖ ^ 2 = u * (2 - u) := by
      simp only [u]
      nlinarith [hn]
    rw [hx2] at e1
    have e1' : inner ℝ (horiz w) (horiz (x : 𝔼 (d + 1))) =
        -(w (Fin.last d) * (x : 𝔼 (d + 1)) (Fin.last d)) := by linarith
    rw [e1'] at e1
    field_simp at e1
    have : w (Fin.last d) * u = 0 := by simp only [u] at e1 ⊢; nlinarith [e1]
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hu.ne'
  have hw0 : ‖horiz w‖ ^ 2 = 0 := by
    rw [hwl, zero_div, zero_mul, add_zero] at e2
    rcases mul_eq_zero.1 e2 with h | h
    · exact absurd h (inv_ne_zero hu.ne')
    · exact h
  have := norm_sq_eq_horiz w
  rw [hw, hw0, hwl] at this
  norm_num at this

/-- The ratio coordinate read off positions, in real numbers. -/
theorem toReal_edist_div (a b c : 𝕊 d) :
    (edist a b / edist a c).toReal = ‖(b : 𝔼 (d + 1)) - a‖ / ‖(c : 𝔼 (d + 1)) - a‖ := by
  rw [ENNReal.toReal_div, edist_dist, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_ofReal dist_nonneg, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm,
    dist_eq_norm, norm_sub_rev (a : 𝔼 (d + 1)) b, norm_sub_rev (a : 𝔼 (d + 1)) c]

end GaussDictionary

namespace GaussDictionary

/-- Off the collision `x_i = x_j`, the direction coordinate is `(x_j - x_i)/|x_j - x_i|`. -/
theorem direction_eq (p : FultonMacPherson d n) {i j : Option (Fin n)}
    (hij : p.1.1 i ≠ p.1.1 j) :
    p.1.2.1 i j = ‖(p.1.1 j : 𝔼 (d + 1)) - p.1.1 i‖⁻¹ • ((p.1.1 j : 𝔼 (d + 1)) - p.1.1 i) := by
  have hc : Continuous fun z : (Option (Fin n) → 𝕊 d) ×
      (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
      (Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ≥0∞) =>
      (z.1 j : 𝔼 (d + 1)) - z.1 i := by fun_prop
  refine eqOn_inter_closure
    (S := range fun c : SphereConfigurationSpace d n => fmCoord (withInfty c))
    (U := {z | z.1 i ≠ z.1 j}) (isOpen_ne_fun (by fun_prop) (by fun_prop))
    (f := fun z => z.2.1 i j)
    (g := fun z => ‖(z.1 j : 𝔼 (d + 1)) - z.1 i‖⁻¹ • ((z.1 j : 𝔼 (d + 1)) - z.1 i))
    (Continuous.continuousOn (by fun_prop)) (fun z hz => ?_) ?_ ⟨hij, p.2⟩
  · have hv : ((z.1 j : 𝔼 (d + 1)) - z.1 i) ≠ 0 :=
      sub_ne_zero.2 fun h => hz (Subtype.ext h).symm
    exact ((hc.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 hv)).smul
      hc.continuousAt).continuousWithinAt
  · rintro _ ⟨-, c, rfl⟩
    rfl

/-- Off the collision `x_i = x_k`, the ratio coordinate is `|x_i - x_j|/|x_i - x_k|`. -/
theorem ratio_eq_edist (p : FultonMacPherson d n) {i j k : Option (Fin n)}
    (hik : p.1.1 i ≠ p.1.1 k) :
    p.1.2.2 i j k = edist (p.1.1 i) (p.1.1 j) / edist (p.1.1 i) (p.1.1 k) := by
  refine eqOn_inter_closure
    (S := range fun c : SphereConfigurationSpace d n => fmCoord (withInfty c))
    (U := {z | z.1 i ≠ z.1 k}) (isOpen_ne_fun (by fun_prop) (by fun_prop))
    (f := fun z => z.2.2 i j k)
    (g := fun z => edist (z.1 i) (z.1 j) / edist (z.1 i) (z.1 k))
    (Continuous.continuousOn (by fun_prop)) (fun z hz => ?_) ?_ ⟨hik, p.2⟩
  · refine ContinuousAt.continuousWithinAt ?_
    exact ENNReal.Tendsto.div (Continuous.tendsto (by fun_prop) z)
      (Or.inr (edist_pos.2 hz).ne') (Continuous.tendsto (by fun_prop) z)
      (Or.inl (edist_ne_top _ _))
  · rintro _ ⟨-, c, rfl⟩
    rfl

/-- On `C̄_n(S^d, ∞)`, `2 u_{d+1} = -|x_j - ∞|` for the direction `u` from `∞` to `x_j`. -/
theorem direction_none_last (p : FultonMacPherson d n) (k : Fin n) :
    2 * p.1.2.1 none (some k) (Fin.last d) = -‖(p.1.1 (some k) : 𝔼 (d + 1)) - p.1.1 none‖ := by
  have hC : IsClosed {z : (Option (Fin n) → 𝕊 d) ×
      (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
      (Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ≥0∞) |
      2 * z.2.1 none (some k) (Fin.last d) = -‖(z.1 (some k) : 𝔼 (d + 1)) - z.1 none‖} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hC p.2
  rintro _ ⟨c, rfl⟩
  simp only [mem_ofPred_eq, fmCoord, withInfty, Option.elim_none, Option.elim_some]
  have hx : (c.1 k).1 ≠ northPole d := (c.1 k).2
  have ht : 0 < ‖((c.1 k).1 : 𝔼 (d + 1)) - ((northPole d : 𝕊 d) : 𝔼 (d + 1))‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hx (Subtype.ext h))
  have hsq := norm_sub_northPole_sq (c.1 k).1
  rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have hN : ((northPole d : 𝕊 d) : 𝔼 (d + 1)) (Fin.last d) = 1 := by simp [northPole]
  rw [hN]
  field_simp
  nlinarith [hsq]

/-- Where `x_j = ∞`, the direction from `∞` to `x_j` is horizontal: its horizontal part is a unit
vector. -/
theorem norm_horiz_direction_none (p : FultonMacPherson d n) (k : Fin n)
    (hk : p.1.1 (some k) = northPole d) : ‖horiz (p.1.2.1 none (some k))‖ = 1 := by
  have hl := direction_none_last p k
  rw [hk, position_none, sub_self, norm_zero, neg_zero] at hl
  have hu := norm_direction p (i := none) (j := some k) (Option.some_ne_none k).symm
  have hs := norm_sq_eq_horiz (p.1.2.1 none (some k))
  have hl0 : p.1.2.1 none (some k) (Fin.last d) = 0 := by linarith
  rw [hu, hl0] at hs
  nlinarith [norm_nonneg (horiz (p.1.2.1 none (some k)))]

/-- On the face `∂_A`, the positions of the labels in `A` coincide. -/
theorem face_position (A : Finset (Option (Fin n))) (p : FultonMacPherson d n)
    (hp : p ∈ FultonMacPherson.face A) {i j : Option (Fin n)} (hi : i ∈ A) (hj : j ∈ A) :
    p.1.1 i = p.1.1 j := by
  have hc : IsClosed {q : FultonMacPherson d n | q.1.1 i = q.1.1 j} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (fun q hq => (hq i j).2 (Or.inr ⟨hi, hj⟩)) hc hp

/-- The direction between `x_1` and `x_2` is orthogonal to `x_1 + x_2`. -/
theorem inner_direction_add (p : FultonMacPherson d n) (i j : Option (Fin n)) :
    inner ℝ (p.1.2.1 i j) ((p.1.1 i : 𝔼 (d + 1)) + p.1.1 j) = 0 := by
  have hC : IsClosed {z : (Option (Fin n) → 𝕊 d) ×
      (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
      (Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ≥0∞) |
      inner ℝ (z.2.1 i j) ((z.1 i : 𝔼 (d + 1)) + z.1 j) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  refine closure_minimal ?_ hC p.2
  rintro _ ⟨c, rfl⟩
  simp only [mem_ofPred_eq, fmCoord]
  have hi : ‖(withInfty c i : 𝔼 (d + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 (withInfty c i).2
  have hj : ‖(withInfty c j : 𝔼 (d + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 (withInfty c j).2
  rw [real_inner_smul_left, inner_sub_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hi, hj,
    real_inner_comm (withInfty c i : 𝔼 (d + 1))]
  ring

/-- `|∞ - x_1|/|∞ - x_2| = (|∞ - x_2|/|∞ - x_1|)⁻¹` on `C̄_2(S^d, ∞)`. -/
theorem ratio_none_inv (p : FultonMacPherson d 2) :
    p.1.2.2 none (some 0) (some 1) = (p.1.2.2 none (some 1) (some 0))⁻¹ := by
  have hC : IsClosed {z : (Option (Fin 2) → 𝕊 d) ×
      (Option (Fin 2) → Option (Fin 2) → 𝔼 (d + 1)) ×
      (Option (Fin 2) → Option (Fin 2) → Option (Fin 2) → ℝ≥0∞) |
      z.2.2 none (some 0) (some 1) = (z.2.2 none (some 1) (some 0))⁻¹} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hC p.2
  rintro _ ⟨c, rfl⟩
  have h0 := withInfty_injective c
  simp only [mem_ofPred_eq, fmCoord]
  rw [ENNReal.inv_div (Or.inl (edist_ne_top _ _))
    (Or.inl (edist_pos.2 (h0.ne (Option.some_ne_none 0).symm)).ne')]

/-- `|x_1 - x_2|/|x_1 - ∞| ≤ 1 + |∞ - x_2|/|∞ - x_1|` on `C̄_2(S^d, ∞)` (triangle inequality). -/
theorem ratio_some_le (p : FultonMacPherson d 2) :
    p.1.2.2 (some 0) (some 1) none ≤ 1 + p.1.2.2 none (some 1) (some 0) := by
  have hC : IsClosed {z : (Option (Fin 2) → 𝕊 d) ×
      (Option (Fin 2) → Option (Fin 2) → 𝔼 (d + 1)) ×
      (Option (Fin 2) → Option (Fin 2) → Option (Fin 2) → ℝ≥0∞) |
      z.2.2 (some 0) (some 1) none ≤ 1 + z.2.2 none (some 1) (some 0)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hC p.2
  rintro _ ⟨c, rfl⟩
  have h0 := withInfty_injective c
  simp only [mem_ofPred_eq, fmCoord]
  have hne : edist (withInfty c none) (withInfty c (some 0)) ≠ 0 :=
    (edist_pos.2 (h0.ne (Option.some_ne_none 0).symm)).ne'
  rw [edist_comm (withInfty c (some 0)) (withInfty c none)]
  calc edist (withInfty c (some 0)) (withInfty c (some 1)) /
        edist (withInfty c none) (withInfty c (some 0))
      ≤ (edist (withInfty c none) (withInfty c (some 0)) +
          edist (withInfty c none) (withInfty c (some 1))) /
        edist (withInfty c none) (withInfty c (some 0)) := by
        gcongr
        rw [edist_comm (withInfty c none) (withInfty c (some 0))]
        exact edist_triangle _ _ _
    _ = 1 + edist (withInfty c none) (withInfty c (some 1)) /
        edist (withInfty c none) (withInfty c (some 0)) := by
        rw [ENNReal.add_div, ENNReal.div_self hne (edist_ne_top _ _)]

theorem continuousAt_toReal_coord (z : (Option (Fin n) → 𝕊 d) ×
      (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
      (Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ≥0∞)) (i j k : Option (Fin n))
    (h : z.2.2 i j k ≠ ⊤) :
    ContinuousAt (fun z : (Option (Fin n) → 𝕊 d) ×
      (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
      (Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ≥0∞) => (z.2.2 i j k).toReal) z :=
  ContinuousAt.comp (g := ENNReal.toReal) (f := fun z : (Option (Fin n) → 𝕊 d) ×
      (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
      (Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ≥0∞) => z.2.2 i j k)
    (ENNReal.continuousAt_toReal h) (by fun_prop : Continuous fun z : (Option (Fin n) → 𝕊 d) ×
      (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
      (Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ≥0∞) => z.2.2 i j k).continuousAt

/-- Where the ratios are finite, `ρ u_2 = u_1 + σ w` on `C̄_2(S^d, ∞)`: `u_k` the directions from
`∞`, `w` the direction from `x_1` to `x_2`, `ρ = |∞ - x_2|/|∞ - x_1|`, `σ = |x_1 - x_2|/|x_1 - ∞|`
(the relation `x_2 - ∞ = (x_1 - ∞) + (x_2 - x_1)` divided by `|x_1 - ∞|`). -/
theorem ratio_direction_relation (p : FultonMacPherson d 2)
    (hρ : p.1.2.2 none (some 1) (some 0) ≠ ⊤) (hσ : p.1.2.2 (some 0) (some 1) none ≠ ⊤) :
    (p.1.2.2 none (some 1) (some 0)).toReal • p.1.2.1 none (some 1) =
      p.1.2.1 none (some 0) +
        (p.1.2.2 (some 0) (some 1) none).toReal • p.1.2.1 (some 0) (some 1) := by
  refine eqOn_inter_closure
    (S := range fun c : SphereConfigurationSpace d 2 => fmCoord (withInfty c))
    (U := {z | z.2.2 none (some 1) (some 0) ≠ ⊤ ∧ z.2.2 (some 0) (some 1) none ≠ ⊤})
    ((isOpen_ne_fun (by fun_prop) continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const))
    (f := fun z => (z.2.2 none (some 1) (some 0)).toReal • z.2.1 none (some 1))
    (g := fun z =>
      z.2.1 none (some 0) + (z.2.2 (some 0) (some 1) none).toReal • z.2.1 (some 0) (some 1))
    (fun z hz => ((continuousAt_toReal_coord z _ _ _ hz.1).smul
      (Continuous.continuousAt (by fun_prop))).continuousWithinAt)
    (fun z hz => ((Continuous.continuousAt (by fun_prop)).add
      ((continuousAt_toReal_coord z _ _ _ hz.2).smul
        (Continuous.continuousAt (by fun_prop)))).continuousWithinAt) ?_ ⟨⟨hρ, hσ⟩, p.2⟩
  rintro _ ⟨-, c, rfl⟩
  have hi := withInfty_injective c
  have hn : ∀ a b : Option (Fin 2), a ≠ b →
      0 < ‖(withInfty c b : 𝔼 (d + 1)) - withInfty c a‖ := fun a b hab =>
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hab (hi (Subtype.ext h)).symm)
  have h0 := hn none (some 0) (Option.some_ne_none 0).symm
  have h1 := hn none (some 1) (Option.some_ne_none 1).symm
  have h01 := hn (some 0) (some 1) (by decide)
  simp only [fmCoord]
  rw [toReal_edist_div, toReal_edist_div, smul_smul, smul_smul,
    norm_sub_rev (withInfty c none : 𝔼 (d + 1)) (withInfty c (some 0))]
  rw [show ‖(withInfty c (some 1) : 𝔼 (d + 1)) - withInfty c none‖ /
      ‖(withInfty c (some 0) : 𝔼 (d + 1)) - withInfty c none‖ *
      ‖(withInfty c (some 1) : 𝔼 (d + 1)) - withInfty c none‖⁻¹ =
      ‖(withInfty c (some 0) : 𝔼 (d + 1)) - withInfty c none‖⁻¹ by field_simp,
    show ‖(withInfty c (some 1) : 𝔼 (d + 1)) - withInfty c (some 0)‖ /
      ‖(withInfty c (some 0) : 𝔼 (d + 1)) - withInfty c none‖ *
      ‖(withInfty c (some 1) : 𝔼 (d + 1)) - withInfty c (some 0)‖⁻¹ =
      ‖(withInfty c (some 0) : 𝔼 (d + 1)) - withInfty c none‖⁻¹ by field_simp, ← smul_add]
  congr 1
  abel

/-- The direction `w` from `x_1` to `x_2` has `|w_{d+1}| ≤ (|x_1 - ∞| + |x_2 - ∞|)/2`: at a point
where both collide with `∞` it is horizontal. -/
theorem abs_direction_last_le (p : FultonMacPherson d 2) :
    |p.1.2.1 (some 0) (some 1) (Fin.last d)| ≤
      (‖(p.1.1 (some 0) : 𝔼 (d + 1)) - p.1.1 none‖ +
        ‖(p.1.1 (some 1) : 𝔼 (d + 1)) - p.1.1 none‖) / 2 := by
  have hC : IsClosed {z : (Option (Fin 2) → 𝕊 d) ×
      (Option (Fin 2) → Option (Fin 2) → 𝔼 (d + 1)) ×
      (Option (Fin 2) → Option (Fin 2) → Option (Fin 2) → ℝ≥0∞) |
      |z.2.1 (some 0) (some 1) (Fin.last d)| ≤
        (‖(z.1 (some 0) : 𝔼 (d + 1)) - z.1 none‖ + ‖(z.1 (some 1) : 𝔼 (d + 1)) - z.1 none‖) / 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hC p.2
  rintro _ ⟨c, rfl⟩
  have hi := withInfty_injective c
  simp only [mem_ofPred_eq, fmCoord]
  have hs : 0 < ‖(withInfty c (some 1) : 𝔼 (d + 1)) - withInfty c (some 0)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h =>
      absurd (Option.some_injective _ (hi (Subtype.ext h))) (by decide))
  have e0 := norm_sub_northPole_sq (withInfty c (some 0))
  have e1 := norm_sub_northPole_sq (withInfty c (some 1))
  have hN : withInfty c none = northPole d := rfl
  rw [hN]
  have htri := abs_norm_sub_norm_le ((withInfty c (some 0) : 𝔼 (d + 1)) - northPole d)
    ((withInfty c (some 1) : 𝔼 (d + 1)) - northPole d)
  rw [sub_sub_sub_cancel_right,
    norm_sub_rev (withInfty c (some 0) : 𝔼 (d + 1)) (withInfty c (some 1))] at htri
  set t₀ := ‖(withInfty c (some 0) : 𝔼 (d + 1)) - ((northPole d : 𝕊 d) : 𝔼 (d + 1))‖
  set t₁ := ‖(withInfty c (some 1) : 𝔼 (d + 1)) - ((northPole d : 𝕊 d) : 𝔼 (d + 1))‖
  set s := ‖(withInfty c (some 1) : 𝔼 (d + 1)) - withInfty c (some 0)‖
  rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs]
  have hl : (withInfty c (some 1) : 𝔼 (d + 1)) (Fin.last d) -
      (withInfty c (some 0) : 𝔼 (d + 1)) (Fin.last d) = (t₀ ^ 2 - t₁ ^ 2) / 2 := by linarith
  rw [hl, inv_mul_le_iff₀ hs, abs_le]
  have ht₀ : 0 ≤ t₀ := norm_nonneg _
  have ht₁ : 0 ≤ t₁ := norm_nonneg _
  obtain ⟨hl1, hl2⟩ := abs_le.1 htri
  constructor <;> nlinarith

theorem continuousAt_toReal_ratio (p : FultonMacPherson d n) (i j k : Option (Fin n))
    (h : p.1.2.2 i j k ≠ ⊤) :
    ContinuousAt (fun q : FultonMacPherson d n => (q.1.2.2 i j k).toReal) p :=
  ContinuousAt.comp (g := ENNReal.toReal) (f := fun q : FultonMacPherson d n => q.1.2.2 i j k)
    (ENNReal.continuousAt_toReal h)
    (by fun_prop : Continuous fun q : FultonMacPherson d n => q.1.2.2 i j k).continuousAt

/-- The positions of a point of `C̄_2(S^{d+1}, ∞)` whose positions are pairwise distinct. -/
theorem stratum_ne (q : FultonMacPherson (d + 1) 2) (hq : Function.Injective q.1.1) (k : Fin 2) :
    q.1.1 none ≠ q.1.1 (some k) ∧ q.1.1 (some k) ≠ northPole (d + 1) := by
  have h := hq.ne (Option.some_ne_none k).symm
  exact ⟨h, fun e => h (by rw [e, position_none])⟩

theorem toReal_ratio_none (q : FultonMacPherson (d + 1) 2) (hq : Function.Injective q.1.1)
    (j k : Fin 2) : (q.1.2.2 none (some j) (some k)).toReal =
      ‖(q.1.1 (some j) : 𝔼 (d + 2)) - ((northPole (d + 1) : 𝕊 (d + 1)) : 𝔼 (d + 2))‖ /
        ‖(q.1.1 (some k) : 𝔼 (d + 2)) - ((northPole (d + 1) : 𝕊 (d + 1)) : 𝔼 (d + 2))‖ := by
  rw [ratio_eq_edist q (stratum_ne q hq k).1, ENNReal.toReal_div, edist_dist, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal dist_nonneg, position_none,
    dist_comm, Subtype.dist_eq, dist_eq_norm, dist_comm, Subtype.dist_eq, dist_eq_norm]

/-- On the open stratum the Gauss map is the normalisation of any positive multiple of
`y_2 - y_1`. -/
theorem gauss_eq_of_sub_eq (q : FultonMacPherson (d + 1) 2) {c : ℝ} {V : 𝔼 (d + 1)} (hc : 0 < c)
    (hV : V ≠ 0)
    (h : stereoEquator (d + 1) (q.1.1 (some 1)) - stereoEquator (d + 1) (q.1.1 (some 0)) = c • V) :
    (FultonMacPherson.gauss q : 𝔼 (d + 1)) = ‖V‖⁻¹ • V := by
  unfold FultonMacPherson.gauss
  dsimp only
  split_ifs with h0
  · rw [h] at h0
    exact absurd h0 (smul_ne_zero hc.ne' hV)
  show ‖_‖⁻¹ • _ = _
  rw [h]
  simp only [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv]
  congr 1
  field_simp

/-- The Gauss map tends to `V p` at `p` if it is the normalisation of `V`, continuous at `p` with
`|V p| = 1`, on the open stratum. -/
theorem tendsto_gauss_of_eq (p : FultonMacPherson (d + 1) 2)
    (V : FultonMacPherson (d + 1) 2 → 𝔼 (d + 1)) (hVc : ContinuousAt V p) (hVp : ‖V p‖ = 1)
    (h : ∀ q : FultonMacPherson (d + 1) 2, Function.Injective q.1.1 → V q ≠ 0 →
      (FultonMacPherson.gauss q : 𝔼 (d + 1)) = ‖V q‖⁻¹ • V q) :
    Tendsto (fun q => (FultonMacPherson.gauss q : 𝔼 (d + 1)))
      (𝓝[(FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ] p) (𝓝 (V p)) := by
  have hV0 : V p ≠ 0 := fun h0 => by rw [h0, norm_zero] at hVp; exact zero_ne_one hVp
  have hW : ContinuousAt (fun q => ‖V q‖⁻¹ • V q) p :=
    (hVc.norm.inv₀ (norm_ne_zero_iff.2 hV0)).smul hVc
  have hT := hW.tendsto.mono_left (nhdsWithin_le_nhds (s :=
    (FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ))
  rw [hVp, inv_one, one_smul] at hT
  refine hT.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hVc.eventually_ne hV0), self_mem_nhdsWithin] with q hq hb
  exact (h q (not_not.1 hb) hq).symm

/-- The Gauss map tends to `V p/|V p|` at `p` if it is the normalisation of `V`, continuous at `p`
with `V p ≠ 0`, on the open stratum. -/
theorem tendsto_gauss_of_ne (p : FultonMacPherson (d + 1) 2)
    (V : FultonMacPherson (d + 1) 2 → 𝔼 (d + 1)) (hVc : ContinuousAt V p) (hV0 : V p ≠ 0)
    (h : ∀ q : FultonMacPherson (d + 1) 2, Function.Injective q.1.1 → V q ≠ 0 →
      (FultonMacPherson.gauss q : 𝔼 (d + 1)) = ‖V q‖⁻¹ • V q) :
    Tendsto (fun q => (FultonMacPherson.gauss q : 𝔼 (d + 1)))
      (𝓝[(FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ] p)
      (𝓝 (‖V p‖⁻¹ • V p)) := by
  have hW : ContinuousAt (fun q => ‖V q‖⁻¹ • V q) p :=
    (hVc.norm.inv₀ (norm_ne_zero_iff.2 hV0)).smul hVc
  refine (hW.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hVc.eventually_ne hV0), self_mem_nhdsWithin] with q hq hb
  exact (h q (not_not.1 hb) hq).symm

/-- On the open stratum, `y_2 - y_1 = (2/|x_2 - ∞|) (u_2' - ρ u_1')`, with `u_k'` the horizontal
part of the direction from `∞` to `x_k` and `ρ = |∞ - x_2|/|∞ - x_1|`. -/
theorem stereo_sub_eq_one (q : FultonMacPherson (d + 1) 2) (hq : Function.Injective q.1.1) :
    stereoEquator (d + 1) (q.1.1 (some 1)) - stereoEquator (d + 1) (q.1.1 (some 0)) =
      (2 / ‖(q.1.1 (some 1) : 𝔼 (d + 2)) - ((northPole (d + 1) : 𝕊 (d + 1)) : 𝔼 (d + 2))‖) •
        (horiz (q.1.2.1 none (some 1)) -
          (q.1.2.2 none (some 1) (some 0)).toReal • horiz (q.1.2.1 none (some 0))) := by
  obtain ⟨h0, h0'⟩ := stratum_ne q hq 0
  obtain ⟨h1, h1'⟩ := stratum_ne q hq 1
  rw [toReal_ratio_none q hq, direction_eq q h0, direction_eq q h1, position_none,
    stereoEquator_eq _ h0', stereoEquator_eq _ h1']
  have ht0 : 0 < ‖(q.1.1 (some 0) : 𝔼 (d + 2)) - ((northPole (d + 1) : 𝕊 (d + 1)) : 𝔼 (d + 2))‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => h0' (Subtype.ext h))
  have ht1 : 0 < ‖(q.1.1 (some 1) : 𝔼 (d + 2)) - ((northPole (d + 1) : 𝕊 (d + 1)) : 𝔼 (d + 2))‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => h1' (Subtype.ext h))
  exact sub_smul_eq_one ht0.ne' ht1.ne' _ _

/-- On the open stratum, `y_2 - y_1 = (2/|x_1 - ∞|) (ρ' u_2' - u_1')`, with
`ρ' = |∞ - x_1|/|∞ - x_2|`. -/
theorem stereo_sub_eq_zero (q : FultonMacPherson (d + 1) 2) (hq : Function.Injective q.1.1) :
    stereoEquator (d + 1) (q.1.1 (some 1)) - stereoEquator (d + 1) (q.1.1 (some 0)) =
      (2 / ‖(q.1.1 (some 0) : 𝔼 (d + 2)) - ((northPole (d + 1) : 𝕊 (d + 1)) : 𝔼 (d + 2))‖) •
        ((q.1.2.2 none (some 0) (some 1)).toReal • horiz (q.1.2.1 none (some 1)) -
          horiz (q.1.2.1 none (some 0))) := by
  obtain ⟨h0, h0'⟩ := stratum_ne q hq 0
  obtain ⟨h1, h1'⟩ := stratum_ne q hq 1
  rw [toReal_ratio_none q hq, direction_eq q h0, direction_eq q h1, position_none,
    stereoEquator_eq _ h0', stereoEquator_eq _ h1']
  have ht0 : 0 < ‖(q.1.1 (some 0) : 𝔼 (d + 2)) - ((northPole (d + 1) : 𝕊 (d + 1)) : 𝔼 (d + 2))‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => h0' (Subtype.ext h))
  have ht1 : 0 < ‖(q.1.1 (some 1) : 𝔼 (d + 2)) - ((northPole (d + 1) : 𝕊 (d + 1)) : 𝔼 (d + 2))‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => h1' (Subtype.ext h))
  exact sub_smul_eq_zero ht0.ne' ht1.ne' _ _

/-- On the open stratum, `y_2 - y_1 = (2s/t_2²) (w - (2⟨u_1, w⟩ + σ) u_1)'`: `s = |x_2 - x_1|`,
`t_2 = |x_2 - ∞|`, `w` the direction from `x_1` to `x_2`, `u_1` the direction from `∞` to `x_1`,
`σ = |x_1 - x_2|/|x_1 - ∞|`. -/
theorem stereo_sub_eq_some (q : FultonMacPherson (d + 1) 2) (hq : Function.Injective q.1.1) :
    stereoEquator (d + 1) (q.1.1 (some 1)) - stereoEquator (d + 1) (q.1.1 (some 0)) =
      (2 * ‖(q.1.1 (some 1) : 𝔼 (d + 2)) - q.1.1 (some 0)‖ /
        ‖(q.1.1 (some 1) : 𝔼 (d + 2)) - ((northPole (d + 1) : 𝕊 (d + 1)) : 𝔼 (d + 2))‖ ^ 2) •
        horiz (q.1.2.1 (some 0) (some 1) - (2 * inner ℝ (q.1.2.1 none (some 0))
          (q.1.2.1 (some 0) (some 1)) + (q.1.2.2 (some 0) (some 1) none).toReal) •
            q.1.2.1 none (some 0)) := by
  obtain ⟨h0, h0'⟩ := stratum_ne q hq 0
  obtain ⟨h1, h1'⟩ := stratum_ne q hq 1
  have h01 : q.1.1 (some 0) ≠ q.1.1 (some 1) := hq.ne (by decide)
  rw [direction_eq q h0, direction_eq q h01, ratio_eq_edist q h0.symm, toReal_edist_div,
    position_none, stereoEquator_eq _ h0', stereoEquator_eq _ h1']
  set N : 𝔼 (d + 2) := ((northPole (d + 1) : 𝕊 (d + 1)) : 𝔼 (d + 2))
  set x₀ : 𝔼 (d + 2) := ((q.1.1 (some 0) : 𝕊 (d + 1)) : 𝔼 (d + 2))
  set x₁ : 𝔼 (d + 2) := ((q.1.1 (some 1) : 𝕊 (d + 1)) : 𝔼 (d + 2))
  have ht₀ : 0 < ‖x₀ - N‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => h0' (Subtype.ext h))
  have ht₁ : 0 < ‖x₁ - N‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => h1' (Subtype.ext h))
  have hs : 0 < ‖x₁ - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => h01 (Subtype.ext h).symm)
  have hsplit : x₁ - N = (x₀ - N) + (x₁ - x₀) := by abel
  have ht : ‖x₁ - N‖ ^ 2 = ‖x₀ - N‖ ^ 2 + 2 * inner ℝ (x₀ - N) (x₁ - x₀) + ‖x₁ - x₀‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
  have e₁ : horiz (‖x₁ - N‖⁻¹ • (x₁ - N)) = ‖x₁ - N‖⁻¹ • (horiz (x₀ - N) + horiz (x₁ - x₀)) := by
    rw [horiz_smul, hsplit, horiz_add]
  rw [norm_sub_rev N x₀, e₁, horiz_smul (‖x₀ - N‖⁻¹) (x₀ - N), real_inner_smul_left,
    real_inner_smul_right, horiz_sub (‖x₁ - x₀‖⁻¹ • (x₁ - x₀)), horiz_smul (‖x₁ - x₀‖⁻¹),
    horiz_smul _ (‖x₀ - N‖⁻¹ • (x₀ - N)), horiz_smul (‖x₀ - N‖⁻¹) (x₀ - N)]
  exact sub_smul_eq_some ht₀.ne' ht₁.ne' hs.ne' ht _ _

/-- Near a point where `x_2 = ∞` and `|∞ - x_2|/|∞ - x_1| = 0`, the Gauss map tends to the
horizontal part of the direction from `∞` to `x_2`. -/
theorem tendsto_gauss_one (p : FultonMacPherson (d + 1) 2)
    (hx : p.1.1 (some 1) = northPole (d + 1)) (hρ : p.1.2.2 none (some 1) (some 0) = 0) :
    Tendsto (fun q => (FultonMacPherson.gauss q : 𝔼 (d + 1)))
      (𝓝[(FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ] p)
      (𝓝 (horiz (p.1.2.1 none (some 1)))) := by
  have hc := continuousAt_toReal_ratio p none (some 1) (some 0)
    (by rw [hρ]; exact ENNReal.zero_ne_top)
  have hT := tendsto_gauss_of_eq p (fun q => horiz (q.1.2.1 none (some 1)) -
      (q.1.2.2 none (some 1) (some 0)).toReal • horiz (q.1.2.1 none (some 0)))
    ((continuous_horiz.comp (by fun_prop)).continuousAt.sub
      (hc.smul (continuous_horiz.comp (by fun_prop)).continuousAt))
    (by simp only [hρ, ENNReal.toReal_zero, zero_smul, sub_zero]
        exact norm_horiz_direction_none p 1 hx)
    (fun q hq hV => gauss_eq_of_sub_eq q (by
      have := (stratum_ne q hq 1).2
      exact div_pos two_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => this (Subtype.ext h)))) hV
      (stereo_sub_eq_one q hq))
  simpa only [hρ, ENNReal.toReal_zero, zero_smul, sub_zero] using hT

/-- Near a point where `x_1 = ∞` and `|∞ - x_1|/|∞ - x_2| = 0`, the Gauss map tends to MINUS the
horizontal part of the direction from `∞` to `x_1`. -/
theorem tendsto_gauss_zero (p : FultonMacPherson (d + 1) 2)
    (hx : p.1.1 (some 0) = northPole (d + 1)) (hρ : p.1.2.2 none (some 0) (some 1) = 0) :
    Tendsto (fun q => (FultonMacPherson.gauss q : 𝔼 (d + 1)))
      (𝓝[(FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ] p)
      (𝓝 (-horiz (p.1.2.1 none (some 0)))) := by
  have hc := continuousAt_toReal_ratio p none (some 0) (some 1)
    (by rw [hρ]; exact ENNReal.zero_ne_top)
  have hT := tendsto_gauss_of_eq p (fun q =>
      (q.1.2.2 none (some 0) (some 1)).toReal • horiz (q.1.2.1 none (some 1)) -
        horiz (q.1.2.1 none (some 0)))
    ((hc.smul (continuous_horiz.comp (by fun_prop)).continuousAt).sub
      (continuous_horiz.comp (by fun_prop)).continuousAt)
    (by simp only [hρ, ENNReal.toReal_zero, zero_smul, zero_sub, norm_neg]
        exact norm_horiz_direction_none p 0 hx)
    (fun q hq hV => gauss_eq_of_sub_eq q (by
      have := (stratum_ne q hq 0).2
      exact div_pos two_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => this (Subtype.ext h)))) hV
      (stereo_sub_eq_zero q hq))
  simpa only [hρ, ENNReal.toReal_zero, zero_smul, zero_sub] using hT

/-- Near a point where `x_1 = x_2 = x ≠ ∞`, the Gauss map tends to the normalised derivative of
`stereoEquator` at `x` applied to the direction coordinate from `x_1` to `x_2`. -/
theorem tendsto_gauss_diag (p : FultonMacPherson (d + 1) 2)
    (h01 : p.1.1 (some 0) = p.1.1 (some 1)) (hx : p.1.1 (some 0) ≠ northPole (d + 1)) :
    Tendsto (fun q => (FultonMacPherson.gauss q : 𝔼 (d + 1)))
      (𝓝[(FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ] p)
      (𝓝 (‖fderiv ℝ (stereoEquator (d + 1)) (p.1.1 (some 0)) (p.1.2.1 (some 0) (some 1))‖⁻¹ •
        fderiv ℝ (stereoEquator (d + 1)) (p.1.1 (some 0)) (p.1.2.1 (some 0) (some 1)))) := by
  set x : 𝔼 (d + 2) := ((p.1.1 (some 0) : 𝕊 (d + 1)) : 𝔼 (d + 2)) with hxdef
  set L := fderiv ℝ (stereoEquator (d + 1)) x
  have hu := one_sub_last_pos _ hx
  have hS : HasStrictFDerivAt (stereoEquator (d + 1)) L x :=
    (contDiffAt_stereoEquator hu.ne').hasStrictFDerivAt one_ne_zero
  have hLw : L (p.1.2.1 (some 0) (some 1)) ≠ 0 := by
    refine fderiv_stereoEquator_ne_zero _ hx (norm_direction p (by decide)) ?_
    have := inner_direction_add p (some 0) (some 1)
    rw [← h01, inner_add_right] at this
    linarith
  have hφ : Tendsto (fun q : FultonMacPherson (d + 1) 2 =>
      ((q.1.1 (some 1) : 𝔼 (d + 2)), (q.1.1 (some 0) : 𝔼 (d + 2)))) (𝓝 p) (𝓝 (x, x)) := by
    have hc : Continuous fun q : FultonMacPherson (d + 1) 2 =>
        ((q.1.1 (some 1) : 𝔼 (d + 2)), (q.1.1 (some 0) : 𝔼 (d + 2))) := by fun_prop
    have := hc.tendsto p
    simp only [x, h01] at this ⊢
    exact this
  have hE := tendsto_inv_norm_smul_of_isLittleO (hS.isLittleO.comp_tendsto hφ)
  have hLc : Tendsto (fun q : FultonMacPherson (d + 1) 2 => L (q.1.2.1 (some 0) (some 1))) (𝓝 p)
      (𝓝 (L (p.1.2.1 (some 0) (some 1)))) :=
    (L.continuous.comp (by fun_prop : Continuous fun q : FultonMacPherson (d + 1) 2 =>
      q.1.2.1 (some 0) (some 1))).tendsto p
  set D : FultonMacPherson (d + 1) 2 → 𝔼 (d + 1) := fun q =>
    ‖(q.1.1 (some 1) : 𝔼 (d + 2)) - q.1.1 (some 0)‖⁻¹ •
      (stereoEquator (d + 1) (q.1.1 (some 1)) - stereoEquator (d + 1) (q.1.1 (some 0)))
  have hD : Tendsto D (𝓝[(FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ] p)
      (𝓝 (L (p.1.2.1 (some 0) (some 1)))) := by
    have := (hLc.add hE).mono_left (nhdsWithin_le_nhds (s :=
      (FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ))
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq' : q.1.1 (some 0) ≠ q.1.1 (some 1) :=
      (not_not.1 hq).ne (by decide)
    simp only [Function.comp_apply, D]
    rw [direction_eq q hq', L.map_smul, ← smul_add, add_sub_cancel]
  have hN := (hD.norm.inv₀ (norm_ne_zero_iff.2 hLw)).smul hD
  refine hN.congr' ?_
  filter_upwards [hD.eventually_ne hLw, self_mem_nhdsWithin] with q hq hb
  have hq' : q.1.1 (some 0) ≠ q.1.1 (some 1) := (not_not.1 hb).ne (by decide)
  have hs : 0 < ‖(q.1.1 (some 1) : 𝔼 (d + 2)) - q.1.1 (some 0)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => hq' (Subtype.ext h).symm)
  refine (gauss_eq_of_sub_eq q hs hq ?_).symm
  simp only [D, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- At a point where `x_1 = x_2 = ∞`, the open-stratum Gauss map has a limit. -/
theorem exists_tendsto_gauss_triple (p : FultonMacPherson (d + 1) 2)
    (h0 : p.1.1 (some 0) = northPole (d + 1)) (h1 : p.1.1 (some 1) = northPole (d + 1)) :
    ∃ v : 𝔼 (d + 1), ‖v‖ = 1 ∧ Tendsto (fun q => (FultonMacPherson.gauss q : 𝔼 (d + 1)))
      (𝓝[(FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ] p) (𝓝 v) := by
  by_cases hρ : p.1.2.2 none (some 1) (some 0) = 0
  · exact ⟨_, norm_horiz_direction_none p 1 h1, tendsto_gauss_one p h1 hρ⟩
  by_cases hρ' : p.1.2.2 none (some 0) (some 1) = 0
  · exact ⟨_, by rw [norm_neg]; exact norm_horiz_direction_none p 0 h0,
      tendsto_gauss_zero p h0 hρ'⟩
  have hρt : p.1.2.2 none (some 1) (some 0) ≠ ⊤ := fun h => hρ' (by
    rw [ratio_none_inv, h, ENNReal.inv_top])
  have hc := continuousAt_toReal_ratio p none (some 1) (some 0) hρt
  by_cases hV : horiz (p.1.2.1 none (some 1)) -
      (p.1.2.2 none (some 1) (some 0)).toReal • horiz (p.1.2.1 none (some 0)) ≠ 0
  · refine ⟨_, norm_inv_smul_self hV, tendsto_gauss_of_ne p
      (fun q => horiz (q.1.2.1 none (some 1)) -
        (q.1.2.2 none (some 1) (some 0)).toReal • horiz (q.1.2.1 none (some 0)))
      ((continuous_horiz.comp (by fun_prop)).continuousAt.sub
        (hc.smul (continuous_horiz.comp (by fun_prop)).continuousAt)) hV
      (fun q hq hV => gauss_eq_of_sub_eq q (by
        have := (stratum_ne q hq 1).2
        exact div_pos two_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => this (Subtype.ext h)))) hV
        (stereo_sub_eq_one q hq))⟩
  rw [not_not, sub_eq_zero] at hV
  have hσt : p.1.2.2 (some 0) (some 1) none ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hρt⟩) (ratio_some_le p)
  have hn0 := norm_horiz_direction_none p 0 h0
  have hn1 := norm_horiz_direction_none p 1 h1
  have hl : ∀ k : Fin 2, p.1.1 (some k) = northPole (d + 1) →
      p.1.2.1 none (some k) (Fin.last (d + 1)) = 0 := fun k hk => by
    have := direction_none_last p k
    rw [hk, position_none, sub_self, norm_zero, neg_zero] at this
    linarith
  have hρ1 : (p.1.2.2 none (some 1) (some 0)).toReal = 1 := by
    have := congrArg norm hV
    rw [norm_smul, hn1, hn0, mul_one, Real.norm_of_nonneg ENNReal.toReal_nonneg] at this
    exact this.symm
  rw [hρ1, one_smul] at hV
  have hR := ratio_direction_relation p hρt hσt
  rw [hρ1, one_smul] at hR
  set w := p.1.2.1 (some 0) (some 1)
  set σ := (p.1.2.2 (some 0) (some 1) none).toReal
  have hσw : σ • w = p.1.2.1 none (some 1) - p.1.2.1 none (some 0) := by rw [hR]; abel
  have hσ0 : σ = 0 := by
    have hh : horiz (σ • w) = 0 := by rw [hσw, horiz_sub, hV, sub_self]
    have hla : (σ • w) (Fin.last (d + 1)) = 0 := by
      rw [hσw, PiLp.sub_apply, hl 1 h1, hl 0 h0, sub_self]
    have := norm_sq_eq_horiz (σ • w)
    rw [hh, hla, norm_zero] at this
    have hz : σ • w = 0 := by
      have : ‖σ • w‖ = 0 := by nlinarith [norm_nonneg (σ • w)]
      exact norm_eq_zero.1 this
    rcases smul_eq_zero.1 hz with h | h
    · exact h
    · have := norm_direction p (i := some 0) (j := some 1) (by decide)
      rw [← show w = p.1.2.1 (some 0) (some 1) from rfl, h, norm_zero] at this
      exact absurd this zero_ne_one
  have hwl : w (Fin.last (d + 1)) = 0 := by
    have := abs_direction_last_le p
    rw [h0, h1, position_none, sub_self, norm_zero, add_zero, zero_div] at this
    exact abs_nonpos_iff.1 this
  have hσc := continuousAt_toReal_ratio p (some 0) (some 1) none hσt
  have hV3 :
      horiz (w - (2 * inner ℝ (p.1.2.1 none (some 0)) w + σ) • p.1.2.1 none (some 0)) ≠ 0 := by
    intro hz
    rw [hσ0, add_zero, horiz_sub, horiz_smul, sub_eq_zero] at hz
    have hk := inner_eq_horiz (p.1.2.1 none (some 0)) w
    rw [hl 0 h0, zero_mul, add_zero, hz, real_inner_smul_right, real_inner_self_eq_norm_sq, hn0,
      one_pow, mul_one] at hk
    have hk0 : inner ℝ (p.1.2.1 none (some 0)) w = 0 := by linarith
    rw [hk0, mul_zero, zero_smul] at hz
    have := norm_sq_eq_horiz w
    rw [hz, hwl, norm_zero, norm_direction p (i := some 0) (j := some 1) (by decide)] at this
    norm_num at this
  refine ⟨_, norm_inv_smul_self hV3, tendsto_gauss_of_ne p
    (fun q => horiz (q.1.2.1 (some 0) (some 1) -
      (2 * inner ℝ (q.1.2.1 none (some 0)) (q.1.2.1 (some 0) (some 1)) +
        (q.1.2.2 (some 0) (some 1) none).toReal) • q.1.2.1 none (some 0)))
    (continuous_horiz.continuousAt.comp ((Continuous.continuousAt (by fun_prop)).sub
      (((continuousAt_const.mul (Continuous.continuousAt (by fun_prop))).add hσc).smul
        (Continuous.continuousAt (by fun_prop))))) hV3
    (fun q hq hV => gauss_eq_of_sub_eq q ?_ hV (stereo_sub_eq_some q hq))⟩
  have h1' := (stratum_ne q hq 1).2
  have h01 : q.1.1 (some 0) ≠ q.1.1 (some 1) := hq.ne (by decide)
  exact div_pos (mul_pos two_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => h01 (Subtype.ext h).symm)))
    (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => h1' (Subtype.ext h))) 2)

end GaussDictionary

/-- Dictionary (a): at every point `p` of `∂C̄_2(S^{d+1}, ∞)` the open-stratum Gauss map has a limit
along `𝓝[boundaryᶜ] p`; `φ₀ p` is that limit (`gaussMap_eq_of_tendsto`). -/
theorem exists_tendsto_gauss
    (p : (FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))) :
    ∃ w : 𝕊 d, Tendsto FultonMacPherson.gauss
      (𝓝[(FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ] p.1) (𝓝 w) := by
  obtain ⟨q, hq⟩ := p
  have hq' : ¬ Function.Injective q.1.1 := hq
  suffices h : ∃ v : 𝔼 (d + 1), ‖v‖ = 1 ∧
      Tendsto (fun q' => (FultonMacPherson.gauss q' : 𝔼 (d + 1)))
      (𝓝[(FultonMacPherson.boundary : Set (FultonMacPherson (d + 1) 2))ᶜ] q) (𝓝 v) by
    obtain ⟨v, hv, hT⟩ := h
    exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, tendsto_subtype_rng.2 hT⟩
  have hfin : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> decide
  by_cases h0 : q.1.1 (some 0) = northPole (d + 1) <;>
    by_cases h1 : q.1.1 (some 1) = northPole (d + 1)
  · exact GaussDictionary.exists_tendsto_gauss_triple q h0 h1
  · have hρ : q.1.2.2 none (some 0) (some 1) = 0 := by
      rw [GaussDictionary.ratio_eq_edist q (i := none) (j := some 0) (k := some 1)
        (by rw [position_none]; exact Ne.symm h1), position_none, h0, edist_self, ENNReal.zero_div]
    exact ⟨_, by rw [norm_neg]; exact GaussDictionary.norm_horiz_direction_none q 0 h0,
      GaussDictionary.tendsto_gauss_zero q h0 hρ⟩
  · have hρ : q.1.2.2 none (some 1) (some 0) = 0 := by
      rw [GaussDictionary.ratio_eq_edist q (i := none) (j := some 1) (k := some 0)
        (by rw [position_none]; exact Ne.symm h0), position_none, h1, edist_self, ENNReal.zero_div]
    exact ⟨_, GaussDictionary.norm_horiz_direction_none q 1 h1,
      GaussDictionary.tendsto_gauss_one q h1 hρ⟩
  · have h01 : q.1.1 (some 0) = q.1.1 (some 1) := by
      by_contra h01
      refine hq' fun a b hab => ?_
      rcases a with _ | a <;> rcases b with _ | b
      · rfl
      · rw [position_none] at hab
        rcases hfin b with rfl | rfl
        · exact absurd hab.symm h0
        · exact absurd hab.symm h1
      · rw [position_none] at hab
        rcases hfin a with rfl | rfl
        · exact absurd hab h0
        · exact absurd hab h1
      · rcases hfin a with rfl | rfl <;> rcases hfin b with rfl | rfl
        · rfl
        · exact absurd hab h01
        · exact absurd hab.symm h01
        · rfl
    have hL := GaussDictionary.fderiv_stereoEquator_ne_zero _ h0
      (w := q.1.2.1 (some 0) (some 1)) (norm_direction q (by decide)) (by
        have := GaussDictionary.inner_direction_add q (some 0) (some 1)
        rw [← h01, inner_add_right] at this
        linarith)
    exact ⟨_, GaussDictionary.norm_inv_smul_self hL, GaussDictionary.tendsto_gauss_diag q h01 h0⟩

/-- Dictionary (b): on the face `∂_{2,∞}` (`x_2 = ∞`) the Gauss map `φ₀` is the horizontal part
of the direction coordinate from `∞` to `x_2`. -/
theorem gaussMap_face_one_none (p : FultonMacPherson (d + 1) 2)
    (hp : p ∈ FultonMacPherson.face ({some 1, none} : Finset (Option (Fin 2)))) :
    (FultonMacPherson.gaussMap ⟨p, face_subset_boundary _ (by decide) hp⟩ : 𝔼 (d + 1)) =
      WithLp.toLp 2 fun i => p.1.2.1 none (some 1) (Fin.castSucc i) := by
  have hx : p.1.1 (some 1) = northPole (d + 1) :=
    (GaussDictionary.face_position _ p hp (by decide) (by decide)).trans (position_none p)
  have hρ : p.1.2.2 none (some 1) (some 0) = 0 := face_ratio _ p hp (by decide) (by decide) (by decide)
  have hn := GaussDictionary.norm_horiz_direction_none p 1 hx
  have h := gaussMap_eq_of_tendsto ⟨p, face_subset_boundary _ (by decide) hp⟩
    ⟨GaussDictionary.horiz (p.1.2.1 none (some 1)), mem_sphere_zero_iff_norm.2 hn⟩
    (tendsto_subtype_rng.2 (GaussDictionary.tendsto_gauss_one p hx hρ))
  rw [h]
  rfl

/-- Dictionary (c): on the face `∂_{1,∞}` (`x_1 = ∞`, i.e. over `{∞} × S^{d+1}`) the Gauss map
`φ₀` is MINUS the horizontal part of the direction coordinate from `∞` to `x_1`. -/
theorem gaussMap_face_zero_none (p : FultonMacPherson (d + 1) 2)
    (hp : p ∈ FultonMacPherson.face ({some 0, none} : Finset (Option (Fin 2)))) :
    (FultonMacPherson.gaussMap ⟨p, face_subset_boundary _ (by decide) hp⟩ : 𝔼 (d + 1)) =
      -WithLp.toLp 2 fun i => p.1.2.1 none (some 0) (Fin.castSucc i) := by
  have hx : p.1.1 (some 0) = northPole (d + 1) :=
    (GaussDictionary.face_position _ p hp (by decide) (by decide)).trans (position_none p)
  have hρ : p.1.2.2 none (some 0) (some 1) = 0 := face_ratio _ p hp (by decide) (by decide) (by decide)
  have hn : ‖-GaussDictionary.horiz (p.1.2.1 none (some 0))‖ = 1 := by
    rw [norm_neg]
    exact GaussDictionary.norm_horiz_direction_none p 0 hx
  have h := gaussMap_eq_of_tendsto ⟨p, face_subset_boundary _ (by decide) hp⟩
    ⟨-GaussDictionary.horiz (p.1.2.1 none (some 0)), mem_sphere_zero_iff_norm.2 hn⟩
    (tendsto_subtype_rng.2 (GaussDictionary.tendsto_gauss_zero p hx hρ))
  rw [h]
  rfl

/-- Dictionary (d): on the face `∂_{1,2}` over `x ≠ ∞` (`x_1 = x_2 = x`) the Gauss map `φ₀` is the
normalised derivative of `stereoEquator` at `x` applied to the direction coordinate from `x_1` to
`x_2`. -/
theorem gaussMap_face_zero_one (p : FultonMacPherson (d + 1) 2)
    (hp : p ∈ FultonMacPherson.face ({some 0, some 1} : Finset (Option (Fin 2))))
    (hx : p.1.1 (some 0) ≠ northPole (d + 1)) :
    (FultonMacPherson.gaussMap ⟨p, face_subset_boundary _ (by decide) hp⟩ : 𝔼 (d + 1)) =
      ‖fderiv ℝ (stereoEquator (d + 1)) (p.1.1 (some 0)) (p.1.2.1 (some 0) (some 1))‖⁻¹ •
        fderiv ℝ (stereoEquator (d + 1)) (p.1.1 (some 0)) (p.1.2.1 (some 0) (some 1)) := by
  have h01 : p.1.1 (some 0) = p.1.1 (some 1) :=
    GaussDictionary.face_position _ p hp (by decide) (by decide)
  have hL := GaussDictionary.fderiv_stereoEquator_ne_zero _ hx
    (w := p.1.2.1 (some 0) (some 1)) (norm_direction p (by decide)) (by
      have := GaussDictionary.inner_direction_add p (some 0) (some 1)
      rw [← h01, inner_add_right] at this
      linarith)
  have hn : ‖‖fderiv ℝ (stereoEquator (d + 1)) (p.1.1 (some 0)) (p.1.2.1 (some 0) (some 1))‖⁻¹ •
      fderiv ℝ (stereoEquator (d + 1)) (p.1.1 (some 0)) (p.1.2.1 (some 0) (some 1))‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hL)]
  have h := gaussMap_eq_of_tendsto ⟨p, face_subset_boundary _ (by decide) hp⟩
    ⟨_, mem_sphere_zero_iff_norm.2 hn⟩
    (tendsto_subtype_rng.2 (GaussDictionary.tendsto_gauss_diag p h01 hx))
  rw [h]

/-- `S^1` is oriented counterclockwise: `o(S^1)_{e_0}(e_1) = 1` (outward normal first). -/
theorem sphereOrientationForm_circle :
    EuclideanSpace.sphereOrientationForm 1 (EuclideanSpace.single 0 1)
      ![EuclideanSpace.single 1 1] = 1 := by
  have he : ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] =
      ⇑(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    funext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  simp only [EuclideanSpace.sphereOrientationForm, AlternatingMap.curryLeft_apply_apply]
  rw [he, Module.Basis.det_self]

/-- Reversing one vector in each of the two blocks keeps a frame of `C_2(S^{d+1}, ∞)` positive:
`o(C_2) = o_{x_1} ∧ o_{x_2}` is the product orientation, not ⸢each block positive⸣. -/
theorem isPositiveFrame_neg_neg (c : SphereConfigurationSpace (d + 1) 2)
    (v : Fin 2 → Fin (d + 1) → 𝔼 (d + 2)) (h : IsPositiveFrame c v) :
    IsPositiveFrame c fun k => Function.update (v k) 0 (-v k 0) := by
  refine ⟨fun k a => ?_, ?_⟩
  · dsimp only
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [Function.update_self, inner_neg_right, h.1 k 0, neg_zero]
    · rw [Function.update_of_ne ha]
      exact h.1 k a
  · have h2 := h.2
    rw [Fin.prod_univ_two] at h2 ⊢
    simp only [AlternatingMap.map_update_neg, Function.update_eq_self, neg_mul_neg]
    exact h2

end SphereConfigurationSpace

namespace DiskBundle.FultonMacPhersonBundleCore

variable {d n : ℕ} {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {J : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {Z : DiskBundle J B d}

/-- Transitions of `EC̄^n(π)` fix every point of a configuration lying in `U∞`. -/
theorem coordChange_position_of_mem_upperHemisphere (E : FultonMacPhersonBundleCore Z n)
    (i j : Z.ι) (b : B) (p : SphereConfigurationSpace.FultonMacPherson d n) (k : Fin n)
    (hk : p.1.1 (some k) ∈ upperHemisphere d) :
    (E.coordChange i j b p).1.1 (some k) = p.1.1 (some k) := by
  rw [E.coordChange_position]
  unfold diffDiskBoundary.sphereAct
  exact if_neg (not_lt.2 hk)

/-- Transitions of `EC̄^n(π)` move a point at `y ∈ int D^d` to `g_{ij}(b)(y)`: the diagonal
action of the transitions of `π`, in the same direction. -/
theorem coordChange_position_stereo (E : FultonMacPhersonBundleCore Z n) (i j : Z.ι) (b : B)
    (p : SphereConfigurationSpace.FultonMacPherson d n) (k : Fin n) {y : 𝔼 d} (hy : ‖y‖ < 1)
    (hp : p.1.1 (some k) = stereoEquatorSymm d y) :
    (E.coordChange i j b p).1.1 (some k) =
      stereoEquatorSymm d ((Z.coordChange i j b : Equiv.Perm (𝔼 d)) y) := by
  rw [E.coordChange_position, hp]
  unfold diffDiskBoundary.sphereAct
  rw [if_pos (SphereConfigurationSpace.stereo_last_neg hy),
    SphereConfigurationSpace.stereo_left_inv]

end DiskBundle.FultonMacPhersonBundleCore

namespace NormalizedConfigurationSpace

variable {d n : ℕ}

/-- `S_1(ℝ^d)` is empty: one point at the origin has `∑ |y_ℓ|² = 0 ≠ 1`. -/
theorem isEmpty_one : IsEmpty (NormalizedConfigurationSpace d 1) :=
  ⟨fun y => by
    have h := y.2.2
    rw [Fin.sum_univ_one, y.2.1 0 rfl, norm_zero] at h
    norm_num at h⟩

/-- `S_2(ℝ^d) ≅ S^{d-1}` by `y ↦ y_2`: injective with image the unit sphere. -/
theorem two_injective_and_range :
    Function.Injective (fun y : NormalizedConfigurationSpace d 2 => y.1.1 1) ∧
      range (fun y : NormalizedConfigurationSpace d 2 => y.1.1 1) = sphere 0 1 := by
  refine ⟨fun y y' h => ?_, ?_⟩
  · apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (y.2.1 0 rfl).trans (y'.2.1 0 rfl).symm
    · exact h
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      have h := y.2.2
      rw [Fin.sum_univ_two, y.2.1 0 rfl, norm_zero] at h
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg (y.1.1 1)]
    · intro hx
      have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
      have hne : (0 : 𝔼 d) ≠ x := by rintro rfl; simp at hx'
      refine ⟨⟨⟨![0, x], fun i j hij => ?_⟩, fun i hi => ?_, ?_⟩, rfl⟩
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij.symm hne
        · rfl
      · have : i = 0 := Fin.ext hi
        subst this
        rfl
      · simp [Fin.sum_univ_two, hx']

/-- Every point of `S̄_{n+1}(ℝ^d)` has its first point at the south pole (`y_1 = 0`). -/
theorem closureFM_first (p : SphereConfigurationSpace.FultonMacPherson d (n + 1))
    (hp : p ∈ closureFM d (n + 1)) : p.1.1 (some 0) = stereoEquatorSymm d 0 := by
  refine (closure_minimal ?_ (isClosed_eq ?_ continuous_const) :
    closureFM d (n + 1) ⊆ {q | q.1.1 (some 0) = stereoEquatorSymm d 0}) hp
  · rintro q ⟨y, hy⟩
    rw [mem_ofPred_eq, hy 0, y.2.1 0 rfl]
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_subtype_val)

end NormalizedConfigurationSpace

namespace DiskBundle.FultonMacPhersonBundleCore

open SphereConfigurationSpace

/-- The associated bundle `C̄^n(π)` of the product `(D^d, ∂)`-bundle over `ℝ`: the product bundle
`ℝ × C̄_n(S^d, ∞) → ℝ`, one chart, whose transitions are the diagonal action of the identity. -/
def productFultonMacPhersonBundleCore (d n : ℕ) :
    FultonMacPhersonBundleCore (DiskTwist.productDiskBundle d) n where
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := trivial
  coordChange _ _ _ p := p
  coordChange_self _ _ _ _ := rfl
  continuousOn_coordChange _ _ := continuous_snd.continuousOn
  coordChange_comp _ _ _ _ _ _ := rfl
  baseSet_eq := rfl
  indexAt_eq := rfl
  coordChange_position _ _ _ _ _ := (DiskTwist.sphereAct_one _).symm

/-- The product bundle `ℝ × C̄₂(S⁴, ∞) → ℝ` of the product `(D⁴, ∂)`-bundle: the degenerate
term, all of whose transitions are the identity. -/
def fmBundleCore_four_two : FultonMacPhersonBundleCore (DiskTwist.productDiskBundle 4) 2 :=
  productFultonMacPhersonBundleCore 4 2

/-- Every transition of the product bundle is the identity of `C̄_n(S^d, ∞)`. -/
theorem productFultonMacPhersonBundleCore_coordChange (d n : ℕ) (i j : Unit) (b : ℝ)
    (p : FultonMacPherson d n) : (productFultonMacPhersonBundleCore d n).coordChange i j b p = p :=
  rfl

/-- The ambient space of Sinha's coordinates of `C̄_n(S^d, ∞)`: positions, directions, ratios. -/
abbrev FMAmbient (d n : ℕ) : Type :=
  (Option (Fin n) → 𝕊 d) × (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
    (Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ≥0∞)

/-- Sinha's coordinates are continuous at pairwise distinct labelled points. -/
theorem continuousAt_fmCoord {d n : ℕ} {x : Option (Fin n) → 𝕊 d}
    (hx : Function.Injective x) : ContinuousAt fmCoord x := by
  have hcv : ∀ i, Continuous fun y : Option (Fin n) → 𝕊 d => (y i : 𝔼 (d + 1)) :=
    fun i => continuous_subtype_val.comp (continuous_apply i)
  unfold fmCoord
  refine continuousAt_id.prodMk (ContinuousAt.prodMk ?_ ?_)
  · refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, smul_zero]
      exact continuousAt_const
    · have hv : ((x j : 𝔼 (d + 1)) - x i) ≠ 0 :=
        sub_ne_zero.2 fun h => hij (hx (Subtype.ext h)).symm
      have hc := ((hcv j).sub (hcv i)).continuousAt (x := x)
      exact (hc.norm.inv₀ (norm_ne_zero_iff.2 hv)).smul hc
  · refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ?_
    have he : ∀ a b, ContinuousAt (fun y : Option (Fin n) → 𝕊 d => edist (y a) (y b)) x :=
      fun a b => ((continuous_apply a).edist (continuous_apply b)).continuousAt
    by_cases hik : i = k
    · subst hik
      by_cases hij : i = j
      · subst hij
        simp only [edist_self, ENNReal.zero_div]
        exact continuousAt_const
      · exact ENNReal.Tendsto.div (he i j) (Or.inl (edist_pos.2 (hx.ne hij)).ne') (he i i)
          (Or.inl (edist_ne_top _ _))
    · exact ENNReal.Tendsto.div (he i j) (Or.inr (edist_pos.2 (hx.ne hik)).ne') (he i k)
        (Or.inl (edist_ne_top _ _))

/-- A point of `C̄_n(S^d, ∞)` whose positions are pairwise distinct is given by Sinha's
coordinates of its positions: it lies in the open stratum. -/
theorem eq_fmCoord {d n : ℕ} (p : FultonMacPherson d n) (hp : Function.Injective p.1.1) :
    p.1 = fmCoord p.1.1 := by
  have hC : IsClosed {q : FMAmbient d n | Function.Injective q.1 → q = fmCoord q.1} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro q hq
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hq
    obtain ⟨hinj, hne⟩ := hq
    have h1 : ∀ᶠ q' in 𝓝 q, ∀ i j, i ≠ j → q'.1 i ≠ q'.1 j := by
      refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h => absurd hij h
      · have hi : Continuous fun q : FMAmbient d n => q.1 i :=
          (continuous_apply i).comp continuous_fst
        have hj : Continuous fun q : FMAmbient d n => q.1 j :=
          (continuous_apply j).comp continuous_fst
        exact ((hi.prodMk hj).continuousAt.eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hinj.ne hij))).mono
            fun _ h _ => h
    have h2 : ∀ᶠ q' in 𝓝 q, q' ≠ fmCoord q'.1 :=
      (continuousAt_id.prodMk
        ((continuousAt_fmCoord hinj).comp continuous_fst.continuousAt)).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
    filter_upwards [h1, h2] with q' h1 h2
    exact fun h => h2 (h fun a b hab => by_contra fun hne => h1 a b hne hab)
  exact closure_minimal (fun q hq => by obtain ⟨c, rfl⟩ := hq; exact fun _ => rfl) hC p.2 hp

/-- The configuration of one point `x ≠ ∞` of `S²`. -/
def onePointConf (x : 𝕊 2) (hx : x ≠ EuclideanSpace.northPole 2) : SphereConfigurationSpace 2 1 :=
  ⟨fun _ => ⟨x, hx⟩, fun a b _ => Subsingleton.elim a b⟩

/-- A point of `C̄₁(S², ∞)` whose position is `y ≠ ∞` is the interior point of the configuration
`y`. -/
theorem ofConf_onePointConf (p : FultonMacPherson 2 1) (y : 𝕊 2)
    (hy : y ≠ EuclideanSpace.northPole 2) (e : y = p.1.1 (some 0)) :
    ofConf (onePointConf y hy) = p := by
  have hinj : Function.Injective p.1.1 := by
    rintro (_ | a) (_ | b) h
    · rfl
    · rw [position_none, ← Subsingleton.elim 0 b, ← e] at h
      exact absurd h.symm hy
    · rw [position_none, ← Subsingleton.elim 0 a, ← e] at h
      exact absurd h hy
    · rw [Subsingleton.elim a b]
  refine Subtype.ext ?_
  change fmCoord (withInfty (onePointConf y hy)) = p.1
  rw [eq_fmCoord p hinj]
  congr 1
  funext o
  rcases o with _ | k
  · exact (position_none p).symm
  · rw [← Subsingleton.elim 0 k]
    exact e

/-- The twist by `t` acting on `C̄₁(S², ∞)`: it moves the position `x ≠ ∞` to `sAct t x` and fixes
the points at `∞`. -/
def fmTwist (t : ℝ) (p : FultonMacPherson 2 1) : FultonMacPherson 2 1 :=
  if h : p.1.1 (some 0) = EuclideanSpace.northPole 2 then p else
    ofConf (onePointConf (DiskTwist.sAct t (p.1.1 (some 0))) (DiskTwist.sAct_ne_northPole t h))

/-- `fmTwist t` moves the position by the twist `t`. -/
theorem fmTwist_position (t : ℝ) (p : FultonMacPherson 2 1) (k : Fin 1) :
    (fmTwist t p).1.1 (some k) = DiskTwist.sAct t (p.1.1 (some k)) := by
  rw [← Subsingleton.elim 0 k]
  unfold fmTwist
  split_ifs with h
  · rw [h, DiskTwist.sAct_northPole]
  · rfl

/-- Two one-point configurations with the same point give the same point of `C̄₁(S², ∞)`. -/
theorem ofConf_onePointConf_eq {y y' : 𝕊 2} (hy : y ≠ EuclideanSpace.northPole 2)
    (hy' : y' ≠ EuclideanSpace.northPole 2) (e : y = y') :
    ofConf (onePointConf y hy) = ofConf (onePointConf y' hy') := by
  subst e
  rfl

/-- `fmTwist` is an action of the additive group `ℝ` on `C̄₁(S², ∞)`. -/
theorem fmTwist_fmTwist (a b : ℝ) (p : FultonMacPherson 2 1) :
    fmTwist b (fmTwist a p) = fmTwist (a + b) p := by
  by_cases h : p.1.1 (some 0) = EuclideanSpace.northPole 2
  · have ha : fmTwist a p = p := dif_pos h
    rw [ha, show fmTwist b p = p from dif_pos h, show fmTwist (a + b) p = p from dif_pos h]
  · have h' : (fmTwist a p).1.1 (some 0) ≠ EuclideanSpace.northPole 2 := by
      rw [fmTwist_position]
      exact DiskTwist.sAct_ne_northPole a h
    have e1 : fmTwist b (fmTwist a p) =
        ofConf (onePointConf _ (DiskTwist.sAct_ne_northPole b h')) := dif_neg h'
    have e2 : fmTwist (a + b) p =
        ofConf (onePointConf _ (DiskTwist.sAct_ne_northPole (a + b) h)) := dif_neg h
    rw [e1, e2]
    exact ofConf_onePointConf_eq _ _ (by rw [fmTwist_position, DiskTwist.sAct_sAct])

/-- `fmTwist 0` is the identity. -/
theorem fmTwist_zero (p : FultonMacPherson 2 1) : fmTwist 0 p = p := by
  unfold fmTwist
  split_ifs with h
  · rfl
  · exact ofConf_onePointConf _ _ _ (DiskTwist.sAct_zero _)

/-- `fmTwist t` fixes every point whose position has last coordinate `> -3/5`. -/
theorem fmTwist_of_gt (t : ℝ) (p : FultonMacPherson 2 1)
    (hp : -3 / 5 < ((p.1.1 (some 0) : 𝕊 2) : 𝔼 3) (Fin.last 2)) : fmTwist t p = p := by
  unfold fmTwist
  split_ifs with h
  · rfl
  · exact ofConf_onePointConf _ _ _ (DiskTwist.sAct_of_gt t hp)

/-- The positions `(y, ∞)` of the one-point configuration `y`. -/
def onePointPos (y : 𝕊 2) (o : Option (Fin 1)) : 𝕊 2 :=
  o.elim (EuclideanSpace.northPole 2) fun _ => y

/-- The positions of a one-point configuration depend continuously on the point. -/
theorem continuous_onePointPos : Continuous onePointPos :=
  continuous_pi fun o => by
    rcases o with _ | k
    exacts [continuous_const, continuous_id]

/-- The positions `(y, ∞)` are distinct when `y ≠ ∞`. -/
theorem onePointPos_injective {y : 𝕊 2} (hy : y ≠ EuclideanSpace.northPole 2) :
    Function.Injective (onePointPos y) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd h.symm hy
  · exact absurd h hy
  · rw [Subsingleton.elim a b]

/-- `fmTwist t` is continuous: near a point at `∞` it is the identity, elsewhere it is Sinha's
coordinates of the twisted position. -/
theorem continuous_fmTwist (t : ℝ) : Continuous (fmTwist t) := by
  have hpos : Continuous fun q : FultonMacPherson 2 1 => q.1.1 (some 0) :=
    (continuous_apply _).comp (continuous_fst.comp continuous_subtype_val)
  have hl : Continuous fun q : FultonMacPherson 2 1 =>
      ((q.1.1 (some 0) : 𝕊 2) : 𝔼 3) (Fin.last 2) :=
    ((continuous_apply (Fin.last 2)).comp (PiLp.continuous_ofLp 2 _)).comp
      (continuous_subtype_val.comp hpos)
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases h : p.1.1 (some 0) = EuclideanSpace.northPole 2
  · have h1 : -3 / 5 < ((p.1.1 (some 0) : 𝕊 2) : 𝔼 3) (Fin.last 2) := by
      rw [h]
      simp [EuclideanSpace.northPole]
      norm_num
    exact continuousAt_id.congr ((hl.continuousAt.eventually (lt_mem_nhds h1)).mono
      fun q hq => (fmTwist_of_gt t q hq).symm)
  · have hev : ∀ᶠ q in 𝓝 p, q.1.1 (some 0) ≠ EuclideanSpace.northPole 2 :=
      hpos.continuousAt.eventually_ne h
    have key : ∀ q : FultonMacPherson 2 1, q.1.1 (some 0) ≠ EuclideanSpace.northPole 2 →
        (fmTwist t q).1 = fmCoord (onePointPos (DiskTwist.sAct t (q.1.1 (some 0)))) :=
      fun q hq => by
        rw [fmTwist, dif_neg hq]
        rfl
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine ContinuousAt.congr ?_ (hev.mono fun q hq => (key q hq).symm)
    have hc : Continuous fun q : FultonMacPherson 2 1 =>
        onePointPos (DiskTwist.sAct t (q.1.1 (some 0))) :=
      continuous_onePointPos.comp ((DiskTwist.continuous_sAct t).comp hpos)
    exact (continuousAt_fmCoord (onePointPos_injective (DiskTwist.sAct_ne_northPole t h))).comp
      (x := p) hc.continuousAt

/-- The associated `C̄₁(S², ∞)`-bundle `C̄¹(π) : EC̄¹(π) → ℝ` of the two-chart `(D², ∂)`-bundle
`π = twistDiskBundle` over `ℝ`.

The construction follows Watanabe, Some exotic nontrivial elements … (S⁴), §2.2, unnumbered,
p. 6. There, the configuration-space bundle associated to a `(D^d, ∂)`-bundle `π` is built from
the charts of `π`, with the structure group acting on configurations. The bundle defined here is
an example of that construction chosen for this library; the source gives no example at this
point.

Identification: both charts lie over all of `ℝ` with fibre `C̄₁(S², ∞)`, whose points are one
point `x ∈ S² − ∞` or its limits at `∞`. The transition from chart `i` to chart `j` sends `x` to
`g · x`, with `g = twist (e_j - e_i)` in `Diff(D², ∂)` and `e_false = 0`, `e_true = 1`.
The twist by `1` is not the identity: it rotates `(1/4, 0)` off its axis.

Collapsed at this term: `n = 1`, so the diagonal action has one leg and the only face is
`{1, ∞}`, fixed pointwise by every transition. The cocycle is the coboundary `h_j h_i⁻¹` with
`h_i = twist e_i`, constant in `b`, so the bundle is globally trivial. The source's own instances
are `n = 2` (p. 7) and `n = 2k`, `d = 4` (p. 8).

Limits: `n = 1`, so the action moves one point and no collision face occurs. `d = 2`: §2.2 is
written for every `d`, and `d = 4` is assumed from §2.4, p. 8. The cocycle is a coboundary, so
the bundle is isomorphic to the product. Over `ℝ` every such bundle is trivial. -/
def twistFMBundleCore : FultonMacPhersonBundleCore DiskTwist.twistDiskBundle 1 where
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := false
  mem_baseSet_at _ := trivial
  coordChange i j _ p := fmTwist (DiskTwist.chartExp j - DiskTwist.chartExp i) p
  coordChange_self i _ _ p := by
    rw [sub_self]
    exact fmTwist_zero p
  continuousOn_coordChange _ _ := ((continuous_fmTwist _).comp continuous_snd).continuousOn
  coordChange_comp i j k _ _ p := by
    rw [fmTwist_fmTwist]
    congr 1
    ring
  baseSet_eq := rfl
  indexAt_eq := rfl
  coordChange_position _ _ _ p k := fmTwist_position _ p k

/-- The transition of `twistFMBundleCore` from chart `false` to chart `true` sends the one-point
configuration at `y ∈ int D²` to the one-point configuration at `twist 1 y`. -/
theorem twistFMBundleCore_coordChange_ofConf (b : ℝ) {y : 𝔼 2} (hy : ‖y‖ < 1) :
    twistFMBundleCore.coordChange false true b
        (ofConf (onePointConf (stereoEquatorSymm 2 y)
          (DiskTwist.stereoEquatorSymm_ne_northPole _))) =
      ofConf (onePointConf (stereoEquatorSymm 2 (DiskTwist.twistFun 1 y))
        (DiskTwist.stereoEquatorSymm_ne_northPole _)) := by
  have hl : ((stereoEquatorSymm 2 y : 𝕊 2) : 𝔼 3) (Fin.last 2) < 0 := stereo_last_neg hy
  have h1 : DiskTwist.chartExp true - DiskTwist.chartExp false = 1 := by
    norm_num [DiskTwist.chartExp]
  have e : fmTwist 1 (ofConf (onePointConf (stereoEquatorSymm 2 y)
      (DiskTwist.stereoEquatorSymm_ne_northPole _))) =
      ofConf (onePointConf (DiskTwist.sAct 1 (stereoEquatorSymm 2 y))
        (DiskTwist.sAct_ne_northPole 1 (DiskTwist.stereoEquatorSymm_ne_northPole y))) :=
    dif_neg (DiskTwist.stereoEquatorSymm_ne_northPole y)
  change fmTwist (DiskTwist.chartExp true - DiskTwist.chartExp false) _ = _
  rw [h1, e]
  exact ofConf_onePointConf_eq _ _
    (by rw [DiskTwist.sAct_of_neg 1 hl, DiskTwist.stereoEquator_stereoEquatorSymm])

/-- The infinite face at the term (`n = 1`, `j = 1`): every transition fixes `∂C̄₁(S², ∞)`
pointwise. The corresponding statement about the faces at infinity is in Watanabe, §2.4, p. 9,
where `d = 4`. -/
theorem twistFMBundleCore_coordChange_boundary (i j : Bool) (b : ℝ) (p : FultonMacPherson 2 1)
    (hp : p ∈ FultonMacPherson.boundary) : twistFMBundleCore.coordChange i j b p = p := by
  have hp' : ¬ Function.Injective p.1.1 := hp
  have h0 : p.1.1 (some 0) = EuclideanSpace.northPole 2 := by
    obtain ⟨a, c, h, hac⟩ := Function.not_injective_iff.1 hp'
    rcases a with _ | a <;> rcases c with _ | c
    · exact absurd rfl hac
    · rw [Subsingleton.elim 0 c, ← h, position_none]
    · rw [Subsingleton.elim 0 a, h, position_none]
    · exact absurd (congrArg some (Subsingleton.elim a c)) hac
  exact dif_pos h0

/-- Every associated `C̄₁(S², ∞)`-bundle core of `twistDiskBundle` has the transitions of
`twistFMBundleCore`: the clause `coordChange_position` fixes them on the open stratum, and
continuity fixes them on the boundary. -/
theorem twistFMBundleCore_unique (E : FultonMacPhersonBundleCore DiskTwist.twistDiskBundle 1) :
    E.coordChange = twistFMBundleCore.coordChange := by
  funext i j b
  have hb : ∀ k, E.baseSet k = univ := fun k => congrFun E.baseSet_eq k
  have hE : Continuous (E.coordChange i j b) :=
    (E.continuousOn_coordChange i j).comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => ⟨⟨(hb i).symm ▸ mem_univ b, (hb j).symm ▸ mem_univ b⟩, mem_univ _⟩
  refine Continuous.ext_on (fun q => mem_closure_compl_boundary q) hE
    (continuous_fmTwist (DiskTwist.chartExp j - DiskTwist.chartExp i)) fun p hp => ?_
  have hinj : Function.Injective p.1.1 := not_not.1 hp
  have h0 : p.1.1 (some 0) ≠ EuclideanSpace.northPole 2 := fun h =>
    Option.some_ne_none 0 (hinj (h.trans (position_none p).symm))
  have hpos : (E.coordChange i j b p).1.1 (some 0) =
      DiskTwist.sAct (DiskTwist.chartExp j - DiskTwist.chartExp i) (p.1.1 (some 0)) :=
    E.coordChange_position i j b p 0
  have e : fmTwist (DiskTwist.chartExp j - DiskTwist.chartExp i) p =
      ofConf (onePointConf (DiskTwist.sAct (DiskTwist.chartExp j - DiskTwist.chartExp i)
        (p.1.1 (some 0))) (DiskTwist.sAct_ne_northPole _ h0)) := dif_neg h0
  change E.coordChange i j b p = fmTwist (DiskTwist.chartExp j - DiskTwist.chartExp i) p
  rw [e]
  exact (ofConf_onePointConf _ _ _ hpos.symm).symm

/-- The point of `C̄₁(S², ∞)` of the configuration `(1/4, 0)` of `S² − ∞ ≅ ℝ²`. -/
def quarterPoint : FultonMacPherson 2 1 :=
  ofConf (onePointConf (stereoEquatorSymm 2 DiskTwist.quarter)
    (DiskTwist.stereoEquatorSymm_ne_northPole _))

/-- Cocycle round trip. It holds in every bundle core by `coordChange_comp` and
`coordChange_self`, and is not evidence about this model. -/
theorem twistFMBundleCore_coordChange_coordChange (b : ℝ) (p : FultonMacPherson 2 1) :
    twistFMBundleCore.coordChange true false b (twistFMBundleCore.coordChange false true b p) =
      p := by
  change fmTwist _ (fmTwist _ p) = p
  rw [fmTwist_fmTwist, show DiskTwist.chartExp true - DiskTwist.chartExp false +
    (DiskTwist.chartExp false - DiskTwist.chartExp true) = 0 by ring]
  exact fmTwist_zero p

/-- Separation from the product bundle, whose transitions are all the identity: the transition
of `twistFMBundleCore` from chart `false` to chart `true` moves the point `(1/4, 0)`.
This is `twist 1 ≠ 1`, a fact about `π`, carried through `coordChange_position`; it holds of every
core over `twistDiskBundle`. -/
theorem twistFMBundleCore_coordChange_ne (b : ℝ) :
    twistFMBundleCore.coordChange false true b quarterPoint ≠ quarterPoint := by
  intro h
  have hq : ‖DiskTwist.quarter‖ ^ 2 = 1 / 16 := by
    rw [DiskTwist.norm_sq_two]
    simp [DiskTwist.quarter]
    norm_num
  have hl : ((stereoEquatorSymm 2 DiskTwist.quarter : 𝕊 2) : 𝔼 3) (Fin.last 2) < 0 := by
    rw [DiskTwist.stereoEquatorSymm_last, hq]
    norm_num
  have h' : fmTwist (DiskTwist.chartExp true - DiskTwist.chartExp false) quarterPoint =
      quarterPoint := h
  have h1 : stereoEquator 2 (DiskTwist.sAct (DiskTwist.chartExp true - DiskTwist.chartExp false)
      (stereoEquatorSymm 2 DiskTwist.quarter)) =
        stereoEquator 2 (stereoEquatorSymm 2 DiskTwist.quarter) := by
    have h2 := congrArg (fun p : FultonMacPherson 2 1 => stereoEquator 2 (p.1.1 (some 0))) h'
    simp only [fmTwist_position] at h2
    exact h2
  rw [DiskTwist.sAct_of_neg _ hl, DiskTwist.stereoEquator_stereoEquatorSymm,
    DiskTwist.stereoEquator_stereoEquatorSymm,
    show DiskTwist.chartExp true - DiskTwist.chartExp false = 1 by norm_num [DiskTwist.chartExp]]
    at h1
  have h2 := DiskTwist.twistFun_quarter_one_pos
  rw [h1] at h2
  simp [DiskTwist.quarter] at h2

end DiskBundle.FultonMacPhersonBundleCore

namespace SphereConfigurationSpace

/-- The south pole `(0, -1)` and the equator point `(1, 0)` of `S^1` form a configuration of
`C_2(S^1, ∞)`: the south pole is admitted, and so is a point of the hemisphere `U∞`.
Catalogue: ht-def-configuration-space-of-ordered-points. -/
theorem exists_southPole_equator_one_two :
    ∃ c : SphereConfigurationSpace 1 2,
      (c.1 0 : 𝔼 2) = EuclideanSpace.single 1 (-1) ∧ (c.1 1 : 𝔼 2) = EuclideanSpace.single 0 1 := by
  have hs : EuclideanSpace.single (1 : Fin 2) (-1 : ℝ) ∈ sphere (0 : 𝔼 2) 1 := by
    simp
  have he : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ sphere (0 : 𝔼 2) 1 := by
    simp
  have hs' : (⟨_, hs⟩ : 𝕊 1) ≠ northPole 1 := by
    intro h
    have := congrArg (fun x : 𝕊 1 => (x : 𝔼 2) 1) h
    simp [northPole] at this
    norm_num at this
  have he' : (⟨_, he⟩ : 𝕊 1) ≠ northPole 1 := by
    intro h
    have := congrArg (fun x : 𝕊 1 => (x : 𝔼 2) 1) h
    simp [northPole] at this
  refine ⟨⟨![⟨⟨_, hs⟩, hs'⟩, ⟨⟨_, he⟩, he'⟩], fun a b hab => ?_⟩, rfl, rfl⟩
  fin_cases a <;> fin_cases b
  · rfl
  · have := congrArg (fun x : ({northPole 1}ᶜ : Set (𝕊 1)) => ((x : 𝕊 1) : 𝔼 2) 1) hab
    simp at this
  · have := congrArg (fun x : ({northPole 1}ᶜ : Set (𝕊 1)) => ((x : 𝕊 1) : 𝔼 2) 1) hab
    simp at this
  · rfl

/-- The configurations of `C_2(S^1, ∞)` are ordered: two distinct configurations have the same set
of points (a configuration and its relabelling by the transposition of the two labels).
Catalogue: ht-def-configuration-space-of-ordered-points. -/
theorem exists_ne_range_eq_one_two :
    ∃ c c' : SphereConfigurationSpace 1 2, c ≠ c' ∧
      range (fun k => (c.1 k : 𝕊 1)) = range (fun k => (c'.1 k : 𝕊 1)) := by
  obtain ⟨c, h0, h1⟩ := exists_southPole_equator_one_two
  refine ⟨c, ⟨c.1 ∘ Equiv.swap 0 1, c.2.comp (Equiv.injective _)⟩, fun h => ?_, ?_⟩
  · have := congrArg (fun c : SphereConfigurationSpace 1 2 => ((c.1 0 : 𝕊 1) : 𝔼 2) 1) h
    simp only [Function.comp_apply, Equiv.swap_apply_left] at this
    rw [h0, h1] at this
    simp at this
  · exact ((Equiv.swap (0 : Fin 2) 1).surjective.range_comp (fun k => (c.1 k : 𝕊 1))).symm

end SphereConfigurationSpace

namespace DiskBundle.FultonMacPhersonBundleCore

/-- There are a `(D², ∂)`-bundle `π` over `ℝ`, two charts, a base point and a point of
`C̄₁(S², ∞)` such that associated cores `EC̄^1(π)` exist and the transition of every one of them
moves that point: the transitions of `EC̄^1(π)` are not all the identity.
Catalogue: ht-con-associated-c-n-s-d-bundle-c-n-ec-n-b. -/
theorem exists_coordChange_moves :
    ∃ (Z : DiskBundle 𝓘(ℝ, ℝ) ℝ 2) (i j : Z.ι) (b : ℝ)
      (p : SphereConfigurationSpace.FultonMacPherson 2 1),
      Nonempty (FultonMacPhersonBundleCore Z 1) ∧
        ∀ E : FultonMacPhersonBundleCore Z 1, E.coordChange i j b p ≠ p := by
  refine ⟨DiskTwist.twistDiskBundle, false, true, 0, quarterPoint, ⟨twistFMBundleCore⟩,
    fun E h => ?_⟩
  have hq : ‖DiskTwist.quarter‖ ^ 2 = 1 / 16 := by
    rw [DiskTwist.norm_sq_two]
    simp [DiskTwist.quarter]
    norm_num
  have hl : ((stereoEquatorSymm 2 DiskTwist.quarter : 𝕊 2) : 𝔼 3) (Fin.last 2) < 0 := by
    rw [DiskTwist.stereoEquatorSymm_last, hq]
    norm_num
  have e2 : DiskTwist.twistDiskBundle.coordChange false true 0 = DiskTwist.twist 1 :=
    congrFun DiskTwist.twistDiskBundle_coordChange 0
  have key : quarterPoint.1.1 (some 0) =
      diffDiskBoundary.sphereAct (DiskTwist.twistDiskBundle.coordChange false true 0)
        (quarterPoint.1.1 (some 0)) :=
    (congrArg (fun q : SphereConfigurationSpace.FultonMacPherson 2 1 => q.1.1 (some 0))
      h).symm.trans (E.coordChange_position false true 0 quarterPoint 0)
  rw [e2] at key
  change stereoEquatorSymm 2 DiskTwist.quarter =
    DiskTwist.sAct 1 (stereoEquatorSymm 2 DiskTwist.quarter) at key
  rw [DiskTwist.sAct_of_neg _ hl] at key
  have h1 := congrArg (fun x : 𝕊 2 => stereoEquator 2 (x : 𝔼 3)) key
  simp only [DiskTwist.stereoEquator_stereoEquatorSymm] at h1
  have h2 := DiskTwist.twistFun_quarter_one_pos
  rw [← h1] at h2
  simp [DiskTwist.quarter] at h2

/-- There are a `(D², ∂)`-bundle `π` over `ℝ`, charts `i`, `j`, a base point `b` and a point `p`
of `C̄₁(S², ∞)` such that associated cores `EC̄^1(π)` exist and in every one of them the
transition from `i` to `j` does not move the position of `p` by `g_{ji}(b)`, the transition of
`π` in the other direction.
Catalogue: ht-con-associated-c-n-s-d-bundle-c-n-ec-n-b. -/
theorem exists_coordChange_not_inverse :
    ∃ (Z : DiskBundle 𝓘(ℝ, ℝ) ℝ 2) (i j : Z.ι) (b : ℝ)
      (p : SphereConfigurationSpace.FultonMacPherson 2 1),
      Nonempty (FultonMacPhersonBundleCore Z 1) ∧
        ∀ E : FultonMacPhersonBundleCore Z 1, (E.coordChange i j b p).1.1 (some 0) ≠
          diffDiskBoundary.sphereAct (Z.coordChange j i b) (p.1.1 (some 0)) := by
  refine ⟨DiskTwist.twistDiskBundle, false, true, 0, quarterPoint, ⟨twistFMBundleCore⟩,
    fun E h => ?_⟩
  have hq : ‖DiskTwist.quarter‖ ^ 2 = 1 / 16 := by
    rw [DiskTwist.norm_sq_two]
    simp [DiskTwist.quarter]
    norm_num
  have hl : ((stereoEquatorSymm 2 DiskTwist.quarter : 𝕊 2) : 𝔼 3) (Fin.last 2) < 0 := by
    rw [DiskTwist.stereoEquatorSymm_last, hq]
    norm_num
  have e1 : DiskTwist.twistDiskBundle.coordChange true false 0 = DiskTwist.twist (-1) := by
    change DiskTwist.twist (DiskTwist.chartExp false - DiskTwist.chartExp true) = _
    norm_num [DiskTwist.chartExp]
  have e2 : DiskTwist.twistDiskBundle.coordChange false true 0 = DiskTwist.twist 1 :=
    congrFun DiskTwist.twistDiskBundle_coordChange 0
  have key : diffDiskBoundary.sphereAct (DiskTwist.twistDiskBundle.coordChange false true 0)
        (quarterPoint.1.1 (some 0)) =
      diffDiskBoundary.sphereAct (DiskTwist.twistDiskBundle.coordChange true false 0)
        (quarterPoint.1.1 (some 0)) :=
    (E.coordChange_position false true 0 quarterPoint 0).symm.trans h
  rw [e1, e2] at key
  change DiskTwist.sAct 1 (stereoEquatorSymm 2 DiskTwist.quarter) =
    DiskTwist.sAct (-1) (stereoEquatorSymm 2 DiskTwist.quarter) at key
  rw [DiskTwist.sAct_of_neg _ hl, DiskTwist.sAct_of_neg _ hl] at key
  have h1 := congrArg (fun x : 𝕊 2 => stereoEquator 2 x 1) key
  simp only [DiskTwist.stereoEquator_stereoEquatorSymm] at h1
  have h2 : DiskTwist.twistFun (-1) DiskTwist.quarter 1 =
      -DiskTwist.twistFun 1 DiskTwist.quarter 1 := by
    simp [DiskTwist.twistFun, DiskTwist.quarter, Real.sin_neg]
  have h3 := DiskTwist.twistFun_quarter_one_pos
  linarith

end DiskBundle.FultonMacPhersonBundleCore

/-!
## The configuration space `C_n(S^d, ∞)` in the terms of its definition

A configuration is an `n`-tuple of pairwise distinct points of the sphere, none of them the
point `∞`; for `n = 1` it is a point of the sphere other than `∞`.
-/

namespace SphereConfigurationSpace

variable {d n : ℕ}

/-- No point of a configuration is the point `∞`. -/
theorem point_ne_northPole (c : SphereConfigurationSpace d n) (i : Fin n) :
    (c.1 i).1 ≠ northPole d :=
  (c.1 i).2

/-- The points of a configuration are pairwise distinct. -/
theorem point_ne_point (c : SphereConfigurationSpace d n) {i j : Fin n} (hij : i ≠ j) :
    (c.1 i).1 ≠ (c.1 j).1 :=
  fun h => hij (c.2 (Subtype.ext h))

/-- The configurations are the `n`-tuples of pairwise distinct points of the sphere other than
`∞`, and nothing else: every such tuple is the tuple of points of exactly one configuration. -/
theorem existsUnique_point_eq (x : Fin n → 𝕊 d) (hx : ∀ i j, i ≠ j → x i ≠ x j)
    (hinf : ∀ i, x i ≠ northPole d) :
    ∃! c : SphereConfigurationSpace d n, ∀ i, (c.1 i).1 = x i := by
  refine ⟨⟨fun i => ⟨x i, hinf i⟩, fun i j h => ?_⟩, fun i => rfl, fun c hc => ?_⟩
  · by_contra hij
    exact hx i j hij (congrArg Subtype.val h)
  · exact Subtype.ext (funext fun i => Subtype.ext (hc i))

/-- For `n = 1` the configuration space is the sphere without the point `∞`: every point other
than `∞` is the point of exactly one configuration. -/
theorem existsUnique_point_eq_one (x : 𝕊 d) (hx : x ≠ northPole d) :
    ∃! c : SphereConfigurationSpace d 1, (c.1 0).1 = x := by
  obtain ⟨c, hc, huniq⟩ := existsUnique_point_eq (n := 1) (fun _ => x)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hx)
  refine ⟨c, hc 0, fun c' hc' => huniq c' fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  exact hc'

/-- Exchanging the two points of a configuration of two points gives another configuration. -/
theorem exists_swap (c : SphereConfigurationSpace d 2) :
    ∃ c' : SphereConfigurationSpace d 2, c'.1 0 = c.1 1 ∧ c'.1 1 = c.1 0 ∧ c' ≠ c := by
  refine ⟨⟨fun i => c.1 (Equiv.swap 0 1 i), fun i j h => (Equiv.swap 0 1).injective (c.2 h)⟩,
    rfl, rfl, fun h => ?_⟩
  have h1 : c.1 1 = c.1 0 := congrArg (fun c'' : SphereConfigurationSpace d 2 => c''.1 0) h
  exact absurd (c.2 h1) (by decide)

end SphereConfigurationSpace

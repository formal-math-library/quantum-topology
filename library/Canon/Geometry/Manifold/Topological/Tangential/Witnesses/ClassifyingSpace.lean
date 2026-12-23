import Canon.Geometry.Manifold.Topological.Tangential

/-!
# The classifying space of the homeomorphisms of `ℝⁿ` is a Kan complex

Continuous maps on faces of the standard simplex that agree where two faces meet extend to the
simplex, if the face opposite to some vertex is not among them.  A horn in `BTop(n)` gives the
homeomorphisms between the missing vertex and any other one on the faces that contain both; they
extend, and their composites fill the horn.
-/

noncomputable section

open CategoryTheory Simplicial

namespace SingularKan

variable {n : ℕ} {S : Finset (Fin (n + 2))} (hS : S.Nonempty)

/-- The least of the coordinates in `S` of a point of the standard simplex. -/
def least (y : stdSimplex ℝ (Fin (n + 2))) : ℝ :=
  S.inf' hS fun k ↦ y k

theorem least_le (y : stdSimplex ℝ (Fin (n + 2))) {k : Fin (n + 2)} (hk : k ∈ S) :
    least hS y ≤ y k :=
  Finset.inf'_le (fun k ↦ y k) hk

theorem least_nonneg (y : stdSimplex ℝ (Fin (n + 2))) : 0 ≤ least hS y :=
  (Finset.le_inf'_iff _ _).2 fun k _ ↦ y.2.1 k

theorem continuous_least : Continuous (least hS) :=
  Continuous.finset_inf'_apply hS fun k _ ↦ (continuous_apply k).comp continuous_subtype_val

variable {a : Fin (n + 2)}

/-- The retraction of the standard simplex onto the union of the faces opposite to the vertices in
`S`: the least of the coordinates in `S` is subtracted from each of them, and the coordinate `a`,
which is not in `S`, is increased accordingly. -/
def faceRetr (ha : a ∉ S) (y : stdSimplex ℝ (Fin (n + 2))) : stdSimplex ℝ (Fin (n + 2)) :=
  ⟨fun k ↦ y k + ((if k = a then S.card * least hS y else 0) - if k ∈ S then least hS y else 0),
    fun k ↦ by
      beta_reduce
      have h₀ : 0 ≤ y k := y.2.1 k
      have h₁ := least_nonneg hS y
      by_cases hk : k ∈ S
      · rw [if_pos hk, if_neg (ne_of_mem_of_not_mem hk ha)]
        linarith [least_le hS y hk]
      · rw [if_neg hk, sub_zero]
        refine add_nonneg h₀ ?_
        split_ifs
        exacts [mul_nonneg (Nat.cast_nonneg _) h₁, le_rfl],
    by
      have h := y.2.2
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ a,
        if_pos (Finset.mem_univ a), ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, sub_self, add_zero]
      exact h⟩

theorem faceRetr_apply (ha : a ∉ S) {k : Fin (n + 2)} (hk : k ∈ S)
    (y : stdSimplex ℝ (Fin (n + 2))) :
    faceRetr hS ha y k = y k - least hS y := by
  change y k + ((if k = a then S.card * least hS y else 0) - if k ∈ S then least hS y else 0) = _
  rw [if_pos hk, if_neg (ne_of_mem_of_not_mem hk ha), zero_sub, sub_eq_add_neg]

theorem exists_faceRetr_eq_zero (ha : a ∉ S) (y : stdSimplex ℝ (Fin (n + 2))) :
    ∃ k ∈ S, faceRetr hS ha y k = 0 := by
  obtain ⟨k, hk, h⟩ := Finset.exists_mem_eq_inf' hS fun k ↦ y k
  exact ⟨k, hk, by rw [faceRetr_apply hS ha hk, sub_eq_zero]; exact h.symm⟩

theorem faceRetr_eq_self (ha : a ∉ S) {y : stdSimplex ℝ (Fin (n + 2))} {j : Fin (n + 2)}
    (hj : j ∈ S)
    (hy : y j = 0) : faceRetr hS ha y = y := by
  have hm : least hS y = 0 := le_antisymm (hy ▸ least_le hS y hj) (least_nonneg hS y)
  refine stdSimplex.ext (funext fun k ↦ ?_)
  change y k + ((if k = a then S.card * least hS y else 0) - if k ∈ S then least hS y else 0) = y k
  rw [hm]
  simp

theorem continuous_faceRetr (ha : a ∉ S) : Continuous (faceRetr hS ha) := by
  refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
  refine ((continuous_apply k).comp continuous_subtype_val).add (Continuous.sub ?_ ?_)
  · split_ifs
    exacts [continuous_const.mul (continuous_least hS), continuous_const]
  · split_ifs
    exacts [continuous_least hS, continuous_const]

/-- Continuous maps on the faces of the standard simplex opposite to the vertices in `S`, which
agree where two faces meet, extend to the simplex if some vertex is not in `S`. -/
theorem exists_face_filler {X : Type*} [TopologicalSpace X] [Nonempty X] (ha : a ∉ S)
    (σ : ∀ j ∈ S, C(stdSimplex ℝ (Fin (n + 1)), X))
    (hσ : ∀ j k hj hk (y : stdSimplex ℝ (Fin (n + 2))) (hyj : y j = 0) (hyk : y k = 0),
      σ j hj (faceProj j y hyj) = σ k hk (faceProj k y hyk)) :
    ∃ τ : C(stdSimplex ℝ (Fin (n + 2)), X), ∀ j hj w,
      τ (stdSimplex.map j.succAbove w) = σ j hj w := by
  classical
  obtain rfl | hS := S.eq_empty_or_nonempty
  · exact ⟨ContinuousMap.const _ (Classical.arbitrary X),
      fun j hj ↦ absurd hj (Finset.notMem_empty j)⟩
  let r := faceRetr hS ha
  choose k hk hr using exists_faceRetr_eq_zero hS ha
  let g : stdSimplex ℝ (Fin (n + 2)) → X := fun y ↦ σ (k y) (hk y) (faceProj _ (r y) (hr y))
  let A : S → Set (stdSimplex ℝ (Fin (n + 2))) := fun j ↦ {y | r y j.1 = 0}
  have hr' : Continuous r := continuous_faceRetr hS ha
  have hA (j) : IsClosed (A j) :=
    isClosed_eq (((continuous_apply j.1).comp continuous_subtype_val).comp hr') continuous_const
  have hcont (j) : ContinuousOn g (A j) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (A j).domRestrict g = fun y : A j ↦ σ j.1 j.2 (faceProj j.1 (r y.1) y.2) :=
      funext fun y ↦ hσ _ _ _ _ _ _ _
    rw [this]
    refine (σ j.1 j.2).continuous.comp (Continuous.subtype_mk (continuous_pi fun l ↦ ?_) _)
    exact ((continuous_apply (j.1.succAbove l)).comp continuous_subtype_val).comp
      (hr'.comp continuous_subtype_val)
  refine ⟨⟨g, (locallyFinite_of_finite A).continuous
    (Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.2 ⟨⟨k y, hk y⟩, hr y⟩) hA hcont⟩,
    fun j hj w ↦ ?_⟩
  have h₀ := map_succAbove_apply_self j w
  have h₁ : r (stdSimplex.map j.succAbove w) = stdSimplex.map j.succAbove w :=
    faceRetr_eq_self hS ha hj h₀
  have h₂ : r (stdSimplex.map j.succAbove w) j = 0 := by rw [h₁]; exact h₀
  exact (hσ _ j _ hj _ _ h₂).trans (by rw [faceProj_congr j h₁ h₂ h₀, faceProj_map])

end SingularKan

namespace TopMfld

open SingularKan

variable {n : ℕ}

/-- The homeomorphisms of `ℝⁿ`, with their inverses. -/
def HomeoPair (n : ℕ) : Type :=
  {p : (euclidean n ⟶ euclidean n) × (euclidean n ⟶ euclidean n) //
    p.1 ≫ p.2 = 𝟙 _ ∧ p.2 ≫ p.1 = 𝟙 _}

instance : TopologicalSpace (HomeoPair n) := instTopologicalSpaceSubtype

instance : Nonempty (HomeoPair n) := ⟨⟨(𝟙 _, 𝟙 _), Category.id_comp _, Category.id_comp _⟩⟩

/-- The identity between the inclusions of faces, on places. -/
theorem succAbove_succAbove {m : ℕ} {j k : Fin (m + 3)} (hjk : j < k) (r : Fin (m + 1)) :
    k.succAbove ((j.castPred (Fin.ne_last_of_lt hjk)).succAbove r) =
      j.succAbove ((k.pred (Fin.ne_zero_of_lt hjk)).succAbove r) := by
  have h := SimplexCategory.δ_comp_δ' (n := m) (i := j.castPred (Fin.ne_last_of_lt hjk)) (j := k)
    (by simpa using hjk)
  exact congrArg (fun θ : ⦋m⦌ ⟶ ⦋m + 2⦌ ↦ θ.toOrderHom r) h

/-- The faces of a horn in the classifying space agree where two of them meet. -/
theorem horn_agree_of_lt {m : ℕ} {a : Fin (m + 2)} {f : ∀ j ≠ a, Δ[m] ⟶ eucNerve n}
    (hf : SSet.horn.IsCompatible f) {j k : Fin (m + 2)} (hjk : j < k) (hj : j ≠ a) (hk : k ≠ a)
    (y : stdSimplex ℝ (Fin (m + 2))) (hyj : y j = 0) (hyk : y k = 0) (p q p' q' : Fin (m + 1))
    (hp : j.succAbove p = k.succAbove p') (hq : j.succAbove q = k.succAbove q') :
    EucChain.trans (k := ⦋m⦌) (SSet.yonedaEquiv (f j hj)) p q (faceProj j y hyj) =
      EucChain.trans (k := ⦋m⦌) (SSet.yonedaEquiv (f k hk)) p' q' (faceProj k y hyk) := by
  obtain _ | m := m
  · have h₁ := Fin.val_ne_of_ne hj
    have h₂ := Fin.val_ne_of_ne hk
    omega
  have hc := congrArg SSet.yonedaEquiv (hf j k hj hk hjk)
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc
  have hu : faceProj j y hyj (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
    rw [faceProj_apply, Fin.succAbove_pred_of_lt j k hjk]
    exact hyk
  set w := faceProj _ (faceProj j y hyj) hu with hw
  have h₁ : stdSimplex.map (k.pred (Fin.ne_zero_of_lt hjk)).succAbove w = faceProj j y hyj :=
    map_faceProj _ _ hu
  have h₂ : stdSimplex.map k.succAbove
      (stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w) = y := by
    rw [map_succAbove_map_succAbove j k hjk w, h₁, map_faceProj]
  have h₃ : faceProj k y hyk =
      stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w := by
    rw [← faceProj_map k (stdSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w)]
    exact faceProj_congr k h₂.symm _ _
  -- the places on the common face
  have hpl {p p' : Fin (m + 2)} (hp : j.succAbove p = k.succAbove p') :
      ∃ r, (k.pred (Fin.ne_zero_of_lt hjk)).succAbove r = p ∧
        (j.castPred (Fin.ne_last_of_lt hjk)).succAbove r = p' := by
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (x := p) (y := k.pred (Fin.ne_zero_of_lt hjk))
      (by
        rintro rfl
        rw [Fin.succAbove_pred_of_lt j k hjk] at hp
        exact Fin.succAbove_ne k p' hp.symm)
    refine ⟨r, hr, Fin.succAbove_right_injective (p := k) ?_⟩
    rw [succAbove_succAbove hjk, hr, hp]
  obtain ⟨r, rfl, rfl⟩ := hpl hp
  obtain ⟨s, rfl, rfl⟩ := hpl hq
  rw [h₃, ← h₁]
  exact congrArg (fun x : EucChain n ⦋m⦌ ↦ x.trans r s w) hc

/-- The faces of a horn in the classifying space agree where two of them meet. -/
theorem horn_agree {m : ℕ} {a : Fin (m + 2)} {f : ∀ j ≠ a, Δ[m] ⟶ eucNerve n}
    (hf : SSet.horn.IsCompatible f) {j k : Fin (m + 2)} (hj : j ≠ a) (hk : k ≠ a)
    (y : stdSimplex ℝ (Fin (m + 2))) (hyj : y j = 0) (hyk : y k = 0) (p q p' q' : Fin (m + 1))
    (hp : j.succAbove p = k.succAbove p') (hq : j.succAbove q = k.succAbove q') :
    EucChain.trans (k := ⦋m⦌) (SSet.yonedaEquiv (f j hj)) p q (faceProj j y hyj) =
      EucChain.trans (k := ⦋m⦌) (SSet.yonedaEquiv (f k hk)) p' q' (faceProj k y hyk) := by
  rcases lt_trichotomy j k with h | rfl | h
  · exact horn_agree_of_lt hf h hj hk y hyj hyk p q p' q' hp hq
  · obtain rfl := Fin.succAbove_right_injective hp
    obtain rfl := Fin.succAbove_right_injective hq
    rfl
  · exact (horn_agree_of_lt hf h hk hj y hyk hyj p' q' p q hp.symm hq.symm).symm

/-- `BTop(n)` is a Kan complex. -/
theorem kanComplex_eucNerve (n : ℕ) : (eucNerve n).KanComplex := by
  rw [SSet.KanComplex.iff]
  intro m a f hf
  let x (j) (hj : j ≠ a) : EucChain n ⦋m⦌ := SSet.yonedaEquiv (f j hj)
  -- the place of a vertex on a face
  have hpl (j i : Fin (m + 2)) (h : i ≠ j) : ∃ p, j.succAbove p = i := Fin.exists_succAbove_eq h
  choose pl hpl using hpl
  -- the homeomorphisms between the places `i` and `a`, which the faces with both of them give
  let σ (i j : Fin (m + 2)) (hj : j ≠ a) (hi : i ≠ j) :
      C(stdSimplex ℝ (Fin (m + 1)), HomeoPair n) :=
    ⟨fun w ↦ ⟨((x j hj).trans (pl j i hi) (pl j a hj.symm) w,
        (x j hj).trans (pl j a hj.symm) (pl j i hi) w),
        ((x j hj).trans_trans _ _ _ _).trans ((x j hj).trans_self _ _),
        ((x j hj).trans_trans _ _ _ _).trans ((x j hj).trans_self _ _)⟩,
      (((x j hj).trans _ _).continuous.prodMk ((x j hj).trans _ _).continuous).subtype_mk _⟩
  have key (i : Fin (m + 2)) : ∃ τ : C(stdSimplex ℝ (Fin (m + 2)), HomeoPair n),
      ∀ j (hj : j ≠ a) (hi : i ≠ j) w, τ (stdSimplex.map j.succAbove w) = σ i j hj hi w := by
    classical
    obtain ⟨τ, hτ⟩ := exists_face_filler (S := Finset.univ.filter fun j ↦ j ≠ a ∧ i ≠ j) (a := a)
      (by simp) (fun j hj ↦ σ i j (Finset.mem_filter.1 hj).2.1 (Finset.mem_filter.1 hj).2.2)
      fun j k hj hk y hyj hyk ↦ Subtype.ext (Prod.ext
        (horn_agree hf _ _ y hyj hyk _ _ _ _ (by rw [hpl, hpl]) (by rw [hpl, hpl]))
        (horn_agree hf _ _ y hyj hyk _ _ _ _ (by rw [hpl, hpl]) (by rw [hpl, hpl])))
    exact ⟨τ, fun j hj hi w ↦ hτ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hi⟩) w⟩
  choose τ hτ using key
  let c : EucChain n ⦋m + 1⦌ := ⟨fun i l ↦ ⟨fun t ↦ (τ i t).1.1 ≫ (τ l t).1.2,
      (continuous_comp _ _ _).comp
        ((continuous_fst.comp (continuous_subtype_val.comp (τ i).continuous)).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp (τ l).continuous)))⟩,
    fun i t ↦ (τ i t).2.1, fun i j l t ↦ by
      change ((τ i t).1.1 ≫ (τ j t).1.2) ≫ (τ j t).1.1 ≫ (τ l t).1.2 = (τ i t).1.1 ≫ (τ l t).1.2
      rw [Category.assoc, ← Category.assoc (τ j t).1.2, (τ j t).2.2, Category.id_comp]⟩
  refine ⟨SSet.yonedaEquiv.symm c, fun j hj ↦ ?_⟩
  refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ j).trans ?_
  rw [Equiv.symm_apply_eq]
  refine EucChain.ext' fun p q w ↦ ?_
  have hp := hτ (j.succAbove p) j hj (Fin.succAbove_ne j p) w
  have hq := hτ (j.succAbove q) j hj (Fin.succAbove_ne j q) w
  have hpl' (p) : pl j (j.succAbove p) (Fin.succAbove_ne j p) = p :=
    Fin.succAbove_right_injective (hpl j _ _)
  change (τ (j.succAbove p) (stdSimplex.map j.succAbove w)).1.1 ≫
    (τ (j.succAbove q) (stdSimplex.map j.succAbove w)).1.2 = _
  rw [hp, hq]
  change (x j hj).trans _ _ w ≫ (x j hj).trans _ _ w = _
  rw [(x j hj).trans_trans, hpl', hpl']

end TopMfld

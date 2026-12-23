import Canon.CobordismProgram.Strata.Proofs.Generic.GenericImage
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Generic position with respect to a wall

The wall of a subset of `ℝ^(N+1) × ℝ^n` is its part where the first coordinate `x₀` vanishes.  The
image of a submanifold is thin along the wall when on every line in a direction `i` the times at
which `x₀` and the times from `i` on are critical together on the wall have empty interior.  An
exchange of `x₀` with times turns these values into critical values or values in a fibre, so
generic cones make a submanifold thin and thin along the wall at once.

## Main definitions

* `CobordismProgram.Generic.IsWallThinImage X f`.

## Main results

* `CobordismProgram.Generic.exists_dense_isThinImage_wall`.
-/

open Set Module CobordismLow
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Generic

variable {N n : ℕ}

/-- The image of `X` under `x ↦ x + f x` is thin along the wall where the first coordinate
vanishes: on each line in a direction `i` the times of the wall at which that coordinate and the
times from `i` on are critical together have empty interior. -/
def IsWallThinImage (X : Set ((Fin (N + 1) → ℝ) × (Fin n → ℝ)))
    (f : (Fin (N + 1) → ℝ) × (Fin n → ℝ) → (Fin (N + 1) → ℝ) × (Fin n → ℝ)) : Prop :=
  ∀ (i : Fin n) (y : Fin n → ℝ),
    interior ((fun x => (x + f x).2 i) ''
      {x : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) | x ∈ X ∧ (x + f x).1 0 = 0 ∧
      (∀ j, i < j → (x + f x).2 j = y j) ∧
      ∃ (a : ℝ) (w : Fin n → ℝ), ¬ ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ X x),
        (v + fderiv ℝ f x v).1 0 = a ∧ ∀ j, i ≤ j → (v + fderiv ℝ f x v).2 j = w j}) = ∅

/-- The exchange of the first coordinate with the time `i`, as a linear map. -/
def swapMap (i : Fin n) : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) →ₗ[ℝ]
    (Fin (N + 1) → ℝ) × (Fin n → ℝ) where
  toFun z := (Function.update z.1 0 (z.2 i), Function.update z.2 i (z.1 0))
  map_add' z z' := Prod.ext
    (funext fun j => by rcases eq_or_ne j 0 with rfl | h <;> simp [*])
    (funext fun j => by rcases eq_or_ne j i with rfl | h <;> simp [*])
  map_smul' a z := Prod.ext
    (funext fun j => by rcases eq_or_ne j 0 with rfl | h <;> simp [*])
    (funext fun j => by rcases eq_or_ne j i with rfl | h <;> simp [*])

/-- Exchanging twice changes nothing. -/
theorem swapMap_swapMap (i : Fin n) (z : (Fin (N + 1) → ℝ) × (Fin n → ℝ)) :
    swapMap i (swapMap i z) = z := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · rcases eq_or_ne j 0 with rfl | h <;> simp [swapMap, *]
  · rcases eq_or_ne j i with rfl | h <;> simp [swapMap, *]

/-- The exchange of the first coordinate with the time `i`. -/
def swapFirst (i : Fin n) : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) ≃L[ℝ]
    (Fin (N + 1) → ℝ) × (Fin n → ℝ) :=
  (LinearEquiv.ofLinearMap (swapMap i) (swapMap i) (LinearMap.ext (swapMap_swapMap i))
    (LinearMap.ext (swapMap_swapMap i))).toContinuousLinearEquiv

/-- The change of coordinates for the wall critical values in direction `i`: the first coordinate
becomes the time `i`, and for `i > 0` the time `i` becomes the time before it. -/
def wallCoords (i : Fin n) : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) ≃L[ℝ]
    (Fin (N + 1) → ℝ) × (Fin n → ℝ) :=
  if h : (i : ℕ) = 0 then swapFirst i
  else (swapFirst i).trans (swapFirst ⟨(i : ℕ) - 1, by omega⟩)

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

/-- A linear change of coordinates carries a chart of a submanifold to one of its image. -/
def mapChart (A : E ≃L[ℝ] E) (c : Canon.SubmanifoldChart n X) :
    Canon.SubmanifoldChart n (A '' X) where
  domain := c.domain
  source := A.symm ⁻¹' c.source
  param v := A (c.param v)
  coord p := c.coord (A.symm p)
  isOpen_domain := c.isOpen_domain
  isOpen_source := c.isOpen_source.preimage A.symm.continuous
  contDiffOn_param := A.contDiff.comp_contDiffOn c.contDiffOn_param
  contDiffOn_coord := c.contDiffOn_coord.comp A.symm.contDiff.contDiffOn fun _ h => h
  param_mem v hv := ⟨mem_image_of_mem A (c.param_mem v hv).1, by
    simpa using (c.param_mem v hv).2⟩
  coord_mem p hp := c.coord_mem _ hp
  coord_param v hv := by simpa using c.coord_param v hv
  param_coord := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxs⟩
    have hxs' : x ∈ c.source := by simpa using hxs
    simpa using c.param_coord x ⟨hx, hxs'⟩

/-- Linear changes of coordinates keep submanifolds. -/
theorem isSubmanifold_image (A : E ≃L[ℝ] E) (hX : Canon.IsSubmanifold n X) :
    Canon.IsSubmanifold n (A '' X) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc⟩ := hX x hx
  exact ⟨mapChart A c, by simpa [mapChart] using hc⟩

/-- The tangent spaces of a changed submanifold are changed back to tangent vectors. -/
theorem symm_mem_span_tangentConeAt (A : E ≃L[ℝ] E) {x : E} {v : E}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ (A '' X) (A x))) :
    A.symm v ∈ Submodule.span ℝ (tangentConeAt ℝ X x) := by
  have hmaps : MapsTo A.symm (A '' X) X := by
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  have hcone : MapsTo A.symm (tangentConeAt ℝ (A '' X) (A x)) (tangentConeAt ℝ X x) := by
    have h := (A.symm.hasFDerivAt (x := A x)).hasFDerivWithinAt.mapsTo_tangent_cone
      (s := A '' X)
    intro u hu
    have h' := tangentConeAt_mono (mapsTo_iff_image_subset.1 hmaps) (h hu)
    simpa using h'
  have hle : Submodule.span ℝ (tangentConeAt ℝ (A '' X) (A x)) ≤
      (Submodule.span ℝ (tangentConeAt ℝ X x)).comap (A.symm.toLinearEquiv : E →ₗ[ℝ] E) :=
    Submodule.span_le.2 fun u hu => Submodule.subset_span (hcone hu)
  exact hle hv

end Transport

variable {K : ℕ}

/-- The perturbations in changed coordinates. -/
def conjPerturbation
    (A : ((Fin N → ℝ) × (Fin n → ℝ)) ≃L[ℝ] (Fin N → ℝ) × (Fin n → ℝ))
    (ev : (Fin K → ℝ) →ₗ[ℝ] (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ)) :
    (Fin K → ℝ) →ₗ[ℝ] (Fin N → ℝ) × (Fin n → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) where
  toFun p x := A (ev p (A.symm x))
  map_add' p q := funext fun x => by simp
  map_smul' a p := funext fun x => by simp

/-- A position which is generic in the coordinates of the wall is thin along it. -/
theorem isWallThinImage_of_isGenericImage {X : Set ((Fin (N + 1) → ℝ) × (Fin n → ℝ))}
    {f : (Fin (N + 1) → ℝ) × (Fin n → ℝ) → (Fin (N + 1) → ℝ) × (Fin n → ℝ)}
    (h : ∀ i : Fin n, IsGenericImage (wallCoords i '' X)
      fun x => wallCoords i (f ((wallCoords i).symm x))) :
    IsWallThinImage X f := by
  intro i y
  set A := wallCoords (N := N) i with hA
  let f' := fun x => A (f (A.symm x))
  have hmove : ∀ x, A x + f' (A x) = A (x + f x) := fun x => by simp [f']
  have hd : ∀ (x : (Fin (N + 1) → ℝ) × (Fin n → ℝ)) (v : (Fin (N + 1) → ℝ) × (Fin n → ℝ)),
      A v + fderiv ℝ f' (A x) (A v) = A (v + fderiv ℝ f x v) := fun x v => by
    have : fderiv ℝ f' (A x) =
        (A : _ →L[ℝ] _).comp ((fderiv ℝ f x).comp (A.symm : _ →L[ℝ] _)) := by
      change fderiv ℝ (A ∘ (f ∘ A.symm)) (A x) = _
      rw [A.comp_fderiv, A.symm.comp_right_fderiv, ContinuousLinearEquiv.symm_apply_apply]
    rw [this]
    simp
  let y' := Function.update y i 0
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · -- all of the wall is critical: its times on the line are values of one coordinate in a fibre
    refine subset_empty_iff.1 ((interior_mono ?_).trans ((h i).interior_fibre 0 y').subset)
    rintro _ ⟨x, ⟨hx, hx0, hxy, -⟩, rfl⟩
    have hAi : A = swapFirst i := by rw [hA, wallCoords, dif_pos hi]
    refine ⟨A x, ⟨mem_image_of_mem A hx, ?_⟩, ?_⟩
    · rw [hmove]
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simpa [hAi, swapFirst, swapMap, y'] using hx0
      · have hlt : i < j := Fin.lt_def.2 (by
          have := Fin.val_ne_of_ne hj
          omega)
        simpa [hAi, swapFirst, swapMap, y', hj] using hxy j hlt
    · change (A x + f' (A x)).1 0 = _
      rw [hmove]
      simp [hAi, swapFirst, swapMap]
  · -- the wall is critical with the times from `i` on where the changed times are from `i - 1` on
    let i' : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hi' : i' < i := Fin.lt_def.2 (Nat.sub_lt hi one_pos)
    have hAi : A = (swapFirst i).trans (swapFirst i') := by
      rw [hA, wallCoords, dif_neg hi.ne']
    have hval : ∀ z : (Fin (N + 1) → ℝ) × (Fin n → ℝ), (A z).2 i' = z.2 i ∧
        (A z).2 i = z.1 0 ∧ ∀ j, j ≠ i' → j ≠ i → (A z).2 j = z.2 j := fun z => by
      refine ⟨?_, ?_, fun j hj hj' => ?_⟩
      · simp [hAi, swapFirst, swapMap]
      · simp [hAi, swapFirst, swapMap, hi'.ne']
      · simp [hAi, swapFirst, swapMap, hj, hj']
    have hafter : ∀ j, i' < j → j = i ∨ i < j := fun j hj => by
      rcases eq_or_ne j i with rfl | hne
      · exact Or.inl rfl
      · have := Fin.lt_def.1 hj
        have := Fin.val_ne_of_ne hne
        exact Or.inr (Fin.lt_def.2 (by simp only [i'] at *; omega))
    refine subset_empty_iff.1 ((interior_mono ?_).trans ((h i).interior_critical i' y').subset)
    rintro _ ⟨x, ⟨hx, hx0, hxy, a, w, hw⟩, rfl⟩
    refine ⟨A x, ⟨mem_image_of_mem A hx, fun j hj => ?_,
      Function.update (Function.update w i a) i' (w i), ?_⟩, ?_⟩
    · rw [hmove]
      rcases hafter j hj with rfl | hlt
      · simpa [y', (hval _).2.1] using hx0
      · simpa [y', hlt.ne', (hval _).2.2 j hj.ne' hlt.ne'] using hxy j hlt
    · rintro ⟨v, hv, hvw⟩
      have hv' : v + fderiv ℝ f' (A x) v = A (A.symm v + fderiv ℝ f x (A.symm v)) := by
        have := hd x (A.symm v)
        rwa [A.apply_symm_apply] at this
      refine hw ⟨A.symm v, symm_mem_span_tangentConeAt A hv, ?_, fun j hj => ?_⟩
      · have h₁ := hvw i hi'.le
        rw [hv', (hval _).2.1] at h₁
        simpa [hi'.ne'] using h₁
      · rcases eq_or_lt_of_le hj with rfl | hlt
        · have h₁ := hvw i' le_rfl
          rw [hv', (hval _).1] at h₁
          simpa using h₁
        · have h₁ := hvw j (hi'.trans hlt).le
          rw [hv', (hval _).2.2 j (hi'.trans hlt).ne' hlt.ne'] at h₁
          simpa [hlt.ne', (hi'.trans hlt).ne'] using h₁
    · change (A x + f' (A x)).2 i' = _
      rw [hmove, (hval _).1]

/-- **Generic cones are thin, also along the wall.** There is a finite-dimensional space of smooth
perturbations such that for every submanifold of dimension `n` and every smooth family of at most
`l` parameters the apices of the cones on it all whose points move the submanifold to a position
thin in the times and thin along the wall are dense. -/
theorem exists_dense_isThinImage_wall (N n l : ℕ) :
    ∃ (K : ℕ) (ev : (Fin K → ℝ) →ₗ[ℝ] ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) →
        ((Fin (N + 1) → ℝ) × (Fin n → ℝ))),
      ContDiff ℝ ∞
        (fun z : (Fin K → ℝ) × ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) => ev z.1 z.2) ∧
      ∀ X : Set ((Fin (N + 1) → ℝ) × (Fin n → ℝ)), Canon.IsSubmanifold n X →
        ∀ (J : Type) [Fintype J], Fintype.card J ≤ l → ∀ g : (J → ℝ) → Fin K → ℝ,
          ContDiff ℝ 1 g → Dense {p | ∀ (w : J → ℝ) (θ : ℝ), θ ∈ Ioc (0 : ℝ) 1 →
            IsThinImage X (ev (θ • p + (1 - θ) • g w)) ∧
              IsWallThinImage X (ev (θ • p + (1 - θ) • g w))} := by
  obtain ⟨K₀, ev₀, hev₀, hjets₀⟩ :=
    exists_finite_jets_surjective ((Fin (N + 1) → ℝ) × (Fin n → ℝ))
      ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) (n + l + 2)
  let π : (Fin (K₀ + 1) → ℝ) →ₗ[ℝ] Fin K₀ → ℝ := LinearMap.funLeft ℝ ℝ Fin.castSucc
  let ev := ev₀.comp π
  have hev : ContDiff ℝ ∞ fun z : (Fin (K₀ + 1) → ℝ) × ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) =>
      ev z.1 z.2 :=
    hev₀.comp (f := fun z : (Fin (K₀ + 1) → ℝ) × ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) =>
      (π z.1, z.2))
      (((LinearMap.toContinuousLinearMap π).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  refine ⟨K₀ + 1, ev, hev, fun X hX J _ hJ g hg => ?_⟩
  have hL : n + Fintype.card J + 2 ≤ n + l + 2 := by omega
  have hjets : ∀ x : Fin (n + l + 2) → ((Fin (N + 1) → ℝ) × (Fin n → ℝ)), Function.Injective x →
      ∀ (v : Fin (n + l + 2) → (Fin (N + 1) → ℝ) × (Fin n → ℝ))
        (T : Fin (n + l + 2) → ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) →L[ℝ]
          ((Fin (N + 1) → ℝ) × (Fin n → ℝ))),
      ∃ p, ∀ a, ev p (x a) = v a ∧ HasFDerivAt (ev p) (T a) (x a) := fun x hx v T => by
    obtain ⟨p, hp⟩ := hjets₀ x hx v T
    have e : π (Fin.snoc p 0) = p := funext fun j => by simp [π, LinearMap.funLeft]
    exact ⟨Fin.snoc p 0, fun a => by
      rw [show ev (Fin.snoc p 0) = ev₀ p from by rw [LinearMap.comp_apply, e]]
      exact hp a⟩
  -- a position generic in the coordinates `A`
  let Bad := fun A : ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) ≃L[ℝ]
      (Fin (N + 1) → ℝ) × (Fin n → ℝ) =>
    {p : Fin (K₀ + 1) → ℝ | ∃ (w : J → ℝ) (θ : ℝ), θ ≠ 0 ∧
      ¬ IsGenericImage (A '' X) (conjPerturbation A ev (θ • p + (1 - θ) • g w))}
  have hsmall : ∀ A, dimH (Bad A) < (K₀ + 1 : ℕ) := fun A => by
    refine dimH_not_isGenericImage_lt (isSubmanifold_image A hX) ?_ hL K₀.succ_pos ?_ hg
    · exact A.contDiff.comp (hev.comp (f := fun z : (Fin (K₀ + 1) → ℝ) ×
        ((Fin (N + 1) → ℝ) × (Fin n → ℝ)) => (z.1, A.symm z.2))
        (contDiff_fst.prodMk (A.symm.contDiff.comp contDiff_snd)))
    · intro x hx v T
      obtain ⟨p, hp⟩ := hjets (fun a => A.symm (x a)) (A.symm.injective.comp hx)
        (fun a => A.symm (v a))
        (fun a => (A.symm : _ →L[ℝ] _).comp ((T a).comp (A : _ →L[ℝ] _)))
      refine ⟨p, fun a => ⟨?_, ?_⟩⟩
      · show A (ev p (A.symm (x a))) = v a
        rw [(hp a).1, A.apply_symm_apply]
      · have h := (A.hasFDerivAt.comp (x a) ((hp a).2.comp (x a) A.symm.hasFDerivAt))
        refine h.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
        simp
  let id' := ContinuousLinearEquiv.refl ℝ ((Fin (N + 1) → ℝ) × (Fin n → ℝ))
  have hbad : dimH (Bad id' ∪ ⋃ i : Fin n, Bad (wallCoords i)) < (K₀ + 1 : ℕ) := by
    rw [dimH_union, dimH_iUnion]
    refine max_lt (hsmall _) ?_
    rcases isEmpty_or_nonempty (Fin n) with he | he
    · simp
    · obtain ⟨i, hi⟩ := Finite.exists_max fun i : Fin n => dimH (Bad (wallCoords i))
      exact (iSup_le hi).trans_lt (hsmall _)
  refine (dense_compl_of_dimH_lt_finrank (hbad.trans_eq ?_)).mono fun p hp w θ hθ => ?_
  · simp
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists, Bad, mem_ofPred_eq,
    not_and, not_not] at hp
  refine ⟨?_, isWallThinImage_of_isGenericImage fun i => ?_⟩
  · have h := hp.1 w θ hθ.1.ne'
    rw [show (id' '' X) = X from image_id X] at h
    exact h.isThinImage
  · exact hp.2 i w θ hθ.1.ne'

end CobordismProgram.Generic

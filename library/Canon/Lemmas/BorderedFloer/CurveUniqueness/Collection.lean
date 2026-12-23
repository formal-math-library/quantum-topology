/-
Reducing a collection of decorated curves without changing its type D structures.
-/
import Canon.BorderedFloer.IntersectionFloer
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Merge
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Parallel
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Merging parallel components

A finite collection of decorated curves whose classes are no proper powers reduces to a collection of
pulled tight curves with one component for each class of parallel components, carrying the sum of
their local systems, and with the same type D structures in every parametrisation.

## Main statements

* `BorderedFloer.CurveUniqueness.exists_isPulledTight`: every class of essential curves has a
  pulled tight member.
* `BorderedFloer.CurveUniqueness.exists_isReducedCollection`: the merged collection.
-/

noncomputable section

namespace BorderedFloer.CurveUniqueness

open PuncturedTorus

/-- The free homotopy class of an immersed curve has a member with the fewest self-intersections. -/
theorem exists_isPulledTight {γ : ℝ → ℝ × ℝ} (hγ : IsImmersedCurve γ) :
    ∃ δ, IsImmersedCurve δ ∧ IsFreelyHomotopic γ δ ∧ ∀ δ', IsImmersedCurve δ' →
      IsFreelyHomotopic δ δ' → (selfIntersections δ).encard ≤ (selfIntersections δ').encard := by
  obtain ⟨m, ⟨δ, ⟨hδ, hγδ⟩, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    ((fun δ => (selfIntersections δ).encard) '' {δ | IsImmersedCurve δ ∧ IsFreelyHomotopic γ δ})
    ⟨_, γ, ⟨hγ, isFreelyHomotopic_refl hγ.1⟩, rfl⟩
  exact ⟨δ, hδ, hγδ, fun δ' hδ' h =>
    not_lt.1 (hmin _ ⟨δ', ⟨hδ', isFreelyHomotopic_trans hγδ h⟩, rfl⟩)⟩

/-- An automorphism of column vectors is a matrix. -/
theorem exists_matrix_of_linearEquiv {n : ℕ}
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ∃ M : GL (Fin n) (ZMod 2), ∀ v, M.1.mulVec v = L v ∧ (M⁻¹).1.mulVec v = L.symm v :=
  ⟨⟨LinearMap.toMatrix' L.toLinearMap, LinearMap.toMatrix' L.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, L.comp_symm, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, L.symm_comp, LinearMap.toMatrix'_id]⟩,
    fun v => ⟨LinearMap.toMatrix'_mulVec L.toLinearMap v,
      LinearMap.toMatrix'_mulVec L.symm.toLinearMap v⟩⟩

/-- Column vectors carried by an invertible matrix. -/
def mulVecEquiv {n : ℕ} (Φ : GL (Fin n) (ZMod 2)) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' Φ.1) (Matrix.toLin' (Φ⁻¹).1)
    (by rw [← Matrix.toLin'_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.toLin'_one])

/-- The local systems over one curve add up to one, inverted for curves that run oppositely. -/
theorem exists_sum_localSystem {ι : Type*} [Finite ι] [DecidableEq ι] [Nonempty ι] (rk : ι → ℕ)
    (hrk : ∀ c, 0 < rk c) (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)) (d : ι → Bool) :
    ∃ n, 0 < n ∧ ∃ (M : GL (Fin n) (ZMod 2))
      (e : ((c : ι) → Fin (rk c) → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)),
      ∀ c u, e (Pi.single c ((Φ c).1.mulVec u)) =
        if d c then M.1.mulVec (e (Pi.single c u)) else (M⁻¹).1.mulVec (e (Pi.single c u)) := by
  let e := (Module.finBasis (ZMod 2) ((c : ι) → Fin (rk c) → ZMod 2)).equivFun
  let A := LinearEquiv.piCongrRight fun c =>
    if d c then mulVecEquiv (Φ c) else (mulVecEquiv (Φ c)).symm
  obtain ⟨M, hM⟩ := exists_matrix_of_linearEquiv (e.symm.trans (A.trans e))
  refine ⟨_, ?_, M, e, fun c u => ?_⟩
  · obtain ⟨c⟩ := ‹Nonempty ι›
    exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨Pi.single c (Pi.single ⟨0, hrk c⟩ 1), by simp⟩
  · have hA : ∀ x, A (Pi.single c x) = Pi.single c
        ((if d c then mulVecEquiv (Φ c) else (mulVecEquiv (Φ c)).symm) x) := fun x => by
      funext c'
      rcases eq_or_ne c' c with rfl | hne
      · simp [A]
      · simp [A, Pi.single_eq_of_ne hne]
    rcases Bool.eq_false_or_eq_true (d c) with h | h
    · rw [h, if_pos rfl, (hM _).1]
      simp [hA, h, mulVecEquiv]
    · rw [h, if_neg Bool.false_ne_true, (hM _).2]
      have hA' : A.symm (Pi.single c u) = Pi.single c ((Φ c).1.mulVec u) := by
        rw [A.symm_apply_eq, hA, h, if_neg Bool.false_ne_true]
        exact congrArg _ ((mulVecEquiv (Φ c)).symm_apply_apply u).symm
      simp [hA']

/-- **Reduction of a collection**: a finite collection of decorated curves none of whose classes is
a proper power gives a reduced collection of pulled tight curves, with one component for each class of
parallel components and the sum of their local systems on it, with the same type D structures. -/
theorem exists_isReducedCollection (r₁ : ℕ) (C₁ : Fin r₁ → DecoratedCurve)
    (hper : ∀ c, ¬ (C₁ c).IsProperPower) :
    ∃ (r₂ : ℕ) (C₂ : Fin r₂ → DecoratedCurve) (f : Fin r₁ → Fin r₂),
      IsReducedCollection C₂ ∧ (∀ b, (C₂ b).IsImage id (C₂ b)) ∧ Function.Surjective f ∧
      (∀ b, ∃ e : ((c : {c // f c = b}) → Fin (C₁ c).rank → ZMod 2) ≃ₗ[ZMod 2]
          (Fin (C₂ b).rank → ZMod 2),
        ∀ c : {c // f c = b},
          (IsFreelyHomotopic (C₁ c).curve (C₂ b).curve ∧ ∀ v,
            e (Pi.single c ((C₁ c).monodromy.val.mulVec v)) =
              (C₂ b).monodromy.val.mulVec (e (Pi.single c v))) ∨
          (IsFreelyHomotopic (C₁ c).curve (fun t => (C₂ b).curve (-t)) ∧ ∀ v,
            e (Pi.single c ((C₁ c).monodromy.val.mulVec v)) =
              ((C₂ b).monodromy⁻¹).val.mulVec (e (Pi.single c v)))) ∧
      ∀ (H : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsTypeDOfCurves N C₁ H → IsTypeDOfCurves N C₂ H := by
  classical
  -- the classes of parallel components
  let S : Setoid (Fin r₁) := ⟨fun a b => IsParallel (C₁ a).curve (C₁ b).curve,
    fun a => isParallel_refl (C₁ a).isImmersed.1, IsParallel.symm, IsParallel.trans⟩
  obtain ⟨r₂, ⟨q⟩⟩ := Finite.exists_equiv_fin (Quotient S)
  let f : Fin r₁ → Fin r₂ := fun c => q (Quotient.mk S c)
  let rep : Fin r₂ → Fin r₁ := fun b => (q.symm b).out
  have hrep : ∀ b, f (rep b) = b := fun b => by simp [f, rep]
  have hf : ∀ c, IsParallel (C₁ c).curve (C₁ (rep (f c))).curve := fun c =>
    IsParallel.symm (Quotient.exact (s := S) (q.injective (hrep (f c))))
  choose δ hδ hγδ hmin using fun b => exists_isPulledTight (C₁ (rep b)).isImmersed
  let d : Fin r₁ → Bool := fun c => decide (IsFreelyHomotopic (C₁ c).curve (δ (f c)))
  have hd : ∀ c, if d c then IsFreelyHomotopic (C₁ c).curve (δ (f c))
      else IsFreelyHomotopic (C₁ c).curve fun t => δ (f c) (-t) := fun c => by
    rcases (hf c).trans (Or.inl (hγδ (f c))) with h | h
    · simp [d, h]
    · by_cases h' : IsFreelyHomotopic (C₁ c).curve (δ (f c)) <;> simp [d, h, h']
  -- the sum of the local systems of a class
  have hsys := fun b => @exists_sum_localSystem {c // f c = b} _ _ ⟨⟨rep b, hrep b⟩⟩
    (fun c => (C₁ c).rank) (fun c => (C₁ c).rank_pos) (fun c => (C₁ c).monodromy) (fun c => d c)
  choose rk hrk M e he using hsys
  let C₂ : Fin r₂ → DecoratedCurve := fun b => ⟨δ b, rk b, M b, hrk b, hδ b⟩
  have hpar : ∀ b, IsParallel (C₁ (rep b)).curve (C₂ b).curve := fun b => Or.inl (hγδ b)
  have hper₂ : ∀ b, ¬ (C₂ b).IsProperPower := fun b h => hper _ ((hpar b).symm.isProperPower h)
  refine ⟨r₂, C₂, f, ⟨fun b h => hper₂ b (isProperPower_of_isPeriodic h), fun a b hab => ?_⟩,
    fun b => ⟨⟨not_isFreelyHomotopic_const (hper₂ b), hmin b⟩, isTorusLift_id, LinearEquiv.refl _ _,
      Or.inl ⟨isFreelyHomotopic_refl (hδ b).1, fun _ => rfl⟩⟩,
    fun b => ⟨rep b, hrep b⟩, fun b => ⟨e b, ?_⟩, fun H hH n N hN => ?_⟩
  · have key : IsParallel (C₂ a).curve (C₂ b).curve → False := fun h => by
      have hq := congrArg q (Quotient.sound (s := S) (((hpar a).trans h).trans (hpar b).symm))
      exact hab ((hrep a).symm.trans (hq.trans (hrep b)))
    exact ⟨fun h => key (Or.inl (isFreelyHomotopic_of_isRegularlyHomotopic h)),
      fun h => key (Or.inr (isFreelyHomotopic_of_isRegularlyHomotopic h))⟩
  · rintro ⟨c, rfl⟩
    have h := hd c
    rcases Bool.eq_false_or_eq_true (d c) with hc | hc
    · rw [hc, if_pos rfl] at h
      exact Or.inl ⟨h, fun v => by simpa [C₂, hc] using he (f c) ⟨c, rfl⟩ v⟩
    · rw [hc, if_neg Bool.false_ne_true] at h
      exact Or.inr ⟨h, fun v => by simpa [C₂, hc] using he (f c) ⟨c, rfl⟩ v⟩
  · obtain ⟨-, k, w, N', hw, hidem, hδ', heq⟩ := hN
    have hword : ∀ b, IsFreelyHomotopic (fun t => H.symm (δ b t)) (wordCurve (w (rep b))) :=
      fun b => isFreelyHomotopic_trans
        (isFreelyHomotopic_torusChange (isTorusChange_symm hH) (isFreelyHomotopic_symm (hγδ b))) (hw (rep b)).2
    have hwords : ∀ c, if d c then IsFreelyHomotopic (wordCurve (w c)) (wordCurve (w (rep (f c))))
        else IsFreelyHomotopic (wordCurve (w c)) fun t => wordCurve (w (rep (f c))) (-t) := by
      intro c
      have h := hd c
      rcases Bool.eq_false_or_eq_true (d c) with hc | hc <;>
        simp only [hc, if_true, Bool.false_eq_true, if_false] at h ⊢ <;>
        refine isFreelyHomotopic_trans (isFreelyHomotopic_symm (hw c).2)
          (isFreelyHomotopic_trans (isFreelyHomotopic_torusChange (isTorusChange_symm hH) h) ?_)
      · exact hword (f c)
      · exact isFreelyHomotopic_reverse (hword (f c))
    choose pos hletter hpos using fun c =>
      exists_pos_of_parallel (hw c).1 (hw (rep (f c))).1 (d c) (hwords c)
    let F : WordFold w (fun c => (C₁ c).monodromy) (fun b => w (rep b))
        (fun b => (C₂ b).monodromy) :=
      { image := f
        dir := d
        pos := pos
        letter := hletter
        pos_add_one := hpos
        mark := fun c => (pos c).symm (if d c then Fin.last _ else 0)
        pos_mark := fun c => (pos c).apply_symm_apply _
        sum := e
        sum_single := he }
    refine ⟨hH, fun b => k (rep b), fun b => w (rep b),
      wordTypeD (fun b => w (rep b)) (fun b => (hw _).1) fun b => (C₂ b).monodromy,
      fun b => ⟨(hw _).1, hword b⟩, fun _ => rfl, rfl, CurveExistence.isHomotopyEquivalent_trans heq ?_⟩
    exact F.isHomotopyEquivalent (fun c => (hw c).1) (fun b => (hw _).1) N' hidem hδ' _
      (fun _ => rfl) rfl

end BorderedFloer.CurveUniqueness

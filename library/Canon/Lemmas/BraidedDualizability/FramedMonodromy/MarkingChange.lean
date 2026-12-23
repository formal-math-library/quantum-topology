/-
The edges between two marked bordisms of one closed framed manifold and the squares on them.
-/
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.CanonicalLoops

/-!
# Change of marking

For two markings `j` and `j'` of vertices that are one closed framed manifold the mixtures of
the isotopies of `j` and of `j'` form families over the plane. Their simplices give an edge from
the one vertex to the other, one back, triangles on both round trips, and, for every framed
diffeomorphism, a square on the edge between its canonical loops at the two markings.

## Main results

* `BraidedDualizability.FFT.exists_markingChange`: the edges, triangles and squares.
* `BraidedDualizability.FFT.isMappingLoop_canonicalLoop`: canonical loops are mapping loops.
-/

open CategoryTheory Opposite Bundle Set Function HigherBord HigherBord.PBordFrGamma HigherCat
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace BraidedDualizability.FFT

variable {n r r' : ℕ} [NeZero n] {K : Fin n → SimplexCategory} {M : Type} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}
  {hF : Manifold.IsTangentFraming F}
  {p p' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {j' : M → (Fin r' → ℝ) × (Fin n → ℝ)}

variable (j j') in
/-- The mixture of the isotopies of two markings: at a point `q` of the plane the time is `t q`
and the weight of the second marking the smoothed `a q`. -/
def changeMap (φ : Manifold.FramedDiffeo hF) (t a : ℝ × ℝ → ℝ) (q : (ℝ × ℝ) × M) :
    (Fin (r + (r + n) + (r' + (r' + n)) + (r + (r + n) + (r' + (r' + n)) + n)) → ℝ) ×
      (Fin n → ℝ) :=
  mix _ n (Real.smoothTransition (a q.1))
    (padProd (r + (r + n)) (r + (r + n) + (r' + (r' + n))) n (isotopy j φ (t q.1) q.2),
      padProd (r' + (r' + n)) (r + (r + n) + (r' + (r' + n))) n (isotopy j' φ (t q.1) q.2))

variable (hp : PBordFrGamma.IsClosedFramedManifold p M F) (h : PBordFrGamma.IsMarking p M F j)
  (hp' : PBordFrGamma.IsClosedFramedManifold p' M F) (h' : PBordFrGamma.IsMarking p' M F j')

/-- The family of the mixtures of the isotopies of two markings. -/
def changeFamily (φ : Manifold.FramedDiffeo hF) (t a : ℝ × ℝ → ℝ) (ht : ContDiff ℝ ∞ t)
    (ha : ContDiff ℝ ∞ a) :
    PlanarFamily n (r + (r + n) + (r' + (r' + n)) + (r + (r + n) + (r' + (r' + n)) + n))
      (fun i => (K i).len) M where
  map := changeMap j j' φ t a
  smooth := by
    have h₁ := (contMDiff_isotopy φ h.1).comp
      ((ht.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd :
        ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ n)) (𝓘(ℝ, ℝ).prod (𝓡∂ n)) ∞
          fun q : (ℝ × ℝ) × M => (t q.1, q.2))
    have h₂ := (contMDiff_isotopy φ h'.1).comp
      ((ht.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd :
        ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ n)) (𝓘(ℝ, ℝ).prod (𝓡∂ n)) ∞
          fun q : (ℝ × ℝ) × M => (t q.1, q.2))
    have h₃ := (contDiff_mix (r + (r + n) + (r' + (r' + n))) n).comp_contMDiff
      (((Real.smoothTransition.contDiff.comp ha).contMDiff.comp contMDiff_fst).prodMk_space
        (((padProd _ _ n).contMDiff.comp h₁).prodMk_space ((padProd _ _ n).contMDiff.comp h₂)))
    simp only [Function.comp_def] at h₃
    exact h₃
  injective q x y e := by
    rcases fst_eq_or_snd_eq_of_mix_eq e with e' | e'
    · exact injective_isotopy φ h.2.1 (t q) (padProd_injective (Nat.le_add_right _ _) n e')
    · exact injective_isotopy φ h'.2.1 (t q) (padProd_injective (Nat.le_add_left _ _) n e')
  immersive q x v w e := by
    let T := mix (r + (r + n) + (r' + (r' + n))) n (Real.smoothTransition (a q))
    let P := padProd (r + (r + n)) (r + (r + n) + (r' + (r' + n))) n
    let P' := padProd (r' + (r' + n)) (r + (r + n) + (r' + (r' + n))) n
    have hi : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin (r + (r + n)) → ℝ) × (Fin n → ℝ))
        (isotopy j φ (t q)) x :=
      ((contMDiff_isotopy φ h.1).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)
    have hi' : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin (r' + (r' + n)) → ℝ) × (Fin n → ℝ))
        (isotopy j' φ (t q)) x :=
      ((contMDiff_isotopy φ h'.1).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)
    have h₁ := P.hasFDerivAt.hasMFDerivAt.comp x hi.hasMFDerivAt
    have h₂ := P'.hasFDerivAt.hasMFDerivAt.comp x hi'.hasMFDerivAt
    have hpr : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ,
        ((Fin (r + (r + n) + (r' + (r' + n))) → ℝ) × (Fin n → ℝ)) ×
          ((Fin (r + (r + n) + (r' + (r' + n))) → ℝ) × (Fin n → ℝ)))
        (fun y => (P (isotopy j φ (t q) y), P' (isotopy j' φ (t q) y))) x _ :=
      ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
    have key := (T.hasFDerivAt.hasMFDerivAt.comp x hpr).mfderiv
    change mfderiv (𝓡∂ n) _
      (T ∘ fun y => (P (isotopy j φ (t q) y), P' (isotopy j' φ (t q) y))) x v =
      mfderiv (𝓡∂ n) _ (T ∘ fun y => (P (isotopy j φ (t q) y), P' (isotopy j' φ (t q) y))) x w at e
    rw [key] at e
    rcases fst_eq_or_snd_eq_of_mix_eq e with e' | e'
    · exact injective_mfderiv_isotopy φ h.1 h.2.2.1 (t q) x
        (padProd_injective (Nat.le_add_right _ _) n e')
    · exact injective_mfderiv_isotopy φ h'.1 h'.2.2.1 (t q) x
        (padProd_injective (Nat.le_add_left _ _) n e')
  bounded := by
    have hc : Continuous fun q : (unitInterval × unitInterval) × M =>
        (mix (r + (r + n) + (r' + (r' + n))) n (q.1.1 : ℝ)
          (padProd _ _ n (mix r n (q.1.2 : ℝ) (j q.2, j (φ.toHomeomorph q.2))),
            padProd _ _ n (mix r' n (q.1.2 : ℝ) (j' q.2, j' (φ.toHomeomorph q.2))))).1 :=
      ((contDiff_mix _ n).continuous.comp
        ((continuous_subtype_val.comp continuous_fst.fst).prodMk
          (((padProd _ _ n).continuous.comp ((contDiff_mix r n).continuous.comp
            ((continuous_subtype_val.comp continuous_fst.snd).prodMk
              ((h.1.continuous.comp continuous_snd).prodMk
                (h.1.continuous.comp (φ.toHomeomorph.continuous.comp continuous_snd)))))).prodMk
          ((padProd _ _ n).continuous.comp ((contDiff_mix r' n).continuous.comp
            ((continuous_subtype_val.comp continuous_fst.snd).prodMk
              ((h'.1.continuous.comp continuous_snd).prodMk
                (h'.1.continuous.comp (φ.toHomeomorph.continuous.comp continuous_snd))))))))).fst
    exact (isCompact_range hc).isBounded.subset (range_subset_iff.2 fun q =>
      ⟨((⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        ⟨_, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩), q.2), rfl⟩)
  matrix := ⟨fun q => φ.homotopy (projIcc 0 1 zero_le_one (1 - t q.1), q.2),
    φ.homotopy.continuous.comp ((continuous_projIcc.comp
      (continuous_const.sub (ht.continuous.comp continuous_fst))).prodMk continuous_snd)⟩
  level := hp.1
  lo i b q := (1 - Real.smoothTransition (a q)) * (p.1.1 i).a b (ExtSimplex.vertex 0) +
    Real.smoothTransition (a q) * (p'.1.1 i).a b (ExtSimplex.vertex 0)
  hi i b q := (1 - Real.smoothTransition (a q)) * (p.1.1 i).b b (ExtSimplex.vertex 0) +
    Real.smoothTransition (a q) * (p'.1.1 i).b b (ExtSimplex.vertex 0)
  smooth_lo _ _ := ((contDiff_const.sub (Real.smoothTransition.contDiff.comp ha)).mul
    contDiff_const).add ((Real.smoothTransition.contDiff.comp ha).mul contDiff_const)
  smooth_hi _ _ := ((contDiff_const.sub (Real.smoothTransition.contDiff.comp ha)).mul
    contDiff_const).add ((Real.smoothTransition.contDiff.comp ha).mul contDiff_const)
  lt i b q := by
    have h₀ := Real.smoothTransition.nonneg (a q)
    have h₁ := Real.smoothTransition.le_one (a q)
    rcases h₀.eq_or_lt with h₂ | h₂
    · rw [← h₂]
      simpa using (p.1.1 i).lt b _
    · exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left ((p.1.1 i).lt b _).le (sub_nonneg.2 h₁))
        (mul_lt_mul_of_pos_left ((p'.1.1 i).lt b _) h₂)
  lo_mono i b b' hb q := add_le_add
    (mul_le_mul_of_nonneg_left ((p.1.1 i).a_mono b b' hb _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left ((p'.1.1 i).a_mono b b' hb _) (Real.smoothTransition.nonneg _))
  hi_mono i b b' hb q := add_le_add
    (mul_le_mul_of_nonneg_left ((p.1.1 i).b_mono b b' hb _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
    (mul_le_mul_of_nonneg_left ((p'.1.1 i).b_mono b b' hb _) (Real.smoothTransition.nonneg _))
  between q x i := by
    have e₁ := between_convex (Real.smoothTransition.nonneg (t q))
      (Real.smoothTransition.le_one (t q))
      (IsMarking.between h hp x i) (IsMarking.between h hp (φ.toHomeomorph x) i)
    have e₂ := between_convex (Real.smoothTransition.nonneg (t q))
      (Real.smoothTransition.le_one (t q))
      (IsMarking.between h' hp' x i) (IsMarking.between h' hp' (φ.toHomeomorph x) i)
    have e := between_convex (Real.smoothTransition.nonneg (a q))
      (Real.smoothTransition.le_one (a q))
      (l₀ := (p.1.1 i).b 0 (ExtSimplex.vertex 0))
      (u₀ := (p.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
      (l₁ := (p'.1.1 i).b 0 (ExtSimplex.vertex 0))
      (u₁ := (p'.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
      (x₀ := (isotopy j φ (t q) x).2 i) (x₁ := (isotopy j' φ (t q) x).2 i)
      (by simp only [isotopy, mix_snd]; constructor <;> linarith [e₁.1, e₁.2])
      (by simp only [isotopy, mix_snd]; constructor <;> linarith [e₂.1, e₂.2])
    have hx : (changeMap j j' φ t a (q, x)).2 i =
        (1 - Real.smoothTransition (a q)) * (isotopy j φ (t q) x).2 i +
          Real.smoothTransition (a q) * (isotopy j' φ (t q) x).2 i := by
      simp only [changeMap, mix_snd]
      rfl
    rw [hx]
    exact e

variable {t a : ℝ × ℝ → ℝ} {φ : Manifold.FramedDiffeo hF} {ht : ContDiff ℝ ∞ t}
  {ha : ContDiff ℝ ∞ a}

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- Where the weight vanishes the mixture is the isotopy of the first marking. -/
theorem extendZeroProd_changeMap_zero {q : ℝ × ℝ} (hq : Real.smoothTransition (a q) = 0) (x : M) :
    extendZeroProd _ n (changeMap j j' φ t a (q, x)) =
      extendZeroProd _ n (isotopy j φ (t q) x) := by
  rw [changeMap, hq, (mix_zero_one _ n _ _).1]
  exact (extendZeroProd_padProd (Nat.le_add_right _ _) n _).trans
    (extendZeroProd_padProd (Nat.le_add_right _ _) n _)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M] in
/-- Where the weight is one the mixture is the isotopy of the second marking. -/
theorem extendZeroProd_changeMap_one {q : ℝ × ℝ} (hq : Real.smoothTransition (a q) = 1) (x : M) :
    extendZeroProd _ n (changeMap j j' φ t a (q, x)) =
      extendZeroProd _ n (isotopy j' φ (t q) x) := by
  rw [changeMap, hq, (mix_zero_one _ n _ _).2]
  exact (extendZeroProd_padProd (Nat.le_add_right _ _) n _).trans
    (extendZeroProd_padProd (Nat.le_add_left _ _) n _)

/-- A point of weight zero and time zero is the first vertex. -/
theorem isVertexAt_changeFamily_zero {q : ℝ × ℝ} (hq : Real.smoothTransition (a q) = 0)
    (hq' : t q = 0) : (changeFamily hp h hp' h' φ t a ht ha).IsVertexAt F p j q := by
  refine ⟨fun _ _ => by simp [changeFamily, hq], fun _ _ => by simp [changeFamily, hq], id,
    surjective_id, mdifferentiable_id, fun x => (extendZeroProd_changeMap_zero hq x).trans
      (by rw [hq']; exact extendZeroProd_isotopy_zero φ x), fun x v => ?_⟩
  change mfderiv (𝓡∂ n) (𝓡∂ n) id x (F x ((φ.homotopy
    (projIcc 0 1 zero_le_one (1 - t q), x)).val v)) = F x v
  rw [hq', sub_zero, projIcc_right, mfderiv_id]
  exact congrArg (fun u : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ =>
    F x (u.val v)) (φ.homotopy_one x)

/-- A point of weight one and time zero is the second vertex. -/
theorem isVertexAt_changeFamily_one {q : ℝ × ℝ} (hq : Real.smoothTransition (a q) = 1)
    (hq' : t q = 0) : (changeFamily hp h hp' h' φ t a ht ha).IsVertexAt F p' j' q := by
  refine ⟨fun _ _ => by simp [changeFamily, hq], fun _ _ => by simp [changeFamily, hq], id,
    surjective_id, mdifferentiable_id, fun x => (extendZeroProd_changeMap_one hq x).trans
      (by rw [hq']; exact extendZeroProd_isotopy_zero φ x), fun x v => ?_⟩
  change mfderiv (𝓡∂ n) (𝓡∂ n) id x (F x ((φ.homotopy
    (projIcc 0 1 zero_le_one (1 - t q), x)).val v)) = F x v
  rw [hq', sub_zero, projIcc_right, mfderiv_id]
  exact congrArg (fun u : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ =>
    F x (u.val v)) (φ.homotopy_one x)

/-- A segment at time zero or one is the segment of the identity at time zero with the same
weights. -/
theorem simplex_changeFamily_eq {l : ℕ} {P P' : (Fin (l + 1) → ℝ) →L[ℝ] ℝ × ℝ}
    {φ' : Manifold.FramedDiffeo hF} {t' a' : ℝ × ℝ → ℝ} {ht' : ContDiff ℝ ∞ t'}
    {ha' : ContDiff ℝ ∞ a'} (b : ℝ) (hb : b = 0 ∨ b = 1)
    (hP : ∀ s : ExtSimplex l, t (P s.1) = b) (hP' : ∀ s : ExtSimplex l, t' (P' s.1) = 0)
    (hw : ∀ s : ExtSimplex l,
      Real.smoothTransition (a (P s.1)) = Real.smoothTransition (a' (P' s.1))) :
    (changeFamily hp h hp' h' φ t a ht ha).simplex hF P =
      (changeFamily hp h hp' h' φ' t' a' ht' ha').simplex hF P' := by
  obtain ⟨g, hg, hgs, hj, hm⟩ : ∃ g : M → M, Surjective g ∧ MDifferentiable (𝓡∂ n) (𝓡∂ n) g ∧
      (∀ x, isotopy j φ b x = isotopy j φ' 0 (g x) ∧ isotopy j' φ b x = isotopy j' φ' 0 (g x)) ∧
      ∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) g x (F x ((φ.homotopy
        (projIcc 0 1 zero_le_one (1 - b), x)).val v)) = F (g x) v := by
    rcases hb with rfl | rfl
    · refine ⟨id, surjective_id, mdifferentiable_id, fun x => ?_, fun x v => ?_⟩
      · simp [isotopy, Real.smoothTransition.zero, (mix_zero_one _ n _ _).1]
      · rw [sub_zero, projIcc_right, mfderiv_id]
        exact congrArg (fun u : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ =>
          F x (u.val v)) (φ.homotopy_one x)
    · refine ⟨φ.toHomeomorph, φ.toHomeomorph.surjective, φ.smooth.mdifferentiable (by simp),
        fun x => ?_, fun x v => ?_⟩
      · simp [isotopy, Real.smoothTransition.zero, Real.smoothTransition.one,
          (mix_zero_one _ n _ _).1, (mix_zero_one _ n _ _).2]
      · rw [sub_self, projIcc_left]
        exact φ.homotopy_zero x v
  refine PlanarFamily.simplex_eq_simplex hF (fun _ => g) (fun _ => hg) (fun _ => hgs)
    (fun s i c => ?_) (fun s i c => ?_) (fun s x => ?_) fun s x v => ?_
  · simp only [changeFamily, hw s]
  · simp only [changeFamily, hw s]
  · change extendZeroProd _ n (changeMap j j' φ t a (P s.1, x)) =
      extendZeroProd _ n (changeMap j j' φ' t' a' (P' s.1, g x))
    simp only [changeMap, hw s, hP s, hP' s, (hj x).1, (hj x).2]
  · change mfderiv (𝓡∂ n) (𝓡∂ n) g x (F x ((φ.homotopy
      (projIcc 0 1 zero_le_one (1 - t (P s.1)), x)).val v)) =
        F (g x) ((φ'.homotopy (projIcc 0 1 zero_le_one (1 - t' (P' s.1)), g x)).val v)
    rw [hP s, hP' s, sub_zero, projIcc_right, hm x v]
    exact (congrArg (fun u : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ =>
      F (g x) (u.val v)) (φ'.homotopy_one (g x))).symm

/-- An edge of weight zero along which the time runs is the canonical loop at the first marking. -/
theorem simplex_changeFamily_zero {P : (Fin (1 + 1) → ℝ) →L[ℝ] ℝ × ℝ}
    (hP : ∀ s : ExtSimplex 1, t (P s.1) = s.1 1)
    (hw : ∀ s : ExtSimplex 1, Real.smoothTransition (a (P s.1)) = 0) :
    (changeFamily hp h hp' h' φ t a ht ha).simplex hF P = canonicalLoop hp h φ := by
  refine PlanarFamily.simplex_congr hF (fun s i c => ?_) (fun s i c => ?_) (fun s x => ?_)
    fun s x => ?_
  · simp [changeFamily, canonicalFamily, isotopyFamily, hw s]
  · simp [changeFamily, canonicalFamily, isotopyFamily, hw s]
  · refine (extendZeroProd_changeMap_zero (hw s) x).trans ?_
    rw [hP s]
    rfl
  · change φ.homotopy (projIcc 0 1 zero_le_one (1 - t (P s.1)), x) = _
    rw [hP s]
    rfl

/-- An edge of weight one along which the time runs is the canonical loop at the second
marking. -/
theorem simplex_changeFamily_one {P : (Fin (1 + 1) → ℝ) →L[ℝ] ℝ × ℝ}
    (hP : ∀ s : ExtSimplex 1, t (P s.1) = s.1 1)
    (hw : ∀ s : ExtSimplex 1, Real.smoothTransition (a (P s.1)) = 1) :
    (changeFamily hp h hp' h' φ t a ht ha).simplex hF P = canonicalLoop hp' h' φ := by
  refine PlanarFamily.simplex_congr hF (fun s i c => ?_) (fun s i c => ?_) (fun s x => ?_)
    fun s x => ?_
  · simp [changeFamily, canonicalFamily, isotopyFamily, hw s]
  · simp [changeFamily, canonicalFamily, isotopyFamily, hw s]
  · refine (extendZeroProd_changeMap_one (hw s) x).trans ?_
    rw [hP s]
    rfl
  · change φ.homotopy (projIcc 0 1 zero_le_one (1 - t (P s.1)), x) = _
    rw [hP s]
    rfl

include hp h in
/-- The two ends of the canonical loop are the marked vertex. -/
theorem spatial_canonicalLoop (i : Fin 2) :
    StableStrTuple.spatial (fun _ : Fin 1 => i) (canonicalLoop hp h φ) = p :=
  (isVertexAt_isotopyFamily hp h (fun _ => φ) (φ.smooth.comp contMDiff_snd)
    (φ.homotopy.continuous.comp continuous_snd) (if i = 0 then 0 else 1) 0
    (by fin_cases i <;> simp)).corner_eq hp h hF (by fin_cases i <;> simp)

include hp h in
/-- The canonical loop of a framed diffeomorphism is a mapping loop of its class. -/
theorem isMappingLoop_canonicalLoop :
    PBordFrGamma.IsMappingLoop (canonicalLoop hp h φ) M hF j (QuotientGroup.mk φ) := by
  refine ⟨hp.1, ?_, φ, r + (r + n), isotopy j φ, rfl, contMDiff_isotopy φ h.1,
    injective_isotopy φ h.2.1, injective_mfderiv_isotopy φ h.1 h.2.2.1, fun x => ?_, fun x => ?_,
    ?_, fun s x i => ?_, fun s ht x v => ?_⟩
  · rw [delta_eq_spatial, delta_eq_spatial]
    exact (spatial_canonicalLoop hp h _).trans (spatial_canonicalLoop hp h _).symm
  · have e := extendZeroProd_isotopy_zero (j := j) φ x
    exact ⟨congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.1) e,
      congrArg (fun u : (ℕ → ℝ) × (Fin n → ℝ) => u.2) e⟩
  · simp [isotopy, Real.smoothTransition.zero, Real.smoothTransition.one,
      (mix_zero_one r n _ _).1, (mix_zero_one r n _ _).2]
  · exact (canonicalFamily hp h φ).support_simplex hF timeLine
  · exact (canonicalFamily hp h φ).between (timeLine s.1) x i
  · have e := (canonicalFamily hp h φ).mem_simplex hF timeLine (s, x) v
    have hm : (canonicalFamily hp h φ).matrix (timeLine s.1, x) =
        φ.homotopy (⟨1 - s.1 1, ht⟩, x) :=
      congrArg (fun u => φ.homotopy (u, x)) (projIcc_of_mem zero_le_one ht)
    rw [PlanarFamily.vector, hm] at e
    exact e

include hp h hp' h' in
/-- Two marked vertices that are one closed framed manifold are joined by an edge and one back,
with triangles on both round trips and, for every framed diffeomorphism, a square on the edge
between its canonical loops. -/
theorem exists_markingChange :
    ∃ γ γ' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋1⦌,
      (StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) γ = p ∧
        StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) γ = p') ∧
      (StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) γ' = p' ∧
        StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) γ' = p) ∧
      (∃ τ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋2⦌,
        StableStrTuple.spatial (Fin.succAbove (2 : Fin 3)) τ = γ ∧
        StableStrTuple.spatial (Fin.succAbove (0 : Fin 3)) τ = γ' ∧
        StableStrTuple.spatial (Fin.succAbove (1 : Fin 3)) τ =
          StableStrTuple.spatial (fun _ : Fin 2 => (0 : Fin 1)) p) ∧
      (∃ τ : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋2⦌,
        StableStrTuple.spatial (Fin.succAbove (2 : Fin 3)) τ = γ' ∧
        StableStrTuple.spatial (Fin.succAbove (0 : Fin 3)) τ = γ ∧
        StableStrTuple.spatial (Fin.succAbove (1 : Fin 3)) τ =
          StableStrTuple.spatial (fun _ : Fin 2 => (0 : Fin 1)) p') ∧
      ∀ φ : Manifold.FramedDiffeo hF, ∃ τ τ' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋2⦌,
        StableStrTuple.spatial (Fin.succAbove (2 : Fin 3)) τ = canonicalLoop hp h φ ∧
        StableStrTuple.spatial (Fin.succAbove (0 : Fin 3)) τ = γ ∧
        StableStrTuple.spatial (Fin.succAbove (2 : Fin 3)) τ' = γ ∧
        StableStrTuple.spatial (Fin.succAbove (0 : Fin 3)) τ' = canonicalLoop hp' h' φ ∧
        StableStrTuple.spatial (Fin.succAbove (1 : Fin 3)) τ =
          StableStrTuple.spatial (Fin.succAbove (1 : Fin 3)) τ' := by
  let D : ∀ (_ : Manifold.FramedDiffeo hF) (t a : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ t → ContDiff ℝ ∞ a → _ :=
    changeFamily hp h hp' h'
  have hc : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ) := contDiff_const
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 - q.1 := contDiff_snd.sub contDiff_fst
  have hd' : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - (q.2 - q.1) := contDiff_const.sub hd
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - q.2 := contDiff_const.sub contDiff_snd
  let E := D 1 _ _ hc contDiff_snd
  let E' := D 1 _ _ hc hr
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := lowerHalf_comp
  have hsum : ∀ s : ExtSimplex 1, s.1 0 + s.1 1 = 1 := fun s => by
    simpa [Fin.sum_univ_two] using s.2
  refine ⟨E.simplex hF leftLine, E'.simplex hF leftLine, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨(D 1 _ _ hc hd).simplex hF upperHalf, ?_, ?_, ?_⟩,
    ⟨(D 1 _ _ hc hd').simplex hF upperHalf, ?_, ?_, ?_⟩,
    fun φ => ⟨(D φ _ _ contDiff_fst contDiff_snd).simplex hF lowerHalf,
      (D φ _ _ contDiff_fst contDiff_snd).simplex hF upperHalf, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (isVertexAt_changeFamily_zero hp h hp' h' (q := (0, 0))
      Real.smoothTransition.zero rfl).corner_eq hp h hF (by simp)
  · exact (isVertexAt_changeFamily_one hp h hp' h' (q := (0, 1))
      Real.smoothTransition.one rfl).corner_eq hp' h' hF (by simp)
  · exact (isVertexAt_changeFamily_one hp h hp' h' (q := (0, 0))
      (by simp [Real.smoothTransition.one]) rfl).corner_eq hp' h' hF (by simp)
  · exact (isVertexAt_changeFamily_zero hp h hp' h' (q := (0, 1))
      (by simp [Real.smoothTransition.zero]) rfl).corner_eq hp h hF (by simp)
  · rw [PlanarFamily.spatial_simplex, e₄]
    exact simplex_changeFamily_eq hp h hp' h' 0 (Or.inl rfl) (fun _ => rfl) (fun _ => rfl)
      fun s => by simp [leftLine]
  · rw [PlanarFamily.spatial_simplex, e₅]
    refine simplex_changeFamily_eq hp h hp' h' 0 (Or.inl rfl) (fun _ => rfl) (fun _ => rfl)
      fun s => congrArg Real.smoothTransition ?_
    change (s.1 0 + s.1 1) - s.1 1 = 1 - s.1 1
    rw [hsum]
  · rw [PlanarFamily.spatial_simplex, e₆]
    exact PlanarFamily.simplex_eq_degenerate hp h hF _ _ fun s =>
      isVertexAt_changeFamily_zero hp h hp' h' (by simp [diagLine, Real.smoothTransition.zero]) rfl
  · rw [PlanarFamily.spatial_simplex, e₄]
    exact simplex_changeFamily_eq hp h hp' h' 0 (Or.inl rfl) (fun _ => rfl) (fun _ => rfl)
      fun s => by simp [leftLine]
  · rw [PlanarFamily.spatial_simplex, e₅]
    refine simplex_changeFamily_eq hp h hp' h' 0 (Or.inl rfl) (fun _ => rfl) (fun _ => rfl)
      fun s => congrArg Real.smoothTransition ?_
    change 1 - ((s.1 0 + s.1 1) - s.1 1) = s.1 1
    rw [hsum]
    ring
  · rw [PlanarFamily.spatial_simplex, e₆]
    exact PlanarFamily.simplex_eq_degenerate hp' h' hF _ _ fun s =>
      isVertexAt_changeFamily_one hp h hp' h' (by simp [diagLine, Real.smoothTransition.one]) rfl
  · rw [PlanarFamily.spatial_simplex, e₁]
    exact simplex_changeFamily_zero hp h hp' h' (fun _ => rfl) fun _ => Real.smoothTransition.zero
  · rw [PlanarFamily.spatial_simplex, e₂]
    exact simplex_changeFamily_eq hp h hp' h' 1 (Or.inr rfl) hsum (fun _ => rfl) fun _ => rfl
  · rw [PlanarFamily.spatial_simplex, e₄]
    exact simplex_changeFamily_eq hp h hp' h' 0 (Or.inl rfl) (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl
  · rw [PlanarFamily.spatial_simplex, e₅]
    refine simplex_changeFamily_one hp h hp' h' (fun _ => rfl) fun s => ?_
    change Real.smoothTransition (s.1 0 + s.1 1) = 1
    rw [hsum, Real.smoothTransition.one]
  · rw [PlanarFamily.spatial_simplex, PlanarFamily.spatial_simplex, e₃, e₆]

end BraidedDualizability.FFT

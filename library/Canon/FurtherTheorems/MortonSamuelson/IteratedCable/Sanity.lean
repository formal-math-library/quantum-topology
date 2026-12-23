/-
Tests for the iterated algebraic cables of the unknot and their coloured HOMFLYPT invariants.
-/
import Canon.Homfly.FramedSkeinMap.Sanity
import Canon.Homfly.IteratedCable.Sanity
import Canon.Lemmas.FurtherTheory.AlgebraicCable.Iterated
import Canon.Lemmas.LowDimensionalTopology.OoguriVafa.UnknotCauchy
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegree
import Canon.Lemmas.FurtherTheorems.MortonSamuelson.HallValue
import Canon.Lemmas.FurtherNotions.SolidTorus.Action
import Canon.FurtherTheorems.MortonSamuelson.IteratedCable

/-!
# Tests for `FurtherTheorems.MortonSamuelson.IteratedCable`

* A framed knot has an `(m, n)` cable exactly for coprime `m`, `n`.  The cable winds `m` times along
  the knot and `n` times round it.
* An iterated cable is an embedding of the thickened annulus in space which keeps the orientation.
* The invariants `J^H` are the values which the cabling formula gives.  They exist and are unique.
* The sign of the meridian is the one for which the curve `(0, 1)` has the eigenvalue of the source
  on the core.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open scoped Manifold ContDiff
open Skein Homfly Homfly.FramedAnnulus

/-- A framed knot has an algebraic `(m, n)` cable exactly when `m` and `n` are coprime. -/
theorem exists_isAlgebraicCable_iff {M : Type*} (x : ℤ × ℤ) (j : (Circle × ℝ) × ℝ → M) :
    (∃ j', IsAlgebraicCable x j j') ↔ Int.gcd x.1 x.2 = 1 := by
  constructor
  · rintro ⟨_, γ, rfl, -⟩
    rw [← Int.isCoprime_iff_gcd_eq_one]
    refine ⟨γ 1 1, -γ 0 1, ?_⟩
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    linear_combination h
  · intro h
    obtain ⟨γ, h₀, h₁⟩ := (Int.isCoprime_iff_gcd_eq_one.2 h).exists_SL2_col 0
    exact ⟨_, γ, Prod.ext h₀ h₁, rfl⟩

/-- The algebraic `(m, n)` cable winds `m` times along the knot and `n` times round it. -/
theorem IsAlgebraicCable.core {M : Type*} {x : ℤ × ℤ} {j j' : (Circle × ℝ) × ℝ → M}
    (h : IsAlgebraicCable x j j') (θ : ℝ) :
    j' ((Circle.exp θ, 0), 0) =
      j ((Circle.exp (x.1 * θ), Real.exp 2 * Real.cos (x.2 * θ)),
        -(Real.exp 2 * Real.sin (x.2 * θ))) := by
  obtain ⟨γ, rfl, rfl⟩ := h
  exact congrArg j (cableInclusion_core γ θ)

/-- The inclusion of the neighbourhood of a cable in angles. -/
theorem cableInclusion_exp (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (θ r h : ℝ) :
    cableInclusion γ ((Circle.exp θ, r), h) =
      ((Circle.exp (γ 0 0 * θ + γ 0 1 * Real.arctan r), Real.exp (1 + Real.exp h) *
          Real.cos (γ 1 0 * θ + γ 1 1 * Real.arctan r)),
        -(Real.exp (1 + Real.exp h) * Real.sin (γ 1 0 * θ + γ 1 1 * Real.arctan r))) := by
  simp [cableInclusion, Collar.outer, Collar.lift, TorusPlacement.slopeEmbedding,
    TorusPlacement.thickMatrix, TorusPlacement.axisAnnulus, ← Circle.exp_intCast_mul,
    ← Circle.exp_add, Lens.shell_exp]

/-- The neighbourhoods of the iterated cables are the composed inclusions, the last pair first. -/
theorem isIteratedCable_iff {xs : List (ℤ × ℤ)} {j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsIteratedCable xs j ↔ ∃ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ),
      γs.map (fun γ => (γ 0 0, γ 1 0)) = xs ∧
        j = fun p => unknotTube (γs.foldr (fun γ x => cableInclusion γ x) p) := by
  constructor
  · intro h
    induction h with
    | unknot => exact ⟨[], rfl, rfl⟩
    | cable h hx ih =>
      obtain ⟨γs, rfl, rfl⟩ := ih
      obtain ⟨γ, rfl, rfl⟩ := hx
      exact ⟨γs ++ [γ], by simp, by funext p; simp⟩
  · rintro ⟨γs, rfl, rfl⟩
    induction γs using List.reverseRecOn with
    | nil => exact .unknot
    | append_singleton γs γ ih =>
      rw [List.map_append]
      exact ih.cable ⟨γ, rfl, by funext p; simp⟩

/-- The core of the iterated cable of two pairs runs `m₁ m₂` times along the unknot and `n₁ m₂`
times round it. -/
theorem IsIteratedCable.hasDegree {x y : ℤ × ℤ} {j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsIteratedCable [x, y] j) : ∃ (p q : ℝ → Circle) (ρ : ℝ → ℝ),
      HasDegree p (x.1 * y.1) ∧ HasDegree q (x.2 * y.1) ∧ ∀ t, 0 < ρ t ∧
        j ((Circle.exp (2 * Real.pi * t), 0), 0) =
          unknotTube ((p t, ρ t * (q t : ℂ).re), -(ρ t * (q t : ℂ).im)) := by
  obtain ⟨γs, hγ, rfl⟩ := isIteratedCable_iff.1 h
  match γs with
  | [γ, δ] =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hγ
    obtain ⟨rfl, rfl⟩ := hγ
    set r : ℝ → ℝ := fun t => Real.arctan (Real.exp 2 * Real.cos (δ 1 0 * (2 * Real.pi * t)))
    have hr : Continuous r := by fun_prop
    have hr1 : ∀ t, r (t + 1) = r t := fun t => by
      simp only [r]
      rw [show (δ 1 0 : ℝ) * (2 * Real.pi * (t + 1)) =
        δ 1 0 * (2 * Real.pi * t) + δ 1 0 * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
    refine ⟨fun t => Circle.exp (γ 0 0 * (δ 0 0 * (2 * Real.pi * t)) + γ 0 1 * r t),
      fun t => Circle.exp (γ 1 0 * (δ 0 0 * (2 * Real.pi * t)) + γ 1 1 * r t),
      fun t => Real.exp (1 + Real.exp (-(Real.exp 2 * Real.sin (δ 1 0 * (2 * Real.pi * t))))),
      ⟨_, by fun_prop, fun _ => rfl, fun t => by rw [hr1]; push_cast; ring⟩,
      ⟨_, by fun_prop, fun _ => rfl, fun t => by rw [hr1]; push_cast; ring⟩,
      fun t => ⟨Real.exp_pos _, ?_⟩⟩
    refine congrArg unknotTube ((congrArg (cableInclusion γ) (cableInclusion_core δ _)).trans
      ((cableInclusion_exp γ _ _ _).trans ?_))
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, r]

/-- An iterated cable is an embedding of the thickened annulus, keeping the orientation. -/
theorem IsIteratedCable.embedding {xs : List (ℤ × ℤ)}
    {j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsIteratedCable xs j) :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j ∧ Function.Injective j ∧
      (thickenedOrientation annulusOrientation).Preserves
        (Manifold.Orientation.euclidean 3) j := by
  induction h with
  | unknot => exact ⟨contMDiff_unknotTube, injective_unknotTube, preserves_unknotTube⟩
  | cable _ hx ih =>
    obtain ⟨γ, -, rfl⟩ := hx
    exact ⟨ih.1.comp (contMDiff_cableInclusion γ), ih.2.1.comp (injective_cableInclusion γ),
      fun p => (ih.2.2 (cableInclusion γ p)).comp (preserves_cableInclusion γ p)
        (ih.1.mdifferentiableAt (by simp))
        ((contMDiff_cableInclusion γ).mdifferentiableAt (by simp))⟩

/-- The sequences of coprime pairs have iterated cables. -/
theorem exists_isIteratedCable {xs : List (ℤ × ℤ)} (h : ∀ x ∈ xs, Int.gcd x.1 x.2 = 1) :
    ∃ j, IsIteratedCable xs j := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨_, .unknot⟩
  | append_singleton xs x ih =>
    obtain ⟨j, hj⟩ := ih fun y hy => h y (List.mem_append_left _ hy)
    obtain ⟨j', hj'⟩ := (exists_isAlgebraicCable_iff x j).2 (h x (by simp))
    exact ⟨j', hj.cable hj'⟩

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The difference of a unit and its inverse vanishes exactly where its square is `1`. -/
theorem sub_inv_eq_zero_iff : (s : K) - ↑s⁻¹ = 0 ↔ (s : K) ^ 2 = 1 := by
  rw [sub_eq_zero, Units.val_inv_eq_inv_val, ← mul_eq_one_iff_eq_inv₀ s.ne_zero, pow_two]

/-- The inclusion of the neighbourhood of an algebraic cable induces the cabling map. -/
theorem map_comp_cableInclusion {j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)} (hj hinj ho)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hj' hinj' ho') (Q : AnnulusAlgebra v s) :
    FramedSkein.map (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
        (o := thickenedOrientation annulusOrientation) (o' := Manifold.Orientation.euclidean 3)
        (j := j ∘ cableInclusion γ) hj' hinj' ho' Q =
      FramedSkein.map _ _ _ (o' := Manifold.Orientation.euclidean 3) (j := j) hj hinj ho
        (cableMap v s γ Q) := by
  refine LinearMap.congr_fun (g := (FramedSkein.map _ _ _ hj hinj ho).comp (cableMap v s γ))
    (FramedSkein.hom_ext fun n b hb => ?_) Q
  rw [FramedSkein.map_mk, LinearMap.comp_apply, cableMap_mk, FramedSkein.map_mk]
  rfl

/-- The algebraic `(m, n)` cable is the cable `m L - n M` of `FurtherTheory.algebraicCableMap`,
whose meridian `M` has linking number `+1`: the two map the skein of the solid torus alike. -/
theorem IsAlgebraicCable.map_eq {x : ℤ × ℤ} {j j' : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsAlgebraicCable x j j') {δ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (h₀ : x.1 = δ 0 0)
    (h₁ : x.2 = -δ 1 0) (hj hinj ho hj' hinj' ho') (Q : AnnulusAlgebra v s) :
    FramedSkein.map (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
        (o := thickenedOrientation annulusOrientation) (o' := Manifold.Orientation.euclidean 3)
        (j := j') hj' hinj' ho' Q =
      FramedSkein.map _ _ _ (o' := Manifold.Orientation.euclidean 3) (j := j) hj hinj ho
        (FurtherTheory.algebraicCableMap v s δ Q) := by
  obtain ⟨γ, rfl, rfl⟩ := h
  rw [map_comp_cableInclusion hj hinj ho,
    FurtherTheory.algebraicCableMap_eq_boundaryAction v s h₀ h₁]
  rfl

/-- An iterated cable induces the composite of the cabling maps, followed by the inclusion of the
neighbourhood of the unknot. -/
theorem IsIteratedCable.map_eq {xs : List (ℤ × ℤ)}
    {j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsIteratedCable xs j)
    (γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (hγs : γs.map (fun γ => (γ 0 0, γ 1 0)) = xs) (hj hinj ho) (Q : AnnulusAlgebra v s) :
    FramedSkein.map (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
        (o := thickenedOrientation annulusOrientation) (o' := Manifold.Orientation.euclidean 3)
        (j := j) hj hinj ho Q =
      FramedSkein.map _ _ _ contMDiff_unknotTube injective_unknotTube preserves_unknotTube
        (γs.foldr (fun γ F => cableMap v s γ F) Q) := by
  induction h generalizing γs Q with
  | unknot => rw [List.map_eq_nil_iff.1 hγs]; rfl
  | @cable xs x j j' hi hx ih =>
    obtain ⟨γs, γl, rfl, hγs', hγl⟩ := List.map_eq_append_iff.1 hγs
    obtain ⟨γ, rfl, hγ⟩ := List.map_eq_singleton_iff.1 hγl
    obtain ⟨γ', h', rfl⟩ := hx
    rw [← hγ, Prod.mk.injEq] at h'
    rw [List.foldr_append, ← ih γs hγs' hi.embedding.1 hi.embedding.2.1 hi.embedding.2.2,
      List.foldr_cons, List.foldr_nil, cableMap_eq_of_firstColumn v s h'.1 h'.2,
      map_comp_cableInclusion hi.embedding.1 hi.embedding.2.1 hi.embedding.2.2]

/-- The cabling formula: the invariant of the iterated cable is the evaluation at the unknot of the
composed cabling maps. -/
theorem isHomflyptInvariant_iff (γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (μ : YoungDiagram) (J : K) :
    IsHomflyptInvariant v s (γs.map fun γ => (γ 0 0, γ 1 0)) μ J ↔
      ∃ ev Q, IsUnknotEvaluation v s ev ∧ IsIdempotentClosure v s μ Q ∧
        ev (γs.foldr (fun γ F => cableMap v s γ F) Q) = J := by
  constructor
  · rintro ⟨hs, j, hj, hinj, ho, Q, hxs, hQ, h⟩
    obtain ⟨ev, hev, -⟩ := existsUnique_isUnknotEvaluation (v := v)
      (sub_inv_eq_zero_iff.not.1 hs)
    refine ⟨ev, Q, hev, hQ, ?_⟩
    obtain ⟨-, e, he, rfl⟩ := hev
    rw [hxs.map_eq γs rfl] at h
    rw [LinearMap.comp_apply, h, map_smul, he, smul_eq_mul, mul_one]
  · rintro ⟨_, Q, ⟨hs, e, he, rfl⟩, hQ, rfl⟩
    obtain ⟨j, hj⟩ := exists_isIteratedCable (xs := γs.map fun γ => (γ 0 0, γ 1 0)) fun x hx => by
      obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hx
      exact (exists_isAlgebraicCable_iff (M := Unit) _ fun _ => ()).1 ⟨_, γ, rfl, rfl⟩
    refine ⟨sub_inv_eq_zero_iff.not.2 hs, j, hj.embedding.1, hj.embedding.2.1, hj.embedding.2.2, Q,
      hj, hQ, ?_⟩
    rw [hj.map_eq γs rfl]
    obtain ⟨c, hc⟩ := SkeinStructure.UnknotEvaluation.exists_eq_smul_mk_empty (v⁻¹).isUnit
      (FramedSkein.map (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
        contMDiff_unknotTube injective_unknotTube preserves_unknotTube
        (γs.foldr (fun γ F => cableMap v s γ F) Q))
    rw [LinearMap.comp_apply, hc, map_smul, he, smul_eq_mul, mul_one]

/-- Where `s ^ 2 = 1`, outside the source's ring, there is no invariant. -/
theorem not_isHomflyptInvariant_of_sq_eq_one (hs : (s : K) ^ 2 = 1) (xs : List (ℤ × ℤ))
    (μ : YoungDiagram) (J : K) : ¬ IsHomflyptInvariant v s xs μ J :=
  fun h => h.1 (sub_inv_eq_zero_iff.2 hs)

/-- The pairs of a sequence with an iterated cable are coprime. -/
theorem IsIteratedCable.gcd_eq_one {xs : List (ℤ × ℤ)}
    {j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsIteratedCable xs j) :
    ∀ x ∈ xs, Int.gcd x.1 x.2 = 1 := by
  induction h with
  | unknot => simp
  | cable _ hx ih =>
    intro y hy
    rcases List.mem_append.1 hy with h | h
    · exact ih y h
    · rw [List.mem_singleton.1 h]
      exact (exists_isAlgebraicCable_iff _ _).1 ⟨_, hx⟩

/-- A sequence of coprime pairs consists of the first columns of matrices. -/
theorem exists_map_firstColumn {xs : List (ℤ × ℤ)} (h : ∀ x ∈ xs, Int.gcd x.1 x.2 = 1) :
    ∃ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ),
      γs.map (fun γ => (γ 0 0, γ 1 0)) = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨γs, hγs⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨γ, h₀, h₁⟩ := (Int.isCoprime_iff_gcd_eq_one.2 (h x (by simp))).exists_SL2_col 0
    exact ⟨γ :: γs, by rw [List.map_cons, hγs, h₀, h₁]⟩

/-- The invariant is determined by the sequence and the colour. -/
theorem IsHomflyptInvariant.unique {xs : List (ℤ × ℤ)} {μ : YoungDiagram} {J J' : K}
    (h : IsHomflyptInvariant v s xs μ J) (h' : IsHomflyptInvariant v s xs μ J') : J = J' := by
  obtain ⟨γs, rfl⟩ : ∃ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ),
      γs.map (fun γ => (γ 0 0, γ 1 0)) = xs := by
    obtain ⟨-, j, -, -, -, -, hj, -⟩ := h
    exact exists_map_firstColumn hj.gcd_eq_one
  obtain ⟨ev, Q, hev, hQ, rfl⟩ := (isHomflyptInvariant_iff γs μ J).1 h
  obtain ⟨ev', Q', hev', hQ', rfl⟩ := (isHomflyptInvariant_iff γs μ J').1 h'
  have e : ev = ev' := hev.eq hev'
  have eQ : Q = Q' := IsIdempotentClosure.unique v s hQ hQ'
  rw [e, eQ]

section Values

variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin 2) ℚ) F]
  [IsFractionRing (MvPolynomial (Fin 2) ℚ) F] (s v : Fˣ)
  (hs : (s : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 0))
  (hv : (v : F) = algebraMap (MvPolynomial (Fin 2) ℚ) F (MvPolynomial.X 1))

include hs in
/-- The square of a free parameter is not `1`. -/
theorem sq_ne_one_of_eq_X : (s : F) ^ 2 ≠ 1 := fun h =>
  SkeinStructure.zpow_parameter_ne_one hs (n := 2) two_ne_zero
    (Units.ext (by rw [zpow_ofNat, Units.val_pow_eq_pow_val, h, Units.val_one]))

include hs hv in
/-- Over the field `ℚ(s, v)` every sequence of coprime pairs and every colour have exactly one
invariant. -/
theorem existsUnique_isHomflyptInvariant {xs : List (ℤ × ℤ)} (hxs : ∀ x ∈ xs, Int.gcd x.1 x.2 = 1)
    (μ : YoungDiagram) : ∃! J, IsHomflyptInvariant v s xs μ J := by
  obtain ⟨γs, rfl⟩ := exists_map_firstColumn hxs
  obtain ⟨ι, -, -, hschur⟩ := SkeinStructure.exists_schurEmbedding_parameters s v hs hv
  obtain ⟨ev, hev, -⟩ := existsUnique_isUnknotEvaluation (v := v)
    (sq_ne_one_of_eq_X s hs)
  have h := (isHomflyptInvariant_iff γs μ _).2 ⟨ev, _, hev, hschur μ, rfl⟩
  exact ⟨_, h, fun J' h' => h'.unique h⟩

include hs hv in
/-- With one cell as colour the invariant is the value of the framed knot itself. -/
theorem isHomflyptInvariant_box {μ : YoungDiagram} (hμ : μ.cells.card = 1)
    {ev : AnnulusAlgebra v s →ₗ[F] F} (hev : IsUnknotEvaluation v s ev)
    (γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
    IsHomflyptInvariant v s (γs.map fun γ => (γ 0 0, γ 1 0)) μ
      (ev (γs.foldr (fun γ F => cableMap v s γ F) (closure _ _ _ (n := 1) []))) := by
  obtain ⟨ι, -, -, hschur⟩ := SkeinStructure.exists_schurEmbedding_parameters s v hs hv
  obtain ⟨τ, hτ, -⟩ := SkeinStructure.AnnulusClosure.exists_closureMap (v := v) (s := s)
  exact (isHomflyptInvariant_iff γs μ _).2 ⟨ev, _, hev, hschur μ, by
    rw [SkeinStructure.eq_core_of_isIdempotentClosure τ hτ hμ (hschur μ)]⟩

include hs hv in
/-- The direction of the meridian: the curve `(0, 1)` acts on the core by `δ - (s - s⁻¹) v`, as in
the source.  A meridian with linking number `+1` would give `δ + (s - s⁻¹) v⁻¹`. -/
theorem boundaryAction_meridian_core {A : TorusAlgebra v s}
    (hA : TorusAlgebra.IsSlopePowerSum v s (0, 1) A) :
    boundaryAction v s A (closure _ _ _ (n := 1) []) =
      (((↑v⁻¹ : F) - v) / ((s : F) - ↑s⁻¹) - ((s : F) - ↑s⁻¹) * v) •
        closure _ _ _ (n := 1) [] := by
  obtain ⟨ι, -, -, hschur⟩ := SkeinStructure.exists_schurEmbedding_parameters s v hs hv
  obtain ⟨τ, hτ, -⟩ := SkeinStructure.AnnulusClosure.exists_closureMap (v := v) (s := s)
  have hμ : (YoungDiagram.ofRowLens [1] (by decide)).cells = {(0, 0)} := by decide
  rw [← SkeinStructure.eq_core_of_isIdempotentClosure τ hτ (by rw [hμ]; rfl) (hschur _),
    FurtherNotions.SolidTorusAction.boundaryAction_meridian_idempotent hs hv hA (hschur _), hμ]
  simp [sub_eq_add_neg]

include hs hv in
/-- The 0-framed unknot has the value `δ`, its `(1, k)` cable, the unknot with framing `-k`, the
value `v ^ k δ`. -/
theorem isHomflyptInvariant_twist {μ : YoungDiagram} (hμ : μ.cells.card = 1) (k : ℤ) :
    IsHomflyptInvariant v s [] μ (((↑v⁻¹ : F) - v) / ((s : F) - ↑s⁻¹)) ∧
      IsHomflyptInvariant v s [(1, k)] μ
        (((v ^ k : Fˣ) : F) * (((↑v⁻¹ : F) - v) / ((s : F) - ↑s⁻¹))) := by
  obtain ⟨ev, hev, -⟩ := existsUnique_isUnknotEvaluation (v := v)
    (sq_ne_one_of_eq_X s hs)
  have h := isHomflyptInvariant_box s v hs hv hμ hev
  refine ⟨?_, ?_⟩
  · rw [← apply_core_of_isUnknotEvaluation hev]
    exact h []
  · have e := congrArg ev (cableMap_twist v s k)
    rw [powerSum_one, map_smul, apply_core_of_isUnknotEvaluation hev, smul_eq_mul] at e
    rw [← e]
    exact h [⟨!![1, 0; k, 1], by simp [Matrix.det_fin_two]⟩]

include hs hv in
/-- The invariant of the `(2, 3)` cable is that of the trefoil of negative crossings with framing
`-6`, the invariant of the `(2, -3)` cable that of the other trefoil. -/
theorem isHomflyptInvariant_trefoil {μ : YoungDiagram} (hμ : μ.cells.card = 1) :
    IsHomflyptInvariant v s [(2, 3)] μ (((↑v⁻¹ : F) - v) / ((s : F) - ↑s⁻¹) *
        ((v : F) ^ 4 * ((s : F) ^ 2 + (↑s⁻¹ : F) ^ 2) - (v : F) ^ 2)) ∧
      IsHomflyptInvariant v s [(2, -3)] μ (((↑v⁻¹ : F) - v) / ((s : F) - ↑s⁻¹) *
        ((↑v⁻¹ : F) ^ 4 * ((s : F) ^ 2 + (↑s⁻¹ : F) ^ 2) - (↑v⁻¹ : F) ^ 2)) := by
  obtain ⟨ev, hev, -⟩ := existsUnique_isUnknotEvaluation (v := v)
    (sq_ne_one_of_eq_X s hs)
  obtain ⟨h1, h2⟩ := apply_cableMap_trefoils s v hs hv hev
  rw [← h1, ← h2]
  exact ⟨isHomflyptInvariant_box s v hs hv hμ hev [⟨!![2, 1; 3, 2], by simp [Matrix.det_fin_two]⟩],
    isHomflyptInvariant_box s v hs hv hμ hev [⟨!![2, 1; -3, -1], by simp [Matrix.det_fin_two]⟩]⟩

include hs hv in
/-- The sign of the meridian.  The theorem of Morton and Samuelson compares `J^H` with the value of
`J^E` at `q = t = s⁻²`, `u = v²`.  For the pair `(2, 3)` and one cell they agree up to a monomial in
`v` and `s`.  With the other meridian the `(2, 3)` cable would be the present `(2, -3)` cable, whose
invariant is not this value up to a monomial. -/
theorem exists_value_isHomflyptInvariant [CharZero F] {μ : YoungDiagram} (hμ : μ.cells.card = 1)
    {q t u : FractionRing (MvPolynomial (Fin 3) ℚ)}
    (hq : q = algebraMap (MvPolynomial (Fin 3) ℚ) _ (MvPolynomial.X 0))
    (ht : t = algebraMap (MvPolynomial (Fin 3) ℚ) _ (MvPolynomial.X 1))
    (hu : u = algebraMap (MvPolynomial (Fin 3) ℚ) _ (MvPolynomial.X 2)) :
    ∃ J z, IsHallInvariant q t u [(2, 3)] μ J ∧
      MvPolynomial.IsRationalValue ![(s : F)⁻¹ ^ 2, (s : F)⁻¹ ^ 2, (v : F) ^ 2] J z ∧
      (∃ a b : ℤ, IsHomflyptInvariant v s [(2, 3)] μ ((v : F) ^ a * (s : F) ^ b * z)) ∧
      ∀ a b : ℤ, ¬ IsHomflyptInvariant v s [(2, -3)] μ ((v : F) ^ a * (s : F) ^ b * z) := by
  obtain ⟨_, _, h⟩ := exists_monomial_mul_value s v hs hv q t u hq ht hu [(2, 3)]
    (fun x hx => by rw [List.mem_singleton.1 hx]; exact ⟨two_pos, -1, 1, by norm_num⟩) 1
  obtain ⟨J, hJ, -⟩ := (h μ hμ).1
  obtain ⟨h₁, h₂⟩ := isHomflyptInvariant_trefoil s v hs hv hμ
  obtain ⟨z, hz, ⟨a, b, e⟩, hne⟩ := exists_value_trefoil s v hs hv q t u hq ht hu hμ hJ h₁
  exact ⟨J, z, hJ, hz, ⟨a, b, e ▸ h₁⟩, fun a b h => hne a b (h.unique h₂)⟩

include hs hv in
/-- The 0-framed unknot has as its value the product over the cells of
`(v⁻¹ s^c - v s^(-c)) / (s^h - s^(-h))`, with `c` the content and `h` the hook length. -/
theorem isHomflyptInvariant_unknot (μ : YoungDiagram) :
    IsHomflyptInvariant v s [] μ (∏ b ∈ μ.cells,
      ((v : F)⁻¹ * (s : F) ^ ((b.2 : ℤ) - b.1) - v * (s : F) ^ ((b.1 : ℤ) - b.2)) /
        ((s : F) ^ μ.hookLength b - (s : F)⁻¹ ^ μ.hookLength b)) := by
  have := SkeinStructure.charZero_of_algebra_mvPolynomial F
  obtain ⟨ev, hev, -⟩ := existsUnique_isUnknotEvaluation (v := v) (sq_ne_one_of_eq_X s hs)
  obtain ⟨ι, -, hι, h, -⟩ := LowDimensionalTopology.OoguriVafa.exists_unknotSeries s v hs hv hev
  refine (isHomflyptInvariant_iff [] μ _).2 ⟨ev, _, hev, hι μ, (h μ).trans ?_⟩
  refine Finset.prod_congr rfl fun b _ => ?_
  have e : ((s : F) ^ ((b.2 : ℤ) - b.1))⁻¹ * v = v * (s : F) ^ ((b.1 : ℤ) - b.2) := by
    rw [← zpow_neg, neg_sub, mul_comm]
  simp [TorusKnot.bracket, e]

end Values

end FurtherTheorems.MortonSamuelson

end

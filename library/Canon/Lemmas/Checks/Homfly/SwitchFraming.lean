/-
The framed HOMFLYPT skein of the annulus by the switch and framing relations alone.
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Lemmas.FurtherTheory.Homfly.SplitCircle
import Canon.Lemmas.Homfly.FramedSkein.AnnulusInSpace
import Canon.Lemmas.Homfly.FramedSkein.Kink
import Canon.Lemmas.Homfly.FramedSkein.Union
import Canon.Lemmas.Homfly.SpaceValue.Functional
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.PictureNonempty

/-!
# The switch and framing relations alone

The framed HOMFLYPT skein is often printed with two local relations, the switch and the framing
relation, on all links, the empty one included.  No such relation involves the empty link.  So the
small unknot is no multiple of the empty link, and the skein algebra of the annulus by these two
relations has zero divisors; it is no algebra of polynomials.  The third relation of
`Homfly.FramedSkein`, the value of the unknot, cannot be left out.

## Main results

* `Checks.SwitchFraming.not_exists_linearEquiv_isDomain`
-/

open Set
open scoped Manifold ContDiff
open Skein Homfly

noncomputable section

namespace Checks.SwitchFraming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {R : Type*} [CommRing R]

/-- The switch relators `L₊ - L₋ - z L₀` and the framing relators `L' - a L`. -/
def relators [IsManifold I ∞ M] (o : Manifold.Orientation I M) (a z : R) :
    Set (OrientedLinkClass I M →₀ R) :=
  {x | ∃ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
      (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz),
      IsFramedSkeinTriple o bp bm bz ∧
      x = Finsupp.single (OrientedLinkClass.mk bp hp) 1 -
        Finsupp.single (OrientedLinkClass.mk bm hm) 1 -
        z • Finsupp.single (OrientedLinkClass.mk bz hz) 1} ∪
    {x | ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M) (hb : IsBandFamily I b)
      (hc : IsBandFamily I (Function.update b k c)), IsFramingTwistAt o b k c ∧
      x = Finsupp.single (OrientedLinkClass.mk (Function.update b k c) hc) 1 -
        a • Finsupp.single (OrientedLinkClass.mk b hb) 1}

/-- The skein by the switch and framing relations alone. -/
def TwoRelationSkein [IsManifold I ∞ M] (o : Manifold.Orientation I M) (a z : R) : Type _ :=
  (OrientedLinkClass I M →₀ R) ⧸ Submodule.span R (relators o a z)
deriving AddCommGroup, Module R

/-- The number of components of a link, on isotopy classes. -/
def numComponents : OrientedLinkClass I M → ℕ :=
  Quotient.lift (fun L => L.1) fun L L' h => by
    induction h with
    | rel L L' h =>
      obtain ⟨F, σ, -⟩ := h
      simpa using Fintype.card_congr σ
    | refl L => rfl
    | symm L L' _ h => exact h.symm
    | trans L L' L'' _ _ h h' => exact h.trans h'

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {a z : R}

namespace TwoRelationSkein

variable (o a z) in
/-- The class of a link. -/
def mk (c : OrientedLinkClass I M) : TwoRelationSkein o a z :=
  Submodule.Quotient.mk (Finsupp.single c 1)

theorem mk_triple {n m : ℕ} {bp bm : Fin n → ℝ × ℝ → M} {bz : Fin m → ℝ × ℝ → M}
    (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz)
    (h : IsFramedSkeinTriple o bp bm bz) :
    mk o a z (.mk bp hp) - mk o a z (.mk bm hm) = z • mk o a z (.mk bz hz) :=
  sub_eq_zero.1 <| (Submodule.Quotient.mk_eq_zero _).2 <| Submodule.subset_span <|
    Or.inl ⟨n, m, bp, bm, bz, hp, hm, hz, h, rfl⟩

theorem mk_twist {n : ℕ} {b : Fin n → ℝ × ℝ → M} {k : Fin n} {c : ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hc : IsBandFamily I (Function.update b k c))
    (h : IsFramingTwistAt o b k c) :
    mk o a z (.mk (Function.update b k c) hc) = a • mk o a z (.mk b hb) :=
  sub_eq_zero.1 <| (Submodule.Quotient.mk_eq_zero _).2 <| Submodule.subset_span <|
    Or.inr ⟨n, b, k, c, hb, hc, h, rfl⟩

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- A function of links that satisfies both relations is a linear map on the skein. -/
theorem exists_lift (f : OrientedLinkClass I M → P)
    (h₁ : ∀ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
      (hp : IsBandFamily I bp) (hm : IsBandFamily I bm) (hz : IsBandFamily I bz),
      IsFramedSkeinTriple o bp bm bz → f (.mk bp hp) - f (.mk bm hm) = z • f (.mk bz hz))
    (h₂ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M)
      (hb : IsBandFamily I b) (hc : IsBandFamily I (Function.update b k c)),
      IsFramingTwistAt o b k c → f (.mk (Function.update b k c) hc) = a • f (.mk b hb)) :
    ∃ F : TwoRelationSkein o a z →ₗ[R] P, ∀ c, F (mk o a z c) = f c := by
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination R f) (Submodule.span_le.2 ?_), fun c => ?_⟩
  · rintro x (⟨n, m, bp, bm, bz, hp, hm, hz, h, rfl⟩ | ⟨n, b, k, c, hb, hc, h, rfl⟩)
    · simp [h₁ n m bp bm bz hp hm hz h]
    · simp [h₂ n b k c hb hc h]
  · exact (Submodule.liftQ_apply ..).trans (by simp)

/-- The empty link is independent of all others: there is a linear form with the value `1` on it and
`0` on every other link. -/
theorem exists_form_empty : ∃ F : TwoRelationSkein o a z →ₗ[R] R,
    ∀ c, F (mk o a z c) = if numComponents c = 0 then 1 else 0 := by
  refine exists_lift _ (fun n m bp bm bz hp hm hz h => ?_) fun n b k c hb hc h => ?_
  · have hn : n ≠ 0 := by
      obtain ⟨φ, -, -, -, -, ⟨i, -⟩, -⟩ := h
      exact (Fin.pos i).ne'
    have hm' : m ≠ 0 := by
      rintro rfl
      obtain ⟨φ, -, -, -, -, -, -, -, -, h, -⟩ := h
      obtain ⟨x, hx⟩ := zeroSmoothing_inter_standardBall_nonempty
      obtain ⟨⟨i, -⟩, -⟩ := h.symm ▸ mem_image_of_mem φ hx
      exact i.elim0
    have e1 : numComponents (OrientedLinkClass.mk bp hp) = n := rfl
    have e2 : numComponents (OrientedLinkClass.mk bm hm) = n := rfl
    have e3 : numComponents (OrientedLinkClass.mk bz hz) = m := rfl
    simp [e1, e2, e3, hn, hm']
  · have e1 : numComponents (OrientedLinkClass.mk b hb) = n := rfl
    have e2 : numComponents (OrientedLinkClass.mk (Function.update b k c) hc) = n := rfl
    simp [e1, e2, (Fin.pos k).ne']

/-- The framed HOMFLYPT skein is a quotient of the skein by the two relations. -/
theorem exists_toFramedSkein (δ : R) : ∃ F : TwoRelationSkein o a z →ₗ[R] FramedSkein o a z δ,
    ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      F (mk o a z (.mk b hb)) = FramedSkein.mk o a z δ b hb := by
  let f (c : OrientedLinkClass I M) : FramedSkein o a z δ :=
    Submodule.Quotient.mk (Finsupp.single c 1)
  obtain ⟨F, hF⟩ := exists_lift (o := o) (a := a) (z := z) f
    (fun _ _ _ _ _ hp hm hz h => FramedSkein.mk_triple hp hm hz h)
    fun _ _ _ _ hb hc h => FramedSkein.mk_twist hb hc h
  exact ⟨F, fun n b hb => hF _⟩

/-- In a connected three-manifold a small circle beside a non-empty link has the value
`(a - a⁻¹) / z`. -/
theorem smul_mk_append [T2Space M] [BoundarylessManifold I M] [PreconnectedSpace M]
    (hE : Module.finrank ℝ E = 3) {a : Rˣ} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (i : Fin n) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall o φ) (hd : Disjoint (φ '' standardBall) (bandSet b))
    (hb' : IsBandFamily I (Fin.append b (circleBand φ))) :
    z • mk o (a : R) z (.mk _ hb') = ((a : R) - ↑a⁻¹) • mk o (a : R) z (.mk b hb) := by
  obtain ⟨b₁, φ₁, hb₁, hb₂, hcl, hφ₁, hd₁, h⟩ :=
    exists_smul_circle_beside_eq (o := o) hE (mk o (a : R) z)
      (fun _ _ _ _ _ hp hm hz h => mk_triple hp hm hz h) (fun _ _ _ _ hb hc h => mk_twist hb hc h)
      hb i
  rw [← h, FurtherTheory.SplitCircle.SameBeside.of_isotopic o hE (Quotient.exact hcl.symm) φ φ₁
    hb' hb₂ hφ hφ₁ hd hd₁]

end TwoRelationSkein

open TwoRelationSkein

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The skein of the annulus by the two relations, at the parameters of Morton and Samuelson. -/
abbrev AnnulusSkein (v s : Kˣ) : Type _ :=
  TwoRelationSkein (thickenedOrientation annulusOrientation) (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)

/-- **Two relations are not enough.** The skein of the annulus by the switch and framing relations
on all links, the empty one included, is no domain under stacking, so it is no algebra of
polynomials. -/
theorem not_exists_linearEquiv_isDomain (hs : (s : K) ^ 2 ≠ 1) (hv : (v : K) ^ 2 ≠ 1) :
    ¬ ∃ (A : Type*) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra K A)
      (e : AnnulusSkein v s ≃ₗ[K] A),
      ∀ (n n' : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ) (b' : Fin n' → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily _ b) (hb' : IsBandFamily _ b'),
        e (mk _ _ _ (.mk _ (hb.stack hb'))) =
          e (mk _ _ _ (.mk b hb)) * e (mk _ _ _ (.mk b' hb')) := by
  rintro ⟨A, _, _, _, e, he⟩
  have hE : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ) = 3 := by simp
  obtain ⟨φ, hφ, -⟩ := exists_isOrientedBall (thickenedOrientation annulusOrientation) hE
    (x := ((1, 0), 0)) BoundarylessManifold.isInteriorPoint Filter.univ_mem
  have hinv (t : Kˣ) (ht : (t : K) ^ 2 ≠ 1) : (t : K) - ↑t⁻¹ ≠ 0 := fun h => ht <| by
    rw [sq]
    nth_rw 1 [sub_eq_zero.1 h]
    exact t.inv_mul
  have hz := hinv s hs
  have ha : (↑v⁻¹ : K) - ↑v ≠ 0 := fun h => hinv v hv (by rw [← neg_sub, h, neg_zero])
  have hd₀ : Disjoint (φ '' standardBall)
      (bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → (Circle × ℝ) × ℝ)) :=
    disjoint_right.2 fun x ⟨i, _⟩ => i.elim0
  have h0 := IsBandFamily.of_fin_zero (I := ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
    (Fin.elim0 : Fin 0 → ℝ × ℝ → (Circle × ℝ) × ℝ)
  have h1 := FurtherTheory.SplitCircle.isBandFamily_append h0 hφ hd₀
  have hO : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (circleBand φ) := by
    have h : circleBand φ = fun _ q => φ (tiltedBand 0 q) := by
      funext i q
      simp [circleBand, tiltedBand, flatRing]
    exact h ▸ SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hcl : OrientedLinkClass.mk _ h1 = OrientedLinkClass.mk _ hO :=
    OrientedLinkClass.mk_eq_of_reindex _ _ (finCongr (Nat.zero_add 1)) fun i => by
      simp [Fin.elim0_append]
  -- the unknot is not zero
  have hy : e (mk _ _ _ (.mk _ hO)) ≠ 0 := by
    intro h
    obtain ⟨F, hF⟩ := exists_toFramedSkein (o := thickenedOrientation annulusOrientation)
      (a := (↑v⁻¹ : K)) (z := (s : K) - ↑s⁻¹) ((↑v⁻¹ - v) / ((s : K) - ↑s⁻¹))
    obtain ⟨T, hT, hTi, hTo⟩ := exists_annulusInSpace
    have h2 := congrArg F ((map_eq_zero_iff e e.injective).1 h)
    rw [← hcl, hF, map_zero, FramedSkein.mk_circle h0 h1 hφ hd₀] at h2
    have h3 := congrArg (spaceValue v (Ne.isUnit hz) (mul_div_cancel₀ _ hz) ∘
      FramedSkein.map _ _ _ hT hTi hTo) h2
    simp only [Function.comp_apply, map_smul, map_zero, FramedSkein.map_mk, spaceValue_empty] at h3
    exact div_ne_zero ha hz (by simpa using h3)
  -- a combination of the unknot and the empty link annihilates the unknot
  let x := ((s : K) - ↑s⁻¹) • e (mk _ _ _ (.mk _ hO)) - ((↑v⁻¹ : K) - v) • e (mk _ _ _ (.mk _ h0))
  have hx : x ≠ 0 := by
    obtain ⟨F, hF⟩ := exists_form_empty (o := thickenedOrientation annulusOrientation)
      (a := (↑v⁻¹ : K)) (z := (s : K) - ↑s⁻¹)
    intro h
    have h2 := congrArg (fun y => F (e.symm y)) h
    simp only [x, map_sub, map_smul, e.symm_apply_apply, hF, map_zero] at h2
    have e1 : numComponents (OrientedLinkClass.mk _ hO) = 1 := rfl
    have e2 : numComponents (OrientedLinkClass.mk _ h0) = 0 := rfl
    rw [e1, e2, if_neg one_ne_zero, if_pos rfl, smul_zero, zero_sub, smul_eq_mul, mul_one,
      neg_eq_zero] at h2
    exact ha h2
  have hxy : x * e (mk _ _ _ (.mk _ hO)) = 0 := by
    have hup := hO.prodMap_id Height.contDiff_up Height.deriv_up_pos
    have hdown : IsOrientedBall (thickenedOrientation annulusOrientation)
        (Prod.map id Height.down ∘ φ) :=
      hφ.comp (contMDiff_id.prodMap Height.contDiff_down.contMDiff)
        (Function.injective_id.prodMap (Height.injective_of_deriv_pos Height.deriv_down_pos))
        (thickenedOrientation_preserves_prodMap_id _ Height.differentiable_down
          Height.deriv_down_pos)
    have h2 := smul_mk_append (a := v⁻¹) (z := (s : K) - ↑s⁻¹) hE hup 0 hdown ?_ (hO.stack hO)
    · have e1 : OrientedLinkClass.mk _ hup = OrientedLinkClass.mk _ hO :=
        FramedSkeinAlgebra.mk_heightChange hO Height.contDiff_up Height.deriv_up_pos
      have e2 : OrientedLinkClass.mk _ (h0.stack hO) = OrientedLinkClass.mk _ hO :=
        (OrientedLinkClass.mk_eq_of_reindex _
          (hO.prodMap_id Height.contDiff_down Height.deriv_down_pos) (finCongr (Nat.zero_add 1))
          fun i => by
            induction i using Fin.addCases with
            | left i => exact i.elim0
            | right i =>
              rw [Fin.append_right]
              exact congrArg (fun k p => ((circleBand φ k p).1, Height.down (circleBand φ k p).2))
                (Subsingleton.elim _ _)).trans
          (FramedSkeinAlgebra.mk_heightChange hO Height.contDiff_down Height.deriv_down_pos)
      rw [e1, inv_inv] at h2
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, ← he, ← he, ← map_smul, ← map_smul, ← map_sub,
        e2]
      exact (map_eq_zero_iff e e.injective).2 (sub_eq_zero.2 h2)
    · rw [disjoint_left]
      rintro _ ⟨y, -, rfl⟩ ⟨i, u, t, -, h⟩
      exact Height.up_ne_down _ _ (congrArg Prod.snd h)
  exact (mul_ne_zero hx hy) hxy

/-- The skein of the annulus by the switch and framing relations is no algebra of polynomials, in
whatever variables. -/
theorem not_exists_linearEquiv_mvPolynomial (hs : (s : K) ^ 2 ≠ 1) (hv : (v : K) ^ 2 ≠ 1)
    (σ : Type*) :
    ¬ ∃ e : AnnulusSkein v s ≃ₗ[K] MvPolynomial σ K,
      ∀ (n n' : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ) (b' : Fin n' → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily _ b) (hb' : IsBandFamily _ b'),
        e (mk _ _ _ (.mk _ (hb.stack hb'))) =
          e (mk _ _ _ (.mk b hb)) * e (mk _ _ _ (.mk b' hb')) :=
  fun ⟨e, he⟩ => not_exists_linearEquiv_isDomain hs hv
    ⟨_, inferInstance, inferInstance, inferInstance, e, he⟩

end Checks.SwitchFraming

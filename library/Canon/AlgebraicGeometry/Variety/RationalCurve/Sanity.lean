import Canon.AlgebraicGeometry.Variety.RationalCurve
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u

open CategoryTheory Polynomial LaurentPolynomial
open scoped DualNumber

namespace AlgebraicGeometry

/-- The coefficient of `t^n` in the Laurent polynomial of `P` is that of `P`. -/
theorem toLaurent_coeff_natCast {R : Type*} [Semiring R] (P : R[X]) (n : ℕ) :
    (toLaurent P).coeff (n : ℤ) = P.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact (Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n).trans (toFinsupp_apply P n)

/-- A polynomial has no negative powers of `t`. -/
theorem toLaurent_coeff_neg {R : Type*} [Semiring R] (P : R[X]) (n : ℕ) :
    (toLaurent P).coeff (-((n : ℤ) + 1)) = 0 := by
  rw [← Finsupp.notMem_support_iff, LaurentPolynomial.support_coeff_toLaurent]
  simp only [Finset.mem_map, Nat.castEmbedding_apply, not_exists, not_and]
  intro a _ h
  omega

/-- If `P(t) = Q(t⁻¹)` then `P` is the constant `Q(0)`. -/
theorem eq_C_of_toLaurent_eq_invert {R : Type*} [CommSemiring R] {P Q : R[X]}
    (h : toLaurent P = invert (toLaurent Q)) : P = Polynomial.C (Q.coeff 0) := by
  ext n
  rcases n with _ | m
  · rw [coeff_C_zero, ← toLaurent_coeff_natCast, h, invert_apply]
    have h0 := toLaurent_coeff_natCast Q 0
    rw [Nat.cast_zero] at h0
    rw [Nat.cast_zero, neg_zero, h0]
  · rw [coeff_C_succ, ← toLaurent_coeff_natCast, h, invert_apply, Nat.cast_succ,
      toLaurent_coeff_neg]

variable {k : Type u} [Field k]

/-- The affine line `𝔸¹_k = Spec k[t]` has a smooth structure map. -/
theorem rationalCurve_smooth_affineLine :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr {}

/-- The origin of `𝔸¹_k` is a `k`-point. -/
theorem origin_comp_affineLine :
    Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k k[X])) = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  all_goals exact CommRingCat.hom_ext (RingHom.ext fun a => by simp)

/-- The `k[ε]`-point `t ↦ e` of `𝔸¹_k` is a `k`-morphism. -/
theorem affineLine_tangent_over (e : k[ε]) :
    Spec.map (CommRingCat.ofHom (eval₂RingHom (algebraMap k k[ε]) e)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
      Spec.map (CommRingCat.ofHom (algebraMap k k[ε])) := by
  rw [← Spec.map_comp]
  congr 1
  all_goals exact CommRingCat.hom_ext (RingHom.ext fun a => by simp)

/-- For `e ∈ εk`, the `k[ε]`-point `t ↦ e` of `𝔸¹_k` is a tangent vector at the origin. -/
theorem affineLine_tangent_fst (e : k[ε]) (he : TrivSqZeroExt.fst e = 0) :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (eval₂RingHom (algebraMap k k[ε]) e)) =
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) := by
  rw [← Spec.map_comp]
  congr 1
  all_goals exact CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => by simp)
    (by simpa using he))

/-- Evaluating `Spec k[ε][t] → Spec k[ε]` at `t = 0` is the identity of `Spec k[ε]`. -/
theorem eval_zero_comp_C {Y : Scheme.{u}} (v : Spec (.of k[ε]) ⟶ Y) :
    Spec.map (CommRingCat.ofHom (evalRingHom (0 : k[ε]))) ≫
      Spec.map (CommRingCat.ofHom (R := k[ε]) (S := k[ε][X]) Polynomial.C) ≫ v = v := by
  rw [← Category.assoc, ← Spec.map_comp]
  conv_rhs => rw [← Category.id_comp v]
  rw [← Spec.map_id]
  congr 2
  all_goals exact CommRingCat.hom_ext (RingHom.ext fun a => by simp)

variable {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- The constant curve `ℙ¹ → X` at a `k`-point `x`: both charts factor through `Spec k`. -/
noncomputable def ProjectiveLineMap.const (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _) :
    ProjectiveLineMap f k where
  chart₀ := Spec.map (CommRingCat.ofHom (algebraMap k k[X])) ≫ x
  chart₁ := Spec.map (CommRingCat.ofHom (algebraMap k k[X])) ≫ x
  chart₀_over := by rw [Category.assoc, hx, Category.comp_id]
  chart₁_over := by rw [Category.assoc, hx, Category.comp_id]
  glue := by
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    all_goals exact CommRingCat.hom_ext (RingHom.ext fun a => by simp)

/-- The deformation of the constant curve at `x` along a tangent vector `v` at `x`: both charts
factor through `v : Spec k[ε] → X`. -/
noncomputable def ProjectiveLineMap.constDeformation (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _)
    (v : Spec (.of k[ε]) ⟶ X) (hv : v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k k[ε])))
    (hvx : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ v = x) :
    (ProjectiveLineMap.const x hx).Deformation where
  chart₀ := Spec.map (CommRingCat.ofHom (R := k[ε]) (S := k[ε][X]) Polynomial.C) ≫ v
  chart₁ := Spec.map (CommRingCat.ofHom (R := k[ε]) (S := k[ε][X]) Polynomial.C) ≫ v
  chart₀_over := by
    rw [Category.assoc, hv, ← Spec.map_comp]
    congr 2
  chart₁_over := by
    rw [Category.assoc, hv, ← Spec.map_comp]
    congr 2
  glue := by
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    all_goals exact CommRingCat.hom_ext (RingHom.ext fun a => by simp)
  restrict₀ := by
    have h : Spec.map (CommRingCat.ofHom (mapRingHom (TrivSqZeroExt.fstHom k k k).toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (R := k[ε]) (S := k[ε][X]) Polynomial.C) ≫ v =
        (ProjectiveLineMap.const x hx).chart₀ := by
      show _ = Spec.map (CommRingCat.ofHom (algebraMap k k[X])) ≫ x
      rw [← hvx, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 2
      all_goals exact CommRingCat.hom_ext (RingHom.ext fun a => by simp)
    rw [h]
  restrict₁ := by
    have h : Spec.map (CommRingCat.ofHom (mapRingHom (TrivSqZeroExt.fstHom k k k).toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (R := k[ε]) (S := k[ε][X]) Polynomial.C) ≫ v =
        (ProjectiveLineMap.const x hx).chart₁ := by
      show _ = Spec.map (CommRingCat.ofHom (algebraMap k k[X])) ≫ x
      rw [← hvx, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 2
      all_goals exact CommRingCat.hom_ext (RingHom.ext fun a => by simp)
    rw [h]

/-- The value at `t = 0` of the constant curve at `x` is `x`. -/
theorem ProjectiveLineMap.eval_zero_const (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _) :
    Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) ≫ (ProjectiveLineMap.const x hx).chart₀ =
      x := by
  change Spec.map _ ≫ Spec.map _ ≫ x = x
  rw [← Category.assoc, ← Spec.map_comp]
  conv_rhs => rw [← Category.id_comp x]
  rw [← Spec.map_id]
  congr 2
  all_goals exact CommRingCat.hom_ext (RingHom.ext fun a => by simp)

/-- A morphism `ℙ¹_R → 𝔸¹_k` is `t ↦ P`, `s ↦ Q` for `k`-algebra maps with `P(t) = Q(t⁻¹)`. -/
theorem ProjectiveLineMap.exists_affineLine {R : Type u} [CommRing R] [Algebra k R]
    (φ : ProjectiveLineMap (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) R) :
    ∃ ψ₀ ψ₁ : k[X] →ₐ[k] R[X], φ.chart₀ = Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ∧
      φ.chart₁ = Spec.map (CommRingCat.ofHom ψ₁.toRingHom) ∧
      toLaurent (ψ₀ Polynomial.X) = invert (toLaurent (ψ₁ Polynomial.X)) := by
  have over : ∀ g : Spec (.of R[X]) ⟶ Spec (.of k[X]),
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
        Spec.map (CommRingCat.ofHom (algebraMap k R[X])) →
      ∃ ψ : k[X] →ₐ[k] R[X], g = Spec.map (CommRingCat.ofHom ψ.toRingHom) := by
    intro g hg
    rw [← Spec.map_preimage g, ← Spec.map_comp] at hg
    have hg' := Spec.map_injective hg
    refine ⟨{ toRingHom := (Spec.preimage g).hom, commutes' := fun a => ?_ }, ?_⟩
    · exact congrArg (fun h => h.hom a) hg'
    · exact (Spec.map_preimage g).symm
  obtain ⟨ψ₀, h₀⟩ := over φ.chart₀ φ.chart₀_over
  obtain ⟨ψ₁, h₁⟩ := over φ.chart₁ φ.chart₁_over
  refine ⟨ψ₀, ψ₁, h₀, h₁, ?_⟩
  have hg := φ.glue
  rw [h₀, h₁, ← Spec.map_comp, ← Spec.map_comp] at hg
  have := congrArg (fun h => h.hom Polynomial.X) (Spec.map_injective hg)
  simpa using this

/-- Every morphism `ℙ¹ → 𝔸¹_k` is constant: its values at `t = 0` and `t = 1` agree. -/
theorem ProjectiveLineMap.affineLine_eval_zero_eq_eval_one
    (φ : ProjectiveLineMap (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) k) :
    Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) ≫ φ.chart₀ =
      Spec.map (CommRingCat.ofHom (evalRingHom (1 : k))) ≫ φ.chart₀ := by
  obtain ⟨ψ₀, ψ₁, h₀, -, h⟩ := φ.exists_affineLine
  have hP := eq_C_of_toLaurent_eq_invert h
  rw [h₀, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  all_goals exact CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => by
    rw [← Polynomial.algebraMap_eq]
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    simp) (by simp [hP]))

/-- A first-order deformation of `φ` takes `t = 0` to a tangent vector at `φ(0)`: its value at
`t = 0` restricts to `φ(0)` at `ε = 0`. -/
theorem ProjectiveLineMap.Deformation.fst_comp_eval_zero {φ : ProjectiveLineMap f k}
    (F : φ.Deformation) :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : k[ε]))) ≫ F.chart₀ =
      Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) ≫ φ.chart₀ := by
  rw [← F.restrict₀, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  all_goals exact CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => by simp) (by simp))

/-- A constant curve on a smooth `k`-scheme is free (`φ^*T_X = 𝒪^d`, every `a_i = 0`). -/
theorem ProjectiveLineMap.isFree_const (hf : Smooth f) (x : Spec (.of k) ⟶ X)
    (hx : x ≫ f = 𝟙 _) : (ProjectiveLineMap.const x hx).IsFree := by
  refine ⟨hf, fun v hv hvx => ?_⟩
  rw [eval_zero_const] at hvx
  exact ⟨constDeformation x hx v hv hvx, eval_zero_comp_C v⟩

/-- The constant curve at the origin of `𝔸¹_k` is free (`φ^*T_X = 𝒪`, `a_1 = 0 ≥ 0`). -/
theorem ProjectiveLineMap.isFree_const_affineLine :
    (ProjectiveLineMap.const _ (origin_comp_affineLine (k := k))).IsFree := by
  refine ⟨rationalCurve_smooth_affineLine, fun v hv hvx => ?_⟩
  rw [eval_zero_const] at hvx
  exact ⟨constDeformation _ _ v hv hvx, eval_zero_comp_C v⟩

/-- On `X = Spec k` (dimension zero, `φ^*T_X = 0`) the constant curve is very free. -/
theorem ProjectiveLineMap.isVeryFree_const_point :
    (ProjectiveLineMap.const (f := 𝟙 (Spec (.of k))) (𝟙 _) (Category.id_comp _)).IsVeryFree := by
  refine ⟨inferInstance, fun v w hv hw hvx _ => ?_⟩
  rw [eval_zero_const] at hvx
  refine ⟨constDeformation _ _ v hv hvx, eval_zero_comp_C v, ?_⟩
  rw [Category.comp_id] at hv hw
  exact (eval_zero_comp_C v).trans (hv.trans hw.symm)

/-- The constant curve at the origin of `𝔸¹_k` is not very free (`φ^*T_X = 𝒪`, `a_1 = 0 < 1`):
the tangent vectors `t ↦ 0` at `φ(0)` and `t ↦ ε` at `φ(∞)` are not the values of one
deformation. -/
theorem ProjectiveLineMap.not_isVeryFree_const_affineLine :
    ¬ (ProjectiveLineMap.const _ (origin_comp_affineLine (k := k))).IsVeryFree := by
  rintro ⟨-, H⟩
  have hv : ∀ e : k[ε], TrivSqZeroExt.fst e = 0 →
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (eval₂RingHom (algebraMap k k[ε]) e)) =
        Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) ≫
          (ProjectiveLineMap.const _ (origin_comp_affineLine (k := k))).chart₀ := by
    intro e he
    rw [eval_zero_const]
    exact affineLine_tangent_fst e he
  obtain ⟨F, h0, h1⟩ := H _ _ (affineLine_tangent_over 0) (affineLine_tangent_over ε)
    (hv 0 rfl) (hv ε DualNumber.fst_eps)
  obtain ⟨ψ₀, ψ₁, e₀, e₁, h⟩ := F.toProjectiveLineMap.exists_affineLine
  have hP := eq_C_of_toLaurent_eq_invert h
  change Spec.map _ ≫ F.chart₀ = _ at h0
  change Spec.map _ ≫ F.chart₁ = _ at h1
  rw [e₀, ← Spec.map_comp] at h0
  rw [e₁, ← Spec.map_comp] at h1
  have h0' := congrArg (fun g => g.hom Polynomial.X) (Spec.map_injective h0)
  have h1' := congrArg (fun g => g.hom Polynomial.X) (Spec.map_injective h1)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_evalRingHom, coe_eval₂RingHom, eval₂_X] at h0' h1'
  rw [hP, eval_C] at h0'
  rw [← coeff_zero_eq_eval_zero] at h1'
  have := congrArg TrivSqZeroExt.snd (h0'.symm.trans h1')
  simp at this

/-- A very free curve is free. -/
theorem ProjectiveLineMap.IsVeryFree.isFree {φ : ProjectiveLineMap f k} (h : φ.IsVeryFree) :
    φ.IsFree := by
  refine ⟨h.1, fun v hv hvx => ?_⟩
  let y := Spec.map (CommRingCat.ofHom (evalRingHom (0 : k))) ≫ φ.chart₁
  have hy : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k k[ε])) ≫ y = y := by
    rw [← Category.assoc, ← Spec.map_comp]
    conv_rhs => rw [← Category.id_comp y]
    rw [← Spec.map_id]
    congr 2
  have hw : (Spec.map (CommRingCat.ofHom (algebraMap k k[ε])) ≫ y) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap k k[ε])) := by
    simp only [y, Category.assoc, φ.chart₁_over, ← Spec.map_comp]
    congr 1
    all_goals exact CommRingCat.hom_ext (RingHom.ext fun a => by simp)
  obtain ⟨F, hF, -⟩ := h.2 v _ hv hw hvx hy
  exact ⟨F, hF⟩

/-- The constant curve at the origin of `𝔸¹_ℚ`. -/
noncomputable def ProjectiveLineMap.constOriginRat :
    ProjectiveLineMap (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))) ℚ :=
  ProjectiveLineMap.const _ origin_comp_affineLine

/-- The deformation of the constant curve at the origin of `𝔸¹_ℚ` along `t ↦ ε`. -/
noncomputable def ProjectiveLineMap.constOriginRatDeformation :
    (ProjectiveLineMap.const _ (origin_comp_affineLine (k := ℚ))).Deformation :=
  ProjectiveLineMap.constDeformation _ _ _ (affineLine_tangent_over ε)
    (affineLine_tangent_fst ε DualNumber.fst_eps)

end AlgebraicGeometry

open CategoryTheory Polynomial LaurentPolynomial HomogeneousLocalization
open scoped DualNumber

namespace AlgebraicGeometry

namespace RationalCurvePrep

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A ring hom on `MvPolynomial σ k` scaled by `c` on every variable scales a homogeneous
polynomial of degree `m` by `c ^ m`. -/
theorem map_eq_pow_mul_of_isHomogeneous {σ k S : Type*} [CommSemiring k] [CommSemiring S]
    (b₀ b₁ : MvPolynomial σ k →+* S) (c : S)
    (hC : ∀ a, b₁ (MvPolynomial.C a) = b₀ (MvPolynomial.C a))
    (hX : ∀ i, b₁ (MvPolynomial.X i) = c * b₀ (MvPolynomial.X i)) {p : MvPolynomial σ k} {m : ℕ}
    (hp : p.IsHomogeneous m) : b₁ p = c ^ m * b₀ p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg := hp (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, hC, map_finsuppProd, map_finsuppProd]
  simp only [map_pow, hX, mul_pow]
  rw [Finsupp.prod_mul]
  have hc : (d.prod fun _ e => c ^ e) = c ^ m := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← hdeg]
    simp [Finsupp.weight_apply, Finsupp.sum]
  simp only [hc]
  ring

variable (k : Type u) [Field k]

/-- The grading of `k[X₀, X₁]` by total degree. -/
noncomputable abbrev grading : ℕ → Submodule k (MvPolynomial (Fin 2) k) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) k

/-- The projective line `ℙ¹_k = Proj k[X₀, X₁]`. -/
noncomputable abbrev P1 : Scheme.{u} := Proj (grading k)

/-- The structure map `ℙ¹_k → Spec k`. -/
noncomputable def P1Hom : P1 k ⟶ Spec (.of k) :=
  Proj.toSpecZero (grading k) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (grading k 0)))

variable {k}

/-- The coordinates `X₀, X₁` have degree one. -/
theorem X_mem (i : Fin 2) : MvPolynomial.X i ∈ grading k 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X _ _)

/-- `X₀ X₁` has degree two. -/
theorem X01_mem : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈ grading k 2 :=
  SetLike.mul_mem_graded (X_mem 0) (X_mem 1)

/-- The ring map `k[X₀, X₁]_{(g)} → S` induced by `e : k[X₀, X₁] → S` with `e g` a unit. -/
noncomputable def chartHom {S : Type u} [CommRing S] (g : MvPolynomial (Fin 2) k)
    (e : MvPolynomial (Fin 2) k →+* S) (he : IsUnit (e g)) : Away (grading k) g →+* S :=
  (Localization.awayLift e g he).comp (algebraMap (Away (grading k) g) (Localization.Away g))

/-- `chartHom` depends only on the ring map `e`. -/
theorem chartHom_eq {S : Type u} [CommRing S] {g : MvPolynomial (Fin 2) k}
    {e e' : MvPolynomial (Fin 2) k →+* S} (h : e = e') (he : IsUnit (e g)) (he' : IsUnit (e' g)) :
    chartHom g e he = chartHom g e' he' := by
  subst h; rfl

/-- Composing `Localization.awayLift` with a ring map. -/
theorem awayLift_comp {S S' : Type u} [CommRing S] [CommRing S'] (g : MvPolynomial (Fin 2) k)
    (e : MvPolynomial (Fin 2) k →+* S) (he : IsUnit (e g)) (ρ : S →+* S') :
    ρ.comp (Localization.awayLift e g he) = Localization.awayLift (ρ.comp e) g (he.map ρ) :=
  IsLocalization.ringHom_ext (Submonoid.powers g) (by
    rw [RingHom.comp_assoc]
    simp only [Localization.awayLift, IsLocalization.Away.lift, IsLocalization.lift_comp])

/-- Composing `chartHom` with a ring map. -/
theorem chartHom_comp {S S' : Type u} [CommRing S] [CommRing S'] (g : MvPolynomial (Fin 2) k)
    (e : MvPolynomial (Fin 2) k →+* S) (he : IsUnit (e g)) (ρ : S →+* S') :
    ρ.comp (chartHom g e he) = chartHom g (ρ.comp e) (he.map ρ) := by
  rw [chartHom, chartHom, ← RingHom.comp_assoc, awayLift_comp]

/-- `chartHom` on the degree-zero part is `e`. -/
theorem chartHom_fromZeroRingHom {S : Type u} [CommRing S] (g : MvPolynomial (Fin 2) k)
    (e : MvPolynomial (Fin 2) k →+* S) (he : IsUnit (e g)) (a : grading k 0) :
    chartHom g e he (fromZeroRingHom (grading k) _ a) = e a := by
  simp only [chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  have : (fromZeroRingHom (grading k) (Submonoid.powers g) a).val =
      algebraMap _ (Localization.Away g) (a : MvPolynomial (Fin 2) k) := by
    rw [← Localization.mk_one_eq_algebraMap]; rfl
  rw [this]
  simp only [Localization.awayLift, IsLocalization.Away.lift, IsLocalization.lift_eq]

/-- `chartHom` is compatible with `awayMap`. -/
theorem chartHom_awayMap {S : Type u} [CommRing S] {f g x : MvPolynomial (Fin 2) k}
    (hg : g ∈ grading k 1) (hx : x = f * g)
    (b : MvPolynomial (Fin 2) k →+* S) (hb : IsUnit (b x)) (hf : IsUnit (b f)) :
    (chartHom x b hb).comp (awayMap (grading k) hg hx) = chartHom f b hf := by
  ext a
  simp only [chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    val_awayMap]
  rw [← RingHom.comp_apply (Localization.awayLift b x hb)]
  congr 1
  refine IsLocalization.ringHom_ext (Submonoid.powers f) ?_
  rw [RingHom.comp_assoc]
  simp only [Localization.awayLift, IsLocalization.Away.lift, IsLocalization.lift_comp]

/-- `γ` on `k[X₀, X₁]_{(X₀X₁)}` does not change when `b` is rescaled by `c` on each variable. -/
theorem chartHom_X01_eq {S : Type u} [CommRing S] (b₀ b₁ : MvPolynomial (Fin 2) k →+* S) (c : S)
    (hC : ∀ a, b₁ (MvPolynomial.C a) = b₀ (MvPolynomial.C a))
    (hX : ∀ i, b₁ (MvPolynomial.X i) = c * b₀ (MvPolynomial.X i))
    (hb₀ : IsUnit (b₀ (MvPolynomial.X 0 * MvPolynomial.X 1)))
    (hb₁ : IsUnit (b₁ (MvPolynomial.X 0 * MvPolynomial.X 1))) :
    chartHom _ b₀ hb₀ = chartHom _ b₁ hb₁ := by
  ext a
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (grading k) X01_mem a
  obtain ⟨v₀, hv₀⟩ := isUnit_iff_exists_inv.mp hb₀
  obtain ⟨v₁, hv₁⟩ := isUnit_iff_exists_inv.mp hb₁
  simp only [chartHom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  rw [Localization.awayLift_mk b₀ _ p v₀ hv₀ n, Localization.awayLift_mk b₁ _ p v₁ hv₁ n]
  have hp' := (MvPolynomial.mem_homogeneousSubmodule _ _).1 hp
  have hx : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)
  rw [map_eq_pow_mul_of_isHomogeneous b₀ b₁ c hC hX hp']
  rw [map_eq_pow_mul_of_isHomogeneous b₀ b₁ c hC hX hx] at hv₁
  have hv : v₀ = c ^ 2 * v₁ := by
    linear_combination (-v₀) * hv₁ + (c ^ 2 * v₁) * hv₀
  rw [hv, smul_eq_mul, mul_comm n 2, pow_mul, mul_pow]
  ring

/-- A chart `Spec R[t] → ℙ¹_k` built from a `k`-algebra map lies over `k`. -/
theorem chart_over {R : Type u} [CommRing R] [Algebra k R] (g : MvPolynomial (Fin 2) k)
    (hg : g ∈ grading k 1) (e : MvPolynomial (Fin 2) k →+* R[X]) (he : IsUnit (e g))
    (hC : ∀ a, e (MvPolynomial.C a) = algebraMap k R[X] a) :
    (Spec.map (CommRingCat.ofHom (chartHom g e he)) ≫ Proj.awayι (grading k) g hg one_pos) ≫
      P1Hom k = Spec.map (CommRingCat.ofHom (algebraMap k R[X])) := by
  rw [P1Hom, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    chartHom_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap]
  rw [MvPolynomial.algebraMap_eq, hC]

/-- Precomposing a chart with a ring map of the coordinate ring. -/
theorem map_chart {R R' : Type u} [CommRing R] [CommRing R'] (g : MvPolynomial (Fin 2) k)
    (hg : g ∈ grading k 1) (e : MvPolynomial (Fin 2) k →+* R[X]) (he : IsUnit (e g))
    (e' : MvPolynomial (Fin 2) k →+* R'[X]) (he' : IsUnit (e' g)) (ρ : R[X] →+* R'[X])
    (h : ρ.comp e = e') :
    Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom (chartHom g e he)) ≫
      Proj.awayι (grading k) g hg one_pos =
      Spec.map (CommRingCat.ofHom (chartHom g e' he')) ≫ Proj.awayι (grading k) g hg one_pos := by
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, chartHom_comp,
    chartHom_eq h]

/-- `(t⁻¹ - δ t⁻²)(t + δ) = 1` when `δ² = 0`. -/
theorem translate_key {R : Type u} [CommRing R] (δ : R) (hδ : δ * δ = 0) :
    (T (-1) - LaurentPolynomial.C δ * T (-2)) * (T 1 + LaurentPolynomial.C δ) = 1 := by
  have h1 : (T (-1) * T 1 : R[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  have h2 : (T (-2) * T 1 : R[T;T⁻¹]) = T (-1) := by rw [← T_add]; norm_num
  have h3 : (LaurentPolynomial.C δ * LaurentPolynomial.C δ : R[T;T⁻¹]) = 0 := by
    rw [← map_mul, hδ, map_zero]
  linear_combination h1 - LaurentPolynomial.C δ * h2 - T (-2) * h3

variable (k) in
/-- Chart data of a morphism `ℙ¹_R → ℙ¹_k`: maps `e₀, e₁` of `k[X₀, X₁]` into the two
coordinate rings `R[t]`, `R[s]` inverting `X₀`, resp. `X₁`, whose Laurent images `b₀, b₁` differ
by the scalar `c` on each variable. -/
structure ChartData (R : Type u) [CommRing R] [Algebra k R] where
  /-- The chart `t ≠ ∞`, inverting `X₀`. -/
  e₀ : MvPolynomial (Fin 2) k →+* R[X]
  /-- The chart `s ≠ ∞`, inverting `X₁`. -/
  e₁ : MvPolynomial (Fin 2) k →+* R[X]
  /-- `e₀` on the overlap. -/
  b₀ : MvPolynomial (Fin 2) k →+* R[T;T⁻¹]
  /-- `e₁` on the overlap, `s = t⁻¹`. -/
  b₁ : MvPolynomial (Fin 2) k →+* R[T;T⁻¹]
  /-- The ratio `b₁ / b₀` on the variables. -/
  c : R[T;T⁻¹]
  he₀ : IsUnit (e₀ (MvPolynomial.X 0))
  he₁ : IsUnit (e₁ (MvPolynomial.X 1))
  hb₀ : IsUnit (b₀ (MvPolynomial.X 0 * MvPolynomial.X 1))
  hb₁ : IsUnit (b₁ (MvPolynomial.X 0 * MvPolynomial.X 1))
  hC₀ : ∀ a, e₀ (MvPolynomial.C a) = algebraMap k R[X] a
  hC₁ : ∀ a, e₁ (MvPolynomial.C a) = algebraMap k R[X] a
  hL₀ : toLaurent.comp e₀ = b₀
  hL₁ : ((invert (R := R)).toAlgHom.toRingHom.comp toLaurent).comp e₁ = b₁
  hbC : ∀ a, b₁ (MvPolynomial.C a) = b₀ (MvPolynomial.C a)
  hbX : ∀ i, b₁ (MvPolynomial.X i) = c * b₀ (MvPolynomial.X i)

namespace ChartData

variable {R : Type u} [CommRing R] [Algebra k R] (D : ChartData k R)

/-- The chart `Spec R[t] → ℙ¹_k`. -/
noncomputable def chart₀ : Spec (.of R[X]) ⟶ P1 k :=
  Spec.map (CommRingCat.ofHom (chartHom _ D.e₀ D.he₀)) ≫ Proj.awayι (grading k) _ (X_mem 0) one_pos

/-- The chart `Spec R[s] → ℙ¹_k`. -/
noncomputable def chart₁ : Spec (.of R[X]) ⟶ P1 k :=
  Spec.map (CommRingCat.ofHom (chartHom _ D.e₁ D.he₁)) ≫ Proj.awayι (grading k) _ (X_mem 1) one_pos

/-- The morphism `ℙ¹_R → ℙ¹_k` of the chart data. -/
noncomputable def toLineMap : ProjectiveLineMap (P1Hom k) R where
  chart₀ := D.chart₀
  chart₁ := D.chart₁
  chart₀_over := chart_over _ _ _ _ D.hC₀
  chart₁_over := chart_over _ _ _ _ D.hC₁
  glue := by
    have h₀ : Spec.map (CommRingCat.ofHom toLaurent) ≫
        Spec.map (CommRingCat.ofHom (chartHom _ D.e₀ D.he₀)) =
        Spec.map (CommRingCat.ofHom (chartHom _ D.b₀ D.hb₀)) ≫
          Spec.map (CommRingCat.ofHom (awayMap (grading k) (X_mem 1) rfl)) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        chartHom_comp, chartHom_awayMap]
      · exact congrArg _ (congrArg _ (chartHom_eq D.hL₀ _ _))
      · exact isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact D.hb₀)
    have h₁ : Spec.map (CommRingCat.ofHom ((invert (R := R)).toAlgHom.toRingHom.comp toLaurent)) ≫
        Spec.map (CommRingCat.ofHom (chartHom _ D.e₁ D.he₁)) =
        Spec.map (CommRingCat.ofHom (chartHom _ D.b₀ D.hb₀)) ≫
          Spec.map (CommRingCat.ofHom (awayMap (grading k) (X_mem 0) (mul_comm _ _))) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        chartHom_comp, chartHom_X01_eq D.b₀ D.b₁ D.c D.hbC D.hbX D.hb₀ D.hb₁, chartHom_awayMap]
      · exact congrArg _ (congrArg _ (chartHom_eq D.hL₁ _ _))
      · exact isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact D.hb₁)
    rw [chart₀, chart₁, ← Category.assoc, h₀, Category.assoc, Proj.SpecMap_awayMap_awayι,
      ← Category.assoc, h₁, Category.assoc, Proj.SpecMap_awayMap_awayι]

end ChartData

variable (k) in
/-- The chart data of `t ↦ t + δ` (so `s ↦ s - δ s²`), for `δ ∈ R` with `δ² = 0`: for `δ = 0` the
identity of `ℙ¹`, for `δ = ε` its first-order deformation along the vector field `∂/∂t`. -/
noncomputable def translate (R : Type u) [CommRing R] [Algebra k R] (δ : R) (hδ : δ * δ = 0) :
    ChartData k R where
  e₀ := MvPolynomial.eval₂Hom (algebraMap k R[X]) ![1, Polynomial.X + Polynomial.C δ]
  e₁ := MvPolynomial.eval₂Hom (algebraMap k R[X])
    ![Polynomial.X - Polynomial.C δ * Polynomial.X ^ 2, 1]
  b₀ := MvPolynomial.eval₂Hom (algebraMap k R[T;T⁻¹]) ![1, T 1 + LaurentPolynomial.C δ]
  b₁ := MvPolynomial.eval₂Hom (algebraMap k R[T;T⁻¹])
    ![T (-1) - LaurentPolynomial.C δ * T (-2), 1]
  c := T (-1) - LaurentPolynomial.C δ * T (-2)
  he₀ := by simp
  he₁ := by simp
  hb₀ := by
    simpa using IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans (translate_key δ hδ))
  hb₁ := by simpa using IsUnit.of_mul_eq_one _ (translate_key δ hδ)
  hC₀ a := by simp
  hC₁ a := by simp
  hL₀ := MvPolynomial.ringHom_ext (fun a => by simp) (fun i => by fin_cases i <;> simp)
  hL₁ := MvPolynomial.ringHom_ext (fun a => by simp) (fun i => by fin_cases i <;> simp)
  hbC a := by simp
  hbX i := by
    fin_cases i
    · simp
    · simpa using (translate_key δ hδ).symm

variable (k) in
/-- The identity rational curve `ℙ¹_k → ℙ¹_k = Proj k[X₀, X₁]`, on the charts `t = X₁/X₀` and
`s = X₀/X₁`: a line, non-constant. -/
noncomputable def idLine : ProjectiveLineMap (P1Hom k) k :=
  (translate k k 0 (mul_zero 0)).toLineMap

variable (k) in
/-- The first-order deformation `t ↦ t + ε` of the identity curve of `ℙ¹_k`: the global section
`∂/∂t` of `T_{ℙ¹} = 𝒪(2)`, nonzero at `t = 0` and vanishing to order two at `∞`. -/
noncomputable def idLineDeformation : (idLine k).Deformation where
  toProjectiveLineMap := (translate k k[ε] ε DualNumber.eps_mul_eps).toLineMap
  restrict₀ := map_chart _ _ _ _ _ _ _ (MvPolynomial.ringHom_ext
    (fun a => by simp [translate, Polynomial.algebraMap_apply])
    (fun i => by fin_cases i <;> simp [translate]))
  restrict₁ := map_chart _ _ _ _ _ _ _ (MvPolynomial.ringHom_ext
    (fun a => by simp [translate, Polynomial.algebraMap_apply])
    (fun i => by fin_cases i <;> simp [translate]))

end RationalCurvePrep

/-- The identity rational curve `ℙ¹_ℚ → ℙ¹_ℚ`, `ℙ¹_ℚ = Proj ℚ[X₀, X₁]` (Poonen §9.2.2: a rational
curve `f : ℙ¹ → X`, here `X = ℙ¹`, `f = id`), a non-constant curve.
Catalogue: nt-def-free-rational-curve. -/
noncomputable def idLineRat_prepWitness :
    ProjectiveLineMap (RationalCurvePrep.P1Hom ℚ) ℚ :=
  RationalCurvePrep.idLine ℚ

/-- The first-order deformation `t ↦ t + ε`, `s ↦ s - εs²` of the identity curve of `ℙ¹_ℚ`: the
nonzero section `∂/∂t` of `id^*T_{ℙ¹} = 𝒪(2)` (Poonen §9.2.2).
Catalogue: nt-def-free-rational-curve. -/
noncomputable def idLineDef_prepWitness : idLineRat_prepWitness.Deformation :=
  RationalCurvePrep.idLineDeformation ℚ

end AlgebraicGeometry

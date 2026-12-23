import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Arcs in a unipotent group to finite order

Let `l` give an order to every degree of a positively graded Hopf algebra.  The points over power
series at which the functions of degree `x` vanish to the order `l x` form a subgroup.  An affine
space represents its left cosets: the points whose coordinates are polynomials of degrees less than
these orders.

## Main definitions

* `PositiveGradedBialgebra.IsDeep`: points at which the functions vanish to given orders.
* `PositiveGradedBialgebra.IsUniversalArc`: points that represent the cosets.

## Main results

* `PositiveGradedBialgebra.Generators.isUniversalArc`: the points with polynomial coordinates.
* `PositiveGradedBialgebra.IsUniversalArc.exists_translation`: translations of the cosets.
-/

noncomputable section

open scoped TensorProduct

universe u v w

namespace PositiveGradedBialgebra

open HopfAlgebra

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] (𝒜 : X → Submodule k H) (l : X →+ ℤ) {A R : Type u} [CommRing A] [Algebra k A]
  [CommRing R] [Algebra k R]

/-- The functions of degree `x` vanish at a point over power series to the order `l x`. -/
def IsDeep (g : Points k H (PowerSeries R)) : Prop :=
  ∀ x, ∀ a ∈ 𝒜 x, PowerSeries.X ^ (l x).toNat ∣ pointHom g a

/-- A family of points over power series that represents the left cosets of the deep points. -/
def IsUniversalArc (u : Points k H (PowerSeries A)) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] (g : Points k H (PowerSeries R)),
    ∃! v : A →ₐ[k] R, IsDeep 𝒜 l ((pointsMap k H (PowerSeries.mapAlgHom v) u)⁻¹ * g)

variable {𝒜 l} {deg : X →+ ℤ} {I : Type*}

/-- The orders of the products of functions. -/
private theorem pow_toNat_dvd {y z : X} {p q : PowerSeries R}
    (hp : PowerSeries.X ^ (l y).toNat ∣ p) (hq : PowerSeries.X ^ (l z).toNat ∣ q) :
    PowerSeries.X ^ (l (y + z)).toNat ∣ p * q := by
  refine (pow_dvd_pow _ ?_).trans (pow_add (PowerSeries.X (R := R)) _ _ ▸ mul_dvd_mul hp hq)
  rw [map_add]
  omega

/-- **The product** of deep points. -/
theorem IsDeep.mul (hA : IsPositiveGrading deg 𝒜) {g g' : Points k H (PowerSeries R)}
    (h : IsDeep 𝒜 l g) (h' : IsDeep 𝒜 l g') : IsDeep 𝒜 l (g * g') := by
  intro x a ha
  rw [pointHom_mul]
  have h1 := hA.comul_mem x a ha
  generalize Coalgebra.comul (R := k) a = t at h1 ⊢
  induction h1 using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨y, z, rfl, b, hb, c, hc, rfl⟩ := hs
    rw [Algebra.TensorProduct.lift_tmul]
    exact pow_toNat_dvd (h y b hb) (h' z c hc)
  | zero => simp
  | add s t _ _ hs ht => rw [map_add]; exact dvd_add hs ht
  | smul c s _ hs => rw [map_smul, Algebra.smul_def]; exact hs.mul_left _

/-- Deep points stay deep over other algebras. -/
theorem IsDeep.map {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    {g : Points k H (PowerSeries R)} (h : IsDeep 𝒜 l g) :
    IsDeep 𝒜 l (pointsMap k H (PowerSeries.mapAlgHom φ) g) := fun x a ha => by
  have h1 := map_dvd (PowerSeries.mapAlgHom φ) (h x a ha)
  rwa [map_pow, PowerSeries.mapAlgHom_apply, PowerSeries.map_X] at h1

variable [DecidableEq X]

/-- A point is deep if its coordinates are divisible by the powers. -/
theorem Generators.isDeep_iff (G : Generators (k := k) 𝒜 I) (hA : IsPositiveGrading deg 𝒜)
    {g : Points k H (PowerSeries R)} :
    IsDeep 𝒜 l g ↔ ∀ i, PowerSeries.X ^ (l (G.degree i)).toNat ∣ G.coord g i := by
  refine ⟨fun h i => h _ _ (G.elem_mem i), fun h x a ha => ?_⟩
  have h1 := G.induction hA (fun y => ((Ideal.span {PowerSeries.X ^ (l y).toNat}).restrictScalars
    k).comap (pointHom g).toLinearMap) (by simp) (fun i => ?_) (fun y z b hb c hc => ?_) x ha
  · simpa [Ideal.mem_span_singleton] using h1
  · simpa [Ideal.mem_span_singleton, coord] using h i
  · simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton, map_mul] at hb hc ⊢
    exact pow_toNat_dvd hb hc

variable [GradedAlgebra 𝒜]

/-- **The inverse** of a deep point. -/
theorem IsDeep.inv (hA : IsPositiveGrading deg 𝒜) {g : Points k H (PowerSeries R)}
    (h : IsDeep 𝒜 l g) : IsDeep 𝒜 l g⁻¹ := by
  intro x
  induction hn : (deg x).toNat using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro a ha
    by_cases hx : x = 0
    · simp [hx]
    let L := (Algebra.TensorProduct.lift (pointHom g⁻¹) (pointHom g)
      fun _ _ => Commute.all _ _).toLinearMap
    have h1 : ∀ s ∈ reducedTensorSpan 𝒜 x, PowerSeries.X ^ (l x).toNat ∣ L s := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨y, z, rfl, hy, hz, b, hb, c, hc, rfl⟩ := hs
        by_cases hb0 : b = 0
        · simp [L, hb0]
        by_cases hc0 : c = 0
        · simp [L, hc0]
        have h2 := hA.deg_pos hy hb hb0
        have h3 := hA.deg_pos hz hc hc0
        rw [map_add] at hn
        simp only [L, AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul]
        exact pow_toNat_dvd (ih _ (by omega) y rfl b hb) (h z c hc)
      | zero => simp
      | add s t _ _ hs ht => rw [map_add]; exact dvd_add hs ht
      | smul c s _ hs => rw [map_smul, Algebra.smul_def]; exact hs.mul_left _
    have h2 := h1 _ (hA.comul_sub_mem hx ha)
    have h3 : L (Coalgebra.comul a) = 0 := by
      rw [AlgHom.toLinearMap_apply, ← pointHom_mul, inv_mul_cancel, pointHom_one,
        hA.counit_eq_zero hx ha, map_zero]
    simp only [map_sub, map_add, h3, L, AlgHom.toLinearMap_apply, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul, mul_one] at h2
    simpa using dvd_sub (dvd_neg.2 h2) (h x a ha)

/-- The coordinates of a quotient of two points, if the denominator changes at the level `n`. -/
theorem Generators.coord_inv_mul (G : Generators (k := k) 𝒜 I) (hA : IsPositiveGrading deg 𝒜)
    {n : ℤ} {p p' : Points k H R} (h : G.Agree (deg := deg) n p p') (g : Points k H R) {i : I}
    (hi : deg (G.degree i) ≤ n) :
    G.coord (p'⁻¹ * g) i = G.coord (p⁻¹ * g) i + G.coord p i - G.coord p' i := by
  have h1 := (G.agree_iff_inv_mul_mem hA).1 h
  have h2 := G.coord_mul_left hA h1 (p'⁻¹ * g) hi
  have h3 := G.coord_mul_right hA p h1 hi
  rw [mul_assoc, mul_inv_cancel_left] at h2
  rw [mul_inv_cancel_left] at h3
  linear_combination h3 - h2

/-- **The points with polynomial coordinates represent the cosets.** -/
theorem Generators.isUniversalArc [CharZero k] [Finite I] (G : Generators (k := k) 𝒜 I)
    (hA : IsPositiveGrading deg 𝒜) {n : ℕ} (e : (Σ i, Fin (l (G.degree i)).toNat) ≃ Fin n) :
    IsUniversalArc 𝒜 l ((G.pointsEquiv hA).symm fun i ↦
      ∑ s, PowerSeries.monomial s.1 (MvPolynomial.X (e ⟨i, s⟩) : MvPolynomial (Fin n) k)) := by
  intro R _ _ g
  let p (v : MvPolynomial (Fin n) k →ₐ[k] R) := pointsMap k H (PowerSeries.mapAlgHom v)
    ((G.pointsEquiv hA).symm fun i ↦ ∑ s, PowerSeries.monomial s.1 (MvPolynomial.X (e ⟨i, s⟩)))
  have hp (v i) : G.coord (p v) i =
      ∑ s, PowerSeries.monomial s.1 (v (MvPolynomial.X (e ⟨i, s⟩))) := by
    simp only [p, G.coord_pointsMap, G.coord_pointsEquiv_symm, PowerSeries.mapAlgHom_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => PowerSeries.ext fun m => ?_
    simp [PowerSeries.coeff_monomial, apply_ite v]
  have hc (v i) (s : Fin (l (G.degree i)).toNat) :
      PowerSeries.coeff s.1 (G.coord (p v) i) = v (MvPolynomial.X (e ⟨i, s⟩)) := by
    simp [hp, PowerSeries.coeff_monomial, Fin.val_inj]
  have hpos (i) : 0 < deg (G.degree i) := by
    obtain ⟨φ, -, -, h, -⟩ := G.exists_form i
    exact hA.deg_pos (G.degree_ne_zero i) (G.elem_mem i) fun h0 => by simp [h0] at h
  have hex (m : ℕ) : ∃ v, ∀ i, deg (G.degree i) < m →
      PowerSeries.X ^ (l (G.degree i)).toNat ∣ G.coord ((p v)⁻¹ * g) i := by
    induction m with
    | zero => exact ⟨MvPolynomial.aeval 0, fun i hi => absurd (hpos i) hi.not_gt⟩
    | succ m ih =>
      obtain ⟨v, hv⟩ := ih
      let v' : MvPolynomial (Fin n) k →ₐ[k] R := MvPolynomial.aeval fun t =>
        v (MvPolynomial.X t) + if deg (G.degree (e.symm t).1) = m then
          PowerSeries.coeff (e.symm t).2.1 (G.coord ((p v)⁻¹ * g) (e.symm t).1) else 0
      have hv' (i s) : v' (MvPolynomial.X (e ⟨i, s⟩)) = v (MvPolynomial.X (e ⟨i, s⟩)) +
          if deg (G.degree i) = m then PowerSeries.coeff s.1 (G.coord ((p v)⁻¹ * g) i) else 0 := by
        simp only [v', MvPolynomial.aeval_X]
        rw [e.symm_apply_apply]
      have h1 : G.Agree (deg := deg) m (p v) (p v') := fun i hi => by
        simp only [hp, hv', hi.ne, if_false, add_zero]
      refine ⟨v', fun i hi => ?_⟩
      have hi' : deg (G.degree i) ≤ m := by
        push_cast at hi
        omega
      rw [G.coord_inv_mul hA h1 g hi']
      obtain h | h := hi'.lt_or_eq
      · rw [h1 i h, add_sub_cancel_right]
        exact hv i h
      · refine PowerSeries.X_pow_dvd_iff.2 fun s hs => ?_
        rw [map_sub, map_add, hc v i ⟨s, hs⟩, hc v' i ⟨s, hs⟩, hv', if_pos h]
        ring
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i, deg (G.degree i) < N := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun i => deg (G.degree i)).bddAbove
    refine ⟨M.toNat + 1, fun i => ?_⟩
    have h : deg (G.degree i) ≤ M := hM ⟨i, rfl⟩
    push_cast
    omega
  obtain ⟨v, hv⟩ := hex N
  refine ⟨v, (G.isDeep_iff hA).2 fun i => hv i (hN i), fun v' hv' => ?_⟩
  have h1 (m : ℕ) : ∀ i, deg (G.degree i) < m → ∀ s,
      v' (MvPolynomial.X (e ⟨i, s⟩)) = v (MvPolynomial.X (e ⟨i, s⟩)) := by
    induction m with
    | zero => exact fun i hi => absurd (hpos i) hi.not_gt
    | succ m ih =>
      intro i hi s
      have h2 : G.Agree (deg := deg) m (p v) (p v') := fun i hi => by
        simp only [hp, ih i hi]
      have h3 := G.coord_inv_mul hA h2 g (i := i) (by push_cast at hi; omega)
      have h4 := PowerSeries.X_pow_dvd_iff.1 ((G.isDeep_iff hA).1 hv' i) s s.2
      have h5 := PowerSeries.X_pow_dvd_iff.1 (hv i (hN i)) s s.2
      have h6 := congrArg (PowerSeries.coeff s.1) h3
      rw [map_sub, map_add, hc, hc, h5] at h6
      linear_combination h6 - h4
  refine MvPolynomial.algHom_ext fun t => ?_
  obtain ⟨⟨i, s⟩, rfl⟩ := e.surjective t
  exact h1 N i (hN i) s

/-- The unit is deep. -/
theorem isDeep_one (hA : IsPositiveGrading deg 𝒜) :
    IsDeep 𝒜 l (1 : Points k H (PowerSeries R)) := fun x a ha => by
  by_cases hx : x = 0
  · simp [hx]
  · rw [pointHom_one, hA.counit_eq_zero hx ha, map_zero]
    exact dvd_zero _

open Algebra.TensorProduct in
/-- **Translations of the cosets** by a family of points. -/
theorem IsUniversalArc.exists_translation (hA : IsPositiveGrading deg 𝒜)
    {u : Points k H (PowerSeries A)} (hu : IsUniversalArc 𝒜 l u) (g : Points k H (PowerSeries R)) :
    ∃ e : A ⊗[k] R ≃ₐ[k] A ⊗[k] R, (∀ b, e (1 ⊗ₜ b) = 1 ⊗ₜ b) ∧
      IsDeep 𝒜 l ((pointsMap k H (PowerSeries.mapAlgHom (e.toAlgHom.comp includeLeft)) u)⁻¹ *
        (pointsMap k H (PowerSeries.mapAlgHom includeRight) g *
          pointsMap k H (PowerSeries.mapAlgHom includeLeft) u)) := by
  let P {S : Type u} [CommRing S] [Algebra k S] (φ : S →ₐ[k] A ⊗[k] R) :=
    pointsMap k H (PowerSeries.mapAlgHom φ)
  have hP {S : Type u} [CommRing S] [Algebra k S] (φ : S →ₐ[k] A ⊗[k] R)
      (ψ : A ⊗[k] R →ₐ[k] A ⊗[k] R) (g : Points k H (PowerSeries S)) :
      P ψ (P φ g) = P (ψ.comp φ) g :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => PowerSeries.ext fun n => rfl))
  have key (g : Points k H (PowerSeries R)) : ∃ v : A →ₐ[k] A ⊗[k] R,
      IsDeep 𝒜 l ((P v u)⁻¹ * (P includeRight g * P includeLeft u)) := (hu _ _).exists
  obtain ⟨v, hv⟩ := key g
  obtain ⟨v', hv'⟩ := key g⁻¹
  have h1 {v v' : A →ₐ[k] A ⊗[k] R} {g : Points k H (PowerSeries R)}
      (hv : IsDeep 𝒜 l ((P v u)⁻¹ * (P includeRight g * P includeLeft u)))
      (hv' : IsDeep 𝒜 l ((P v' u)⁻¹ * (P includeRight g⁻¹ * P includeLeft u))) :
      (productMap v' includeRight).comp (productMap v includeRight) = .id k _ := by
    have h2 := (hv.map (productMap v' includeRight)).mul hA hv'
    change IsDeep 𝒜 l (P _ _ * _) at h2
    rw [map_mul, map_inv, map_mul, hP, hP, hP, productMap_left, productMap_right, map_inv,
      mul_assoc, mul_assoc, mul_inv_cancel_left, mul_inv_cancel_left] at h2
    have h3 := (hu _ (P includeLeft u)).unique h2
      (by rw [inv_mul_cancel]; exact isDeep_one hA)
    refine Algebra.TensorProduct.ext ?_ (AlgHom.ext fun b => by simp)
    rw [AlgHom.comp_assoc, productMap_left, h3, AlgHom.id_comp]
  refine ⟨.ofAlgHom (productMap v includeRight) (productMap v' includeRight)
    (h1 (g := g⁻¹) hv' (by rwa [inv_inv])) (h1 hv hv'), fun b => by simp, ?_⟩
  exact (productMap_left v includeRight).symm ▸ hv

end PositiveGradedBialgebra

end

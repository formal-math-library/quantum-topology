/-
The orbits of the unit quaternions modulo Pin(2).
-/
import Canon.AlgebraicTopology.Spectrum.Thom.Pin2.Transfer
import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.Veronese
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The embedding of `SU(2)/Pin(2)` and its tube

The unit quaternions act on the unit sphere of `ℍ^n`.  The matrix `x̄_a i x_b` of a unit vector `x`
is multiplied by `1` or `-1` when `x` is multiplied by an element of `Pin(2)`, so its square is a
function on the orbits of `Pin(2)`.  On each orbit of `SU(2)` it is an embedding of `SU(2)/Pin(2)`,
the real projective plane, whose tube of radius `1/4` is embedded.

## Main results

* `ComplementaryLemmas.Pin2Collapse.mem_lieAlgebra_top`, `ComplementaryLemmas.Pin2Collapse.mem_lieAlgebra_pin2`:
  the Lie algebras of the two groups.
* `ComplementaryLemmas.Pin2Collapse.hasDerivAt_emb`: the derivative along the orbits.
* `ComplementaryLemmas.Pin2Collapse.tube`: the tubes are embedded.
-/

open CategoryTheory Unitary Quaternion
open scoped TensorProduct InnerProductSpace

noncomputable section

namespace ComplementaryLemmas

namespace Pin2Collapse

/-- The quaternion `i`. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

@[simp] theorem re_qi : qi.re = 0 := rfl
@[simp] theorem imI_qi : qi.imI = 1 := rfl
@[simp] theorem imJ_qi : qi.imJ = 0 := rfl
@[simp] theorem imK_qi : qi.imK = 0 := rfl

theorem norm_qi : ‖qi‖ = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self qi
  rw [Quaternion.normSq_def', re_qi, imI_qi, imJ_qi, imK_qi] at h
  nlinarith [norm_nonneg qi]

/-- The circle through `1` and a quaternion. -/
def circle (u : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] := Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • u

theorem hasDerivAt_circle (u : ℍ[ℝ]) : HasDerivAt (circle u) u 0 := by
  have h := ((Real.hasDerivAt_cos 0).smul_const (1 : ℍ[ℝ])).add
    ((Real.hasDerivAt_sin 0).smul_const u)
  simp only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add] at h
  exact h

theorem circle_zero (u : ℍ[ℝ]) : circle u 0 = 1 := by
  rw [circle, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]

/-- The circle through `1` and an imaginary unit consists of unit quaternions. -/
theorem circle_mem {u : ℍ[ℝ]} (h0 : u.re = 0) (h1 : ‖u‖ = 1) (t : ℝ) :
    circle u t ∈ unitary ℍ[ℝ] := by
  have hn : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self u
    rw [h1, Quaternion.normSq_def', h0] at h
    linarith
  have hs : star (circle u t) * circle u t = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_def']
    refine (congrArg _ ?_).trans Quaternion.coe_one
    simp [circle, h0]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hs' : circle u t * star (circle u t) = 1 := by
    rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, hs]
  exact Unitary.mem_iff.2 ⟨hs, hs'⟩

/-- The Lie algebra of the unit quaternions consists of the imaginary quaternions. -/
theorem mem_lieAlgebra_top {X : ℍ[ℝ]} :
    X ∈ lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ])) ↔ X.re = 0 := by
  constructor
  · rintro ⟨γ, h0, hγ⟩
    have hs : HasDerivAt (fun _ : ℝ => (1 : ℝ))
        (2 * inner ℝ (((γ 0 : unitary ℍ[ℝ]) : ℍ[ℝ])) X) 0 :=
      hγ.norm_sq.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by simp [CStarRing.norm_coe_unitary])
    have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).unique hs
    rw [h0] at this
    simpa [Quaternion.inner_def] using this.symm
  · intro hX
    rcases eq_or_ne X 0 with rfl | h
    · exact zero_mem _
    · rw [← norm_ne_zero_iff] at h
      have h1 : ‖‖X‖⁻¹ • X‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]
      have h2 : (‖X‖⁻¹ • X).re = 0 := by simp [hX]
      rw [← smul_inv_smul₀ h X]
      exact Submodule.smul_mem _ _ ⟨fun t => ⟨⟨_, circle_mem h2 h1 t⟩, trivial⟩,
        Subtype.ext (Subtype.ext (circle_zero _)), hasDerivAt_circle _⟩

/-- The Lie algebra of `Pin(2)` is the line through `i`. -/
theorem mem_lieAlgebra_pin2 {X : ℍ[ℝ]} : X ∈ lieAlgebra pin2 ↔ X = X.imI • qi := by
  constructor
  · rintro ⟨γ, h0, hγ⟩
    have hX : X.re = 0 := mem_lieAlgebra_top.1 ⟨fun t => ⟨γ t, trivial⟩, Subtype.ext
      (show (γ 0 : unitary ℍ[ℝ]) = 1 by rw [h0]; rfl), hγ⟩
    have hc : ∀ᶠ t in nhds (0 : ℝ), (((γ t : unitary ℍ[ℝ]) : ℍ[ℝ])).re ≠ 0 :=
      (Quaternion.continuous_re.continuousAt.comp hγ.continuousAt).eventually_ne (by simp [h0])
    have hcomm : (fun t => ((γ t : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi -
        qi * ((γ t : unitary ℍ[ℝ]) : ℍ[ℝ])) =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [hc] with t ht
      rcases mem_pin2.1 (γ t).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · ext <;> simp [h1, h2]
      · exact absurd h1 ht
    have hd := ((hγ.mul_const qi).sub (hγ.const_mul qi)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])).congr_of_eventuallyEq hcomm)
    have hJ := congrArg QuaternionAlgebra.imJ hd
    have hK := congrArg QuaternionAlgebra.imK hd
    simp at hJ hK
    ext
    · simp [hX]
    · simp
    · simp; linarith
    · simp; linarith
  · intro hX
    rw [hX]
    exact Submodule.smul_mem _ _ ⟨fun t => ⟨⟨circle qi t, circle_mem rfl norm_qi t⟩,
      Or.inl ⟨by simp [circle], by simp [circle]⟩⟩, Subtype.ext (Subtype.ext (circle_zero _)),
      hasDerivAt_circle _⟩

variable {n : ℕ}

/-- The quaternionic `n × n` matrices, as a Euclidean space. -/
def Form (n : ℕ) : Type := PiLp 2 fun _ : Fin n × Fin n => ℍ[ℝ]

instance : NormedAddCommGroup (Form n) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 fun _ : Fin n × Fin n => ℍ[ℝ]))

instance : InnerProductSpace ℝ (Form n) :=
  inferInstanceAs (InnerProductSpace ℝ (PiLp 2 fun _ : Fin n × Fin n => ℍ[ℝ]))

instance : FiniteDimensional ℝ (Form n) :=
  inferInstanceAs (FiniteDimensional ℝ (PiLp 2 fun _ : Fin n × Fin n => ℍ[ℝ]))

/-- The unit sphere of `ℍ^n`. -/
abbrev Sphere (n : ℕ) : Type := {x : Fin n → ℍ[ℝ] // ∑ i, ‖x i‖ ^ 2 = 1}

/-- For a unit vector `x` of `ℍ^n` the matrices `x̄_a v x_b` depend isometrically on the quaternion
`v`. -/
def form (x : Sphere n) : ℍ[ℝ] →ₗᵢ[ℝ] Form n :=
  show ℍ[ℝ] →ₗᵢ[ℝ] PiLp 2 fun _ : Fin n × Fin n => ℍ[ℝ] from
  { toFun v := WithLp.toLp 2 fun p => star (x.1 p.1) * v * x.1 p.2
    map_add' v w := by
      ext1 p
      exact (congrArg (· * x.1 p.2) (mul_add _ v w)).trans (add_mul _ _ _)
    map_smul' c v := by
      ext1 p
      exact (congrArg (· * x.1 p.2) (mul_smul_comm c _ v)).trans (smul_mul_assoc _ _ _)
    norm_map' v := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
      change ∑ p : Fin n × Fin n, ‖star (x.1 p.1) * v * x.1 p.2‖ ^ 2 = ‖v‖ ^ 2
      simp only [norm_mul, norm_star, mul_pow]
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, x.2, mul_one, ← Finset.sum_mul, one_mul] }

theorem continuous_form : Continuous fun q : Sphere n × ℍ[ℝ] => form q.1 q.2 := by
  have h (i : Fin n) : Continuous fun q : Sphere n × ℍ[ℝ] => q.1.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  exact (PiLp.continuous_toLp 2 fun _ : Fin n × Fin n => ℍ[ℝ]).comp (continuous_pi fun p =>
    ((continuous_star.comp (h p.1)).mul continuous_snd).mul (h p.2))

theorem form_smul (g : (⊤ : Subgroup (unitary ℍ[ℝ]))) (x : Sphere n) (v : ℍ[ℝ]) :
    form (((sp1UnitSphere n).ρ g).hom x) v =
      form x (star ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * v * ((g : unitary ℍ[ℝ]) : ℍ[ℝ])) := by
  refine PiLp.ext fun p => ?_
  change star (((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x.1 p.1) * v *
    (((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * x.1 p.2) =
    star (x.1 p.1) * (star ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * v * ((g : unitary ℍ[ℝ]) : ℍ[ℝ])) * x.1 p.2
  simp only [star_mul, mul_assoc]

/-- The unit quaternions that commute or anticommute with `i` form the group `Pin(2)`. -/
theorem mem_pin2_of_conj {g : unitary ℍ[ℝ]}
    (h : star (g : ℍ[ℝ]) * qi * g = qi ∨ star (g : ℍ[ℝ]) * qi * g = -qi) : g ∈ pin2 := by
  have hg : (g : ℍ[ℝ]) * star (g : ℍ[ℝ]) = 1 := Unitary.coe_mul_star_self g
  have h' : qi * (g : ℍ[ℝ]) = g * qi ∨ qi * (g : ℍ[ℝ]) = -(g * qi) := by
    refine h.imp (fun h => ?_) fun h => ?_
    · rw [← h, ← mul_assoc, ← mul_assoc, hg, one_mul, h]
    · rw [← mul_neg, ← h, ← mul_assoc, ← mul_assoc, hg, one_mul]
  rcases h' with h | h
  · have hJ := congrArg QuaternionAlgebra.imJ h
    have hK := congrArg QuaternionAlgebra.imK h
    simp at hJ hK
    exact .inl ⟨by linarith, by linarith⟩
  · have hR := congrArg QuaternionAlgebra.re h
    have hI := congrArg QuaternionAlgebra.imI h
    simp at hR hI
    exact .inr ⟨by linarith, by linarith⟩

theorem continuous_form_const (v : ℍ[ℝ]) : Continuous fun x : Sphere n => form x v := by
  have h : Continuous fun x : Sphere n => ((x, v) : Sphere n × ℍ[ℝ]) :=
    continuous_id.prodMk continuous_const
  have h' := continuous_form.comp h
  exact h'

/-- The embedding of the `Pin(2)`-orbits: the square of the matrix `x̄_a i x_b`, which an element of
`Pin(2)` multiplies by `1` or `-1`. -/
def emb : C(Sphere n, EuclideanSpace ℝ (Fin (squareDim (Form n)))) where
  toFun x := square (form x qi)
  continuous_toFun := by
    have h := continuous_square.comp (continuous_form_const (n := n) qi)
    exact h

/-- The derivative of `(1 - t X) i (1 + t X)` at `t = 0`. -/
def velocity : lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ])) →ₗ[ℝ] ℍ[ℝ] :=
  (LinearMap.mulLeft ℝ qi - LinearMap.mulRight ℝ qi) ∘ₗ Submodule.subtype _

theorem velocity_apply (X : lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ]))) :
    velocity X = qi * (X : ℍ[ℝ]) - X * qi := rfl

theorem continuous_velocity : Continuous velocity :=
  (continuous_const.mul continuous_subtype_val).sub (continuous_subtype_val.mul continuous_const)

/-- The derivative of the embedding along the orbit of `x`. -/
def deriv (x : Sphere n) : lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ])) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin (squareDim (Form n))) :=
  squareDeriv (form x qi) ∘ₗ (form x).toLinearMap ∘ₗ velocity

theorem continuous_deriv : Continuous fun q : Sphere n × lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ])) =>
    deriv q.1 q.2 := by
  have h1 : Continuous fun q : Sphere n × lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ])) => form q.1 qi :=
    (continuous_form_const qi).comp continuous_fst
  have h2 : Continuous fun q : Sphere n × lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ])) =>
      ((q.1, velocity q.2) : Sphere n × ℍ[ℝ]) :=
    continuous_fst.prodMk (continuous_velocity.comp continuous_snd)
  have h3 := continuous_squareDeriv.comp (h1.prodMk (continuous_form.comp h2))
  exact h3

/-- The elements of `Pin(2)` do not change the value. -/
theorem emb_smul (k : pin2) (x : Sphere n) :
    emb (((sp1UnitSphere n).ρ (Subgroup.inclusion le_top k)).hom x) = emb x := by
  have h : star ((k : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi * ((k : unitary ℍ[ℝ]) : ℍ[ℝ]) = qi ∨
      star ((k : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi * ((k : unitary ℍ[ℝ]) : ℍ[ℝ]) = -qi := by
    have hk : star ((k : unitary ℍ[ℝ]) : ℍ[ℝ]) * ((k : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 :=
      Unitary.coe_star_mul_self _
    rcases mem_pin2.1 k.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine .inl ?_
      have h : qi * ((k : unitary ℍ[ℝ]) : ℍ[ℝ]) = ((k : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi := by
        ext <;> simp [h1, h2]
      rw [mul_assoc, h, ← mul_assoc, hk, one_mul]
    · refine .inr ?_
      have h : qi * ((k : unitary ℍ[ℝ]) : ℍ[ℝ]) = -(((k : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi) := by
        ext <;> simp [h1, h2]
      rw [mul_assoc, h, mul_neg, ← mul_assoc, hk, one_mul]
  change square (form (((sp1UnitSphere n).ρ (Subgroup.inclusion le_top k)).hom x) qi) =
    square (form x qi)
  rw [form_smul]
  refine h.elim (fun h => congrArg (fun q => square (form x q)) h) fun h => ?_
  refine (congrArg (fun q => square (form x q)) h).trans ?_
  rw [map_neg, square_neg]

/-- It is the derivative along the curves in the group. -/
theorem hasDerivAt_emb (x : Sphere n) (γ : ℝ → (⊤ : Subgroup (unitary ℍ[ℝ])))
    (X : lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ]))) (h0 : γ 0 = 1)
    (hγ : HasDerivAt (fun t => ((γ t : unitary ℍ[ℝ]) : ℍ[ℝ])) X 0) :
    HasDerivAt (fun t => emb (((sp1UnitSphere n).ρ (γ t)).hom x)) (deriv x X) 0 := by
  have hX : star (X : ℍ[ℝ]) = -X := by
    ext <;> simp [mem_lieAlgebra_top.1 X.2]
  have h1 : HasDerivAt (fun t => star ((γ t : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi *
      ((γ t : unitary ℍ[ℝ]) : ℍ[ℝ])) (velocity X) 0 := by
    have hs : HasDerivAt (fun t => star ((γ t : unitary ℍ[ℝ]) : ℍ[ℝ])) (star (X : ℍ[ℝ])) 0 :=
      (LinearMap.toContinuousLinearMap (⟨⟨star, star_add⟩, fun c q => by ext <;> simp⟩ :
        ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt 0 hγ
    have h := (hs.mul_const qi).mul hγ
    simp only [h0, OneMemClass.coe_one, star_one, one_mul, mul_one, hX] at h
    rw [velocity_apply, sub_eq_add_neg, add_comm, ← neg_mul]
    exact h
  have h2 := hasDerivAt_square ((form x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h1)
  have h3 : star ((γ 0 : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi * ((γ 0 : unitary ℍ[ℝ]) : ℍ[ℝ]) = qi := by
    rw [h0]
    exact (mul_one _).trans ((congrArg (· * qi) (star_one _)).trans (one_mul qi))
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
  · change squareDeriv (form x (star ((γ 0 : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi *
      ((γ 0 : unitary ℍ[ℝ]) : ℍ[ℝ]))) _ = _
    rw [h3]
    rfl
  · exact congrArg square (form_smul (γ t) x qi)

/-- The velocity is orthogonal to `i`. -/
theorem inner_velocity (X : lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ]))) :
    ⟪qi, velocity X⟫_ℝ = 0 := by
  rw [Quaternion.inner_def, velocity_apply]
  simp

/-- The orbits of `Pin(2)` are embedded by an immersion. -/
theorem mem_lieAlgebra_of_deriv_eq_zero (x : Sphere n)
    (X : lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ]))) (h : deriv x X = 0) :
    (X : ℍ[ℝ]) ∈ lieAlgebra pin2 := by
  have h1 : form x (velocity X) = 0 := eq_zero_of_squareDeriv_eq_zero
    ((form x).norm_map qi |>.trans norm_qi)
    (((form x).inner_map_map _ _).trans (inner_velocity X)) h
  have h2 : velocity X = 0 := (form x).injective (h1.trans (map_zero (form x)).symm)
  have hJ := congrArg QuaternionAlgebra.imJ h2
  have hK := congrArg QuaternionAlgebra.imK h2
  simp [velocity_apply] at hJ hK
  have hX := mem_lieAlgebra_top.1 X.2
  refine mem_lieAlgebra_pin2.2 ?_
  ext
  · simp [hX]
  · simp
  · simp; linarith
  · simp; linarith

/-- The projection of the imaginary quaternions to the line through `i`. -/
def retract : lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ])) →ₗ[ℝ] lieAlgebra pin2 where
  toFun X := ⟨(X : ℍ[ℝ]).imI • qi, mem_lieAlgebra_pin2.2 (by simp)⟩
  map_add' X Y := Subtype.ext (add_smul (X : ℍ[ℝ]).imI (Y : ℍ[ℝ]).imI qi)
  map_smul' c X := Subtype.ext (mul_smul c (X : ℍ[ℝ]).imI qi)

theorem retract_adjointRep (k : pin2) (X : lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ]))) :
    retract (adjointRep ⊤ (Subgroup.inclusion le_top k) X) = adjointRep pin2 k (retract X) := by
  refine Subtype.ext ?_
  change (((k : unitary ℍ[ℝ]) : ℍ[ℝ]) * ((X : ℍ[ℝ]) * star ((k : unitary ℍ[ℝ]) : ℍ[ℝ]))).imI • qi =
    ((k : unitary ℍ[ℝ]) : ℍ[ℝ]) * ((X : ℍ[ℝ]).imI • qi * star ((k : unitary ℍ[ℝ]) : ℍ[ℝ]))
  rcases mem_pin2.1 k.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> ext <;> simp [h1, h2] <;>
    first | exact .inr (by ring) | ring

/-- A normal vector is orthogonal to the part of the orbit orthogonal to the point. -/
theorem inner_squareDeriv_eq_zero (x : Sphere n) {a : EuclideanSpace ℝ (Fin (squareDim (Form n)))}
    (ha : ∀ Y, ⟪deriv x Y, a⟫_ℝ = 0) {q : ℍ[ℝ]} (hq : q.re = 0) :
    ⟪squareDeriv (form x qi) (form x q - ⟪form x qi, form x q⟫_ℝ • form x qi), a⟫_ℝ = 0 := by
  have h1 : ⟪form x qi, form x q⟫_ℝ = q.imI := by
    rw [(form x).inner_map_map, Quaternion.inner_def]
    simp
  let Y : lieAlgebra (⊤ : Subgroup (unitary ℍ[ℝ])) :=
    ⟨(1 / 2 : ℝ) • ((q - q.imI • qi) * qi), mem_lieAlgebra_top.2 (by simp)⟩
  have h2 : velocity Y = q - q.imI • qi := by
    rw [velocity_apply]
    ext <;> simp [Y, hq] <;> ring
  rw [h1, ← map_smul, ← map_sub, ← h2]
  exact ha Y

/-- **The tubes of radius `1/4` are embedded.** -/
theorem tube (g : (⊤ : Subgroup (unitary ℍ[ℝ]))) (x : Sphere n)
    (a b : EuclideanSpace ℝ (Fin (squareDim (Form n)))) (ha : ∀ Y, ⟪deriv x Y, a⟫_ℝ = 0)
    (hb : ∀ Y, ⟪deriv (((sp1UnitSphere n).ρ g).hom x) Y, b⟫_ℝ = 0) (ha' : ‖a‖ ≤ 1 / 4)
    (hb' : ‖b‖ ≤ 1 / 4) (h : emb x + a = emb (((sp1UnitSphere n).ρ g).hom x) + b) :
    (g : unitary ℍ[ℝ]) ∈ pin2 := by
  let y : Sphere n := ((sp1UnitSphere n).ρ g).hom x
  have hg : ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * star ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 :=
    Unitary.coe_mul_star_self _
  have hg' : star ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 :=
    Unitary.coe_star_mul_self _
  have h1 : form y qi =
      form x (star ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi * ((g : unitary ℍ[ℝ]) : ℍ[ℝ])) :=
    form_smul g x qi
  have h2 : form x qi =
      form y (((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi * star ((g : unitary ℍ[ℝ]) : ℍ[ℝ])) := by
    refine Eq.trans ?_ (form_smul g x _).symm
    congr 1
    rw [mul_assoc, mul_assoc, mul_assoc, hg', mul_one, ← mul_assoc, hg', one_mul]
  have h3 := inner_squareDeriv_eq_zero x ha
    (q := star ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi * ((g : unitary ℍ[ℝ]) : ℍ[ℝ])) (by simp; ring)
  have h4 := inner_squareDeriv_eq_zero y hb
    (q := ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * qi * star ((g : unitary ℍ[ℝ]) : ℍ[ℝ])) (by simp; ring)
  rw [← h1] at h3
  rw [← h2] at h4
  have h5 := eq_or_eq_neg_of_square_add_eq ((form x).norm_map qi |>.trans norm_qi)
    ((form y).norm_map qi |>.trans norm_qi) h3 h4 ha' hb' h
  rw [h1, ← map_neg] at h5
  exact mem_pin2_of_conj (h5.imp (fun h => (form x).injective h) fun h => (form x).injective h)

/-- The group of unit quaternions is compact. -/
theorem compactSpace_sp1 : CompactSpace (⊤ : Subgroup (unitary ℍ[ℝ])) := by
  have h : IsCompact (unitary ℍ[ℝ] : Set ℍ[ℝ]) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_unitary
      ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun x hx => by
        simp only [Metric.mem_closedBall, dist_zero_right, CStarRing.norm_of_mem_unitary hx,
          le_refl]⟩)
  have : CompactSpace (unitary ℍ[ℝ]) := isCompact_iff_compactSpace.1 h
  exact isCompact_iff_compactSpace.1 (by simpa only [Subgroup.coe_top] using isCompact_univ)

/-- The unit sphere of `ℍ^n` is compact. -/
theorem compactSpace_sp1UnitSphere (n : ℕ) : CompactSpace (sp1UnitSphere n).V := by
  refine (isCompact_iff_compactSpace (s := {x : Fin n → ℍ[ℝ] | ∑ i, ‖x i‖ ^ 2 = 1})).1 ?_
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
    ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun x hx => ?_⟩)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : ‖x i‖ ^ 2 ≤ 1 := hx ▸ Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h

end Pin2Collapse

end ComplementaryLemmas

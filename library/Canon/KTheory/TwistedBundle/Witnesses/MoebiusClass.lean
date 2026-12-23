import Canon.KTheory.TwistedBundle.Witnesses.Basic
import Canon.KTheory.TwistedBundle.Witnesses.MoebiusModule

/-!
# A class of Clifford modules over the Möbius line

The lines of the square roots of the points of the circle form the Möbius bundle. A bundle of graded
modules over their Clifford algebras has even rank. If it has an odd automorphism of square one, the
rank is divisible by four: the product of the gradation, the automorphism and a root of length one
is an involution, which changes its sign on the way round the circle and so has trace zero. Half the
rank modulo two is therefore an invariant of the class.

## Main results

* `AdditionalLemmas.MoebiusClass.four_dvd_finrank`: the rank of a bundle with an odd automorphism.
* `AdditionalLemmas.MoebiusClass.exists_halfRank`: half the rank modulo two as an invariant.
-/

noncomputable section

open Bundle TensorProduct KTheory KTheory.MoebiusBundle KTheory.TwistedSanity

namespace AdditionalLemmas.MoebiusClass

/-! ### Anticommuting operators -/

section LinearAlgebra

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- An involution of trace zero has eigenspaces of half the dimension. -/
theorem finrank_eq_two_mul {a : V →ₗ[ℂ] V} (ha : ∀ v, a (a v) = v)
    (ht : LinearMap.trace ℂ V a = 0) :
    Module.finrank ℂ V = 2 * Module.finrank ℂ (LinearMap.ker (a - LinearMap.id)) := by
  have hp : LinearMap.IsProj (LinearMap.ker (a - LinearMap.id))
      ((2⁻¹ : ℂ) • (LinearMap.id + a)) :=
    ⟨fun v => by simp [ha, add_comm], fun v hv => by
      have hv' : a v = v := sub_eq_zero.1 (LinearMap.mem_ker.1 hv)
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hv']
      module⟩
  have h := hp.trace
  rw [map_smul, map_add, ht, LinearMap.trace_id, add_zero, smul_eq_mul, inv_mul_eq_iff_eq_mul₀
    two_ne_zero] at h
  exact_mod_cast h

/-- An involution that anticommutes with an invertible operator acts on a space of even
dimension. -/
theorem even_finrank {a b b' : V →ₗ[ℂ] V} (ha : ∀ v, a (a v) = v) (hb : ∀ v, b (b' v) = v)
    (h : ∀ v, a (b v) = -b (a v)) : Even (Module.finrank ℂ V) := by
  have h₁ : LinearMap.trace ℂ V (a ∘ₗ b ∘ₗ b') = -LinearMap.trace ℂ V (b ∘ₗ a ∘ₗ b') := by
    rw [← map_neg]
    exact congrArg _ (LinearMap.ext fun v => h (b' v))
  have h₂ : b ∘ₗ b' = LinearMap.id := LinearMap.ext hb
  have h₃ : b' ∘ₗ b = LinearMap.id := (LinearMap.comp_eq_id_comm ℂ V).1 h₂
  have h₄ : LinearMap.trace ℂ V (b ∘ₗ a ∘ₗ b') = LinearMap.trace ℂ V a := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, h₃, LinearMap.comp_id]
  rw [h₄, h₂, LinearMap.comp_id] at h₁
  exact ⟨_, (finrank_eq_two_mul ha (self_eq_neg.1 h₁)).trans (two_mul _)⟩

variable {ε q c : V →ₗ[ℂ] V} (hε : ∀ v, ε (ε v) = v) (hq : ∀ v, q (q v) = v)
  (hc : ∀ v, c (c v) = -v) (h₁ : ∀ v, q (ε v) = -ε (q v)) (h₂ : ∀ v, c (ε v) = -ε (c v))
  (h₃ : ∀ v, c (q v) = -q (c v))

include hε hq hc h₁ h₂ h₃

omit [FiniteDimensional ℂ V] in
/-- The product of three anticommuting operators is an involution. -/
theorem product_product (v : V) : (ε ∘ₗ q ∘ₗ c) ((ε ∘ₗ q ∘ₗ c) v) = v := by
  simp [h₁, h₂, h₃, hε, hq, hc]

/-- If it has trace zero, the dimension is divisible by four. -/
theorem four_dvd_of_trace (ht : LinearMap.trace ℂ V (ε ∘ₗ q ∘ₗ c) = 0) :
    4 ∣ Module.finrank ℂ V := by
  let K := LinearMap.ker (ε ∘ₗ q ∘ₗ c - LinearMap.id)
  have hK : ∀ {v}, v ∈ K ↔ ε (q (c v)) = v := fun {v} => LinearMap.mem_ker.trans sub_eq_zero
  have hεK : ∀ v ∈ K, ε v ∈ K := fun v hv => hK.2 (by
    rw [h₂, map_neg, h₁, neg_neg, hK.1 hv])
  have hqK : ∀ v ∈ K, q v ∈ K := fun v hv => hK.2 (by
    rw [h₃, map_neg, map_neg, ← h₁, hK.1 hv])
  obtain ⟨k, hk⟩ := even_finrank (a := q.restrict hqK) (b := ε.restrict hεK)
    (b' := ε.restrict hεK) (fun v => Subtype.ext (hq v)) (fun v => Subtype.ext (hε v))
    fun v => Subtype.ext (h₁ v)
  have h := finrank_eq_two_mul (product_product hε hq hc h₁ h₂ h₃) ht
  exact ⟨k, h.trans (by rw [show Module.finrank ℂ K = k + k from hk]; ring)⟩

end LinearAlgebra

/-! ### Modules over the Möbius line -/

/-- The Clifford algebras of the lines of the Möbius bundle, whose vectors have negative squares. -/
abbrev algebras : AlgebraTwist (.ofSpace Circle) :=
  .clifford (isOrthogonal_constAtlas Circle 0) isOrthogonal_unitAtlas

/-- An automorphism of `ℂ^{1|1}` whose square is `-z`. -/
def twist (z : Circle) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun u := ![u 1, -z * u 0]
  map_add' u v := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r u := by ext i; fin_cases i <;> simp [mul_left_comm]
  invFun u := ![-(z : ℂ)⁻¹ * u 1, u 0]
  left_inv u := by ext i; fin_cases i <;> simp
  right_inv u := by ext i; fin_cases i <;> simp

theorem twist_apply (z : Circle) (u : Fin 2 → ℂ) : twist z u = ![u 1, -z * u 0] := rfl

/-- It anticommutes with the roots of `z`. -/
theorem twist_planeAct {z : Circle} (w : line z) (u : Fin 2 → ℂ) :
    twist z (planeAct w u) = -planeAct w (twist z u) := by
  have hw : (z : ℂ) * (starRingEnd ℂ) (w : ℂ) = w := w.2
  have h₁ : ((w : ℂ).re : ℂ) * Complex.I + (w : ℂ).im = Complex.I * (starRingEnd ℂ) (w : ℂ) := by
    apply Complex.ext <;> simp
  have h₂ : ((w : ℂ).re : ℂ) * Complex.I - (w : ℂ).im = Complex.I * w := by
    apply Complex.ext <;> simp
  rw [planeAct_apply, planeAct_apply, twist_apply, twist_apply, h₁, h₂]
  ext i
  fin_cases i
  · simp
    linear_combination (-Complex.I * u 0) * hw
  · simp
    linear_combination (Complex.I * u 1) * hw

variable (T : GradedTwistedBundle (.ofSpace Circle) algebras)

/-- The action of the vectors. -/
def vectorAct (z : Circle) : (Fin 0 → ℝ) × line z →ₗ[ℝ] Module.End ℂ (T.bundle.E z) :=
  ((T.moduleStructure.smul z).toLinearMap.restrictScalars ℝ) ∘ₗ
    ((CliffordAlgebra.ι ((LinearAtlas.virtualForm (constAtlas Circle 0) unitAtlas z).baseChange
      ℂ)).restrictScalars ℝ) ∘ₗ TensorProduct.mk ℝ ℂ _ 1

theorem isCliffordAction : (∀ z w, T.grading.toFun z (T.grading.toFun z w) = w) ∧
      Continuous (fun p : TotalSpace ℂ T.bundle.E =>
        (⟨p.proj, T.grading.toFun p.proj p.snd⟩ : TotalSpace ℂ T.bundle.E)) ∧
      (∀ z v w, T.grading.toFun z (vectorAct T z v w) = -vectorAct T z v (T.grading.toFun z w)) ∧
      (∀ z v w, vectorAct T z v (vectorAct T z v w) =
        (LinearAtlas.virtualForm (constAtlas Circle 0) unitAtlas z v : ℂ) • w) ∧
      ∀ (i : (constAtlas Circle 0).Chart) (j : unitAtlas.Chart)
        (v : (Fin ((constAtlas Circle 0).rank i) → ℝ) × (Fin (unitAtlas.rank j) → ℝ)),
        Continuous fun p : {p : TotalSpace ℂ T.bundle.E //
            p.proj ∈ (constAtlas Circle 0).dom i ∩ unitAtlas.dom j} =>
          (⟨p.1.proj, vectorAct T _ ((constAtlas Circle 0).frame i _ p.2.1 v.1,
            unitAtlas.frame j _ p.2.2 v.2) p.1.snd⟩ : TotalSpace ℂ T.bundle.E) :=
  (AlgebraTwist.exists_iff_clifford_action (τ := .ofSpace Circle)
    (isOrthogonal_constAtlas Circle 0) isOrthogonal_unitAtlas T.bundle T.grading.toFun
      (vectorAct T)).1 ⟨T, fun _ => .refl ℂ _, .id, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem vectorAct_sq {z : Circle} {v : line z} (hv : ‖(v : ℂ)‖ = 1) (w : T.bundle.E z) :
    vectorAct T z (0, v) (vectorAct T z (0, v) w) = -w := by
  rw [(isCliffordAction T).2.2.2.1, virtualForm_unitAtlas, hv]
  simp

variable (q : ∀ z, T.bundle.E z ≃ₗ[ℂ] T.bundle.E z)

/-- The trace of the product of the gradation, the automorphism and a vector. -/
def productTrace (z : Circle) : line z →ₗ[ℝ] ℂ :=
  ((LinearMap.trace ℂ (T.bundle.E z)).restrictScalars ℝ) ∘ₗ
    (LinearMap.mulLeft ℝ (T.grading.toFun z * (q z).toLinearMap : Module.End ℂ (T.bundle.E z))) ∘ₗ
      vectorAct T z ∘ₗ LinearMap.inr ℝ _ _

theorem productTrace_apply (z : Circle) (v : line z) : productTrace T q z v =
    LinearMap.trace ℂ _ (T.grading.toFun z ∘ₗ (q z).toLinearMap ∘ₗ vectorAct T z (0, v)) := rfl

/-- The root `w` of the point `w * w`. -/
def root (w : Circle) : line (w * w) :=
  ⟨w, by
    show ((w * w : Circle) : ℂ) * (starRingEnd ℂ) w = w
    rw [Circle.coe_mul, mul_assoc, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one,
      mul_one]⟩

theorem root_eq (b : Bool) (w : Circle) (h : vec b (w * w) ≠ 0) : root w =
    (((w : ℂ) / vec b (w * w)).re * ‖vec b (w * w)‖) • unitFrame b (w * w) h 1 :=
  Subtype.ext (by
    rw [Submodule.coe_smul, coe_unitFrame, Pi.one_apply, mul_one, smul_smul, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 h), mul_one]
    exact (re_smul_vec (root w).2 h).symm)

theorem continuous_productTrace (hq : Continuous fun p : TotalSpace ℂ T.bundle.E =>
      (⟨p.proj, q p.proj p.snd⟩ : TotalSpace ℂ T.bundle.E)) :
    Continuous fun w : Circle => productTrace T q (w * w) (root w) := by
  refine continuous_iff_continuousAt.2 fun w₀ => ?_
  obtain ⟨i, hi⟩ := (constAtlas Circle 0).exists_mem_dom (w₀ * w₀)
  obtain ⟨j, hj⟩ := unitAtlas.exists_mem_dom (w₀ * w₀)
  let D := (constAtlas Circle 0).dom i ∩ unitAtlas.dom j
  have hD : IsOpen D := ((constAtlas Circle 0).isOpen_dom i).inter (unitAtlas.isOpen_dom j)
  have hm : Continuous fun w : Circle => w * w := continuous_id.mul continuous_id
  have ht : Continuous fun z : D => productTrace T q z (unitFrame j z z.2.2 1) := by
    refine continuous_trace T.bundle D (fun z => T.grading.toFun z ∘ₗ (q z).toLinearMap ∘ₗ
      vectorAct T z (0, unitFrame j z z.2.2 1)) ?_
    exact (T.grading.continuous_toFun.comp (hq.comp
      ((isCliffordAction T).2.2.2.2 i j (0, 1)))).congr fun p => rfl
  let U : Set Circle := (fun w => w * w) ⁻¹' D
  have hv : Continuous fun w : U => vec j ((w : Circle) * w) :=
    (continuous_vec j).comp (hm.comp continuous_subtype_val)
  have hw : Continuous fun w : U => ((w : Circle) : ℂ) :=
    continuous_subtype_val.comp continuous_subtype_val
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt
    ((hD.preimage hm : IsOpen U).mem_nhds ⟨hi, hj⟩)
  exact (((Complex.continuous_re.comp (hw.div hv fun w => w.2.2)).mul hv.norm).smul
    (ht.comp ((hm.comp continuous_subtype_val).subtype_mk fun w : U => w.2))).congr
      fun w => (map_smul _ _ _).symm.trans (congrArg _ (root_eq j w w.2.2).symm)

theorem productTrace_neg {z z' : Circle} (h : z = z') {v : line z} {v' : line z'}
    (hv : (v : ℂ) = -v') : productTrace T q z v = -productTrace T q z' v' := by
  subst h
  rw [show v = -v' from Subtype.ext hv, map_neg]

/-- The rank is even. -/
theorem even_finrank_fiber (z : Circle) : Even (Module.finrank ℂ (T.bundle.E z)) := by
  have := fibre_finite T.toTwistedBundle z
  obtain ⟨w, rfl⟩ : ∃ w : Circle, w * w = z := ⟨Circle.exp (Complex.arg z / 2), by
    rw [← Circle.exp_add, add_halves, Circle.exp_arg]⟩
  have hc := vectorAct_sq T (v := root w) (Circle.norm_coe w)
  exact even_finrank (b := vectorAct T _ (0, root w)) (b' := -vectorAct T _ (0, root w))
    (T.grading.toFun_toFun _) (fun v => (map_neg _ _).trans (by rw [hc, neg_neg]))
    ((isCliffordAction T).2.2.1 _ _)

/-- **An odd automorphism of square one makes the rank divisible by four.** -/
theorem four_dvd_finrank (h : T.HasOddInvolution) (z : Circle) :
    4 ∣ Module.finrank ℂ (T.bundle.E z) := by
  obtain ⟨q, hq, -, hqq, hg, -, ha⟩ := h
  obtain ⟨w, rfl⟩ : ∃ w : Circle, w * w = z := ⟨Circle.exp (Complex.arg z / 2), by
    rw [← Circle.exp_add, add_halves, Circle.exp_arg]⟩
  have hc : ∀ w : Circle, ∀ v, vectorAct T (w * w) (0, root w) (vectorAct T (w * w) (0, root w) v) =
      -v := fun w => vectorAct_sq T (Circle.norm_coe w)
  have hcε : ∀ w : Circle, ∀ v, vectorAct T (w * w) (0, root w) (T.grading.toFun (w * w) v) =
      -T.grading.toFun (w * w) (vectorAct T (w * w) (0, root w) v) := fun w v => by
    rw [(isCliffordAction T).2.2.1, neg_neg]
  have hcq : ∀ w : Circle, ∀ v, vectorAct T (w * w) (0, root w) (q (w * w) v) =
      -q (w * w) (vectorAct T (w * w) (0, root w) v) := fun w v => by
    have h := ha (w * w) 1 _ (CliffordAlgebra.ι_mem_evenOdd_one _ (1 ⊗ₜ (0, root w))) v
    rw [ZMod.val_one, pow_one, neg_one_smul] at h
    exact (neg_eq_iff_eq_neg.2 h).symm
  have := fun z => fibre_finite T.toTwistedBundle z
  choose n hn using fun w => trace_involution_integer _ (product_product
    (T.grading.toFun_toFun (w * w)) (hqq (w * w)) (hc w) (hg (w * w)) (hcε w) (hcq w))
  have hF : ∀ w : Circle, productTrace T q (w * w) (root w) = n w := hn
  have hn' : Continuous n := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
    ((Complex.continuous_re.comp (continuous_productTrace T q hq)).congr fun w => by simp [hF])
  have h₀ : n w = 0 := by
    have h₁ : n (-w) = n w := PreconnectedSpace.constant inferInstance hn'
    have h₂ := productTrace_neg T q (neg_mul_neg w w) (v := root (-w)) (v' := root w)
      (Circle.coe_neg w)
    rw [hF, hF, h₁] at h₂
    exact_mod_cast self_eq_neg.1 h₂
  exact four_dvd_of_trace (T.grading.toFun_toFun (w * w)) (hqq (w * w)) (hc w) (hg (w * w)) (hcε w)
    (hcq w) ((hn w).trans (by rw [h₀, Int.cast_zero]))

/-- **Half the rank modulo two** depends on the class alone. -/
theorem exists_halfRank (z : Circle) : ∃ f : ModuleClasses (.ofSpace Circle) algebras →+ ZMod 2,
    ∀ (T : GradedTwistedBundle (.ofSpace Circle) algebras) (k : ℕ),
      Module.finrank ℂ (T.bundle.E z) = 2 * k → f (.mk T) = k := by
  let f := ModuleClasses.liftHom (A := algebras) (G := ZMod 2)
    (fun T => ((Module.finrank ℂ (T.bundle.E z) / 2 : ℕ) : ZMod 2))
    (fun P Q R ⟨s, _, _⟩ => by
      have := fibre_finite Q.toTwistedBundle z
      have := fibre_finite R.toTwistedBundle z
      obtain ⟨a, ha⟩ := even_finrank_fiber Q z
      obtain ⟨b, hb⟩ := even_finrank_fiber R z
      rw [(s z).finrank_eq, Module.finrank_prod, ha, hb, ← Nat.cast_add]
      congr 1
      omega)
    fun T h => by
      obtain ⟨k, hk⟩ := four_dvd_finrank T h z
      rw [hk, show 4 * k / 2 = 2 * k by omega, Nat.cast_mul]
      exact (congrArg (· * (k : ZMod 2)) (ZMod.natCast_self 2)).trans (zero_mul _)
  refine ⟨f, fun T k hk => (ModuleClasses.liftHom_mk _ _ _ T).trans ?_⟩
  rw [hk, Nat.mul_div_cancel_left k two_pos]

/-- **A module that the wrong square would kill**: `ℂ^{1|1}` over the Möbius line has an odd
automorphism of square `-z`, but its class is not zero. -/
theorem exists_odd_ne_zero :
    ∃ (T : GradedTwistedBundle (.ofSpace Circle) algebras)
      (q : ∀ z, T.bundle.E z ≃ₗ[ℂ] T.bundle.E z),
      Continuous (fun p : TotalSpace ℂ T.bundle.E =>
        (⟨p.proj, q p.proj p.snd⟩ : TotalSpace ℂ T.bundle.E)) ∧
      (∀ (z : Circle) v, q z (q z v) = -(z : ℂ) • v) ∧
      (∀ z v, q z (T.grading.toFun z v) = -T.grading.toFun z (q z v)) ∧
      (∀ (z : Circle) (w : line z) v, q z (T.moduleStructure.smul z
        (CliffordAlgebra.ι _ (1 ⊗ₜ (0, w))) v) =
          -T.moduleStructure.smul z (CliffordAlgebra.ι _ (1 ⊗ₜ (0, w))) (q z v)) ∧
      ModuleClasses.mk T ≠ 0 := by
  obtain ⟨T, f, hf, hg, hs⟩ := exists_module
  have ht : Continuous fun p : Circle × (Fin 2 → ℂ) => (p.1, twist p.1 p.2) := by
    simp only [twist_apply]
    refine continuous_fst.prodMk (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  let q : ∀ z, T.bundle.E z ≃ₗ[ℂ] T.bundle.E z := fun z => ((f z).symm.trans (twist z)).trans (f z)
  have hq : ∀ (z : Circle) u, q z (f z u) = f z (twist z u) := fun z u =>
    congrArg (fun v => f z (twist z v)) ((f z).symm_apply_apply u)
  refine ⟨T, q, hf.isQuotientMap.continuous_iff.2 ((hf.continuous.comp ht).congr fun p =>
    congrArg (TotalSpace.mk p.1) (hq p.1 p.2).symm), fun z v => ?_, fun z v => ?_,
    fun z w v => ?_, fun h => ?_⟩
  · obtain ⟨u, rfl⟩ := (f z).surjective v
    rw [hq, hq, ← map_smul]
    exact congrArg (f z) (by ext i; fin_cases i <;> simp [twist_apply])
  · obtain ⟨u, rfl⟩ := (f z).surjective v
    rw [hg, hq, hq, hg, ← map_neg]
    exact congrArg (f z) (by ext i; fin_cases i <;> simp [twist_apply])
  · obtain ⟨u, rfl⟩ := (f z).surjective v
    rw [hs, hq, hq, hs, twist_planeAct, map_neg]
  · obtain ⟨k, hk⟩ := exists_halfRank 1
    have h₁ := hk T 1 ((f 1).finrank_eq.symm.trans (Module.finrank_fin_fun ℂ))
    rw [h, map_zero] at h₁
    exact absurd h₁ (by decide)

end AdditionalLemmas.MoebiusClass

end

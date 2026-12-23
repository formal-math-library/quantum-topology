import Canon.AlgebraicTopology.TQFT.ModularFunctor.BasicData
import Canon.AlgebraicTopology.TQFT.ModularFunctor.PartitionFunction
import Canon.Topology.ThreeManifold.Surgery


open Set Topology unitInterval ModularFunctor.LabelSet ComplexConjugate
open scoped TensorProduct DirectSum

noncomputable section

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

namespace ModularFunctor

variable {L : Type} [LabelSet L]

def homSurface (Q : ∀ n, StandardSurface (n + 1)) (x : L) (l : List L) :
    LabeledExtendedSurface L :=
  (Q l.length).labeled (Fin.cons (dual x) l.get : Fin (l.length + 1) → L)

def modelAnnulus : Circle × I ≃ₜ modelSurface 2 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun p => ⟨(((1 + 3 * (p.2 : ℝ)) / 4 : ℝ) : ℂ) * conj (p.1 : ℂ), by
      have hs := p.2.2
      have hn : ‖(((1 + 3 * (p.2 : ℝ)) / 4 : ℝ) : ℂ) * conj (p.1 : ℂ)‖ =
          (1 + 3 * (p.2 : ℝ)) / 4 := by
        rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hs.1])]
      refine ⟨by rw [hn]; linarith [hs.2], fun j hj => ?_⟩
      obtain rfl : j = 1 := Fin.ext (by omega)
      have hc : modelCentre 2 1 = 0 := by
        simp only [modelCentre, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_one,
          mul_one, Nat.cast_ofNat, sub_self, zero_div, Complex.ofReal_zero]
      have hr : modelRadius 2 = 1 / 4 := by norm_num [modelRadius]
      rw [hc, sub_zero, hn, hr]
      linarith [hs.1]⟩) (by
      constructor
      · rintro ⟨z, s⟩ ⟨z', s'⟩ h
        have h' := congrArg Subtype.val h
        simp only at h'
        have hn := congrArg norm h'
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, Circle.norm_coe,
          Circle.norm_coe, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [s.2.1]),
          Real.norm_of_nonneg (by linarith [s'.2.1])] at hn
        have hs : s = s' := Subtype.ext (by linarith)
        subst hs
        have hpos : ((((1 + 3 * (s : ℝ)) / 4 : ℝ) : ℂ)) ≠ 0 := by
          norm_cast; linarith [s.2.1]
        have := mul_left_cancel₀ hpos h'
        exact Prod.ext (Circle.ext (by
          simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using congrArg conj this)) rfl
      · rintro ⟨w, hw1, hw2⟩
        have hr : (1 : ℝ) / 4 ≤ ‖w‖ := by
          have := hw2 1 (by decide)
          have hc : modelCentre 2 1 = 0 := by
            simp only [modelCentre, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_one,
              mul_one, Nat.cast_ofNat, sub_self, zero_div, Complex.ofReal_zero]
          have hr : modelRadius 2 = 1 / 4 := by norm_num [modelRadius]
          rwa [hc, sub_zero, hr] at this
        have hw0 : w ≠ 0 := by
          rintro rfl; simp only [one_div, norm_zero, inv_nonpos] at hr; linarith
        have hw0' : (‖w‖ : ℂ) ≠ 0 := by norm_cast; exact norm_ne_zero_iff.2 hw0
        refine ⟨(⟨conj w / (‖w‖ : ℂ), ?_⟩, ⟨(4 * ‖w‖ - 1) / 3, ?_, ?_⟩), ?_⟩
        · rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
            mem_sphere_zero_iff_norm, norm_div, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 hw0)]
        · linarith
        · linarith
        · apply Subtype.ext
          show (((1 + 3 * ((4 * ‖w‖ - 1) / 3)) / 4 : ℝ) : ℂ) * conj (conj w / (‖w‖ : ℂ)) = w
          rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
          field_simp
          push_cast
          ring))
    (by
      refine Continuous.subtype_mk ?_ _
      exact (Complex.continuous_ofReal.comp (by fun_prop)).mul
        (Complex.continuous_conj.comp (by fun_prop)))

def modelAxisArc (n k : ℕ) (s : ℝ) : ℂ :=
  let N : ℝ := n + 1
  let a : ℝ := if k = 0 then -1 else (2 * k - N) / N + 1 / (2 * N)
  let b : ℝ := if k = n then 1 else (2 * (k + 1) - N) / N - 1 / (2 * N)
  ((a + s * (b - a) : ℝ) : ℂ)

variable [Finite L]

def homSpace (V : ModularFunctor L) (Q : ∀ n, StandardSurface (n + 1)) (x : L) (l : List L) :
    ModuleCat.{0} ℂ :=
  V.space (homSurface Q x l)

abbrev SqrtS (V : ModularFunctor.WithDuality L) : Type :=
  {k : L → ℂ // (∀ a, k a ^ 2 = V.duality.S a) ∧ ∀ a, k (dual a) = k a}

abbrev CouponLabel (V : ModularFunctor L) (Q : ∀ n, StandardSurface (n + 1)) (l₁ l₂ : List L) :
    Type :=
  ∀ x, V.homSpace Q x l₁ →ₗ[ℂ] V.homSpace Q x l₂

def homOfVector (V : ModularFunctor.WithDuality L) (k : SqrtS V) {Y : LabeledExtendedSurface L} {E : Type}
    [AddCommGroup E] [Module ℂ E] (ζ : V.space Y.reverse ⊗[ℂ] E) : V.space Y →ₗ[ℂ] E :=
  (TensorProduct.lid ℂ E).toLinearMap ∘ₗ (LinearMap.rTensorHom E).flip ζ ∘ₗ
    renormalizedPairing V k Y

def divideBy {M : Type} [AddCommGroup M] [Module ℂ M] (β : M) : M →ₗ[ℂ] ℂ :=
  open scoped Classical in if h : ∃ φ : Module.Dual ℂ M, φ β = 1 then h.choose else 0

end ModularFunctor

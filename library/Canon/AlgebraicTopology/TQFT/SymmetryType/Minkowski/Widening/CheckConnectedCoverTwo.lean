import Canon.AlgebraicTopology.TQFT.SymmetryType.Minkowski
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

namespace Minkowski

open Matrix

/-- In spacetime dimension `2` the identity component of `I_{1,1}` has no connected two-sheeted
covering group: for every topological group `G` and every surjective covering homomorphism
`G → (I_{1,1})₀` whose kernel has two elements, `G` is not connected. The identity component is
the image of the contractible space `ℝ^{1,1} × ℝ` under `(x, t) ↦ (x, L t)`, where `L t` is the
boost with diagonal entries `√(1 + t²)` and off-diagonal entries `t`, and this map has a
continuous right inverse; so the cover has a continuous section, and on a connected `G` that
section would make the cover injective, against its kernel of order two.
Catalogue: qt-def-poincar-group. -/
theorem not_connectedSpace_of_isCoveringMap_identityComponent_two {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (f : G →* identityComponent 2)
    (hf : Function.Surjective f) (hcov : IsCoveringMap f) (hker : Nat.card f.ker = 2) :
    ¬ ConnectedSpace G := by
  intro hG
  have hform : ∀ w : Space 2, form 2 w = w 0 * w 0 - w 1 * w 1 := fun w => by
    simp only [form, pairing, LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    ring
  have hent : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ v, form 2 (M *ᵥ v) = form 2 v) →
      M 0 0 * M 0 0 - M 1 0 * M 1 0 = 1 ∧ M 1 1 * M 1 1 - M 0 1 * M 0 1 = 1 ∧
        M 0 0 * M 0 1 = M 1 0 * M 1 1 := by
    intro M hM
    have hv : ∀ x y : ℝ, (M 0 0 * x + M 0 1 * y) * (M 0 0 * x + M 0 1 * y) -
        (M 1 0 * x + M 1 1 * y) * (M 1 0 * x + M 1 1 * y) = x * x - y * y := by
      intro x y
      have e0 : (M *ᵥ ![x, y]) 0 = M 0 0 * x + M 0 1 * y := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have e1 : (M *ᵥ ![x, y]) 1 = M 1 0 * x + M 1 1 * y := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h := hM ![x, y]
      rw [hform, hform, e0, e1] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      linear_combination h
    have h1 := hv 1 0
    have h2 := hv 0 1
    have h3 := hv 1 1
    refine ⟨by linear_combination h1, by linear_combination (-1 : ℝ) * h2, ?_⟩
    linear_combination (h3 - h1 - h2) / 2
  have hmat : Continuous fun A : lorentzGroup 2 =>
      ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) :=
    Units.continuous_val.comp continuous_subtype_val
  have hconn : ∀ d : lorentzGroup 2 → ℝ, Continuous d → (∀ B, d B ≠ 0) → d 1 = 1 →
      ∀ A ∈ connectedComponent (1 : lorentzGroup 2), 0 < d A := by
    intro d hd hne h1 A hA
    by_contra hneg
    rw [not_lt] at hneg
    have hpc := (isPreconnected_connectedComponent (x := (1 : lorentzGroup 2))).image d
      hd.continuousOn
    obtain ⟨B, -, hB⟩ :=
      hpc.Icc_subset ⟨A, hA, rfl⟩ ⟨1, mem_connectedComponent, h1⟩ ⟨hneg, zero_le_one⟩
    exact hne B hB
  obtain ⟨L, hL⟩ : ∃ L : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ∀ t, L t = !![√(1 + t * t), t; t, √(1 + t * t)] := ⟨_, fun _ => rfl⟩
  obtain ⟨Li, hLi⟩ : ∃ Li : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      ∀ t, Li t = !![√(1 + t * t), -t; -t, √(1 + t * t)] := ⟨_, fun _ => rfl⟩
  have key : ∀ a b c d : ℝ, 0 < a → 0 < d → a * a - c * c = 1 → d * d - b * b = 1 →
      a * b = c * d → a = √(1 + c * c) ∧ b = c ∧ d = √(1 + c * c) := by
    intro a b c d ha hd h1 h2 h3
    have hb2 : b * b = c * c := by
      linear_combination (a * b + c * d) * h3 - b * b * h1 + c * c * h2
    have hbc : b = c := by
      have hprod : (b - c) * (b + c) = 0 := by linear_combination hb2
      rcases mul_eq_zero.mp hprod with h | h
      · linarith
      · have hc : c * (a + d) = 0 := by linear_combination a * h - h3
        rcases mul_eq_zero.mp hc with hc0 | hc0
        · linarith
        · linarith
    refine ⟨?_, hbc, ?_⟩
    · exact ((Real.sqrt_eq_iff_mul_self_eq_of_pos ha).mpr (by linarith)).symm
    · rw [hbc] at h2
      exact ((Real.sqrt_eq_iff_mul_self_eq_of_pos hd).mpr (by linarith)).symm
  have hchar : ∀ A ∈ connectedComponent (1 : lorentzGroup 2),
      ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        L (((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
    intro A hA
    obtain ⟨h1, h2, h3⟩ := hent ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) A.2
    have ha : 0 < ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
      refine hconn (fun B => ((B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
        (hmat.matrix_elem 0 0) (fun B hB => ?_) (by simp) A hA
      obtain ⟨k1, -, -⟩ := hent ((B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) B.2
      rw [hB] at k1
      nlinarith [mul_self_nonneg (((B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0)]
    have hd : 0 < ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
      refine hconn (fun B => ((B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
        (hmat.matrix_elem 1 1) (fun B hB => ?_) (by simp) A hA
      obtain ⟨-, k2, -⟩ := hent ((B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) B.2
      rw [hB] at k2
      nlinarith [mul_self_nonneg (((B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1)]
    obtain ⟨ka, kb, kd⟩ := key _ _ _ _ ha hd h1 h2 h3
    rw [hL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ka, kb, kd]
  have hs : ∀ t : ℝ, √(1 + t * t) * √(1 + t * t) = 1 + t * t := fun t =>
    Real.mul_self_sqrt (by nlinarith [mul_self_nonneg t])
  have hLLi : ∀ t, L t * Li t = 1 := by
    intro t
    rw [hL, hLi]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination hs t
  have hLiL : ∀ t, Li t * L t = 1 := by
    intro t
    rw [hL, hLi]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination hs t
  have hLlor : ∀ t (v : Space 2), form 2 (L t *ᵥ v) = form 2 v := by
    intro t v
    rw [hform, hform, hL]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (v 0 * v 0 - v 1 * v 1) * hs t
  obtain ⟨Lel, hLel, hLeli⟩ : ∃ Lel : ℝ → lorentzGroup 2,
      (∀ t, ((Lel t : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = L t) ∧
      ∀ t, ((((Lel t : GL (Fin 2) ℝ))⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Li t :=
    ⟨fun t => ⟨⟨L t, Li t, hLLi t, hLiL t⟩, hLlor t⟩, fun _ => rfl, fun _ => rfl⟩
  have hLc : Continuous L := by
    rw [show L = fun t => !![√(1 + t * t), t; t, √(1 + t * t)] from funext hL]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hLic : Continuous Li := by
    rw [show Li = fun t => !![√(1 + t * t), -t; -t, √(1 + t * t)] from funext hLi]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hLelc : Continuous Lel := by
    refine continuous_induced_rng.mpr (Units.continuous_iff.mpr ⟨?_, ?_⟩)
    · have : (Units.val ∘ Subtype.val ∘ Lel) = L := funext hLel
      rw [this]
      exact hLc
    · have : (fun t => ((((Lel t : GL (Fin 2) ℝ))⁻¹ : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ)) = Li := funext hLeli
      exact this ▸ hLic
  have hLel0 : Lel 0 = 1 := by
    refine Subtype.ext (Units.ext ?_)
    rw [hLel, hL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hLelcomp : ∀ t, Lel t ∈ connectedComponent (1 : lorentzGroup 2) := fun t =>
    (isPreconnected_range hLelc).subset_connectedComponent ⟨0, hLel0⟩ ⟨t, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Space 2 × ℝ → identityComponent 2,
      ∀ a, (φ a : IsometryGroup 2) = ⟨Multiplicative.ofAdd a.1, Lel a.2⟩ :=
    ⟨fun a => ⟨⟨Multiplicative.ofAdd a.1, Lel a.2⟩, hLelcomp a.2⟩, fun _ => rfl⟩
  have hφc : Continuous φ := by
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
    have : ((fun g : IsometryGroup 2 => (g.left.toAdd, g.right)) ∘ Subtype.val ∘ φ) =
        fun a => (a.1, Lel a.2) := funext fun a => by
      simp only [Function.comp_apply, hφ, toAdd_ofAdd]
    rw [this]
    exact continuous_fst.prodMk (hLelc.comp continuous_snd)
  let ψ : identityComponent 2 → Space 2 × ℝ := fun g =>
    ((g : IsometryGroup 2).left.toAdd,
      (((g : IsometryGroup 2).right : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0)
  have hψc : Continuous ψ := by
    have hi : Topology.IsInducing fun g : IsometryGroup 2 => (g.left.toAdd, g.right) := ⟨rfl⟩
    have hl : Continuous fun g : IsometryGroup 2 => g.left.toAdd :=
      continuous_fst.comp hi.continuous
    have hr : Continuous fun g : IsometryGroup 2 => g.right :=
      continuous_snd.comp hi.continuous
    exact (hl.comp continuous_subtype_val).prodMk
      ((hmat.comp (hr.comp continuous_subtype_val)).matrix_elem 1 0)
  have hφψ : ∀ g, φ (ψ g) = g := by
    intro g
    have hg : (g : IsometryGroup 2).right ∈ connectedComponent (1 : lorentzGroup 2) := g.2
    apply Subtype.ext
    rw [hφ]
    refine SemidirectProduct.ext rfl (Subtype.ext (Units.ext ?_))
    rw [hLel]
    exact (hchar _ hg).symm
  obtain ⟨e₀, he₀⟩ := hf (φ 0)
  obtain ⟨F, ⟨-, hFp⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    (⟨φ, hφc⟩ : C(Space 2 × ℝ, identityComponent 2)) 0 e₀ he₀
  let s : identityComponent 2 → G := fun x => F (ψ x)
  have hsc : Continuous s := F.continuous.comp hψc
  have hsec : ∀ x, f (s x) = x := fun x => (congrFun hFp (ψ x)).trans (hφψ x)
  have heq : (id : G → G) = s ∘ f := by
    refine hcov.eq_of_comp_eq continuous_id (hsc.comp hcov.continuous) ?_ (s 1) ?_
    · funext g
      exact (hsec (f g)).symm
    · exact (congrArg s (hsec 1)).symm
  have hinj : Function.Injective f := fun a b hab =>
    calc a = s (f a) := congrFun heq a
      _ = s (f b) := by rw [hab]
      _ = b := (congrFun heq b).symm
  have hk : f.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).mpr hinj
  rw [hk, Subgroup.card_bot] at hker
  exact absurd hker (by norm_num)

end Minkowski

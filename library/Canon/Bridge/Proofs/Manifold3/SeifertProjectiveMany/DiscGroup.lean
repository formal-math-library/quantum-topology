/-
Homomorphisms of the group of a product over a punctured plane with solid tori at the punctures.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertSphere.EndLoops
import Canon.Lemmas.FundamentalGroup.SolidTori
import Mathlib.GroupTheory.NoncommCoprod

/-!
# A product over a punctured plane filled at the punctures

A space which is the product of the plane without `0, 1, …, n - 1` and the circle, filled by a
solid torus at every puncture, has a homomorphism of its fundamental group for each solution of
the relations of the meridians.  Its values on the fibre, on a horizontal circle round all
punctures and on one fixed class are given.

## Main result

* `Manifold3.exists_monoidHom_of_disc`.
-/

open Set Function Topology FundamentalGroup
open Canon.AxisPunctures (complement base lasso endWord endPoint bijective_lift_lasso prod_lasso)

noncomputable section

namespace Manifold3

universe v

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- **The homomorphisms over a disc.**  In a product over the punctured plane filled by solid
tori let `μ` be a circle round all punctures.  For every central `H` and every solution `Y` of
the relations of the meridians some homomorphism takes the fibre to `H`, the horizontal lift of
`μ` to the product of the `Y k`, and a fixed class to a conjugate of `Y i * Y j`. -/
theorem exists_monoidHom_of_disc (pr : C(X, ℂ))
    (e : (pr ⁻¹' complement n : Set X) ≃ₜ complement n × Circle)
    (he : ∀ x, ((e x).1 : ℂ) = pr x.1) {φ : Fin n → ℂ × Circle → X}
    (hφ : ∀ k, IsOpenEmbedding (φ k))
    (hoff : ∀ k a, φ k a ∈ pr ⁻¹' complement n ↔ a.1 ≠ 0)
    (hdisj : Pairwise fun k m => range (φ k) ∩ range (φ m) ⊆ pr ⁻¹' complement n)
    (hcov : pr ⁻¹' complement n ∪ ⋃ k, range (φ k) = univ) {q : Fin n → ℕ}
    {r : Fin n → ℝ} (hr : ∀ k, 0 < r k) (hrn : ∀ k, r k * (n + 4) ≤ 1)
    (μb : Fin n → C(Circle, complement n))
    (hμb : ∀ k (t : ℝ), (μb k (Circle.exp (2 * Real.pi * t))).1 = endPoint (some k) (r k) t)
    (hmer : ∀ k (u : Circle), pr (φ k ((u : ℂ), 1)) = (μb k (u ^ q k) : ℂ))
    {R : ℝ} (hR : 0 < R) (hRn : R * (n + 4) ≤ 1) (μ : C(Circle, complement n))
    (hμ : ∀ t : ℝ, (μ (Circle.exp (2 * Real.pi * t))).1 = endPoint (n := n) none R t)
    (i j : Fin n) :
    ∃ a₀ : FundamentalGroup X (e.symm (μ 1, 1)).1,
      ∀ {G : Type v} [Group G] (H : G), (∀ g, Commute H g) → ∀ Y : Fin n → G,
        (∀ k, Y k ^ q k * H ^ Circle.degree ⟨fun u => (e (meridianIn (hφ k).continuous (hoff k)
          u)).2, continuous_snd.comp (e.continuous.comp (map_continuous _))⟩ = 1) →
        ∃ θ : FundamentalGroup X (e.symm (μ 1, 1)).1 →* G,
          θ (FundamentalGroup.map ((⟨Subtype.val, continuous_subtype_val⟩ :
              C((pr ⁻¹' complement n : Set X), X)).comp
            ((e.symm : C(complement n × Circle, _)).comp (sliceRight (μ 1)))) 1
              (circleClass (ContinuousMap.id Circle))) = H ∧
          θ (FundamentalGroup.map ((⟨Subtype.val, continuous_subtype_val⟩ :
              C((pr ⁻¹' complement n : Set X), X)).comp
            ((e.symm : C(complement n × Circle, _)).comp ((sliceLeft 1).comp μ))) 1
              (circleClass (ContinuousMap.id Circle))) = (List.ofFn Y).prod ∧
          ∃ g, θ a₀ = g * (Y i * Y j) * g⁻¹ := by
  have hU : IsOpen (pr ⁻¹' complement n : Set X) :=
    Canon.AxisPunctures.isOpen_complement.preimage pr.continuous
  let inc : C((pr ⁻¹' complement n : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let eS : C(complement n × Circle, (pr ⁻¹' complement n : Set X)) := e.symm
  have : PathConnectedSpace (complement n) := by
    refine isPathConnected_iff_pathConnectedSpace.1 ?_
    have : complement n = (range fun k : Fin n => ((k : ℕ) : ℂ))ᶜ := by
      ext z
      simp [complement, eq_comm]
    rw [this]
    exact (finite_range _).countable.isPathConnected_compl_of_one_lt_rank (by simp)
  have : PathConnectedSpace (pr ⁻¹' complement n : Set X) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  let x₀ : (pr ⁻¹' complement n : Set X) := eS (μ 1, 1)
  let P₁ : C((pr ⁻¹' complement n : Set X), complement n) :=
    ⟨fun x => (e x).1, continuous_fst.comp e.continuous⟩
  let P₂ : C((pr ⁻¹' complement n : Set X), Circle) :=
    ⟨fun x => (e x).2, continuous_snd.comp e.continuous⟩
  have hb₁ : P₁ x₀ = μ 1 := by simp [P₁, eS, x₀]
  have hb₂ : P₂ x₀ = 1 := by simp [P₂, eS, x₀]
  let E : FundamentalGroup (pr ⁻¹' complement n : Set X) x₀ →*
      FundamentalGroup (complement n) (μ 1) × FundamentalGroup Circle 1 :=
    (mapOfEq P₁ hb₁).prod (mapOfEq P₂ hb₂)
  have hES : ∀ a, E (FundamentalGroup.map eS (μ 1, 1) a) = prodMulEquiv (μ 1) (1 : Circle) a := by
    intro a
    induction a using Quotient.inductionOn with | _ l => ?_
    refine Prod.ext ((mapOfEq_mk P₁ hb₁ (l.map eS.continuous)).trans ?_)
      ((mapOfEq_mk P₂ hb₂ (l.map eS.continuous)).trans ?_) <;>
    exact congrArg (fun z => fromPath (Path.Homotopic.Quotient.mk z))
      (Path.ext (funext fun t => by simp [P₁, P₂, eS]))
  let gen : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have hgen : Circle.fundamentalGroupEquiv 1 gen = Multiplicative.ofAdd 1 :=
    Circle.fundamentalGroupEquiv_circleClass_id
  -- to the base point below the axis
  let c : Path (μ 1) (base n) := PathConnectedSpace.somePath _ _
  let Tr := fundamentalGroupMulEquivOfPath c
  obtain ⟨g₀, hg₀⟩ := exists_transport_endCircle_eq_conj none hR hRn μ hμ c gen
  rw [hgen, toAdd_ofAdd, zpow_one] at hg₀
  obtain ⟨-, hext⟩ := surjective_and_exists_monoidHom_of_solidTori hU hφ hoff hdisj hcov x₀
  refine ⟨FundamentalGroup.map inc x₀ (FundamentalGroup.map eS (μ 1, 1)
    (FundamentalGroup.map (sliceLeft 1) (μ 1) (Tr.symm (lasso n i * lasso n j)))), ?_⟩
  intro G _ H hH Y hY
  let L := MulEquiv.ofBijective _ (bijective_lift_lasso n)
  let χ : FundamentalGroup (complement n) (base n) →* G :=
    (FreeGroup.lift Y).comp L.symm.toMonoidHom
  have hχ : ∀ k, χ (lasso n k) = Y k := fun k => by
    have : L.symm (lasso n k) = FreeGroup.of k := L.injective (by simp [L])
    simp [χ, this]
  let χ₀ : FundamentalGroup (complement n) (μ 1) →* G :=
    (MulAut.conj (χ g₀)⁻¹).toMonoidHom.comp (χ.comp Tr.toMonoidHom)
  have hχ₀ : ∀ a, χ₀ a = (χ g₀)⁻¹ * χ (Tr a) * χ g₀ := fun a => by simp [χ₀]
  let η : FundamentalGroup Circle 1 →* G :=
    (zpowersHom G H).comp (Circle.fundamentalGroupEquiv 1).toMonoidHom
  let Θ : FundamentalGroup (pr ⁻¹' complement n : Set X) x₀ →* G :=
    (χ₀.noncommCoprod η fun a z => ((hH _).zpow_left _).symm).comp E
  have hΘ : ∀ a, Θ a = χ₀ (E a).1 * H ^ (Circle.fundamentalGroupEquiv 1 (E a).2).toAdd :=
    fun a => rfl
  have hΘE : ∀ {a v}, E a = v →
      Θ a = χ₀ v.1 * H ^ (Circle.fundamentalGroupEquiv 1 v.2).toAdd := fun {a v} h => by
    rw [hΘ, h]
  have hkill : ∀ k (d : Path (meridianIn (hφ k).continuous (hoff k) 1) x₀)
      (β : FundamentalGroup Circle 1), Θ (fundamentalGroupMulEquivOfPath d
        (FundamentalGroup.map (meridianIn (hφ k).continuous (hoff k)) 1 β)) = 1 := by
    intro k d β
    let m := meridianIn (hφ k).continuous (hoff k)
    let w : C(Circle, Circle) :=
      ⟨fun u => (e (m u)).2, continuous_snd.comp (e.continuous.comp (map_continuous _))⟩
    have h₁ : P₁.comp m = (μb k).comp (Circle.zpowMap (q k)) := by
      ext1 u
      refine Subtype.ext ((he _).trans ?_)
      show pr (φ k ((u : ℂ), 1)) = (μb k (u ^ (q k : ℤ)) : ℂ)
      rw [zpow_natCast]
      exact hmer k u
    obtain ⟨c₁, hc₁⟩ := exists_mapOfEq_transport_eq P₁ h₁ hb₁ d
    obtain ⟨c₂, hc₂⟩ := exists_mapOfEq_transport_eq P₂ (show P₂.comp m = w from rfl) hb₂ d
    obtain ⟨a, ha⟩ := exists_transport_endCircle_zpow_eq_conj (some k) (hr k) (hrn k) (μb k)
      (hμb k) (q k) (c₁.trans c) β
    rw [fundamentalGroupMulEquivOfPath_trans] at ha
    have e1 : χ₀ (E (fundamentalGroupMulEquivOfPath d (FundamentalGroup.map m 1 β))).1 =
        (χ g₀)⁻¹ * (χ a * Y k ^ ((q k : ℤ) * (Circle.fundamentalGroupEquiv 1 β).toAdd) *
          (χ a)⁻¹) * χ g₀ := by
      refine (congrArg χ₀ (hc₁ β)).trans ((hχ₀ _).trans ?_)
      refine congrArg (fun z => (χ g₀)⁻¹ * z * χ g₀) ((congrArg χ ha).trans ?_)
      rw [map_mul, map_mul, map_inv, map_zpow, show endWord (some k) = lasso n k from rfl, hχ]
    have e2 : (Circle.fundamentalGroupEquiv 1
        (E (fundamentalGroupMulEquivOfPath d (FundamentalGroup.map m 1 β))).2).toAdd =
        Circle.degree w * (Circle.fundamentalGroupEquiv 1 β).toAdd := by
      refine (congrArg (fun z => (Circle.fundamentalGroupEquiv 1 z).toAdd) (hc₂ β)).trans ?_
      rw [Circle.fundamentalGroupEquiv_mulEquivOfPath, Circle.fundamentalGroupEquiv_map,
        toAdd_zpow, smul_eq_mul]
    refine (hΘ _).trans ((congrArg₂ (fun a b => a * H ^ b) e1 e2).trans ?_)
    show _ * H ^ (Circle.degree w * _) = 1
    generalize (Circle.fundamentalGroupEquiv 1 β).toAdd = t
    have h1 : Y k ^ ((q k : ℤ) * t) * H ^ (Circle.degree w * t) = 1 := by
      rw [zpow_mul, zpow_mul, zpow_natCast, ← ((hH _).zpow_left _).symm.mul_zpow, hY k, one_zpow]
    have h2 : ∀ z, Commute z (H ^ (Circle.degree w * t)) := fun z => ((hH z).zpow_left _).symm
    rw [mul_assoc _ (χ g₀), (h2 (χ g₀)).eq, ← mul_assoc _ (H ^ (_ : ℤ)) (χ g₀),
      mul_assoc (χ g₀)⁻¹ _ (H ^ (_ : ℤ)), mul_assoc (χ a * _) (χ a)⁻¹, (h2 (χ a)⁻¹).eq,
      ← mul_assoc (χ a * _), mul_assoc (χ a) _ (H ^ (_ : ℤ)), h1, mul_one, mul_inv_cancel,
      mul_one, inv_mul_cancel]
  obtain ⟨θ, hθ⟩ := hext Θ (fun k => PathConnectedSpace.somePath _ _) fun k β => hkill k _ β
  refine ⟨θ, ?_, ?_, χ g₀⁻¹, ?_⟩
  · have h : E (FundamentalGroup.map (eS.comp (sliceRight (μ 1))) 1 gen) = (1, gen) :=
      ((congrArg E (map_comp_apply eS _ 1 gen)).trans (hES _)).trans (prodMulEquiv_map_inr _ _ _)
    refine (congrArg θ (map_comp_apply inc (eS.comp (sliceRight (μ 1))) 1 gen)).trans
      ((hθ _).trans ?_)
    refine (hΘE h).trans ?_
    simp only [map_one, one_mul, hgen, toAdd_ofAdd, zpow_one]
  · have h : E (FundamentalGroup.map (eS.comp ((sliceLeft 1).comp μ)) 1 gen) =
        (FundamentalGroup.map μ 1 gen, 1) :=
      ((congrArg E ((map_comp_apply eS _ 1 gen).trans
        (congrArg _ (map_comp_apply (sliceLeft 1) μ 1 gen)))).trans (hES _)).trans
        (prodMulEquiv_map_inl _ _ _)
    refine (congrArg θ (map_comp_apply inc (eS.comp ((sliceLeft 1).comp μ)) 1 gen)).trans
      ((hθ _).trans ?_)
    refine (hΘE h).trans ?_
    simp only [map_one, toAdd_one, zpow_zero, mul_one, hχ₀]
    have h' : χ (Tr (FundamentalGroup.map μ 1 gen)) = χ g₀ * (List.ofFn Y).prod * (χ g₀)⁻¹ := by
      refine (congrArg χ hg₀).trans ?_
      rw [map_mul, map_mul, map_inv, show endWord (n := n) none = _ from (prod_lasso n).symm,
        map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, hχ]
    rw [h']
    group
  · refine (hθ _).trans ?_
    refine (hΘE ((hES _).trans (prodMulEquiv_map_inl _ _ _))).trans ?_
    simp only [map_one, toAdd_one, zpow_zero, mul_one, hχ₀, MulEquiv.apply_symm_apply, map_mul,
      hχ, map_inv, inv_inv]

end Manifold3

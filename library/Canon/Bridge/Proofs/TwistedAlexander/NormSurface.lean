/-
A connected π₁-injective surface of least complexity for a class with torsion module.
-/
import Canon.Bridge.Proofs.Surface.CompressedComponent
import Canon.Bridge.Proofs.TwistedAlexander.SurfaceComponent
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Lemmas.Surface.ChiMinus
import Canon.Manifold3.ThurstonNorm.Proofs.RegularLevel
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothDualSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.NotInjectiveStep

/-!
# A connected surface of least complexity

Let `φ` be a non-trivial class of a compact oriented 3-manifold whose untwisted Alexander module
is torsion, and `S` a smooth dual surface of least complexity.  A component of `S` that does not
separate carries the class; while it is compressible, compressing raises the Euler characteristic
by two and leaves at most two components, so a component that carries the class is no more
complex.  This ends in a connected π₁-injective surface with connected complement, off which the
class vanishes, whose complexity is at most the Thurston norm.

## Main results

* `Circle.nonempty_labelling`: the complement of a fibre is labelled through the class of the map.
* `TwistedAlexanderB.exists_injective_surface_le_norm`: the surface.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff LaurentPolynomial
open Path.Homotopic.Quotient renaming mk → qmk

namespace Circle

/-- The circle without one point has an argument between `-2π` and `0`. -/
theorem exists_log_of_ne_one {X : Type*} [TopologicalSpace X] (f : C(X, Circle))
    (hf : ∀ x, f x ≠ 1) :
    ∃ F : C(X, ℝ), ∀ x, Circle.exp (F x) = f x ∧ F x ∈ Ioo (-(2 * Real.pi)) 0 := by
  let k : X → ℂ := fun x => ((f x * Circle.exp Real.pi : Circle) : ℂ)
  have hk : ∀ x, k x ∈ Complex.slitPlane := by
    intro x
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro hle
    obtain ⟨hre, him⟩ := Complex.nonpos_iff.1 hle
    have hn : (k x).re * (k x).re + (k x).im * (k x).im = 1 := by
      rw [← Complex.normSq_apply]; exact Circle.normSq_coe _
    have hre1 : (k x).re = -1 := by rw [him] at hn; nlinarith
    refine hf x (Circle.ext ?_)
    have h1 : k x = -1 := Complex.ext (by simp [hre1]) (by simp [him])
    simp only [k, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, mul_neg, mul_one] at h1
    simpa using h1
  refine ⟨⟨fun x => Complex.arg (k x) - Real.pi, Continuous.sub (continuous_iff_continuousAt.2
    fun x => (Complex.continuousAt_arg (hk x)).comp
      (by fun_prop : Continuous k).continuousAt) continuous_const⟩, fun x => ⟨?_, ?_, ?_⟩⟩
  rotate_left
  · show -(2 * Real.pi) < Complex.arg (k x) - Real.pi
    linarith [Complex.neg_pi_lt_arg (k x)]
  · show Complex.arg (k x) - Real.pi < 0
    linarith [lt_of_le_of_ne (Complex.arg_le_pi (k x)) (Complex.mem_slitPlane_iff_arg.1 (hk x)).1]
  show Circle.exp (Complex.arg (k x) - Real.pi) = f x
  rw [Circle.exp_sub, Circle.exp_arg, mul_div_assoc, div_self', mul_one]

open Canon in
/-- A set on which a map to the circle misses one is labelled through the class of the map. -/
theorem nonempty_labelling {N : Type*} [TopologicalSpace N] {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (f : C(N, Circle))
    (hφ : ∀ γ, windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) {W : Set N}
    (hW : ∀ x ∈ W, f x ≠ 1) : Nonempty (Labelling (fun g (n : ℤ) => (φ g).toAdd + n) W) := by
  refine TwistedAlexanderB.exists_labelling_of_stabilizer_le_ker fun v g hg => ?_
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨l, rfl⟩ := (Piece.smul_mk_eq_iff g hx γ).1 (MulAction.mem_stabilizer_iff.1 hg)
  obtain ⟨F, hF⟩ := exists_log_of_ne_one (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N)))
    fun y => hW y y.2
  have hw : ∀ z (δ : FundamentalGroup Circle z), windingNumber z δ = fundamentalGroupEquiv z δ :=
    ofAdd_round_monodromy_exp
  have hkey : ∀ z : FundamentalGroup N x, windingNumber (f x₀) (FundamentalGroup.map f x₀
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm z)) =
      windingNumber (f x) (FundamentalGroup.map f x z) := by
    intro z
    obtain ⟨δ, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).surjective z
    rw [MulEquiv.symm_apply_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hw, hw,
      fundamentalGroupEquiv_mulEquivOfPath]
  rw [MonoidHom.mem_ker, ← hφ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  refine (hkey _).trans ((congrArg _ (FundamentalGroup.map_comp_apply f
    (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N)) ⟨x, hx⟩ l).symm).trans ?_)
  exact (congrArg _ (map_eq_one_of_lift _ F (fun y => (hF y).1) _ l)).trans (map_one _)

end Circle

namespace TwistedAlexanderB

open Canon

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}
  {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}

/-- **Compressing to a connected π₁-injective surface.**  The surface found is connected, does not
separate, is π₁-injective, the class vanishes off it and it is no more complex than the components
of the given one. -/
theorem exists_injective_surface_le (o : Manifold.Orientation (𝓡∂ 3) N) (hφ : φ ≠ 1)
    {r : ℤ[T;T⁻¹]} (hr : r ≠ 0)
    (hH : ∀ z : groupHomology (Rep.of (regularRep ℤ φ
      (1 : FundamentalGroup N x₀ →* PUnit.{1}))) 1, r • z = 0)
    {S : Set N} (hS : IsSmoothTwoSidedSurface S)
    (L : Labelling (fun g (n : ℤ) => (φ g).toAdd + n) Sᶜ) {c : ℕ}
    (hc : ∀ x ∈ S, ∀ a : ℤ, HasEulerChar (connectedComponentIn S x) a → -a ≤ c) :
    ∃ C : Set N, IsSmoothTwoSidedSurface C ∧ IsConnected C ∧ IsPi1Injective C ∧
      IsPathConnected Cᶜ ∧ Nonempty (Labelling (fun g (n : ℤ) => (φ g).toAdd + n) Cᶜ) ∧
      ∃ a : ℤ, HasEulerChar C a ∧ -a ≤ c := by
  induction hm : surfaceMeasure S using WellFoundedLT.induction generalizing S with
  | _ m ih =>
    obtain ⟨x, hx, hcompl, ⟨L'⟩⟩ := exists_component_labelling hφ hr hH hS L
    set C := connectedComponentIn S x
    have hCs : IsSmoothTwoSidedSurface C := hS.component x
    have hCc : IsConnected C := isConnected_connectedComponentIn_iff.2 hx
    have hle : surfaceMeasure C ≤ surfaceMeasure S := by
      by_cases he : S ⊆ C
      · exact le_of_eq (congrArg surfaceMeasure
          (Subset.antisymm (connectedComponentIn_subset S x) he))
      · obtain ⟨z, hzS, hzC⟩ := not_subset.1 he
        have h := (hS.surfaceMeasure_diff_lt_of_isClosed (D := S \ C) (hS.isClosed_component x).2
          (by rw [Set.sdiff_sdiff_right_self]; exact hS.1.inter (hS.isClosed_component x).1)
          ⟨z, hzS, hzS, hzC⟩).2.le
        rwa [Set.sdiff_sdiff_right_self,
          inter_eq_right.2 (connectedComponentIn_subset S x)] at h
    obtain ⟨a, ha, -⟩ := hCs.exists_hasEulerChar o hCc
    by_cases hinj : IsPi1Injective C
    · exact ⟨C, hCs, hCc, hinj, hcompl, ⟨L'⟩, a, ha, hc x hx a ha⟩
    obtain ⟨e, he, hC', hlt⟩ := hCs.exists_compressionChart_of_not_isPi1Injective hinj
    obtain ⟨L''⟩ := he.nonempty_labelling_compl L'
    refine ih _ (hm ▸ hlt.trans_le hle) hC' L'' (fun y hy b hb => ?_) rfl
    exact (he.neg_eulerChar_component_le o hCs hCc hC' ha hy hb).trans (hc x hx a ha)

/-- **A connected π₁-injective surface within the norm.**  A non-trivial class with torsion
untwisted module has a connected π₁-injective smooth surface with path connected complement, off
which the class vanishes, whose complexity is at most the norm. -/
theorem exists_injective_surface_le_norm (o : Manifold.Orientation (𝓡∂ 3) N) (hφ : φ ≠ 1)
    {r : ℤ[T;T⁻¹]} (hr : r ≠ 0)
    (hH : ∀ z : groupHomology (Rep.of (regularRep ℤ φ
      (1 : FundamentalGroup N x₀ →* PUnit.{1}))) 1, r • z = 0)
    {m : ℕ} (hm : Manifold3.thurstonNormOfHom φ = m) :
    ∃ C : Set N, IsSmoothTwoSidedSurface C ∧ IsConnected C ∧ IsPi1Injective C ∧
      IsPathConnected Cᶜ ∧ Nonempty (Labelling (fun g (n : ℤ) => (φ g).toAdd + n) Cᶜ) ∧
      ∃ g n : ℕ, Surface.IsOfType C g n 0 ∧ Surface.chiMinusOfType g n ≤ m := by
  obtain ⟨S, c, hS, hcS, hcm⟩ : ∃ (S : Set N) (c : ℕ),
      Manifold3.IsDualSurface φ S ∧ Surface.HasChiMinus S c ∧ c ≤ m := by
    by_contra! h
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ Manifold3.thurstonNormOfHom φ :=
      le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => by
        exact_mod_cast (h S c hS hc : m + 1 ≤ c)
    rw [hm] at hle
    exact absurd (show m + 1 ≤ m by exact_mod_cast hle) (by omega)
  obtain ⟨f, hf, hreg, hwind, -, hchi⟩ := hS.exists_smooth hcS
  have hsurf : IsSmoothTwoSidedSurface (f ⁻¹' {1}) :=
    Circle.isSmoothTwoSidedSurface_fibre hf 1 fun x hx => by
      obtain ⟨v, hv0, hv⟩ := hreg x hx
      exact ⟨v, hv0, by rwa [Manifold3.angularSpeed_eq_mfderiv_im hx]⟩
  obtain ⟨L⟩ := Circle.nonempty_labelling f hwind (W := (f ⁻¹' {1})ᶜ) fun x hx => hx
  obtain ⟨C, hC, hCc, hinj, hcompl, hL, a, ha, hac⟩ := exists_injective_surface_le o hφ hr hH hsurf L
    (c := m) fun x hx a ha => by
      obtain ⟨k, K, g, n, hopen, hdisj, hcover, htype, rfl⟩ := hchi
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ (⟨x, hx⟩ : f ⁻¹' {1}))
      have := hsurf.locallyConnectedSpace
      have hclopen : IsClopen (K j) := by
        refine ⟨⟨?_⟩, hopen j⟩
        rw [show (K j)ᶜ = ⋃ (i) (_ : i ≠ j), K i by
          ext y
          simp only [mem_compl_iff, mem_iUnion, exists_prop]
          refine ⟨fun hy => ?_, fun ⟨i, hij, hi⟩ hy => disjoint_left.1 (hdisj hij) hi hy⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ y)
          exact ⟨i, fun h => hy (h ▸ hi), hi⟩]
        exact isOpen_biUnion fun i _ => hopen i
      have hconn : IsPreconnected (K j) := by
        rw [isPreconnected_iff_preconnectedSpace]
        exact (htype j).connectedSpace.toPreconnectedSpace
      have hK : connectedComponentIn (f ⁻¹' {1}) x = Subtype.val '' K j := by
        rw [connectedComponentIn_eq_image hx]
        exact congrArg _ (Subset.antisymm
          (hclopen.connectedComponent_subset hj) (hconn.subset_connectedComponent hj))
      have hχ : HasEulerChar (connectedComponentIn (f ⁻¹' {1}) x)
          (2 - 2 * (g j : ℤ) - n j) :=
        (htype j).hasEulerChar.of_homeomorph
          ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hK.symm))
      have hj : Surface.chiMinusOfType (g j) (n j) ≤ m :=
        (Finset.single_le_sum (f := fun i => Surface.chiMinusOfType (g i) (n i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hcm
      rw [ha.unique hχ]
      simp only [Surface.chiMinusOfType] at hj
      omega
  obtain ⟨g, n, htype⟩ := hC.exists_isOfType o hCc
  refine ⟨C, hC, hCc, hinj, hcompl, hL, g, n, htype, ?_⟩
  have := ha.unique htype.hasEulerChar
  simp only [Surface.chiMinusOfType]
  omega

end TwistedAlexanderB

end

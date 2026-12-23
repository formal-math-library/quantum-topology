/-
Presentations of a knot in a rational homology sphere with no value one at the meridians.
-/
import Canon.Bridge.Proofs.Lescop.KnotPresentation
import Canon.Lemmas.Casson.WalkerData
import Canon.Lemmas.Kirby.TwistLinking
import Canon.Lemmas.Manifold3.SurgeryCoreValue
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph

/-!
# Moving a presentation of a knot

A knot in a rational homology sphere is presented by a framed link of the sphere in which every
component has, in the homology of the exterior of the knot, a meridian of infinite order: the
cores of the surgery are pushed through the knot with fingers until a homomorphism of the knot
group onto `ℤ` sees each of them.  In coordinates, all entries of `E₀⁻¹ l` are then nonzero.

These are auxiliary facts for the proof of Lescop's comparison with Walker's invariant; none of
them is a notion of a source.

## Main results

* `Lescop.exists_knotPresentation_meridians_ne_one`: such presentations exist.
-/

noncomputable section

open Set FundamentalGroup
open scoped Manifold ContDiff

namespace Knot.Tube

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {n : ℕ} {L : Knot.Link (𝓡 3) Y n}

/-- The value at the image of a meridian is the value on the image of the circle. -/
theorem map_meridianClass_eq_segValue (T : Tube L) (i : Fin n) {S : Type*} [TopologicalSpace S]
    {A : Type*} [CommGroup A] {x₀ : S} (φ : FundamentalGroup S x₀ →* A)
    (η : ∀ y : S, Path x₀ y) (f : C(L.complement, S)) (δ : Path (f (T.basePoint i)) x₀) :
    φ (fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map f _ (T.meridianClass i))) =
      segValue φ η (fun α : ℝ => f ⟨T i (0, Complex.exp (α * Complex.I)),
        T.mem_complement i 0 (Complex.exp_ne_zero _)⟩) 0 (2 * Real.pi) := by
  have hc : Continuous fun α : ℝ => f ⟨T i (0, Complex.exp (α * Complex.I)),
      T.mem_complement i 0 (Complex.exp_ne_zero _)⟩ :=
    f.continuous.comp (((T.continuous i).comp (by fun_prop)).subtype_mk _)
  rw [segValue_eq hc.continuousOn]
  refine (pathValue_eq_mulEquivOfPath φ η ((T.torusLoop i 1 0).map f.continuous) δ).symm.trans
    (pathValue_congr_fun φ η _ _ fun s => ?_)
  refine congrArg f (Subtype.ext ?_)
  show T i _ = T i _
  simp [mul_comm]

end Knot.Tube

namespace Lescop

/-- The open disc round a component is filled by the tube, scaled. -/
private theorem exists_univBall_eq {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ≠ 0) (hwR : ‖w‖ < R) :
    ∃ z : ℂ, z ≠ 0 ∧ OpenPartialHomeomorph.univBall (0 : ℂ) R z = w := by
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) R
  have hm : w ∈ b.target := by
    rw [OpenPartialHomeomorph.univBall_target _ hR]
    simpa using hwR
  refine ⟨b.symm w, fun h => hw ?_, b.right_inv hm⟩
  rw [← b.right_inv hm, h, OpenPartialHomeomorph.univBall_apply_zero]

/-- The unit circle goes to a circle. -/
private theorem univBall_exp {R : ℝ} (hR : 0 < R) (α : ℝ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) R (Complex.exp (α * Complex.I)) =
      ((R * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (α * Complex.I) := by
  rw [Kirby.univBall_zero_apply hR, Complex.norm_exp_ofReal_mul_I, one_pow, one_add_one_eq_two]

/-- A homomorphism of the group of a knot in a rational homology sphere onto `ℤ` is not trivial
at the meridian. -/
theorem meridianClass_ne_one {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)
    {φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ}
    (hφ : Function.Surjective φ) : φ (T.meridianClass 0) ≠ 1 := by
  intro hμ
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have := hM.finite_abelianization (T.basePoint 0 : M)
  obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd 1)
  obtain ⟨k, hk⟩ := T.abelianization_pow_card_mem_zpowers (Abelianization.of g)
  have h := congrArg (Abelianization.lift φ) hk
  simp only [map_zpow, Abelianization.lift_apply_of, map_pow, hμ, one_zpow, hg] at h
  have hn : Nat.card (Abelianization (FundamentalGroup M (T.basePoint 0 : M))) ≠ 0 :=
    Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  have := congrArg Multiplicative.toAdd h
  simp at this
  exact hn (by exact_mod_cast this.symm)

/-- The value at a meridian of the link, read in the manifold through a surgery map. -/
private theorem map_meridian_ne_one {n k : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {L₀ : Knot.Link (𝓡 3) Y n} {T₀ : Knot.Tube L₀}
    {L : Knot.Link (𝓡 3) Y k} {T : Knot.Tube L} {M : Type*} [TopologicalSpace M] {g : Y → M}
    {U : Set M} {x₀ : U} {A : Type*} [CommGroup A] (φ : FundamentalGroup U x₀ →* A)
    (η : ∀ y : U, Path x₀ y) {i : Fin n} {j : Fin k} {R : ℝ} (hR : 0 < R)
    (htube : ∀ t w, T j (t, w) = T₀ i (t, OpenPartialHomeomorph.univBall (0 : ℂ) R w))
    (hne : ∀ {ρ r : ℝ}, 0 < ρ → ρ < r →
      (∀ t w, w ≠ 0 → ‖w‖ < r → g (T₀ i (t, w)) ∈ U) →
      ∀ hm : ∀ α : ℝ, g (T₀ i (0, (ρ : ℂ) * Complex.exp (α * Complex.I))) ∈ U,
        segValue φ η (fun α => ⟨g (T₀ i (0, (ρ : ℂ) * Complex.exp (α * Complex.I))), hm α⟩)
          0 (2 * Real.pi) ≠ 1)
    (f : C(L.complement, U)) (hf : ∀ y, (f y : M) = g y) {b : L.complement}
    (p : Path (T.basePoint j) b) (δ : Path (f b) x₀) :
    φ (fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map f b
      (fundamentalGroupMulEquivOfPath p (T.meridianClass j)))) ≠ 1 := by
  have hU : ∀ t w, w ≠ 0 → ‖w‖ < R → g (T₀ i (t, w)) ∈ U := fun t w hw hwR => by
    obtain ⟨z, hz, e⟩ := exists_univBall_eq hR hw hwR
    rw [← e, ← htube, ← hf ⟨_, T.mem_complement j t hz⟩]
    exact Subtype.coe_prop _
  have hρ : 0 < R * (Real.sqrt 2)⁻¹ := by positivity
  have hρR : R * (Real.sqrt 2)⁻¹ < R :=
    mul_lt_of_lt_one_right hR (inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num)))
  have hm : ∀ α : ℝ,
      g (T₀ i (0, ((R * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.exp (α * Complex.I))) ∈ U :=
    fun α => hU _ _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _))
      (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hρ]; exact hρR)
  rw [map_fundamentalGroupMulEquivOfPath, ← fundamentalGroupMulEquivOfPath_trans,
    T.map_meridianClass_eq_segValue j φ η f]
  refine fun h => hne hρ hρR hU hm ((segValue_congr fun α _ => Subtype.ext ?_).trans h)
  rw [hf]
  exact congrArg g ((by rw [htube, univBall_exp hR] : T j _ = T₀ i _).symm)

/-- **Presentations with fingers through the knot**: every knot in a rational homology sphere has
a presentation in which a given homomorphism of the knot group onto `ℤ` is nontrivial at the
meridian of every component. -/
theorem exists_knotPresentation_meridians_ne_one (M : BordismB.ClosedOrientedManifold 3)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    {K : Knot.Link (𝓡 3) M.carrier 1} (T : Knot.Tube K) (hT : T.PreservesOrientation M.orientation)
    {φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ}
    (hφ : Function.Surjective φ) :
    ∃ P : KnotPresentation M T, ∀ (i : Fin P.n)
      (p : Path (P.tube.basePoint i.castSucc) (P.tube.basePoint (Fin.last P.n))),
      φ (P.groupHom (fundamentalGroupMulEquivOfPath p
        (P.tube.meridianClass i.castSucc))) ≠ 1 := by
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M.carrier
  have := T.pathConnectedSpace_complement_of_pathConnectedSpace
  let η : ∀ y : K.complement, Path (T.basePoint 0) y := fun y =>
    PathConnectedSpace.somePath _ _
  obtain ⟨n, L₀, T₀, g, hg⟩ := exists_isSurgeryMap_sphere M
  obtain ⟨Ψ, hΨ, hK, hne⟩ :=
    hg.exists_diffeomorph_segValue_ne_one T φ η (meridianClass_ne_one hM T hφ)
  obtain ⟨P, hn, R, hR, hmap, htube⟩ :=
    KnotPresentation.exists_of_isSurgeryMap (hg.comp_diffeomorph Ψ hΨ) hT hK
  exact ⟨P, fun i p => map_meridian_ne_one (g := fun y => Ψ (g y))
    (U := (K.complement : Set M.carrier)) φ η (hR (i.cast hn)) (fun t w => htube i (t, w))
    (fun h1 h2 => hne (i.cast hn) h1 h2) P.map hmap p P.path⟩

end Lescop

import Canon.Goldman.RepresentationSpace.Sanity
import Canon.Goldman.TangentIdentification
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Canon.Lemmas.Goldman.LieGroup.FlipGroup
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.Goldman.Representation.CurveLift
import Canon.Lemmas.Goldman.Representation.LineQuotient
import Canon.Lemmas.Goldman.Representation.NonrealQuaternion
import Canon.Lemmas.Goldman.Representation.RealLine
import Canon.Lemmas.Goldman.Symplectic.InvariantForm
import Canon.Lemmas.Goldman.Symplectic.QuotientTangentIdentification
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tangent identifications: tests

For the surface of genus two and the group `SU(2)` the classes of irreducible representations form
a manifold of dimension six with exactly one identification, and so for every surface and every
compact connected Lie group with finite centre.  On the positive representations of `ℤ` in `ℝˣ`,
with the logarithm at the generator as projection, the identification is the value of a cocycle at
the generator; twice it is none.  On the non-real quaternions, where orbits are spheres, it is the
variation of the real part and of the norm of the imaginary part, with two-dimensional coboundaries
and two-dimensional first cohomology.  The reflections of the line form one orbit: all their
cocycles are coboundaries, and the point is their smooth quotient, though conjugation moves every
one of them.  An identification is unique and kills the velocities of curves with a constant image.
The first variations of conjugation paths are exactly the coboundaries, and these are exactly the
cocycles killed; the derivative of an image path depends only on the class of its first variation.
A single representation, and a projection that jumps inside an orbit, have none.
-/

noncomputable section

namespace Goldman.TangentIdentificationSanity

open groupCohomology Goldman.RealLine
open scoped Manifold ContDiff Topology Quaternion

section General

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {E : Type} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type} [Group π]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type} [TopologicalSpace HM]
  {J : ModelWithCorners 𝕜 EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold J ∞ M] [T2Space M]
  {U : Set (π →* G)} {p : U → M}
  {Θ Θ' : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation I G).comp φ.1)) ≃ₗ[𝕜]
    TangentSpace J (p φ)}

/-- The clause on cocycles is no condition of its own: an identification is a smooth quotient in
which the derivatives of the images of paths are given by the first variations. -/
theorem isTangentIdentification_iff :
    IsTangentIdentification I J U p Θ ↔ IsSmoothQuotient I J U p ∧
      ∀ c : 𝕜 → U, (∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) I ∞ (fun t => (c t).1 γ) 0) →
        ∃ z : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp (c 0).1)),
          (∀ γ, z γ = velocity I (fun t => (c t).1) γ) ∧
            HasMFDerivAt 𝓘(𝕜, 𝕜) J (p ∘ c) 0
              (ContinuousLinearMap.toSpanSingleton 𝕜 (Θ (c 0) (H1π _ z))) :=
  ⟨fun h => ⟨h.isSmoothQuotient, h.exists_cocycle⟩,
    fun h => { isSmoothQuotient := h.1, exists_cocycle := h.2 }⟩

/-- There is at most one identification: at a smooth point every cocycle is the velocity of a
curve in the set. -/
theorem isTangentIdentification_unique (h : IsTangentIdentification I J U p Θ)
    (h' : IsTangentIdentification I J U p Θ') : Θ = Θ' := by
  funext φ
  refine LinearEquiv.ext fun a => ?_
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π _)).1 inferInstance a
  obtain ⟨c, hc, hc0, hv⟩ := (h.isSmoothQuotient.isSmoothPoint φ.1 φ.2).exists_isSmoothCurve
    h.isSmoothQuotient.isOpen φ.2 (u := fun γ => z γ) fun g k =>
      ((mem_cocycles₁_iff (A := Rep.of ((LieGroup.adRepresentation I G).comp φ.1)) z).1 z.2 g k).trans
        (add_comm _ _)
  obtain rfl : c 0 = φ := Subtype.ext hc0
  obtain ⟨z₁, hz₁, h₁⟩ := h.exists_cocycle c hc.contMDiffAt
  obtain ⟨z₂, hz₂, h₂⟩ := h'.exists_cocycle c hc.contMDiffAt
  obtain rfl : z₁ = z := Subtype.ext (funext fun γ => (hz₁ γ).trans (hv γ).symm)
  obtain rfl : z₂ = z₁ := Subtype.ext (funext fun γ => (hz₂ γ).trans (hz₁ γ).symm)
  have he := DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) (1 : 𝕜)
  exact (one_smul 𝕜 _).symm.trans (he.trans (one_smul 𝕜 _))

/-- Every tangent vector at the class of a point is the velocity of the image of a path through
the point. -/
theorem exists_path_tangent (h : IsTangentIdentification I J U p Θ) (φ : U)
    (v : TangentSpace J (p φ)) :
    ∃ c : 𝕜 → U, (∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) I ∞ (fun t => (c t).1 γ) 0) ∧ c 0 = φ ∧
      ∃ w : TangentSpace J (p (c 0)),
        HasMFDerivAt 𝓘(𝕜, 𝕜) J (p ∘ c) 0 (ContinuousLinearMap.toSpanSingleton 𝕜 w) ∧
          @id EM w = @id EM v := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (H1π _)).1 inferInstance ((Θ φ).symm v)
  obtain ⟨c, hc, hc0, hv⟩ := h.exists_curve φ z
  subst hc0
  obtain ⟨z', hz', hd⟩ := h.exists_cocycle c hc
  obtain rfl : z' = z := Subtype.ext (funext fun γ => (hz' γ).trans (hv γ).symm)
  exact ⟨c, hc, rfl, _, hd, congrArg (@id EM) ((congrArg (Θ (c 0)) hz).trans
    ((Θ (c 0)).apply_symm_apply v))⟩

/-- The velocity of a curve with constant image, as a curve inside an orbit, has class zero. -/
theorem class_eq_zero_of_constant_image (h : IsTangentIdentification I J U p Θ) (c : 𝕜 → U)
    (hc : IsSmoothCurve I fun t => (c t).1) (hconst : ∀ t, p (c t) = p (c 0)) :
    ∃ z : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp (c 0).1)),
      (∀ γ, z γ = velocity I (fun t => (c t).1) γ) ∧ H1π _ z = 0 := by
  obtain ⟨z, hz, hd⟩ := h.exists_cocycle c hc.contMDiffAt
  have hp : p ∘ c = fun _ => p (c 0) := funext hconst
  have h0 : mfderiv 𝓘(𝕜, 𝕜) J (p ∘ c) 0 (1 : 𝕜) = 0 := by
    rw [hp, mfderiv_const]
    rfl
  rw [hd.mfderiv] at h0
  exact ⟨z, hz, (LinearEquiv.map_eq_zero_iff _).1 ((one_smul 𝕜 _).symm.trans h0)⟩

/-- A cocycle on `ℤ` is determined by its value at the generator. -/
theorem cocycle_ext {A : Rep.{0} 𝕜 (Multiplicative ℤ)} {z w : cocycles₁ A}
    (h : z gen = w gen) : z = w := by
  refine Subtype.ext (funext fun γ => ?_)
  have hz := (mem_cocycles₁_iff (A := A) z).1 z.2
  have hw := (mem_cocycles₁_iff (A := A) w).1 w.2
  let S : Subgroup (Multiplicative ℤ) :=
    { carrier := {γ | z γ = w γ}
      one_mem' := (cocycles₁_map_one z).trans (cocycles₁_map_one w).symm
      mul_mem' := fun {a b} (ha : z a = w a) (hb : z b = w b) =>
        (hz a b).trans ((congrArg₂ (fun s t => A.ρ a t + s) ha hb).trans (hw a b).symm)
      inv_mem' := fun {a} (ha : z a = w a) => by
        have e₁ := cocycles₁_map_inv z a
        have e₂ := cocycles₁_map_inv w a
        rw [ha, ← e₂] at e₁
        exact ((A.ρ.apply_bijective a).1 e₁) }
  have hS : Subgroup.zpowers gen ≤ S := (Subgroup.zpowers_le).2 h
  refine hS ⟨γ.toAdd, ?_⟩
  show gen ^ γ.toAdd = γ
  rw [← ofAdd_zsmul]
  simp

end General

section Surface

open LieGroup.ChartCalculus

/-- The identification exists and is unique: on a smooth quotient of representations of a surface
group with minimal infinitesimal centraliser, for a Lie group with an invariant nondegenerate
symmetric form on its Lie algebra, the first variations identify the tangent spaces with first
cohomology in exactly one way. -/
theorem existsUnique_isTangentIdentification {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g d : ℕ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] {U : Set (π →* G)} {p : U → M}
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) (e : π ≃* SurfaceGroup g)
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
    (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
    (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(ℝ, E) G π) :
    ∃! Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
        TangentSpace (𝓡 d) (p φ),
      IsTangentIdentification 𝓘(ℝ, E) (𝓡 d) U p Θ := by
  obtain ⟨Θ, hΘ⟩ := hp.exists_isTangentIdentification e B hB hsym hnd hUW
  exact ⟨Θ, hΘ, fun Θ' h => isTangentIdentification_unique h hΘ⟩

end Surface

section Compact

open LieGroup.ChartCalculus

/-- **The source's spaces.**  The classes of the representations with central centraliser of a
surface group of genus `g` in a compact connected Lie group with finite centre form a manifold of
dimension `(2g - 2) dim G`, and its tangent spaces are identified with first cohomology in exactly
one way. -/
theorem exists_existsUnique_isTangentIdentification {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : Type) [TopologicalSpace G] [T2Space G]
    [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Finite (Subgroup.center G)] (g : ℕ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin ((2 * g - 2) * Module.finrank ℝ E))) M)
      (_ : IsManifold (𝓡 ((2 * g - 2) * Module.finrank ℝ E)) ∞ M)
      (p : centralLocus (SurfaceGroup g) G → M),
      ∃! Θ : ∀ φ : centralLocus (SurfaceGroup g) G,
          H1 (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ.1)) ≃ₗ[ℝ]
            TangentSpace (𝓡 ((2 * g - 2) * Module.finrank ℝ E)) (p φ),
        IsTangentIdentification 𝓘(ℝ, E) (𝓡 ((2 * g - 2) * Module.finrank ℝ E))
          (centralLocus (SurfaceGroup g) G) p Θ := by
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨B, hB, hsym, hpos⟩ := LieGroup.exists_invariant_posDef E G
  obtain ⟨M, i₁, i₂, i₃, i₄, p, -, Θ, hΘ⟩ :=
    exists_isTangentIdentification_centralLocus (MulEquiv.refl (SurfaceGroup g)) B hB hsym
      (fun a h => hpos a (h a)) rfl
  exact ⟨M, i₁, i₂, i₃, i₄, p, Θ, hΘ, fun Θ' h => isTangentIdentification_unique h hΘ⟩

end Compact

section UnitQuaternions

open Metric

/-- The unit quaternions, the group `SU(2)`. -/
abbrev S3 := sphere (0 : ℍ[ℝ]) 1

/-- The quaternions have dimension four. -/
theorem fact_finrank : Fact (Module.finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩

attribute [local instance] fact_finrank

/-- The unit quaternions are a Lie group. -/
theorem lieGroup_S3 : LieGroup (𝓡 3) ∞ S3 where
  contMDiff_mul := by
    have h : ContMDiff ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : S3 × S3 => (p.1 : ℍ[ℝ]) * (p.2 : ℍ[ℝ]) :=
      ((contDiff_fst.mul contDiff_snd).contMDiff (f := fun z : ℍ[ℝ] × ℍ[ℝ] => z.1 * z.2)).comp
        ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space
          (contMDiff_coe_sphere.comp contMDiff_snd))
    exact h.codRestrict_sphere fun p => (p.1 * p.2).2
  contMDiff_inv := by
    let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
      { toFun := star
        map_add' := star_add
        map_smul' := fun r q => by ext <;> simp }
    have e : ∀ p : S3, ((p⁻¹ : S3) : ℍ[ℝ]) = L (p : ℍ[ℝ]) := fun p => by
      rw [unitSphere.coe_inv, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self,
        norm_eq_of_mem_sphere p, one_mul, inv_one, one_smul]
      rfl
    have h : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : S3 => ((p⁻¹ : S3) : ℍ[ℝ]) := by
      simp only [e]
      exact (L.toContinuousLinearMap.contDiff.contMDiff).comp (contMDiff_coe_sphere (n := 3))
    exact h.codRestrict_sphere fun p => (p⁻¹).2

attribute [local instance] lieGroup_S3

/-- The quaternion with given coefficients. -/
def quat (a b c d : ℝ) : ℍ[ℝ] := ⟨a, b, c, d⟩

@[local simp] theorem re_quat (a b c d : ℝ) : (quat a b c d).re = a := rfl

@[local simp] theorem imI_quat (a b c d : ℝ) : (quat a b c d).imI = b := rfl

@[local simp] theorem imJ_quat (a b c d : ℝ) : (quat a b c d).imJ = c := rfl

@[local simp] theorem imK_quat (a b c d : ℝ) : (quat a b c d).imK = d := rfl

/-- The quaternions with squares of coefficients adding up to one are units. -/
def unit (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : S3 :=
  ⟨quat a b c d, by
    have h1 : Quaternion.normSq (quat a b c d) = 1 := by
      rw [Quaternion.normSq_def']
      exact h
    rw [Quaternion.normSq_eq_norm_mul_self] at h1
    exact mem_sphere_zero_iff_norm.2 ((mul_self_eq_one_iff.1 h1).resolve_right
      fun h2 => by linarith [norm_nonneg (quat a b c d)])⟩

/-- The unit quaternion `i`. -/
def unitI : S3 := unit 0 1 0 0 (by norm_num)

/-- The unit quaternion `j`. -/
def unitJ : S3 := unit 0 0 1 0 (by norm_num)

/-- The unit quaternions that commute with `i` and `j` are `1` and `-1`. -/
theorem eq_or_eq_neg_of_commute {q : S3} (hi : q * unitI = unitI * q)
    (hj : q * unitJ = unitJ * q) : (q : ℍ[ℝ]) = 1 ∨ (q : ℍ[ℝ]) = -1 := by
  have h1 : (q : ℍ[ℝ]) * quat 0 1 0 0 = quat 0 1 0 0 * q := congrArg Subtype.val hi
  have h2 : (q : ℍ[ℝ]) * quat 0 0 1 0 = quat 0 0 1 0 * q := congrArg Subtype.val hj
  have h3 := congrArg (fun a : ℍ[ℝ] => a.imJ) h1
  have h4 := congrArg (fun a : ℍ[ℝ] => a.imK) h1
  have h5 := congrArg (fun a : ℍ[ℝ] => a.imK) h2
  simp at h3 h4 h5
  have hq : (q : ℍ[ℝ]) = ((q : ℍ[ℝ]).re : ℍ[ℝ]) := by ext <;> simp <;> linarith
  have hn : ‖(q : ℍ[ℝ])‖ = 1 := norm_eq_of_mem_sphere q
  rw [hq, Quaternion.norm_coe, Real.norm_eq_abs] at hn
  rw [hq]
  rcases (abs_eq zero_le_one).1 hn with h | h <;> simp [h]

/-- The centre of the group of unit quaternions is finite. -/
theorem finite_center_S3 : Finite (Subgroup.center S3) := by
  have hf : ({1, -1} : Set ℍ[ℝ]).Finite := by simp
  have : Finite ({1, -1} : Set ℍ[ℝ]) := hf
  exact Finite.of_injective
    (fun q : Subgroup.center S3 => (⟨((q : S3) : ℍ[ℝ]), eq_or_eq_neg_of_commute
      (Subgroup.mem_center_iff.1 q.2 unitI).symm (Subgroup.mem_center_iff.1 q.2 unitJ).symm⟩ :
        ({1, -1} : Set ℍ[ℝ])))
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : ({1, -1} : Set ℍ[ℝ]) => x.1) h))

/-- A representation of the surface group of genus two in the unit quaternions, with handles
`(i, j)` and `(j, i)`. -/
def quaternionRep : SurfaceGroup 2 →* S3 :=
  PresentedGroup.toGroup (f := Sum.elim ![unitI, unitJ] ![unitJ, unitI]) (by
    rintro r rfl
    simp [SurfaceGroup.relator, commutatorElement_def, List.ofFn_succ, mul_assoc])

/-- Its centraliser is the centre. -/
theorem quaternionRep_mem : quaternionRep ∈ centralLocus (SurfaceGroup 2) S3 := by
  intro q hq
  have h : ∀ x, q * quaternionRep x * q⁻¹ = quaternionRep x := fun x => DFunLike.congr_fun hq x
  have hi := h (PresentedGroup.of (Sum.inl 0))
  have hj := h (PresentedGroup.of (Sum.inr 0))
  simp only [quaternionRep, PresentedGroup.toGroup.of] at hi hj
  have h1 := eq_or_eq_neg_of_commute (q := q) (mul_inv_eq_iff_eq_mul.1 hi)
    (mul_inv_eq_iff_eq_mul.1 hj)
  refine Subgroup.mem_center_iff.2 fun k => Subtype.ext ?_
  show (k : ℍ[ℝ]) * (q : ℍ[ℝ]) = (q : ℍ[ℝ]) * (k : ℍ[ℝ])
  rcases h1 with h1 | h1 <;> simp [h1]

/-- The unit quaternions are connected. -/
theorem connectedSpace_S3 : ConnectedSpace S3 :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]
    norm_num) 0 zero_le_one)

/-- **The surface of genus two and `SU(2)`.**  The classes of the irreducible representations, such
as `quaternionRep`, form a manifold of dimension six, with exactly one tangent identification. -/
theorem existsUnique_isTangentIdentification_unitQuaternions :
    quaternionRep ∈ centralLocus (SurfaceGroup 2) S3 ∧
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 6)) M) (_ : IsManifold (𝓡 6) ∞ M)
        (p : centralLocus (SurfaceGroup 2) S3 → M),
        ∃! Θ : ∀ φ : centralLocus (SurfaceGroup 2) S3,
            H1 (Rep.of ((LieGroup.adRepresentation (𝓡 3) S3).comp φ.1)) ≃ₗ[ℝ]
              TangentSpace (𝓡 6) (p φ),
          IsTangentIdentification (𝓡 3) (𝓡 6) (centralLocus (SurfaceGroup 2) S3) p Θ := by
  have := connectedSpace_S3
  have := finite_center_S3
  refine ⟨quaternionRep_mem, ?_⟩
  have h := exists_existsUnique_isTangentIdentification (E := EuclideanSpace ℝ (Fin 3)) S3 2
  rw [finrank_euclideanSpace_fin] at h
  exact h

end UnitQuaternions

section Coboundary

open LieGroup.ChartCalculus

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]
  {π : Type} [Group π]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] {HM : Type} [TopologicalSpace HM]
  {J : ModelWithCorners 𝕜 EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold J ∞ M] [T2Space M]
  {U : Set (π →* G)} {p : U → M}
  {Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation 𝓘(𝕜, E) G).comp φ.1)) ≃ₗ[𝕜]
    TangentSpace J (p φ)}

/-- A path of conjugates of `φ` by `g t`, with `g 0 = 1`, has as first variation the coboundary
`γ ↦ X - Ad (φ γ) X` of the velocity `X` of `g`. -/
theorem velocity_conjugationPath (φ : π →* G) {g : 𝕜 → G}
    (hg : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ g 0) (hg0 : g 0 = 1) (γ : π) :
    @id E (velocity 𝓘(𝕜, E) (fun t => (MulAut.conj (g t)).toMonoidHom.comp φ) γ) =
      rightLogDeriv 𝓘(𝕜, E) g 0 1 -
        chartAd 𝓘(𝕜, E) (φ γ) (rightLogDeriv 𝓘(𝕜, E) g 0 1) := by
  have hinv : rightLogDeriv 𝓘(𝕜, E) (fun t => (g t)⁻¹) 0 = -rightLogDeriv 𝓘(𝕜, E) g 0 := by
    have h := rightLogDeriv_mul 𝓘(𝕜, E) hg hg.inv
    simp only [mul_inv_cancel, rightLogDeriv_const, hg0, chartAd_one,
      ContinuousLinearMap.id_comp] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hgφ : ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ (fun t => g t * φ γ) 0 := hg.mul contMDiffAt_const
  refine (congrArg (@id E) (velocity_eq_rightLogDeriv
    (c := fun t => (MulAut.conj (g t)).toMonoidHom.comp φ) γ (hgφ.mul hg.inv))).trans ?_
  show rightLogDeriv 𝓘(𝕜, E) (fun t => g t * φ γ * (g t)⁻¹) 0 1 = _
  rw [rightLogDeriv_mul 𝓘(𝕜, E) hgφ hg.inv, rightLogDeriv_mul_const 𝓘(𝕜, E) hg, hinv, hg0,
    one_mul]
  simp [sub_eq_add_neg]

/-- Every vector of the Lie algebra is the velocity of a path through the identity. -/
theorem exists_path_one (X : E) : ∃ g : 𝕜 → G, g 0 = 1 ∧
    ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ g 0 ∧ rightLogDeriv 𝓘(𝕜, E) g 0 1 = X := by
  let τ : 𝕜 → E := fun t => origin 𝓘(𝕜, E) G + t • X
  have hτ : ContDiff 𝕜 ∞ τ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hτ0 : τ 0 = origin 𝓘(𝕜, E) G := by simp [τ]
  have hp : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (param 𝓘(𝕜, E) G) (τ 0) := by
    rw [hτ0]
    exact contMDiffAt_param 𝓘(𝕜, E) (mem_extChartAt_target 1)
  refine ⟨fun t => param 𝓘(𝕜, E) G (τ t), ?_, hp.comp 0 hτ.contMDiff.contMDiffAt, ?_⟩
  · show param 𝓘(𝕜, E) G (τ 0) = 1
    rw [hτ0]
    exact param_origin _
  · have hd : HasDerivAt τ X 0 := by
      exact one_smul 𝕜 X ▸ ((hasDerivAt_id (0 : 𝕜)).smul_const X).const_add _
    rw [rightLogDeriv_comp 𝓘(𝕜, E) hp hd.differentiableAt, hτ0, hd.hasFDerivAt.fderiv,
      rightLogDeriv, param_origin, chartAd_one, show logDeriv 𝓘(𝕜, E) (param 𝓘(𝕜, E) G)
      (origin 𝓘(𝕜, E) G) = _ from chartLogDeriv_origin 𝓘(𝕜, E) G]
    simp

/-- The tangent space of the orbit of `φ` is the space of coboundaries, and it is exactly what
`Θ φ` kills: a cocycle has class zero, or has tangent vector zero, just when it is the first
variation of a path of conjugates of `φ`. -/
theorem orbitVelocity_iff_killed (h : IsTangentIdentification 𝓘(𝕜, E) J U p Θ) (φ : U)
    (z : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(𝕜, E) G).comp φ.1))) :
    (Θ φ (H1π _ z) = 0 ↔ ∃ g : 𝕜 → G, g 0 = 1 ∧ ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ g 0 ∧
      ∀ γ, z γ = velocity 𝓘(𝕜, E) (fun t => (MulAut.conj (g t)).toMonoidHom.comp φ.1) γ) ∧
    ∀ g : 𝕜 → G, ∀ t, p ⟨(MulAut.conj (g t)).toMonoidHom.comp φ.1,
      h.isSmoothQuotient.conj_mem (g t) φ.1 φ.2⟩ = p φ := by
  refine ⟨(LinearEquiv.map_eq_zero_iff _).trans ((H1π_eq_zero_iff z).trans ⟨?_, ?_⟩),
    fun g t => ((h.isSmoothQuotient.eq_iff _ _).2 ⟨g t, rfl⟩).symm⟩
  · rintro ⟨Y, hY⟩
    obtain ⟨g, hg0, hg, hX⟩ := exists_path_one (𝕜 := 𝕜) (G := G) (-@id E Y)
    refine ⟨g, hg0, hg, fun γ => (congrFun hY γ).symm.trans ?_⟩
    rw [d₀₁_hom_apply]
    have he := velocity_conjugationPath φ.1 hg hg0 γ
    rw [hX, map_neg, sub_neg_eq_add, neg_add_eq_sub] at he
    exact (congrArg (fun a : E => a - @id E Y) (adRepresentation_apply (φ.1 γ) (@id E Y))).trans
      he.symm
  · rintro ⟨g, hg0, hg, hz⟩
    refine ⟨show GroupLieAlgebra 𝓘(𝕜, E) G from -rightLogDeriv 𝓘(𝕜, E) g 0 1,
      funext fun γ => ?_⟩
    rw [d₀₁_hom_apply]
    refine Eq.trans ?_ (hz γ).symm
    refine Eq.trans ?_ (velocity_conjugationPath φ.1 hg hg0 γ).symm
    refine (congrArg (fun a : E => a - -rightLogDeriv 𝓘(𝕜, E) g 0 1)
      (adRepresentation_apply (φ.1 γ) (-rightLogDeriv 𝓘(𝕜, E) g 0 1))).trans ?_
    rw [map_neg]
    abel

/-- The derivative of an image path depends only on the class of the first variation: two paths
through one point whose first variations differ by a coboundary have the same derivative, so the
tangent vector of a class is not a choice. -/
theorem derivative_congr_class (h : IsTangentIdentification 𝓘(𝕜, E) J U p Θ) {c c' : 𝕜 → U}
    (hc : ∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ (fun t => (c t).1 γ) 0)
    (hc' : ∀ γ, ContMDiffAt 𝓘(𝕜, 𝕜) 𝓘(𝕜, E) ∞ (fun t => (c' t).1 γ) 0) (h0 : c' 0 = c 0)
    (hX : ∃ X : GroupLieAlgebra 𝓘(𝕜, E) G, ∀ γ,
      velocity 𝓘(𝕜, E) (fun t => (c' t).1) γ = velocity 𝓘(𝕜, E) (fun t => (c t).1) γ +
        (X - LieGroup.adRepresentation 𝓘(𝕜, E) G ((c 0).1 γ) X)) :
    @id EM (mfderiv 𝓘(𝕜, 𝕜) J (p ∘ c') 0 (1 : 𝕜)) =
      @id EM (mfderiv 𝓘(𝕜, 𝕜) J (p ∘ c) 0 (1 : 𝕜)) := by
  obtain ⟨z, hz, hd⟩ := h.exists_cocycle c hc
  obtain ⟨z', hz', hd'⟩ := h.exists_cocycle c' hc'
  obtain ⟨X, hX⟩ := hX
  rw [hd.mfderiv, hd'.mfderiv]
  have key : ∀ (ψ : U) (_ : ψ = c 0)
      (w : cocycles₁ (Rep.of ((LieGroup.adRepresentation 𝓘(𝕜, E) G).comp ψ.1))),
      (∀ γ, w γ = velocity 𝓘(𝕜, E) (fun t => (c' t).1) γ) →
      @id EM (Θ ψ (H1π _ w)) = @id EM (Θ (c 0) (H1π _ z)) := by
    rintro ψ rfl w hw
    refine congrArg (fun a => @id EM (Θ (c 0) a)) ?_
    rw [H1π_eq_iff]
    refine ⟨-X, funext fun γ => ?_⟩
    rw [d₀₁_hom_apply, map_neg]
    show @id E (-LieGroup.adRepresentation 𝓘(𝕜, E) G ((c 0).1 γ) X - -X) = @id E (w γ - z γ)
    rw [hw γ, hz γ, hX γ]
    abel_nf
  exact (one_smul 𝕜 (@id EM (Θ (c' 0) (H1π _ z')))).trans
    ((key _ h0 z' hz').trans (one_smul 𝕜 (@id EM (Θ (c 0) (H1π _ z)))).symm)

end Coboundary

section Line

/-- The adjoint action of `ℝˣ` is trivial. -/
theorem adRepresentation_real (g : ℝˣ) (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ g X = X := by
  refine (Units.mfderiv_conj_apply (R := ℝ) g X).trans ?_
  show (g : ℝ) * @id ℝ X * (↑g⁻¹ : ℝ) = @id ℝ X
  rw [mul_comm (g : ℝ), mul_assoc, Units.mul_inv, mul_one]

variable (φ : Multiplicative ℤ →* ℝˣ)

/-- The coefficients at a representation in `ℝˣ`. -/
abbrev lineRep : Rep.{0} ℝ (Multiplicative ℤ) :=
  Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp φ)

/-- The cocycle with value `a` at the generator. -/
def lineCocycle (a : ℝ) : cocycles₁ (lineRep φ) :=
  ⟨fun γ => (show GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ from (γ.toAdd : ℝ) * a),
    (mem_cocycles₁_iff (A := lineRep φ) _).2 fun g h => by
      refine Eq.trans ?_ (congrArg (fun s => s + _) (adRepresentation_real (φ g) _).symm)
      show (((g * h).toAdd : ℤ) : ℝ) * a = (h.toAdd : ℝ) * a + (g.toAdd : ℝ) * a
      rw [toAdd_mul]
      push_cast
      ring⟩

theorem lineCocycle_gen (a : ℝ) : @id ℝ (lineCocycle φ a gen) = a := by
  show ((gen.toAdd : ℤ) : ℝ) * a = a
  simp [gen]

/-- The value of a cocycle at the generator. -/
def evalGen : cocycles₁ (lineRep φ) ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective
    { toFun := fun z : cocycles₁ (lineRep φ) => (show ℝ from z gen)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun z w (h : @id ℝ (z gen) = @id ℝ (w gen)) => cocycle_ext h, fun a => ⟨lineCocycle φ a, lineCocycle_gen φ a⟩⟩

theorem bijective_H1π : Function.Bijective (H1π (lineRep φ)) := by
  refine ⟨?_, (ModuleCat.epi_iff_surjective _).1 inferInstance⟩
  intro z w h
  rw [← sub_eq_zero]
  have h0 : H1π (lineRep φ) (z - w) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨X, hX⟩ := (H1π_eq_zero_iff (A := lineRep φ) _).1 h0
  refine Subtype.ext (funext fun γ => ?_)
  refine (congrFun hX γ).symm.trans ?_
  rw [d₀₁_hom_apply]
  exact sub_eq_zero.2 (adRepresentation_real (φ γ) X)

/-- First cohomology is the value at the generator. -/
def lineClass : H1 (lineRep φ) ≃ₗ[ℝ] ℝ :=
  (LinearEquiv.ofBijective (H1π (lineRep φ)).hom (bijective_H1π φ)).symm.trans (evalGen φ)

theorem lineClass_H1π (z : cocycles₁ (lineRep φ)) :
    lineClass φ (H1π _ z) = @id ℝ (z gen) := by
  show evalGen φ ((LinearEquiv.ofBijective (H1π (lineRep φ)).hom (bijective_H1π φ)).symm _) = _
  rw [show H1π (lineRep φ) z =
    LinearEquiv.ofBijective (H1π (lineRep φ)).hom (bijective_H1π φ) z from rfl,
    LinearEquiv.symm_apply_apply]
  rfl

/-- A curve of positive representations with logarithm `f` has velocity `f' 0` at the
generator. -/
theorem velocity_exp {c : ℝ → Multiplicative ℤ →* ℝˣ} {f : ℝ → ℝ} {a : ℝ}
    (hc : ∀ t, c t = ofGen (expUnit (f t))) (hf : HasDerivAt f a 0) (γ : Multiplicative ℤ) :
    @id ℝ (velocity 𝓘(ℝ, ℝ) c γ) = (γ.toAdd : ℝ) * a := by
  have hval : ∀ t, (c t γ : ℝ) = Real.exp ((γ.toAdd : ℝ) * f t) := fun t => by
    rw [hc t]
    show ((ofGen (expUnit (f t)) γ : ℝˣ) : ℝ) = _
    rw [zpowersHom_apply, ← expUnit_mul]
    rfl
  have hd : HasDerivAt (fun t => (c t γ : ℝ) * (↑(c 0 γ)⁻¹ : ℝ))
      (Real.exp ((γ.toAdd : ℝ) * f 0) * ((γ.toAdd : ℝ) * a) * (↑(c 0 γ)⁻¹ : ℝ)) 0 := by
    simp only [hval]
    exact ((hf.const_mul _).exp).mul_const _
  refine (Units.mfderiv_curve_apply_one hd).trans ?_
  rw [← hval 0, mul_assoc, mul_comm ((γ.toAdd : ℝ) * a), ← mul_assoc, Units.mul_inv, one_mul]

theorem mdifferentiableAt_logGen {c : ℝ → positiveReps}
    (hc : ∀ γ, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => (c t).1 γ) 0) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (logGen ∘ c) 0 :=
  ((contMDiff_logUnit.contMDiffAt).comp 0 (hc gen)).mdifferentiableAt (by simp)

/-- On the positive representations the identification is the value at the generator. -/
theorem isTangentIdentification_line :
    IsTangentIdentification 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) positiveReps logGen fun φ => lineClass φ.1 where
  isSmoothQuotient := RealLine.isSmoothQuotient_logGen
  exists_cocycle c hc := by
    have hd := (mdifferentiableAt_logGen hc).differentiableAt.hasDerivAt
    refine ⟨lineCocycle (c 0).1 (deriv (logGen ∘ c) 0), fun γ => ?_, ?_⟩
    · exact (velocity_exp (c := fun t => (c t).1) (fun t => ((congrArg ofGen
        (expUnit_logUnit (c t).2)).trans (ofGen_apply_gen _)).symm) hd γ).symm
    · have he : (show ℝ from lineClass (c 0).1 (H1π _ (lineCocycle (c 0).1
          (deriv (logGen ∘ c) 0)))) = deriv (logGen ∘ c) 0 :=
        (lineClass_H1π _ _).trans (lineCocycle_gen _ _)
      refine hd.hasFDerivAt.hasMFDerivAt.congr_mfderiv ?_
      exact congrArg (ContinuousLinearMap.toSpanSingleton ℝ) he.symm

/-- Twice the identification is none. -/
theorem not_isTangentIdentification_double :
    ¬ IsTangentIdentification 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) positiveReps logGen fun φ =>
      (lineClass φ.1).trans (LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) two_ne_zero) := fun h => by
  let φ₀ : positiveReps := ⟨1, by simp [positiveReps]⟩
  have h1 := congrFun (isTangentIdentification_unique isTangentIdentification_line h) φ₀
  have h2 := LinearEquiv.congr_fun h1 (H1π _ (lineCocycle φ₀.1 1))
  have h3 : (1 : ℝ) = 2 * 1 :=
    ((lineClass_H1π _ _).trans (lineCocycle_gen _ _)).symm.trans
      (h2.trans (congrArg ((2 : ℝ) * ·) ((lineClass_H1π _ _).trans (lineCocycle_gen _ _))))
  norm_num at h3

/-- The arctangent of the logarithm, a map of the positive representations into a line that is
not onto. -/
def arctanGen (φ : positiveReps) : ℝ := Real.arctan (logGen φ)

/-- A projection that is not onto has none: the manifold must be the quotient. -/
theorem not_isTangentIdentification_arctan
    (Θ : ∀ φ : positiveReps, H1 (lineRep φ.1) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) (arctanGen φ)) :
    ¬ IsTangentIdentification 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) positiveReps arctanGen Θ := fun h => by
  obtain ⟨φ, hφ⟩ := h.isSmoothQuotient.surjective 2
  have h1 := Real.arctan_lt_pi_div_two (logGen φ)
  have h2 := Real.pi_le_four
  have h3 : Real.arctan (logGen φ) = 2 := hφ
  linarith

/-- A single representation has none, as no manifold is the smooth quotient of a set that is not
open. -/
theorem not_isTangentIdentification_point
    (Θ : ∀ φ : ({1} : Set (Multiplicative ℤ →* ℝˣ)),
      H1 (lineRep φ.1) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ) ((fun _ => (0 : ℝ)) φ)) :
    ¬ IsTangentIdentification 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ({1} : Set (Multiplicative ℤ →* ℝˣ))
      (fun _ => (0 : ℝ)) Θ :=
  fun h => not_isOpen_singleton_rep 1 h.isSmoothQuotient.isOpen

end Line

section Quaternion

open NonrealQuaternion LieGroup.ChartCalculus

/-- The coefficients at a representation in the units of the quaternions. -/
abbrev quatRep (φ : Multiplicative ℤ →* ℍ[ℝ]ˣ) : Rep.{0} ℝ (Multiplicative ℤ) :=
  Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ).comp φ)

theorem quatRep_apply (φ : Multiplicative ℤ →* ℍ[ℝ]ˣ) (γ : Multiplicative ℤ) (X : ℍ[ℝ]) :
    @id ℍ[ℝ] ((quatRep φ).ρ γ X) = (φ γ : ℍ[ℝ]) * X * (↑(φ γ)⁻¹ : ℍ[ℝ]) :=
  Units.mfderiv_conj_apply (R := ℍ[ℝ]) (φ γ) X

/-- The first variation of a path is a cocycle. -/
theorem exists_cocycle_quat (c : ℝ → Multiplicative ℤ →* ℍ[ℝ]ˣ)
    (hc : ∀ γ, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun t => c t γ) 0) :
    ∃ z : cocycles₁ (quatRep (c 0)), ∀ γ, z γ = velocity 𝓘(ℝ, ℍ[ℝ]) c γ := by
  refine ⟨⟨velocity 𝓘(ℝ, ℍ[ℝ]) c, (mem_cocycles₁_iff (A := quatRep (c 0)) _).2 fun a b => ?_⟩,
    fun γ => rfl⟩
  refine (velocity_eq_rightLogDeriv (a * b) (hc (a * b))).trans ?_
  rw [rightLogDeriv_map_mul 𝓘(ℝ, ℍ[ℝ]) hc a b]
  refine Eq.trans (add_comm _ _) ?_
  refine congrArg₂ (fun s t : ℍ[ℝ] => s + t) ?_ (velocity_eq_rightLogDeriv a (hc a)).symm
  exact (congrArg (chartAd 𝓘(ℝ, ℍ[ℝ]) (c 0 a)) (velocity_eq_rightLogDeriv b (hc b)).symm).trans
    (adRepresentation_apply (c 0 a) _).symm

/-- The velocity at the generator of a path with derivative `w` there is `w` translated from the
right to the identity. -/
theorem velocity_quat {c : ℝ → Multiplicative ℤ →* ℍ[ℝ]ˣ} {w : ℍ[ℝ]}
    (hw : HasDerivAt (fun t => (c t gen : ℍ[ℝ])) w 0) :
    @id ℍ[ℝ] (velocity 𝓘(ℝ, ℍ[ℝ]) c gen) = w * (↑(c 0 gen)⁻¹ : ℍ[ℝ]) :=
  Units.mfderiv_curve_apply_one (f := fun t => c t gen * (c 0 gen)⁻¹) (hw.mul_const _)

/-- A cocycle may have any value at the generator. -/
theorem exists_cocycle_gen (φ : Multiplicative ℤ →* ℍ[ℝ]ˣ) (a : ℍ[ℝ]) :
    ∃ z : cocycles₁ (quatRep φ), @id ℍ[ℝ] (z gen) = a := by
  classical
  let τ : ℝ → ℍ[ℝ] := fun t => (φ gen : ℍ[ℝ]) + t • (a * (φ gen : ℍ[ℝ]))
  let f : ℝ → ℍ[ℝ]ˣ := fun t => if h : τ t = 0 then φ gen else Units.mk0 (τ t) h
  have hτd : HasDerivAt τ (a * (φ gen : ℍ[ℝ])) 0 := by
    exact one_smul ℝ (a * (φ gen : ℍ[ℝ])) ▸
      ((hasDerivAt_id (0 : ℝ)).smul_const (a * (φ gen : ℍ[ℝ]))).const_add _
  have h0 : f 0 = φ gen := by simp [f, τ]
  have hev : (fun t => (f t : ℍ[ℝ])) =ᶠ[𝓝 0] τ := by
    filter_upwards [hτd.continuousAt.eventually_ne (show τ 0 ≠ 0 by simp [τ])] with t ht
    simp [f, ht]
  have hf : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ f 0 := by
    have hd : ContDiffAt ℝ ∞ (fun t => (f t : ℍ[ℝ])) 0 :=
      (contDiff_const.add (contDiff_id.smul contDiff_const) : ContDiff ℝ ∞ τ).contDiffAt.congr_of_eventuallyEq
        hev
    refine ⟨(Units.isOpenEmbedding_val.toIsInducing.continuousAt_iff).2 hd.continuousAt |>.continuousWithinAt, ?_⟩
    simp only [ContDiffWithinAtProp, Function.comp_def, mfld_simps]
    exact hd.contDiffWithinAt
  let c : ℝ → Multiplicative ℤ →* ℍ[ℝ]ˣ := fun t => ofGen (f t)
  have hc : ∀ γ, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun t => c t γ) 0 := fun γ => by
    simp only [c, ofGen, zpowersHom_apply]
    exact (Goldman.RepresentationSpaceSanity.contMDiff_zpow_units _).contMDiffAt.comp 0 hf
  obtain ⟨z, hz⟩ := exists_cocycle_quat c hc
  have hc0 : c 0 = φ := (congrArg ofGen h0).trans (ofGen_apply_gen φ)
  have hv : @id ℍ[ℝ] (z gen) = a := by
    refine (congrArg (@id ℍ[ℝ]) (hz gen)).trans ((velocity_quat (w := a * (φ gen : ℍ[ℝ])) ?_).trans ?_)
    · simp only [c, ofGen_gen]
      exact hτd.congr_of_eventuallyEq hev
    · rw [hc0, mul_assoc, Units.mul_inv, mul_one]
  exact hc0 ▸ ⟨z, hv⟩

/-- The variation of the real part and of the squared norm of the imaginary part along a
cocycle. -/
def quatVariation (φ : nonreal) : cocycles₁ (quatRep φ.1) →ₗ[ℝ] ℝ × ℝ where
  toFun z := fderiv ℝ pair (φ.1 gen : ℍ[ℝ]ˣ) (@id ℍ[ℝ] (z gen) * ((φ.1 gen : ℍ[ℝ]ˣ) : ℍ[ℝ]))
  map_add' z w := (congrArg (fderiv ℝ pair _) (add_mul (@id ℍ[ℝ] (z gen)) (@id ℍ[ℝ] (w gen)) _)).trans
    (map_add _ _ _)
  map_smul' t z := (congrArg (fderiv ℝ pair _) (smul_mul_assoc t (@id ℍ[ℝ] (z gen)) _)).trans
    (map_smul _ _ _)

theorem fderiv_pair_apply {q : ℍ[ℝ]} (w : ℍ[ℝ]) :
    fderiv ℝ pair q w =
      (w.re, 2 * (q.imI * w.imI + q.imJ * w.imJ + q.imK * w.imK)) := by
  have hd : HasFDerivAt pair (reCLM.prod ((2 • innerSL ℝ (imCLM q)).comp imCLM)) q :=
    reCLM.hasFDerivAt.prodMk imCLM.hasFDerivAt.norm_sq
  rw [hd.fderiv]
  simp [Quaternion.inner_def]
  ring

/-- The variations killed are exactly the coboundaries, which make up the tangent plane of the
sphere of conjugates. -/
theorem quatVariation_eq_zero_iff (φ : nonreal) (z : cocycles₁ (quatRep φ.1)) :
    quatVariation φ z = 0 ↔ H1π (quatRep φ.1) z = 0 := by
  set q : ℍ[ℝ] := ((φ.1 gen : ℍ[ℝ]ˣ) : ℍ[ℝ]) with hq
  have hL : quatVariation φ z = fderiv ℝ pair q (@id ℍ[ℝ] (z gen) * q) := rfl
  rw [hL, fderiv_pair_apply, H1π_eq_zero_iff]
  constructor
  · intro h
    set w : ℍ[ℝ] := @id ℍ[ℝ] (z gen) * q with hw
    obtain ⟨hre, him⟩ : w.re = 0 ∧ q.imI * w.imI + q.imJ * w.imJ + q.imK * w.imK = 0 := by
      simpa using h
    have hn : q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 ≠ 0 := fun h0 => φ.2 <| by
      ext <;> simp [← hq] <;> nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
    let X : ℍ[ℝ] := (4 * (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2))⁻¹ • (w * q.im - q.im * w)
    have hX : q * X - X * q = w := by
      ext <;> simp [X, hre] <;> field_simp <;> grind
    let zX : cocycles₁ (quatRep φ.1) :=
      ⟨d₀₁ (quatRep φ.1) (show GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ from X),
        d₀₁_apply_mem_cocycles₁ (A := quatRep φ.1) _⟩
    refine ⟨show GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ from X,
      congrArg Subtype.val (show zX = z from cocycle_ext ?_)⟩
    show d₀₁ (quatRep φ.1) (show GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ from X) gen = _
    rw [d₀₁_hom_apply]
    refine (congrArg (fun a : ℍ[ℝ] => a - X) (quatRep_apply φ.1 gen X)).trans ?_
    refine Eq.trans ?_ ((congrArg (· * (↑(φ.1 gen)⁻¹ : ℍ[ℝ])) hX).trans ?_)
    · rw [sub_mul, mul_assoc X, Units.mul_inv, mul_one]
    · rw [hw, mul_assoc, Units.mul_inv, mul_one]
      rfl
  · rintro ⟨Y, hY⟩
    have hv : @id ℍ[ℝ] (z gen) =
        q * @id ℍ[ℝ] Y * (↑(φ.1 gen)⁻¹ : ℍ[ℝ]) - @id ℍ[ℝ] Y := by
      refine (congrArg (@id ℍ[ℝ]) (congrFun hY gen).symm).trans ?_
      rw [d₀₁_hom_apply]
      exact congrArg (fun a : ℍ[ℝ] => a - @id ℍ[ℝ] Y) (quatRep_apply φ.1 gen (@id ℍ[ℝ] Y))
    rw [hv, sub_mul, mul_assoc (q * _), Units.inv_mul, mul_one]
    ext <;> simp <;> ring

theorem surjective_quatVariation (φ : nonreal) : Function.Surjective (quatVariation φ) := by
  intro ab
  obtain ⟨w, hw⟩ := surjective_fderiv_pair φ.2 ab
  obtain ⟨z, hz⟩ := exists_cocycle_gen φ.1 (w * (↑(φ.1 gen)⁻¹ : ℍ[ℝ]))
  refine ⟨z, Eq.trans ?_ hw⟩
  show fderiv ℝ pair _ (@id ℍ[ℝ] (z gen) * _) = _
  rw [hz, mul_assoc, Units.inv_mul, mul_one]

/-- First cohomology at a non-real quaternion is a plane, by the variation of the invariants. -/
def quatClass (φ : nonreal) : H1 (quatRep φ.1) ≃ₗ[ℝ] ℝ × ℝ :=
  ((LinearMap.quotKerEquivOfSurjective (H1π (quatRep φ.1)).hom
      ((ModuleCat.epi_iff_surjective _).1 inferInstance)).symm.trans
    (Submodule.quotEquivOfEq _ (LinearMap.ker (quatVariation φ))
      (by ext z; exact (quatVariation_eq_zero_iff φ z).symm))).trans
    (LinearMap.quotKerEquivOfSurjective (quatVariation φ) (surjective_quatVariation φ))

theorem quatClass_H1π (φ : nonreal) (z : cocycles₁ (quatRep φ.1)) :
    quatClass φ (H1π _ z) = quatVariation φ z := by
  simp [quatClass, LinearMap.quotKerEquivOfSurjective_symm_apply]

/-- On the non-real quaternions the identification is the variation of the real part and of the
norm of the imaginary part. -/
theorem isTangentIdentification_quaternion :
    IsTangentIdentification 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) nonreal invariants fun φ => quatClass φ where
  isSmoothQuotient := RepresentationSpaceSanity.isSmoothQuotient_nonreal
  exists_cocycle c hc := by
    obtain ⟨z, hz⟩ := exists_cocycle_quat (fun t => (c t).1) hc
    refine ⟨z, hz, ?_⟩
    have hm : DifferentiableAt ℝ (fun t => ((c t).1 gen : ℍ[ℝ]ˣ).val) 0 :=
      mdifferentiableAt_iff_differentiableAt.1
        (((Units.contMDiff_val (n := ∞)).contMDiffAt.comp 0 (hc gen)).mdifferentiableAt (by simp))
    have hd := (contDiff_pair.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hm.hasDerivAt
    have he : fderiv ℝ pair ((c 0).1 gen : ℍ[ℝ]ˣ) (deriv (fun t => ((c t).1 gen : ℍ[ℝ]ˣ).val) 0) =
        quatClass (c 0) (H1π _ z) := by
      rw [quatClass_H1π]
      refine congrArg (fderiv ℝ pair _) ?_
      rw [hz gen, velocity_quat (c := fun t => (c t).1) hm.hasDerivAt, mul_assoc, Units.inv_mul,
        mul_one]
    refine HasMFDerivAt.congr_mfderiv ⟨?_, ?_⟩
      (congrArg (ContinuousLinearMap.toSpanSingleton ℝ) he)
    · exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 hd.continuousAt
    · simp only [writtenInExtChartAt, Function.comp_def, mfld_simps]
      exact hd.hasFDerivAt.hasFDerivWithinAt

end Quaternion

section Orbit

open Goldman.FlipGroup

/-- The model of the group of the isometries of the line. -/
abbrev flipModel := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, FlipGroup.E₀)

/-- The representations of `ℤ` by a reflection, one orbit. -/
def reflections : Set (Multiplicative ℤ →* Flip) := {φ | (φ gen).2 = -1}

/-- The reflection in `s / 2`. -/
def reflectionAt (s : ℝ) : Flip := (s, (-1 : ℤˣ))

/-- The pair `(x, e)` as an isometry. -/
def mkFlip (x : ℝ) (e : ℤˣ) : Flip := (x, e)

/-- The signs as a manifold of dimension zero. -/
abbrev signCharts : ChartedSpace FlipGroup.E₀ ℤˣ :=
  letI : Unique FlipGroup.E₀ := uniqueModel
  ChartedSpace.ofDiscreteTopology

theorem flip_ext {a b : Flip} (h₁ : a.1 = b.1) (h₂ : a.2 = b.2) : a = b := Prod.ext h₁ h₂

theorem reflectionAt_mul_self (s : ℝ) : reflectionAt s * reflectionAt s = 1 :=
  flip_ext (show s + (((-1 : ℤˣ) : ℤ) : ℝ) * s = 0 by push_cast; ring)
    (show (-1 : ℤˣ) * -1 = 1 by decide)

theorem reflectionAt_zpow (s : ℝ) (k : ℤ) :
    reflectionAt s ^ k = if Even k then 1 else reflectionAt s := by
  rcases Int.even_or_odd k with hk | hk
  · obtain ⟨m, rfl⟩ := hk
    rw [if_pos ⟨m, rfl⟩, zpow_add, ← (Commute.refl (reflectionAt s)).mul_zpow,
      reflectionAt_mul_self, one_zpow]
  · obtain ⟨m, rfl⟩ := hk
    rw [if_neg (Int.not_even_two_mul_add_one m), zpow_add, zpow_mul, zpow_two,
      reflectionAt_mul_self, one_zpow, one_mul, zpow_one]

theorem eq_reflectionAt (φ : reflections) : φ.1 = ofGen (reflectionAt (φ.1 gen).1) :=
  (ofGen_apply_gen φ.1).symm.trans (congrArg ofGen (flip_ext rfl φ.2))

theorem apply_reflections (φ : reflections) (γ : Multiplicative ℤ) :
    φ.1 γ = if Even γ.toAdd then 1 else reflectionAt (φ.1 gen).1 := by
  conv_lhs => rw [eq_reflectionAt φ]
  rw [zpowersHom_apply, reflectionAt_zpow]

/-- The derivative of a curve with constant sign is that of its translation part. -/
theorem mfderiv_flip {f : ℝ → ℝ} {a : ℝ} (e : ℤˣ) (hf : HasDerivAt f a 0) :
    MDifferentiableAt 𝓘(ℝ, ℝ) flipModel (fun t => mkFlip (f t) e) 0 ∧
      @id (ℝ × FlipGroup.E₀) (mfderiv 𝓘(ℝ, ℝ) flipModel (fun t => mkFlip (f t) e) 0 (1 : ℝ)) =
        (a, 0) := by
  let _ : ChartedSpace FlipGroup.E₀ ℤˣ := signCharts
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f 0 := hf.differentiableAt.mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, FlipGroup.E₀) (fun _ : ℝ => e) 0 :=
    mdifferentiableAt_const
  refine ⟨h1.prodMk h2, ?_⟩
  refine (congrArg (fun L => @id (ℝ × FlipGroup.E₀) (L (1 : ℝ))) (h1.mfderiv_prod h2)).trans ?_
  refine Prod.ext ?_ (Subsingleton.elim (α := FlipGroup.E₀) _ _)
  show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f 0) (1 : ℝ) = a
  rw [mfderiv_eq_fderiv]
  refine Eq.trans ?_ hf.deriv
  show (fderiv ℝ f 0) (1 : ℝ) = deriv f 0
  exact fderiv_apply_one_eq_deriv

/-- A reflection acts on the Lie algebra by `-1`. -/
theorem adRepresentation_reflectionAt (s : ℝ) (X : lieAlgebra) :
    LieGroup.adRepresentation flipModel Flip (reflectionAt s) X = -X := by
  rw [eq_smul_basisVector X, map_smul, ← smul_neg]
  congr 1
  have hu := mfderiv_flip 1 (hasDerivAt_id (0 : ℝ))
  have hm : ContMDiff flipModel flipModel ∞ fun a : Flip =>
      reflectionAt s * a * (reflectionAt s)⁻¹ := contMDiff_mul_right.comp contMDiff_mul_left
  have hcomp := mfderiv_comp_apply (I' := flipModel) (I'' := flipModel) (0 : ℝ)
    (g := fun a : Flip => reflectionAt s * a * (reflectionAt s)⁻¹)
    (f := fun t : ℝ => mkFlip t 1) (hm.mdifferentiable (by simp) _) hu.1 (1 : ℝ)
  have he : (fun a : Flip => reflectionAt s * a * (reflectionAt s)⁻¹) ∘
      (fun t : ℝ => mkFlip t 1) = fun t => mkFlip (-t) 1 := funext fun t =>
    flip_ext (show s + (((-1 : ℤˣ) : ℤ) : ℝ) * t +
        ((((-1 : ℤˣ) * 1 : ℤˣ) : ℤ) : ℝ) * -((((-1 : ℤˣ) : ℤ) : ℝ) * s) = -t by
      push_cast
      ring) (show (-1 : ℤˣ) * 1 * -1 = 1 by decide)
  rw [he] at hcomp
  refine Eq.trans ?_ ((hcomp.symm.trans (mfderiv_flip 1 (hasDerivAt_id (0 : ℝ)).neg).2).trans
    (show ((-1 : ℝ), (0 : FlipGroup.E₀)) = @id (ℝ × FlipGroup.E₀) (-basisVector) from
      Prod.ext rfl (Subsingleton.elim (α := FlipGroup.E₀) _ _)))
  exact congrArg _ hu.2.symm

variable (φ : reflections)

/-- The coefficients at a reflection. -/
abbrev flipRep : Rep.{0} ℝ (Multiplicative ℤ) :=
  Rep.of ((LieGroup.adRepresentation flipModel Flip).comp φ.1)

theorem flipRep_apply (γ : Multiplicative ℤ) (X : lieAlgebra) :
    LieGroup.adRepresentation flipModel Flip (φ.1 γ) X = if Even γ.toAdd then X else -X := by
  rw [apply_reflections φ γ]
  split_ifs
  · simp
  · exact adRepresentation_reflectionAt _ X

/-- The cocycle with value `v` at the generator. -/
def flipCocycle (v : lieAlgebra) : cocycles₁ (flipRep φ) :=
  ⟨fun γ => if Even γ.toAdd then 0 else v,
    (mem_cocycles₁_iff (A := flipRep φ) _).2 fun g h => by
      refine Eq.trans ?_ (congrArg (fun s => s + _) (flipRep_apply φ g _).symm)
      show (if Even (g * h).toAdd then (0 : lieAlgebra) else v) = _
      rw [toAdd_mul]
      by_cases hg : Even g.toAdd <;> by_cases hh : Even h.toAdd <;>
        simp [hg, hh, Int.even_add]⟩

theorem flipCocycle_gen (v : lieAlgebra) : flipCocycle φ v gen = v := by
  show (if Even gen.toAdd then (0 : lieAlgebra) else v) = v
  exact if_neg (by simp [gen])

/-- Every cocycle at a reflection is a coboundary. -/
theorem subsingleton_flipClass : Subsingleton (H1 (flipRep φ)) := by
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (H1π _)).1 inferInstance a
  refine (H1π_eq_zero_iff (A := flipRep φ) z).2 ⟨(-(1 / 2 : ℝ)) • (show lieAlgebra from z gen), ?_⟩
  rw [show z = flipCocycle φ (z gen) from cocycle_ext (flipCocycle_gen φ _).symm]
  funext γ
  rw [d₀₁_hom_apply]
  refine (congrArg (fun Y : lieAlgebra => Y - _) (flipRep_apply φ γ _)).trans ?_
  rw [flipCocycle_gen]
  show _ = if Even γ.toAdd then (0 : lieAlgebra) else _
  split_ifs
  · exact sub_self _
  · rw [sub_eq_add_neg, ← neg_smul, ← add_smul, show -(-(1 / 2 : ℝ)) + -(-(1 / 2)) = 1 by norm_num,
      one_smul]

/-- The curve through `φ` whose translation part moves with speed `a`. -/
def flipCurve (a t : ℝ) : reflections :=
  ⟨ofGen (reflectionAt ((φ.1 gen).1 + t * a)), congrArg (fun a : Flip => a.2) (ofGen_gen _)⟩

theorem flipCurve_gen (a t : ℝ) :
    ((flipCurve φ a t).1 gen).1 = (φ.1 gen).1 + t * a :=
  congrArg (fun a : Flip => a.1) (ofGen_gen (reflectionAt ((φ.1 gen).1 + t * a)))

theorem flipCurve_zero (a : ℝ) : flipCurve φ a 0 = φ :=
  Subtype.ext (by
    show ofGen (reflectionAt ((φ.1 gen).1 + 0 * a)) = φ.1
    rw [zero_mul, add_zero, ← eq_reflectionAt])

theorem isSmoothCurve_flipCurve (a : ℝ) :
    IsSmoothCurve flipModel fun t => (flipCurve φ a t).1 := IsSmoothCurve.of_contMDiff fun γ => by
  let _ : ChartedSpace FlipGroup.E₀ ℤˣ := signCharts
  rw [show (fun t => (flipCurve φ a t).1 γ) = fun t =>
    if Even γ.toAdd then 1 else reflectionAt ((φ.1 gen).1 + t * a) from funext fun t => by
      rw [apply_reflections (flipCurve φ a t) γ, flipCurve_gen φ a t]]
  by_cases h : Even γ.toAdd
  · simp only [if_pos h]
    exact contMDiff_const
  · simp only [if_neg h]
    exact ((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff).prodMk
      contMDiff_const

/-- Curves with the same translated values have the same velocity. -/
theorem velocity_congr {c : ℝ → Multiplicative ℤ →* Flip} {γ : Multiplicative ℤ} {f : ℝ → Flip}
    (h : (fun t => c t γ * (c 0 γ)⁻¹) = f) :
    @id (ℝ × FlipGroup.E₀) (velocity flipModel c γ) =
      @id (ℝ × FlipGroup.E₀) (mfderiv 𝓘(ℝ, ℝ) flipModel f 0 (1 : ℝ)) :=
  congrArg (fun g : ℝ → Flip =>
    @id (ℝ × FlipGroup.E₀) (mfderiv 𝓘(ℝ, ℝ) flipModel g 0 (1 : ℝ))) h

/-- The velocity of a curve of reflections is the cocycle of its value at the generator. -/
theorem velocity_reflections (c : ℝ → reflections) (γ : Multiplicative ℤ) :
    velocity flipModel (fun t => (c t).1) γ =
      if Even γ.toAdd then 0 else velocity flipModel (fun t => (c t).1) gen := by
  by_cases h : Even γ.toAdd
  · rw [if_pos h]
    refine (velocity_congr (c := fun t => (c t).1) (f := fun _ => (1 : Flip)) (funext fun t => by
      rw [apply_reflections (c t) γ, apply_reflections (c 0) γ, if_pos h, if_pos h]
      simp)).trans ?_
    rw [mfderiv_const]
    rfl
  · rw [if_neg h]
    refine (velocity_congr (c := fun t => (c t).1) (funext fun t => ?_)).trans
      (velocity_congr (c := fun t => (c t).1) rfl).symm
    have e : ∀ u, reflectionAt ((c u).1 gen).1 = (c u).1 gen := fun u =>
      flip_ext rfl (c u).2.symm
    rw [apply_reflections (c t) γ, apply_reflections (c 0) γ, if_neg h, if_neg h, e, e]

/-- A curve of reflections has as velocity a cocycle. -/
theorem exists_cocycle_reflections (c : ℝ → reflections) :
    ∃ z : cocycles₁ (flipRep (c 0)), ∀ γ, z γ = velocity flipModel (fun t => (c t).1) γ :=
  ⟨flipCocycle _ (velocity flipModel (fun t => (c t).1) gen),
    fun γ => (velocity_reflections c γ).symm⟩

/-- The reflection whose translation part is the coordinate. -/
def reflectionParam (x : line₁) : reflections :=
  ⟨ofGen (reflectionAt (x.1 0)), congrArg (fun a : Flip => a.2) (ofGen_gen _)⟩

theorem isOpen_reflections : IsOpen[homTopology (Multiplicative ℤ) Flip] reflections :=
  letI := homTopology (Multiplicative ℤ) Flip
  ((isOpen_discrete ({-1} : Set ℤˣ)).preimage (continuous_snd :
    Continuous fun a : ℝ × ℤˣ => a.2)).preimage
      ((continuous_apply (A := fun _ : Multiplicative ℤ => Flip) gen).comp continuous_induced_dom)

theorem contMDiff_reflectionParam (γ : Multiplicative ℤ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) flipModel ∞ fun x => (reflectionParam x).1 γ := by
  let _ : ChartedSpace FlipGroup.E₀ ℤˣ := signCharts
  rw [show (fun x => (reflectionParam x).1 γ) = fun x : line₁ =>
    if Even γ.toAdd then 1 else reflectionAt (x.1 0) from funext fun x => by
      show ofGen (reflectionAt (x.1 0)) γ = _
      rw [zpowersHom_apply, reflectionAt_zpow]]
  by_cases h : Even γ.toAdd
  · simp only [if_pos h]
    exact contMDiff_const
  · simp only [if_neg h]
    exact contMDiff_coord.prodMk contMDiff_const

/-- The derivative of the coordinate shifted by `b`, as translation part with constant sign. -/
theorem mfderiv_translation (x : line₁) (v : EuclideanSpace ℝ (Fin 1)) (b : ℝ) (e : ℤˣ) :
    @id (ℝ × FlipGroup.E₀) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) flipModel
      (fun y : line₁ => mkFlip (y.1 0 + b) e) x v) = (v 0, 0) := by
  let _ : ChartedSpace FlipGroup.E₀ ℤˣ := signCharts
  have h0 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) (fun y : line₁ => y.1 0) x :=
    contMDiff_coord.mdifferentiable (by simp) x
  have hb : DifferentiableAt ℝ (fun s : ℝ => s + b) (x.1 0) := differentiableAt_id.add_const b
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ)
      (fun y : line₁ => y.1 0 + b) x := hb.mdifferentiableAt.comp x h0
  have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, FlipGroup.E₀)
      (fun _ : line₁ => e) x := mdifferentiableAt_const
  refine (congrArg (fun L => @id (ℝ × FlipGroup.E₀) (L v)) (h1.mfderiv_prod h2)).trans ?_
  refine Prod.ext ?_ (Subsingleton.elim (α := FlipGroup.E₀) _ _)
  show @id ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) (fun y : line₁ => y.1 0 + b) x v) =
    v 0
  have h3 := mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ)) x (g := fun s : ℝ => s + b)
    (f := fun y : line₁ => y.1 0) hb.mdifferentiableAt h0 v
  rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id] at h3
  exact h3.trans (mfderiv_coord x v)

theorem isLocalParametrization_reflectionParam :
    IsLocalParametrization flipModel fun x => (reflectionParam x).1 := by
  let _ := homTopology (Multiplicative ℤ) Flip
  refine ⟨?_, ?_, contMDiff_reflectionParam, fun x v hv => ?_⟩
  · refine Function.LeftInverse.isEmbedding
      (f := fun φ => (⟨EuclideanSpace.single 0 (φ gen).1, trivial⟩ : line₁)) (fun y => ?_) ?_ ?_
    · refine Subtype.ext ?_
      ext i
      fin_cases i
      simp [reflectionParam]
      rfl
    · exact (((PiLp.continuous_toLp 2 _).comp (continuous_single 0)).comp
        ((continuous_fst : Continuous fun a : ℝ × ℤˣ => a.1).comp
          ((continuous_apply (A := fun _ : Multiplicative ℤ => Flip) gen).comp
            continuous_induced_dom))).subtype_mk _
    · exact continuous_induced_rng.2 (continuous_pi fun γ => (contMDiff_reflectionParam γ).continuous)
  · convert isOpen_reflections
    refine Set.eq_of_subset_of_subset (Set.range_subset_iff.2 fun y => (reflectionParam y).2)
      fun φ hφ => ⟨⟨EuclideanSpace.single 0 (φ gen).1, trivial⟩, ?_⟩
    show ofGen (reflectionAt (EuclideanSpace.single (0 : Fin 1) (φ gen).1 0)) = φ
    rw [show EuclideanSpace.single (0 : Fin 1) (φ gen).1 0 = (φ gen).1 by simp]
    exact (eq_reflectionAt ⟨φ, hφ⟩).symm
  · have h1 := hv gen
    have h2 := mfderiv_translation x v 0 (-1)
    rw [show (fun y : line₁ => mkFlip (y.1 0 + 0) (-1)) = fun y => (reflectionParam y).1 gen from
      funext fun y => flip_ext (by
        rw [show (reflectionParam y).1 gen = reflectionAt (y.1 0) from ofGen_gen _]
        exact add_zero _) (reflectionParam y).2.symm] at h2
    have h3 : @id (EuclideanSpace ℝ (Fin 1)) v 0 = 0 := congrArg Prod.fst (h2.symm.trans (congrArg _ h1))
    exact PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact h3

/-- The reflections of the line are smooth points. -/
theorem isSmoothPoint_reflections : IsSmoothPoint flipModel φ.1 := by
  let x : line₁ := ⟨EuclideanSpace.single 0 (φ.1 gen).1, trivial⟩
  have hx : (reflectionParam x).1 = φ.1 := by
    show ofGen (reflectionAt (EuclideanSpace.single (0 : Fin 1) (φ.1 gen).1 0)) = φ.1
    rw [show EuclideanSpace.single (0 : Fin 1) (φ.1 gen).1 0 = (φ.1 gen).1 by simp]
    exact (eq_reflectionAt φ).symm
  refine ⟨1, line₁, _, isLocalParametrization_reflectionParam, x, hx, fun u hu => ?_⟩
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (@id (ℝ × FlipGroup.E₀) (u gen)).1
  refine ⟨v, fun γ => ?_⟩
  obtain ⟨c, -, -, hcv⟩ := isLocalParametrization_reflectionParam.exists_isSmoothCurve x v
    isOpen_reflections (reflectionParam x).2
  let z : cocycles₁ (flipRep φ) :=
    ⟨u, (mem_cocycles₁_iff (A := flipRep φ) u).2 fun g h => (hu g h).trans (add_comm _ _)⟩
  have hgen : velocity flipModel (fun t => (c t).1) gen = u gen := by
    refine (hcv gen).trans ?_
    show @id (ℝ × FlipGroup.E₀) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) flipModel
      (fun y => (reflectionParam y).1 gen * ((reflectionParam x).1 gen)⁻¹) x v) =
        @id (ℝ × FlipGroup.E₀) (u gen)
    rw [show (fun y => (reflectionParam y).1 gen * ((reflectionParam x).1 gen)⁻¹) =
      fun y : line₁ => mkFlip (y.1 0 + -(x.1 0)) 1 from funext fun y => by
      rw [show (reflectionParam y).1 gen = reflectionAt (y.1 0) from ofGen_gen _,
        show (reflectionParam x).1 gen = reflectionAt (x.1 0) from ofGen_gen _,
        inv_eq_of_mul_eq_one_right (reflectionAt_mul_self _)]
      exact flip_ext (show y.1 0 + (((-1 : ℤˣ) : ℤ) : ℝ) * x.1 0 = y.1 0 + -(x.1 0) by
        push_cast; ring) (show (-1 : ℤˣ) * -1 = 1 by decide)]
    refine (mfderiv_translation x v _ 1).trans ?_
    exact Prod.ext (by simp [v]) (Subsingleton.elim (α := FlipGroup.E₀) _ _)
  calc u γ = flipCocycle φ (u gen) γ := congrFun (congrArg Subtype.val
        (show z = flipCocycle φ (u gen) from cocycle_ext (flipCocycle_gen φ (u gen)).symm)) γ
    _ = velocity flipModel (fun t => (c t).1) γ := by
      rw [velocity_reflections c γ, hgen]
      rfl
    _ = _ := by rw [hcv γ, hx]

/-- The point is the smooth quotient of the reflections of the line, one orbit. -/
theorem isSmoothQuotient_orbit :
    IsSmoothQuotient flipModel 𝓘(ℝ, FlipGroup.E₀) reflections
      fun _ => (0 : FlipGroup.E₀) where
  isOpen := isOpen_reflections
  conj_mem g ψ hψ := by
    show g.2 * (ψ gen).2 * g.2 = -1
    rw [hψ, mul_neg, mul_one, neg_mul, Int.units_mul_self]
  isSmoothPoint ψ hψ := isSmoothPoint_reflections ⟨ψ, hψ⟩
  surjective a := ⟨⟨ofGen (reflectionAt 0), congrArg (fun a : Flip => a.2) (ofGen_gen _)⟩,
    Subsingleton.elim _ _⟩
  eq_iff ψ ψ' := by
    refine iff_of_true rfl ⟨mkFlip (((ψ'.1 gen).1 - (ψ.1 gen).1) / 2) 1, ?_⟩
    have h : ∀ χ : reflections, χ.1 gen = reflectionAt (χ.1 gen).1 := fun χ => flip_ext rfl χ.2
    refine MonoidHom.ext_mint ?_
    refine (congrArg (fun r => mkFlip (((ψ'.1 gen).1 - (ψ.1 gen).1) / 2) 1 * r *
      (mkFlip (((ψ'.1 gen).1 - (ψ.1 gen).1) / 2) 1)⁻¹) (h ψ)).trans
        (Eq.trans (flip_ext ?_ ?_) (h ψ').symm)
    · show ((ψ'.1 gen).1 - (ψ.1 gen).1) / 2 + (((1 : ℤˣ) : ℤ) : ℝ) * (ψ.1 gen).1 + (((1 * -1 : ℤˣ) : ℤ) : ℝ) *
        -((((1 : ℤˣ) : ℤ) : ℝ) * (((ψ'.1 gen).1 - (ψ.1 gen).1) / 2)) = (ψ'.1 gen).1
      push_cast
      ring
    · show (1 : ℤˣ) * -1 * 1 = -1
      simp
  submersion n V ρ _ :=
    ⟨contMDiff_const, fun x w => ⟨0, Subsingleton.elim (α := FlipGroup.E₀) _ _⟩⟩

/-- The projection of the reflections that singles out the one in the origin. -/
def jump (φ : reflections) : ℤˣ := if (φ.1 gen).1 = 0 then 1 else -1

/-- The identification with the tangent space of a point. -/
def zeroClass (φ : reflections) : H1 (flipRep φ) ≃ₗ[ℝ] FlipGroup.E₀ :=
  haveI := subsingleton_flipClass φ
  LinearEquiv.ofSubsingleton _ _

/-- The orbit of reflections has a point as quotient, with zero tangent space. -/
theorem isTangentIdentification_orbit :
    IsTangentIdentification flipModel 𝓘(ℝ, FlipGroup.E₀) reflections (fun _ => (0 : FlipGroup.E₀))
      fun φ => zeroClass φ where
  isSmoothQuotient := isSmoothQuotient_orbit
  exists_cocycle c _ := by
    obtain ⟨z, hz⟩ := exists_cocycle_reflections c
    refine ⟨z, hz, ?_⟩
    refine (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, FlipGroup.E₀))
      (0 : FlipGroup.E₀) (0 : ℝ)).congr_mfderiv ?_
    exact ContinuousLinearMap.ext fun t => Subsingleton.elim (α := FlipGroup.E₀) _ _

/-- A projection that jumps inside an orbit has none. -/
theorem not_isTangentIdentification_jump :
    letI : Unique FlipGroup.E₀ := uniqueModel
    letI : ChartedSpace FlipGroup.E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
    haveI : IsManifold 𝓘(ℝ, FlipGroup.E₀) ∞ ℤˣ := IsManifold.of_discreteTopology _
    ¬ IsTangentIdentification flipModel 𝓘(ℝ, FlipGroup.E₀) reflections jump
      fun φ => zeroClass φ := by
  intro h
  let _ : Unique FlipGroup.E₀ := uniqueModel
  let _ : ChartedSpace FlipGroup.E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  have : IsManifold 𝓘(ℝ, FlipGroup.E₀) ∞ ℤˣ := IsManifold.of_discreteTopology _
  let φ₀ : reflections := ⟨ofGen (reflectionAt 0), congrArg (fun a : Flip => a.2) (ofGen_gen _)⟩
  have hφ₀ : (φ₀.1 gen).1 = 0 := congrArg (fun a : Flip => a.1) (ofGen_gen (reflectionAt 0))
  obtain ⟨z, -, hz⟩ := h.exists_cocycle (flipCurve φ₀ 1) (isSmoothCurve_flipCurve φ₀ 1).contMDiffAt
  have hc := hz.continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (jump ∘ flipCurve φ₀ 1) t = (jump ∘ flipCurve φ₀ 1) 0 :=
    hc.eventually (isOpen_discrete ({(jump ∘ flipCurve φ₀ 1) 0} : Set ℤˣ) |>.mem_nhds rfl)
  obtain ⟨t, ht, ht0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), _).exists
  simp [jump, flipCurve_gen, hφ₀, show t ≠ 0 from ht0] at ht

end Orbit

end Goldman.TangentIdentificationSanity

end

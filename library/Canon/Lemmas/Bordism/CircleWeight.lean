/-
The weight of a gluing of products with the circle vanishes.
-/
import Canon.Bordism.Extended
import Canon.Bordism.Reverse
import Canon.Surface.Torus
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The weight of a gluing of products with the circle

For an identification `e` of a closed surface `S` with `M × S¹`, the complex conjugation of the
second factor is a diffeomorphism of `S` which reverses orientation and fixes `M × {1}` pointwise.
On a product `Y × S¹` the same map restricts to it on both ends.  Hence the three subspaces in the
Maslov index of a gluing of two products with the circle are invariant under an involution which
changes the sign of the intersection form, and the Maslov index vanishes.

## Main results

* `LinearMap.BilinForm.maslovIndexB_eq_zero_of_antisymplectic`: the Maslov index of three
  subspaces invariant under an involution which changes the sign of the form vanishes.
* `BordismB.map_circleReflection_mem_pushLagrangian`,
  `BordismB.map_circleReflection_mem_pullLagrangian`: the subspaces carried through a product with
  the circle are invariant under the reflection.
* `BordismB.maslovIndexB_prodCircle_eq_zero`: the Maslov index of such a gluing vanishes.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The Maslov index of three subspaces invariant under an antisymplectic involution
vanishes**: the involution turns the quadratic form of the index into its negative. -/
theorem maslovIndexB_eq_zero_of_antisymplectic (β : LinearMap.BilinForm ℝ V) (σ : V →ₗ[ℝ] V)
    (hσ : ∀ v, σ (σ v) = v) (hβ : ∀ v w, β (σ v) (σ w) = -β v w) {L₁ L₂ L₃ : Submodule ℝ V}
    (h₁ : ∀ v ∈ L₁, σ v ∈ L₁) (h₂ : ∀ v ∈ L₂, σ v ∈ L₂) (h₃ : ∀ v ∈ L₃, σ v ∈ L₃) :
    β.maslovIndexB L₁ L₂ L₃ = 0 := by
  have hmem : ∀ p ∈ maslovDomain L₁ L₂ L₃, σ.prodMap σ p ∈ maslovDomain L₁ L₂ L₃ := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hab⟩
    refine ⟨⟨h₁ a ha, h₂ b hb⟩, ?_⟩
    show σ a + σ b ∈ L₃
    rw [← map_add]
    exact h₃ _ hab
  let φ : maslovDomain L₁ L₂ L₃ →ₗ[ℝ] maslovDomain L₁ L₂ L₃ :=
    (σ.prodMap σ).restrict hmem
  have hφ : φ ∘ₗ φ = LinearMap.id :=
    LinearMap.ext fun p => Subtype.ext (Prod.ext (hσ p.1.1) (hσ p.1.2))
  let e : QuadraticMap.IsometryEquiv (maslovForm β L₁ L₂ L₃) (-maslovForm β L₁ L₂ L₃) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap φ φ hφ hφ
      map_app' := fun p => by
        show -(β (σ p.1.2) (σ p.1.1 + σ p.1.2)) = β p.1.2 (p.1.1 + p.1.2)
        rw [← map_add, hβ, neg_neg] }
  have h := QuadraticMap.Equivalent.sigPos_eq ⟨e⟩
  rw [sigPos_neg] at h
  rw [maslovIndexB, h, sub_self]

end LinearMap.BilinForm

namespace BordismB

/-- Complex conjugation of the circle, as a diffeomorphism. -/
def circleConjugation : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := Equiv.inv Circle
  contMDiff_toFun := contMDiff_inv (𝓡 1) ∞
  contMDiff_invFun := contMDiff_inv (𝓡 1) ∞

variable {M N P : ClosedOrientedManifold 1} {S S' S'' : ClosedOrientedManifold 2}

/-- The reflection of a surface identified with `M × S¹`: complex conjugation of the second
factor. -/
def circleReflection (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle) :
    S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier :=
  (e.trans (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡 1) M.carrier ∞)
    circleConjugation)).trans e.symm

/-- The reflection in the product. -/
theorem apply_circleReflection (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
    (p : S.carrier) : e (circleReflection e p) = ((e p).1, ((e p).2)⁻¹) :=
  e.apply_symm_apply _

/-- The reflection reverses orientation. -/
theorem reverses_circleReflection {e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e) :
    S.orientation.Reverses S.orientation (circleReflection e) := by
  have h1 : (M.orientation.prod Surface.circleOrientation).Preserves
      (M.orientation.prod (-Surface.circleOrientation))
      (Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡 1) M.carrier ∞) circleConjugation) :=
    Manifold.Orientation.Preserves.prodMap
      (Manifold.Orientation.preserves_diffeomorph_refl _) Surface.reverses_circleOrientation_inv
      ((Diffeomorph.refl (𝓡 1) M.carrier ∞).mdifferentiable (by simp))
      (circleConjugation.mdifferentiable (by simp))
  rw [Manifold.Orientation.prod_neg] at h1
  exact Manifold.Orientation.Preserves.diffeomorph_trans
    (Manifold.Orientation.Preserves.diffeomorph_trans he h1)
    (Manifold.Orientation.preserves_neg_neg_iff.2 he.diffeomorph_symm)

/-- The reflection is an involution on cohomology. -/
theorem map_circleReflection_map_circleReflection
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
    (v : singularCohomologyB ℝ S.carrier ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1
        ⟨circleReflection e, (circleReflection e).continuous⟩
      (singularCohomologyB.map ℝ ℝ 1
        ⟨circleReflection e, (circleReflection e).continuous⟩ v) = v := by
  have h : (⟨circleReflection e, (circleReflection e).continuous⟩ : C(S.carrier, S.carrier)).comp
      ⟨circleReflection e, (circleReflection e).continuous⟩ = ContinuousMap.id S.carrier := by
    ext p
    refine e.injective ?_
    change e (circleReflection e (circleReflection e p)) = e p
    rw [apply_circleReflection, apply_circleReflection, inv_inv]
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h, singularCohomologyB.map_id,
    LinearMap.id_apply]

/-- A diffeomorphism of a surface which reverses orientation changes the sign of its intersection
form. -/
theorem apply_map_map_of_reverses {S : ClosedOrientedManifold (1 + 1)}
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hβ : S.IsCupPairing ℝ β) (f : S.carrier ≃ₘ^∞⟮𝓡 (1 + 1), 𝓡 (1 + 1)⟯ S.carrier)
    (hf : S.orientation.Reverses S.orientation f) (v w : singularCohomologyB ℝ S.carrier ℝ 1) :
    β (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩ v)
      (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩ w) = -β v w := by
  obtain ⟨z, hz, h⟩ := id hβ
  have hneg : S.reverse.IsCupPairing ℝ (-β) := by
    refine ⟨-z, Manifold.IsFundamentalCycle.neg hz, fun φ ψ => ?_⟩
    exact (congrArg Neg.neg (h φ ψ)).trans (map_neg _ z).symm
  exact ClosedOrientedManifold.IsCupPairing.apply_map_map (N := S.reverse) hβ hneg f hf v w

/-- The reflection changes the sign of the intersection form. -/
theorem apply_map_circleReflection {e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β) (v w : singularCohomologyB ℝ S.carrier ℝ 1) :
    β (singularCohomologyB.map ℝ ℝ 1 ⟨circleReflection e, (circleReflection e).continuous⟩ v)
      (singularCohomologyB.map ℝ ℝ 1 ⟨circleReflection e, (circleReflection e).continuous⟩ w) =
      -β v w :=
  apply_map_map_of_reverses hβ (circleReflection e) (reverses_circleReflection he) v w

/-- The classes that vanish on `M × {1}` are invariant under the reflection. -/
theorem map_circleReflection_mem_ker_slice
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle) {f : C(M.carrier, S.carrier)}
    (hf : ∀ x, f x = e.symm (x, 1)) {v : singularCohomologyB ℝ S.carrier ℝ 1}
    (hv : v ∈ LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 f)) :
    singularCohomologyB.map ℝ ℝ 1 ⟨circleReflection e, (circleReflection e).continuous⟩ v ∈
      LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 f) := by
  have h : (⟨circleReflection e, (circleReflection e).continuous⟩ : C(S.carrier, S.carrier)).comp f
      = f := by
    ext x
    refine e.injective ?_
    change e (circleReflection e (f x)) = e (f x)
    rw [apply_circleReflection, hf, e.apply_symm_apply, inv_one]
  rw [LinearMap.mem_ker] at hv ⊢
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h, hv]

section Through

variable {B : BordismB S S'} {Y : BordismB M N}
  (ψ : B.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ (1 + 1)).prod (𝓡 1)⟯ Y.carrier × Circle)
  (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
  (e' : S'.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle)
  (hin : ∀ p, ψ (B.inEnd p) = (Y.inEnd (e p).1, (e p).2))
  (hout : ∀ q, ψ (B.outEnd q) = (Y.outEnd (e' q).1, (e' q).2))

include hin hout in
/-- There is a map of a product with the circle into itself which restricts to the reflections
of its two ends. -/
theorem exists_reflection_prodCircle : ∃ R : C(B.carrier, B.carrier),
    R.comp B.inEnd = B.inEnd.comp ⟨circleReflection e, (circleReflection e).continuous⟩ ∧
    R.comp B.outEnd = B.outEnd.comp ⟨circleReflection e', (circleReflection e').continuous⟩ := by
  refine ⟨⟨fun b => ψ.symm ((ψ b).1, ((ψ b).2)⁻¹), ψ.symm.continuous.comp
    ((continuous_fst.comp ψ.continuous).prodMk (continuous_snd.comp ψ.continuous).inv)⟩, ?_, ?_⟩
  · ext p
    refine ψ.injective ?_
    change ψ (ψ.symm ((ψ (B.inEnd p)).1, ((ψ (B.inEnd p)).2)⁻¹)) =
      ψ (B.inEnd (circleReflection e p))
    rw [ψ.apply_symm_apply, hin, hin, apply_circleReflection]
  · ext q
    refine ψ.injective ?_
    change ψ (ψ.symm ((ψ (B.outEnd q)).1, ((ψ (B.outEnd q)).2)⁻¹)) =
      ψ (B.outEnd (circleReflection e' q))
    rw [ψ.apply_symm_apply, hout, hout, apply_circleReflection]

include ψ hin hout in
/-- A subspace invariant under the reflection, carried forward through a product with the
circle, is invariant. -/
theorem map_circleReflection_mem_pushLagrangian
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hL : ∀ v ∈ L, singularCohomologyB.map ℝ ℝ 1
      ⟨circleReflection e, (circleReflection e).continuous⟩ v ∈ L)
    {v : singularCohomologyB ℝ S'.carrier ℝ 1} (hv : v ∈ B.pushLagrangian L) :
    singularCohomologyB.map ℝ ℝ 1 ⟨circleReflection e', (circleReflection e').continuous⟩ v ∈
      B.pushLagrangian L := by
  obtain ⟨R, hRin, hRout⟩ := exists_reflection_prodCircle ψ e e' hin hout
  obtain ⟨c, hc, rfl⟩ := hv
  refine ⟨singularCohomologyB.map ℝ ℝ 1 R c, ?_, ?_⟩
  · show singularCohomologyB.map ℝ ℝ 1 B.inEnd (singularCohomologyB.map ℝ ℝ 1 R c) ∈ L
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hRin,
      singularCohomologyB.map_comp, LinearMap.comp_apply]
    exact hL _ hc
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hRout,
      singularCohomologyB.map_comp, LinearMap.comp_apply]

include ψ hin hout in
/-- A subspace invariant under the reflection, carried back through a product with the circle,
is invariant. -/
theorem map_circleReflection_mem_pullLagrangian
    {L : Submodule ℝ (singularCohomologyB ℝ S'.carrier ℝ 1)}
    (hL : ∀ v ∈ L, singularCohomologyB.map ℝ ℝ 1
      ⟨circleReflection e', (circleReflection e').continuous⟩ v ∈ L)
    {v : singularCohomologyB ℝ S.carrier ℝ 1} (hv : v ∈ B.pullLagrangian L) :
    singularCohomologyB.map ℝ ℝ 1 ⟨circleReflection e, (circleReflection e).continuous⟩ v ∈
      B.pullLagrangian L := by
  obtain ⟨R, hRin, hRout⟩ := exists_reflection_prodCircle ψ e e' hin hout
  obtain ⟨c, hc, rfl⟩ := hv
  refine ⟨singularCohomologyB.map ℝ ℝ 1 R c, ?_, ?_⟩
  · show singularCohomologyB.map ℝ ℝ 1 B.outEnd (singularCohomologyB.map ℝ ℝ 1 R c) ∈ L
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hRout,
      singularCohomologyB.map_comp, LinearMap.comp_apply]
    exact hL _ hc
  · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hRin,
      singularCohomologyB.map_comp, LinearMap.comp_apply]

end Through

/-- **The Maslov index of a gluing of two products with the circle vanishes**, for the subspaces
of the classes that vanish on the slices at `1` of the three surfaces. -/
theorem maslovIndexB_prodCircle_eq_zero {B₁ : BordismB S S'} {B₂ : BordismB S' S''}
    {Y₁ : BordismB M N} {Y₂ : BordismB N P}
    (ψ₁ : B₁.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ (1 + 1)).prod (𝓡 1)⟯ Y₁.carrier × Circle)
    (ψ₂ : B₂.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ (1 + 1)).prod (𝓡 1)⟯ Y₂.carrier × Circle)
    (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
    {e' : S'.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle}
    (he' : S'.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e')
    (e'' : S''.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ P.carrier × Circle)
    (hin₁ : ∀ p, ψ₁ (B₁.inEnd p) = (Y₁.inEnd (e p).1, (e p).2))
    (hout₁ : ∀ q, ψ₁ (B₁.outEnd q) = (Y₁.outEnd (e' q).1, (e' q).2))
    (hin₂ : ∀ p, ψ₂ (B₂.inEnd p) = (Y₂.inEnd (e' p).1, (e' p).2))
    (hout₂ : ∀ q, ψ₂ (B₂.outEnd q) = (Y₂.outEnd (e'' q).1, (e'' q).2))
    {f : C(M.carrier, S.carrier)} (hf : ∀ x, f x = e.symm (x, 1))
    {f' : C(N.carrier, S'.carrier)} (hf' : ∀ x, f' x = e'.symm (x, 1))
    {f'' : C(P.carrier, S''.carrier)} (hf'' : ∀ x, f'' x = e''.symm (x, 1))
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S'.carrier ℝ 1)}
    (hβ : S'.IsCupPairing (p := 1) (q := 1) ℝ β) :
    β.maslovIndexB (B₁.pushLagrangian (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 f)))
      (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 f'))
      (B₂.pullLagrangian (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 f''))) = 0 :=
  LinearMap.BilinForm.maslovIndexB_eq_zero_of_antisymplectic β _
    (map_circleReflection_map_circleReflection e') (apply_map_circleReflection he' hβ)
    (fun _ hv => map_circleReflection_mem_pushLagrangian ψ₁ e e' hin₁ hout₁
      (fun _ => map_circleReflection_mem_ker_slice e hf) hv)
    (fun _ => map_circleReflection_mem_ker_slice e' hf')
    (fun _ hv => map_circleReflection_mem_pullLagrangian ψ₂ e' e'' hin₂ hout₂
      (fun _ => map_circleReflection_mem_ker_slice e'' hf'') hv)

end BordismB

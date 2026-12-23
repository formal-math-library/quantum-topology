/-
The stack of bundles from universal framed families.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Cover
import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Diagonal
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Universal
import Canon.Lemmas.RingTheory.SmoothOfTangent

/-!
# The stack of bundles is smooth

Universal framed families give the atlas of the stack of bundles.  Their parameters are formally
smooth, so the dimension of their tangent spaces at the rational points gives the dimension of the
stack.

## Main results

* `ClassicalLanglands.BunG.isAlgebraicStack_of_universalFrames`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry
open ClassicalLanglands.Picard (TwoChartCover)

/-- A nontrivial algebra of finite type over an algebraically closed field has a rational
point. -/
theorem Algebra.nonempty_algHom_of_finiteType (k B : Type u) [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [Nontrivial B] :
    Nonempty (B →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ m))).symm.toAlgHom.comp
      (Ideal.Quotient.mkₐ k m)⟩

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [Algebra.Smooth k H] {μ : H →ₗ[k] k}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H}

/-- **Universal framed families make the stack of bundles an algebraic stack**, locally of finite
type and smooth of dimension `d` if their spaces of point derivations have dimension `a² + d`. -/
theorem isAlgebraicStack_of_universalFrames (hc : FDComod.IsComatrix (k := k) c)
    (hμ : RightComodule.IsNormalizedIntegral μ)
    (hF : ∀ (m : ℤ) (a : ℕ), Nonempty (UniversalFrames C.toTwoChartCurve c m a)) {d : ℤ}
    (htan : ∀ {m : ℤ} {a : ℕ} (F : UniversalFrames C.toTwoChartCurve c m a) (i : F.ι)
      [Algebra (F.B i) k] [IsScalarTower k (F.B i) k],
      (Module.finrank k (Derivation k (F.B i) k) : ℤ) = (a : ℤ) ^ 2 + d) :
    let p := (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _)
    p.IsAlgebraicStack ∧ p.IsLocallyOfFiniteType ∧ p.HasSchematicDiagonal @IsAffineHom ∧
      p.IsSmoothOfDimension d := by
  intro p
  obtain ⟨F, M, hM, hft, hsurj⟩ := exists_atlas_family (X := X) (C := C) hc hF
  have hΔ : p.HasSchematicDiagonal @IsAffineHom := Bun.hasSchematicDiagonal_isAffineHom
  have hp : p.IsStackInGroupoids _ := isStackInGroupoids_spec
  -- the members with a point
  let ι' := {x : (m : ULift.{u} ℤ) × (a : ULift.{u} ℕ) × (F m.down a.down).ι //
    Nontrivial ((F x.1.down x.2.1.down).B x.2.2)}
  let x' : ι' → Bun X _ := fun x ↦ (M x.1.1.down x.1.2.1.down x.1.2.2).obj
  have hsurj' : ∀ (t : Bun X _) (s : (p.obj t).left),
      ∃ (i : ι') (z : Bun X _) (_ : z ⟶ x' i) (g : z ⟶ t), s ∈ Set.range (p.map g).left := by
    intro t s
    obtain ⟨x, z, f, g, w, hw⟩ := hsurj t s
    exact ⟨⟨x, PrimeSpectrum.nontrivial (f.base.left w)⟩, z, f, g, w, hw⟩
  have hrel : ∀ i : ι', p.IsSchematicAt (@SmoothOfRelativeDimension (i.1.2.1.down ^ 2)) (x' i) :=
    fun i ↦ hM _ _ _
  have hsm : ∀ i : ι', p.IsSchematicAt @Smooth (x' i) := fun i t ↦ by
    obtain ⟨z, φ, ψ, hz, hψ⟩ := hrel i t
    exact ⟨z, φ, ψ, hz, hψ.smooth⟩
  have hdim : ∀ i : ι', ∃ e : ℕ, (e : ℤ) = (i.1.2.1.down : ℤ) ^ 2 + d ∧
      SmoothOfRelativeDimension e (p.obj (x' i)).hom := by
    rintro ⟨⟨⟨m⟩, ⟨a⟩, i⟩, hi : Nontrivial _⟩
    have := (F m a).finitePresentation i
    have := (F m a).formallySmooth i hc hμ
    obtain ⟨χ⟩ := Algebra.nonempty_algHom_of_finiteType k ((F m a).B i)
    let := χ.toRingHom.toAlgebra
    have : IsScalarTower k ((F m a).B i) k := .of_algebraMap_eq fun r ↦ (χ.commutes r).symm
    have he := htan (F m a) i
    refine ⟨_, he, smoothOfRelativeDimension_of_tangent _ ?_⟩
    intro _ _
    exact Int.ofNat_inj.1 ((htan (F m a) i).trans he.symm)
  choose e he hn using hdim
  exact ⟨Functor.isAlgebraicStack_of_family hp hsurj' (fun a b h ↦ by
      obtain ⟨z, φ, ψ, h₁, -, h₂⟩ := hΔ a b h
      exact ⟨z, φ, ψ, h₁, trivial, h₂⟩) hsm,
    Functor.isLocallyOfFiniteType_of_family hp hsurj' hsm (fun i ↦ hft _ _ _), hΔ,
    Functor.isSmoothOfDimension_of_family hp hsurj' (r := fun i ↦ i.1.2.1.down ^ 2) hrel hn
      fun i ↦ by rw [he i]; push_cast; ring⟩

end ClassicalLanglands.BunG

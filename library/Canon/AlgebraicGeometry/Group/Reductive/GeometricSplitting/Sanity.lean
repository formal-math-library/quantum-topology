import Canon.AlgebraicGeometry.Group.Reductive.GeometricSplitting
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.GLTwo
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.NormTorusCharacter
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.Parity
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.SLTwo
import Mathlib.FieldTheory.Galois.Infinite

namespace ComplementaryLemmas.GeometricSplittingSanity

noncomputable section

open CategoryTheory ComplementaryLemmas.Kottwitz

/-- Over a Galois extension `Ω` the points of `G(Ω)` fixed by the Galois group come from `G(F)`. -/
theorem exists_of_fixed {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    {G : CommAlgCat.{0} F ⥤ GrpCat.{0}} {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (D : GeometricSplitting G Ω ι X Y) (g : G.obj (.of F Ω))
    (hg : ∀ σ : Ω ≃ₐ[F] Ω, (G.map (CommAlgCat.ofHom σ.toAlgHom)).hom g = g) :
    ∃ g₀ : G.obj (.of F F), (G.map (CommAlgCat.ofHom (Algebra.ofId F Ω))).hom g₀ = g := by
  obtain ⟨A, ⟨h⟩⟩ := D.isCorepresentable.has_corepresentation
  let φ : A →ₐ[F] Ω := (h.homEquiv.symm g).hom
  have hφ (a : A) : φ a ∈ (⊥ : Subalgebra F Ω) :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (φ a)).2 fun σ => by
      have := h.homEquiv_symm_comp g (CommAlgCat.ofHom σ.toAlgHom)
      exact congrArg (fun f => f.hom a) (this.trans (congrArg h.homEquiv.symm (hg σ)))
  let ψ : A →ₐ[F] F := (Algebra.botEquiv F Ω : _ →ₐ[F] F).comp (φ.codRestrict ⊥ hφ)
  refine ⟨h.homEquiv (CommAlgCat.ofHom ψ), (h.homEquiv_comp _ _).symm.trans ?_⟩
  refine (congrArg h.homEquiv (CommAlgCat.hom_ext (AlgHom.ext fun a => ?_))).trans
    (h.homEquiv.apply_symm_apply g)
  exact congrArg Subtype.val ((Algebra.botEquiv F Ω).symm_apply_apply ⟨φ a, hφ a⟩)

variable (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω]

/-- The group `GL₂` has a splitting over every extension, by the diagonal torus. -/
def glTwo : GeometricSplitting (GLTwo.group F) Ω Bool ReductivePinningSanity.GL2.XG (ℤ × ℤ) :=
  GLTwo.splitting F Ω

/-- Its cocharacter `(a, b)` is `z ↦ diag(z ^ a, z ^ b)`. -/
theorem glTwo_cocharacterValue (y : ℤ × ℤ) (z : Ωˣ) :
    Units.val (α := Matrix (Fin 2) (Fin 2) Ω) ((glTwo F Ω).cocharacterValue y z) =
      Matrix.diagonal ![((z ^ y.1 : Ωˣ) : Ω), ((z ^ y.2 : Ωˣ) : Ω)] :=
  GLTwo.cocharacterValue_apply F Ω y z

/-- The trivial group has no splitting with a torus of dimension one. -/
theorem isEmpty_trivial (ι Y : Type) [Finite ι] [AddCommGroup Y] [Module.Finite ℤ Y] :
    IsEmpty (GeometricSplitting ((Functor.const (CommAlgCat.{0} F)).obj (GrpCat.of PUnit.{1})) Ω ι
      ℤ Y) :=
  ⟨fun D => by
    let B := AddMonoidAlgebra Ω ℤ
    obtain ⟨a, ha⟩ := D.split.torus_surjective (AddMonoidAlgebra.single 1 1 : B)
    have h : HopfAlgebra.Points.ofAlgHom Ω D.coord (D.split.torus : D.coord →ₐ[Ω] B) = 1 :=
      (D.points B).symm.injective (Subsingleton.elim (α := PUnit) _ _)
    have h1 : D.split.torus a = algebraMap Ω B (Coalgebra.counit a) :=
      congrArg (fun p => p.val.ofConv a) h
    have h2 : (AddMonoidAlgebra.single 1 1 : B) = .single 0 (Coalgebra.counit a) := ha.symm.trans h1
    rcases AddMonoidAlgebra.single_inj.1 h2 with h | h
    · exact one_ne_zero h.1
    · exact one_ne_zero h.1⟩

/-- The group `π₁(SL₂)_Γ` is zero. -/
theorem slTwo_eq_zero (a : (SLTwo.splitting F Ω).FundamentalCoinvariants) : a = 0 :=
  SLTwo.eq_zero F Ω a

/-- In `π₁(GL₂)_Γ` the class of `z ↦ diag(z, 1)` has infinite order. -/
theorem glTwo_smul_eq_zero [Infinite Ω] {n : ℤ}
    (h : n • (glTwo F Ω).split.rootDatum.cocharacterImage (glTwo F Ω).cocharacterGaloisRep (1, 0) =
      0) : n = 0 :=
  GLTwo.smul_generator_eq_zero F Ω h

variable {F Ω} {d : F} {s : Ω} (hs : s * s = algebraMap F Ω d) (h2 : 2 * s ≠ 0)

include hs h2 in
/-- The torus of elements of norm one in `F(√d)`: the Galois group acts by `-1`, so its group
`π₁(T)_Γ` is killed by `2`, for every splitting. -/
theorem normTorus_two_smul {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (D : GeometricSplitting (NormTorus.group d) Ω ι X Y)
    {σ : Ω ≃ₐ[F] Ω} (hσ : σ s = -s) (a : D.FundamentalCoinvariants) : (2 : ℤ) • a = 0 :=
  NormTorus.two_smul_eq_zero hs h2 D hσ a

/-- It is not zero. -/
theorem normTorus_ne_zero : (NormTorus.splitting d hs h2).split.rootDatum.cocharacterImage
    (NormTorus.splitting d hs h2).cocharacterGaloisRep 1 ≠ 0 :=
  cocharacterImage_ne_zero _ (fun i => i.elim) odd_one

end

end ComplementaryLemmas.GeometricSplittingSanity

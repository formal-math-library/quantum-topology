import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.SetOfPrimes
import Canon.Lemmas.ComplementaryLemmas.Spectral.PowerComponents

/-!
# The constant p-divisible group

Over every connective `E∞`-ring `R` there is the constant p-divisible group `ℚ_p/ℤ_p`. The functions
on its torsion subgroup scheme for a finite abelian `p`-group `M` form a finite power of `R`, with
one factor for every homomorphism from `M` to `ℚ_p/ℤ_p`.

## Main results

* `ComplementaryLemmas.isClassicalPDivisibleGroup_constantQpZp`: the locally constant functions with values
  in `ℚ_p/ℤ_p` are a p-divisible group over an ordinary ring.
* `ComplementaryLemmas.constantTorsionIso`: the powers of `R` are the functions on its torsion.
* `ComplementaryLemmas.isPDivisibleGroup_constantTorsion`: so they are a p-divisible group over `R`.
-/

universe u

open CategoryTheory EInfinityRingSpace Opposite ComplementaryLemmas.Spectral

noncomputable section

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring) (p : ℕ)
  [Fact p.Prime]

/-- The functions on the homomorphisms from `M` to `ℚ_p/ℤ_p` with values in `π₀R`. -/
private abbrev dualFunctions (M : Type u) [AddCommGroup M] : CommAlgCat.{u} R₀.ring :=
  CommAlgCat.of R₀.ring ((M →+ Prufer.{u} p) → R₀.ring)

/-- The maps of algebras from a finite power of `π₀R` to `A` are homomorphisms to the locally
constant functions on the spectrum of `A`. -/
private def pointsEquiv (M : Type u) [AddCommGroup M] [Finite M] (A : CommAlgCat.{u} R₀.ring) :
    (dualFunctions R₀ p M ⟶ A) ≃ (M →+ (constantQpZp R₀ p).obj A) :=
  haveI := finite_hom_prufer.{u} (p := p) M
  Equiv.trans ⟨fun f => f.hom, CommAlgCat.ofHom, fun _ => rfl, fun _ => rfl⟩
    (constantGroupEquiv M (Prufer.{u} p) R₀.ring A)

private theorem pointsEquiv_comp (M : Type u) [AddCommGroup M] [Finite M]
    {A B : CommAlgCat.{u} R₀.ring} (φ : dualFunctions R₀ p M ⟶ A) (f : A ⟶ B) :
    pointsEquiv R₀ p M B (φ ≫ f) =
      ((constantQpZp R₀ p).map f).hom.comp (pointsEquiv R₀ p M A φ) :=
  haveI := finite_hom_prufer.{u} (p := p) M
  AddMonoidHom.ext fun m => LocallyConstant.ext fun q => constantGroupEquiv_comp f.hom φ.hom m q

private theorem pointsEquiv_precomp {M M' : Type u} [AddCommGroup M] [Finite M] [AddCommGroup M']
    [Finite M'] (u : M' →+ M) {A : CommAlgCat.{u} R₀.ring} (φ : dualFunctions R₀ p M ⟶ A) :
    pointsEquiv R₀ p M' A (CommAlgCat.ofHom (precompAlgHom R₀.ring
      fun f : M →+ Prufer.{u} p => f.comp u) ≫ φ) = (pointsEquiv R₀ p M A φ).comp u :=
  haveI := finite_hom_prufer.{u} (p := p) M
  haveI := finite_hom_prufer.{u} (p := p) M'
  AddMonoidHom.ext fun m => LocallyConstant.ext fun q =>
    constantGroupEquiv_comp_precompAlgHom u φ.hom m q

/-- The constant sheaf `ℚ_p/ℤ_p` is a p-divisible group over an ordinary ring. -/
theorem isClassicalPDivisibleGroup_constantQpZp :
    IsClassicalPDivisibleGroup R₀ p (constantQpZp R₀ p) := by
  refine ⟨fun A x => exists_pow_nsmul_locallyConstant x, fun M _ _ _ => ?_, fun A x => ?_⟩
  · have := finite_hom_prufer.{u} (p := p) M
    exact ⟨dualFunctions R₀ p M,
      inferInstanceAs (Module.Finite R₀.ring ((M →+ Prufer.{u} p) → R₀.ring)),
      inferInstanceAs (Module.Projective R₀.ring ((M →+ Prufer.{u} p) → R₀.ring)),
      ⟨(NatIso.ofComponents (F := coyoneda.obj (op (dualFunctions R₀ p M)))
        (G := torsion R₀ (constantQpZp R₀ p) M ⋙ forget AddCommGrpCat)
        (fun A => (pointsEquiv R₀ p M A).toIso) fun {A B} f => by
          ext φ
          exact pointsEquiv_comp R₀ p M φ f).symm⟩⟩
  · obtain ⟨y, hy⟩ := exists_nsmul_eq_locallyConstant (Fact.out : p.Prime).ne_zero x
    exact ⟨A, 𝟙 A, RingHom.Finite.of_surjective _ fun b => ⟨b, rfl⟩,
      RingHom.FaithfullyFlat.of_bijective ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩, y,
      hy.trans (congrArg (fun g => AddCommGrpCat.Hom.hom g x)
        ((constantQpZp R₀ p).map_id A)).symm⟩

variable (R) in
/-- The functions on the torsion of `ℚ_p/ℤ_p` over `R`: a finite abelian `p`-group `M` goes to the
power of `R` with one factor for each homomorphism from `M` to `ℚ_p/ℤ_p`. -/
def constantTorsion : AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩ ⥤ Under R where
  obj M := (powerFunctor R).obj (op (M.obj →+ Prufer.{u} p))
  map {M M'} f := (powerFunctor R).map
    (Quiver.Hom.op (↾fun g : M'.obj →+ Prufer.{u} p => g.comp f.hom.hom))

/-- The finite powers of `R` are the functions on the torsion of the constant group. -/
def constantTorsionIso :
    torsionPresheaf p (constantQpZp R₀ p) ≅ (familyPoints R₀ p).obj (op (constantTorsion R p)) := by
  have (M : (AddCommGrpCat.FinitePrimaryGroup.{u} ⟨p, Fact.out⟩)ᵒᵖ) : Finite M.unop.obj :=
    M.unop.property.1
  refine Iso.symm (NatIso.ofComponents (F := (familyPoints R₀ p).obj (op (constantTorsion R p)))
    (fun A => NatIso.ofComponents (fun M => (((powerComponentsIso R₀ _).homFromEquiv.symm.trans
      (pointsEquiv R₀ p M.unop.obj A)).trans
        ⟨AddCommGrpCat.ofHom, fun g => g.hom, fun _ => rfl, fun _ => rfl⟩).toIso)
      fun {M M'} f => ?_) fun {A B} f => ?_)
  · ext φ : 3
    refine AddCommGrpCat.hom_ext ?_
    refine Eq.trans (congrArg (pointsEquiv R₀ p M'.unop.obj A) ?_)
      (pointsEquiv_precomp R₀ p f.unop.hom.hom ((powerComponentsIso R₀ _).hom ≫ φ))
    exact (reassoc_of% powerComponentsIso_map R₀ fun g : M.unop.obj →+ Prufer.{u} p =>
      g.comp f.unop.hom.hom) φ
  · ext M φ : 5
    refine AddCommGrpCat.hom_ext ?_
    exact pointsEquiv_comp R₀ p M.unop.obj ((powerComponentsIso R₀ _).hom ≫ φ) f

/-- The finite powers of `R` are a p-divisible group over `R`. -/
theorem isPDivisibleGroup_constantTorsion :
    IsPDivisibleGroup R₀ p (constantTorsion R p) where
  isFlat M := by
    have := M.property.1
    have := finite_hom_prufer.{u} (p := p) M.obj
    exact isFlat_diagonal R₀
  exists_iso := ⟨⟨_, isClassicalPDivisibleGroup_constantQpZp R₀ p⟩, ⟨constantTorsionIso R₀ p⟩⟩

end ComplementaryLemmas

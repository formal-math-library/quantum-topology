import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.DerivedGeometry.CanonicalSheaf
import Canon.DerivedGeometry.IndCoherentPushforward
import Canon.DerivedGeometry.IndCoherentSheaves
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.InfinityCat.ExchangeEquivalence
import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityCat.UnitVertex
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The theorem on proper pushforward of ind-coherent sheaves
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry.Prestack

/-- Proper pushforward of ind-coherent sheaves and its right adjoint.  The schemes are
quasi-compact separated derived schemes almost of finite type over a field `k` of characteristic
zero.  Quasi-coherent sheaves and, on such schemes, ind-coherent sheaves form quasicategories, and
ind-coherent sheaves are an Ind-completion of the coherent ones.  For a proper map `f : X ⟶ Y`:

* pullback of quasi-coherent sheaves has a right adjoint, which carries coherent sheaves to
  coherent ones;
* the pushforward `Ff` of ind-coherent sheaves exists and has a right adjoint `f^!`, which
  preserves small colimits;
* if `Y` is a point and `X` is smooth of pure dimension `d`, then `f^!(k)` is the canonical sheaf
  in cohomological degree `-d`;
* for a proper `g : Y' ⟶ Y` the fibre product `P`, with projections `p` to `Y'` and `q` to `X`,
  is such a scheme and `p`, `q` are proper; the square induces a transformation from `q_*`
  followed by `f_*` to `p_*` followed by `g_*` on ind-coherent sheaves, and the exchange map of
  any such transformation, from `p^!` followed by `q_*` to `g_*` followed by `f^!`, is
  invertible.

Catalogue: qt-thm-w-gl-proper-pushforward-of-ind-coherent-sheaves
First proved or stated (we believe): Hartshorne (1966), Residues and Duality (classical duality, after Grothendieck); Gaitsgory (2013), Ind-coherent sheaves (IndCoh form).
See more: gaitsgory-rozenblyum-vol1 p.233 ; gaitsgory-rozenblyum-vol1 p.234
Convention: smooth means classical with smooth underlying scheme, which is equivalent; degrees of homology are homological, so cohomological -d is d; a point is a prestack equivalent to the terminal one; k in IndCoh of the point is the image of a unit sheaf. -/
theorem properPushforward_indCoherentSheaves (k : Type u) [Field k] [CharZero k] :
    ∃ (hQ : ∀ Z : Prestack k, SSet.Quasicategory (QCoh Z : SSet.{u + 1}))
      (hI : ∀ Z : Prestack k, IsSchemeAlmostFiniteType Z →
        SSet.Quasicategory (indCoherentSheaves Z : SSet.{u + 1})),
    (∀ Z : Prestack k, IsSchemeAlmostFiniteType Z →
      ∃ j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}),
        InfinityCat.IsIndCompletion.{u} j) ∧
    ∀ (X Y : Prestack k) (f : X ⟶ Y) (hX : IsSchemeAlmostFiniteType X)
      (hY : IsSchemeAlmostFiniteType Y), IsProperMap f.hom →
    (let QX : SSet.QCat.{u + 1} := ⟨(QCoh X : SSet.{u + 1}), hQ X⟩
      let QY : SSet.QCat.{u + 1} := ⟨(QCoh Y : SSet.{u + 1}), hQ Y⟩
      let pb : QY ⟶ QX := ObjectProperty.homMk (underlyingPullback f)
      (∃ fqc, Nonempty (InfinityCat.Adjunction pb fqc)) ∧
      ∀ fqc, Nonempty (InfinityCat.Adjunction pb fqc) →
        ∀ x ∈ coherentObjects X, fqc.hom.app _ x ∈ coherentObjects Y) ∧
    let IndCoh : Prestack k → SSet.{u + 1} := fun Z => indCoherentSheaves Z
    let IX : SSet.QCat.{u + 1} := ⟨IndCoh X, hI X hX⟩
    let IY : SSet.QCat.{u + 1} := ⟨IndCoh Y, hI Y hY⟩
    ∀ (jX : coherentSheaves X ⟶ IndCoh X) (jY : coherentSheaves Y ⟶ IndCoh Y),
      InfinityCat.IsIndCompletion.{u} jX → InfinityCat.IsIndCompletion.{u} jY →
    (∃ F : IX ⟶ IY, IsIndCoherentPushforward f jX jY F.hom) ∧
      ∀ Ff : IX ⟶ IY, IsIndCoherentPushforward f jX jY Ff.hom →
      (∃ Gf, Nonempty (InfinityCat.Adjunction Ff Gf)) ∧
      ∀ (Gf : IY ⟶ IX) (Af : InfinityCat.Adjunction Ff Gf),
        SSet.PreservesSmallColimits.{u} Gf.hom ∧
        (InfinityCat.IsEquivalence Y.proj → ∀ d : ℕ, IsClassical X →
          (∃ (X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
            (e : (classicalPoints X.obj).left ⟶
              nerve ((AlgebraicGeometry.Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements),
            IsUnderlyingScheme X.obj X₀ e ∧
              AlgebraicGeometry.SmoothOfRelativeDimension d X₀.hom) →
          ∃ O : (coherentSheaves Y) _⦋0⦌, InfinityCat.IsUnitVertex (qcohProj Y) O.1.1 ∧
            ∃ ω : (coherentSheaves X) _⦋0⦌, IsCanonicalSheafInDegree X d d ω.1 ∧
              Nonempty (SSet.hoObj (Gf.hom.app _ (jY.app _ O)) ≅ SSet.hoObj (jX.app _ ω))) ∧
        ∀ (Y' : Prestack k) (g : Y' ⟶ Y) (hY' : IsSchemeAlmostFiniteType Y'),
          IsProperMap g.hom →
          let P := fibreProduct g f
          ∃ hP : IsSchemeAlmostFiniteType P, IsProperMap (fibreProduct.fst g f).hom ∧
          IsProperMap (fibreProduct.snd g f).hom ∧
          ∀ (jY' : coherentSheaves Y' ⟶ IndCoh Y')
            (jP : coherentSheaves P ⟶ IndCoh P),
            InfinityCat.IsIndCompletion.{u} jY' → InfinityCat.IsIndCompletion.{u} jP →
              let IY' : SSet.QCat.{u + 1} := ⟨IndCoh Y', hI Y' hY'⟩
              let IP : SSet.QCat.{u + 1} := ⟨IndCoh P, hI P hP⟩
              ∀ (Fg : IY' ⟶ IY) (Fp : IP ⟶ IY') (Fq : IP ⟶ IX),
                IsIndCoherentPushforward g jY' jY Fg.hom →
                IsIndCoherentPushforward (fibreProduct.fst g f) jP jY' Fp.hom →
                IsIndCoherentPushforward (fibreProduct.snd g f) jP jX Fq.hom →
                (∃ α : IndCoh P ⊗ Δ[1] ⟶ IndCoh Y,
                  IsPushforwardTransformation g f jX jY jY' jP Fq.hom Ff.hom Fp.hom Fg.hom α) ∧
                ∀ α : IndCoh P ⊗ Δ[1] ⟶ IndCoh Y,
                  IsPushforwardTransformation g f jX jY jY' jP Fq.hom Ff.hom Fp.hom Fg.hom α →
                  ∀ (Gp : IY' ⟶ IP) (Ap : InfinityCat.Adjunction Fp Gp),
                    InfinityCat.IsExchangeEquivalence Ap Af Fq Fg α :=
  sorry

end DerivedGeometry.Prestack

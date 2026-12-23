/-
Coordinates of formal groups.
-/
import Canon.AlgebraicTopology.Chromatic.Landweber
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.WeierstrassPoints

/-!
# Coordinates of formal groups

A formal group over `K` has a coordinate if its points with values in an algebra are the nilpotent
elements, in a natural way.  So the formal group of an elliptic cohomology theory has a coordinate
if its elliptic curve is given by a Weierstrass equation.

## Main results

* `ComplementaryLemmas.exists_hasCoordinateLaw`.
* `ComplementaryLemmas.WeierstrassPoints.exists_hasCoordinateLaw`.
-/

universe u

open CategoryTheory MvPowerSeries

noncomputable section

namespace ComplementaryLemmas

/-- A formal group law whose operation is commutative on nilpotent elements is commutative. -/
theorem isComm_of_evalNilpotent {R : Type u} [CommRing R] {F : FormalGroup R}
    (h : ∀ (B : CommAlgCat.{u} R) (x y : B), IsNilpotent x → IsNilpotent y →
      F.evalNilpotent x y = F.evalNilpotent y x) : F.IsComm := by
  refine ⟨NilpotentValues.ext_value fun N => ?_⟩
  have hv := NilpotentValues.isNilpotent_jetVar R N (σ := Fin 2)
  have h₀ : NilpotentValues.value hv (X 0 : MvPowerSeries (Fin 2) R) = _ :=
    NilpotentValues.value_X hv 0
  have h₁ : NilpotentValues.value hv (X 1 : MvPowerSeries (Fin 2) R) = _ :=
    NilpotentValues.value_X hv 1
  have h' (i : Fin 2) : IsNilpotent (NilpotentValues.value hv
      ((![X 1, X 0] : Fin 2 → MvPowerSeries (Fin 2) R) i)) := match i with
    | 0 => h₁ ▸ hv 1
    | 1 => h₀ ▸ hv 0
  rw [← NilpotentValues.evalNilpotent_eq_value F hv,
    h (.of R (NilpotentValues.Jet (Fin 2) R N)) _ _ (hv 0) (hv 1),
    NilpotentValues.value_subst hv .X_X h', ← NilpotentValues.evalNilpotent_eq_value F h']
  exact congrArg₂ F.evalNilpotent h₁.symm h₀.symm

/-- **Coordinates.**  A formal group has a coordinate if its points are the nilpotent elements, in a
natural way. -/
theorem exists_hasCoordinateLaw {K : CommRingCat.{u}} (G : CommAlgCat.{u} K ⥤ AddCommGrpCat.{u})
    (c : ∀ B : CommAlgCat.{u} K, G.obj B → {b : B // IsNilpotent b})
    (hc : ∀ B, Function.Bijective (c B)) (zero : ∀ B, (c B 0).1 = 0)
    (nat : ∀ (B C : CommAlgCat.{u} K) (f : B ⟶ C) g, (c C (G.map f g)).1 = f.hom (c B g).1) :
    ∃ F, HasCoordinateLaw (𝟙 K) G F := by
  let e (B : CommAlgCat.{u} K) : G.obj B ≃ {b : B // IsNilpotent b} := .ofBijective (c B) (hc B)
  have he (B : CommAlgCat.{u} K) : (e B).symm ⟨0, IsNilpotent.zero⟩ = 0 :=
    (e B).symm_apply_eq.2 (Subtype.ext (zero B).symm)
  obtain ⟨F, hF⟩ := NilpotentValues.exists_formalGroup (R := K)
    (fun B x y => e B ((e B).symm x + (e B).symm y))
    (fun B C φ x y => by
      have h (x : {b : B // IsNilpotent b}) : (e C).symm ⟨φ x.1, x.2.map φ⟩ =
          G.map (CommAlgCat.ofHom φ) ((e B).symm x) := (e C).symm_apply_eq.2 (Subtype.ext
        ((nat B C (CommAlgCat.ofHom φ) _).trans
          (congrArg (fun b => φ b.1) ((e B).apply_symm_apply x))).symm)
      rw [h, h, ← map_add]
      exact nat B C (CommAlgCat.ofHom φ) _)
    (fun B x => by rw [he, zero_add, Equiv.apply_symm_apply])
    (fun B x => by rw [he, add_zero, Equiv.apply_symm_apply])
    (fun B x y z => by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, add_assoc])
  have hcomm : F.IsComm := isComm_of_evalNilpotent fun B x y hx hy => by
    rw [← hF B ⟨x, hx⟩ ⟨y, hy⟩, ← hF B ⟨y, hy⟩ ⟨x, hx⟩, add_comm]
  let r := restrictCommAlg (𝟙 K)
  have hadd (B : CommAlgCat.{u} K) (g h : G.obj B) :
      (c B (g + h)).1 = F.evalNilpotent (c B g).1 (c B h).1 := by
    have h' := hF B (e B g) (e B h)
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  let t (B : CommAlgCat.{u} K) : G.obj (r.obj B) ≃+ F.NilpotentPoint B :=
    { e (r.obj B) with map_add' g h := Subtype.ext (hadd (r.obj B) g h) }
  exact ⟨⟨F⟩, ⟨NatIso.ofComponents (fun B => (t B).toAddMonCatIso) fun {B C} f => by
    ext g
    exact Subtype.ext (nat (r.obj B) (r.obj C) (r.map f) g)⟩⟩

open TopCat FurtherNotions.WeierstrassScheme in
/-- The formal group of an elliptic cohomology theory has a coordinate if its elliptic curve is
given by a Weierstrass equation. -/
theorem WeierstrassPoints.exists_hasCoordinateLaw
    {μ : TopCat.of (infiniteComplexProjectiveSpace.{u} × infiniteComplexProjectiveSpace.{u}) ⟶
      infiniteComplexProjectiveSpace.{u}}
    (T : EllipticCohomologyTheory μ) (W : WeierstrassCurve T.R) [W.IsElliptic]
    (h : T.E = ellipticCurve W) :
    ∃ F, HasCoordinateLaw (𝟙 (CommRingCat.of (T.A.coeff 0))) T.formalGroup.toFunctor F := by
  have Φ := T.formalIso
  rw [h] at Φ
  let r := restrictCommAlg T.coeffIso.inv
  let p (B : CommAlgCat.{u} (T.A.coeff 0)) : Multiplicative (T.formalGroup.toFunctor.obj B) ≃*
      (ellipticCurve W).formalPoints (specOver T.R (r.obj B)) :=
    (Φ.app B).symm.groupIsoToMulEquiv
  let c (B : CommAlgCat.{u} (T.A.coeff 0)) (g : T.formalGroup.toFunctor.obj B) :
      {t : r.obj B // IsNilpotent t} := coord (p B (Multiplicative.ofAdd g))
  refine ComplementaryLemmas.exists_hasCoordinateLaw (K := .of (T.A.coeff 0)) T.formalGroup.toFunctor c
    (fun B => ?_) (fun B => ?_) fun B C f g => ?_
  · exact bijective_coord.comp ((p B).bijective.comp Multiplicative.ofAdd.bijective)
  · exact (congrArg (fun q => (coord q).1) (map_one (p B))).trans coord_one
  · let φ : r.obj B →ₐ[T.R] r.obj C := (r.map f).hom
    have hp : p C (Multiplicative.ofAdd (T.formalGroup.toFunctor.map f g)) =
        pull φ (p B (Multiplicative.ofAdd g)) :=
      ConcreteCategory.congr_hom (Φ.inv.naturality f) (Multiplicative.ofAdd g)
    exact (congrArg (fun q => (coord q).1) hp).trans (coord_pull φ _)

end ComplementaryLemmas

import Canon.Lemmas.DerivedGeometry.QuasiIdeal.Basic
import Canon.Lemmas.DerivedGeometry.ReducedPoints.BoundedTorsion

/-!
# The derived and the ordinary quotients by powers of an element

For an element `f` of an algebra `B` the quasi-ideal `f ^ n : B → B` models the derived quotient
by `f ^ n` and the inclusion of the ideal of `f ^ n` models the ordinary quotient. The projection
from the first to the second is natural in `n`, and in a Noetherian algebra it has for
`n + c ≤ m` a map back which factors both transition maps, so that the two inverse systems agree.

## Main results

* `QuasiIdeal.derivedTransition`, `QuasiIdeal.quotientTransition`: the transition maps.
* `QuasiIdeal.toQuotient`: the projection.
* `QuasiIdeal.exists_diagonal`: the map back, with both factorisations.
-/

universe u

open CategoryTheory

namespace QuasiIdeal

variable (k : Type u) {B : Type u} [CommRing k] [CommRing B] [Algebra k B]

/-- The inclusion of an ideal is a quasi-ideal. -/
theorem isQuasiIdeal_subtype (J : Ideal B) : J.subtype.IsQuasiIdeal :=
  .of_injective J.injective_subtype

variable {I I' : Type u} [AddCommGroup I] [Module B I] [AddCommGroup I'] [Module B I']
  {d : I →ₗ[B] B} {hd : d.IsQuasiIdeal} {d' : I' →ₗ[B] B} {hd' : d'.IsQuasiIdeal}

/-- The map of simplicial algebras induced by a linear map of quasi-ideals over the same
algebra. -/
def nerveMap (g : I →ₗ[B] I') (h : d'.comp g = d) : nerve k hd ⟶ nerve k hd' where
  app _ := CommAlgCat.ofHom (Simplex.map (hd := hd) (hd' := hd') (AlgHom.id k B) g.toAddMonoidHom
    (fun b y => g.map_smul b y) fun y => congr($h y))
  naturality _ _ _ := rfl

/-- Composites of linear maps give composites of maps of simplicial algebras. -/
theorem nerveMap_comp {I'' : Type u} [AddCommGroup I''] [Module B I''] {d'' : I'' →ₗ[B] B}
    {hd'' : d''.IsQuasiIdeal} {g : I →ₗ[B] I'} {h : d'.comp g = d} {g' : I' →ₗ[B] I''}
    {h' : d''.comp g' = d'} {g'' : I →ₗ[B] I''} {h'' : d''.comp g'' = d}
    (e : g'.comp g = g'') :
    nerveMap k (hd := hd) g h ≫ nerveMap k (hd := hd') (hd' := hd'') g' h' =
      nerveMap k g'' h'' := by
  subst e
  rfl

variable (f : B)

/-- The simplicial algebra modelling the derived quotient by `f ^ n`. -/
abbrev derivedQuotient (n : ℕ) : SimplicialObject (CommAlgCat.{u} k) :=
  nerve k (LinearMap.IsQuasiIdeal.mulLeft (f ^ n))

/-- The simplicial algebra modelling the ordinary quotient by `f ^ n`. -/
abbrev ordinaryQuotient (n : ℕ) : SimplicialObject (CommAlgCat.{u} k) :=
  nerve k (isQuasiIdeal_subtype (Ideal.span {f ^ n}))

/-- The projection from the derived to the ordinary quotient. -/
def toQuotient (n : ℕ) : derivedQuotient k f n ⟶ ordinaryQuotient k f n :=
  nerveMap k ((LinearMap.mulLeft B (f ^ n)).codRestrict (Ideal.span {f ^ n}) fun a =>
    Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self _)) rfl

/-- The transition map between derived quotients. -/
def derivedTransition {n m : ℕ} (h : n ≤ m) : derivedQuotient k f m ⟶ derivedQuotient k f n :=
  nerveMap k (LinearMap.mulLeft B (f ^ (m - n))) <| LinearMap.ext fun a => by
    simp [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

/-- The transition map between ordinary quotients. -/
def quotientTransition {n m : ℕ} (h : n ≤ m) : ordinaryQuotient k f m ⟶ ordinaryQuotient k f n :=
  nerveMap k (Submodule.inclusion
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow f h))) rfl

/-- The projection to the ordinary quotients commutes with the transition maps. -/
theorem derivedTransition_toQuotient {n m : ℕ} (h : n ≤ m) :
    derivedTransition k f h ≫ toQuotient k f n = toQuotient k f m ≫ quotientTransition k f h := by
  refine (nerveMap_comp k (h'' := ?_) rfl).trans (nerveMap_comp k (LinearMap.ext fun a => ?_)).symm
  · refine LinearMap.ext fun a => ?_
    change f ^ n * (f ^ (m - n) * a) = f ^ m * a
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  · refine Subtype.ext ?_
    change f ^ m * a = f ^ n * (f ^ (m - n) * a)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

/-- In a Noetherian algebra the transition maps of both systems of quotients factor through a map
from an ordinary quotient by a higher power to a derived one. -/
theorem exists_diagonal [IsNoetherianRing B] : ∃ c : ℕ, ∀ (n m : ℕ) (hnm : n ≤ m), n + c ≤ m →
    ∃ σ : ordinaryQuotient k f m ⟶ derivedQuotient k f n,
      toQuotient k f m ≫ σ = derivedTransition k f hnm ∧
        σ ≫ toQuotient k f n = quotientTransition k f hnm := by
  obtain ⟨c, hc⟩ := IsNoetherianRing.exists_section_span_pow f
  refine ⟨c, fun n m hnm hnmc => ?_⟩
  obtain ⟨φ, hφ, hφ'⟩ := hc n m hnmc
  exact ⟨nerveMap k φ (LinearMap.ext hφ), nerveMap_comp k (LinearMap.ext fun a => hφ' a),
    nerveMap_comp k (LinearMap.ext fun y => Subtype.ext (hφ y))⟩

end QuasiIdeal

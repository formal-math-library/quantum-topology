import Canon.Lemmas.AffineGroup.Torsor.HomFamily
import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.RepresentationTheory.FiniteReductive.Automorphism

/-!
# Conjugates of families of homomorphisms

A map of torsors along a family of homomorphisms, moved by a point of the group over the base, is a
map along the conjugate family.

## Main definitions and results

* `HopfAlgebra.HomFamily.const`: the constant family of a homomorphism.
* `HopfAlgebra.AffineTorsor.HomOver.exists_twist`: the moved map.
-/

noncomputable section

universe u

namespace HopfAlgebra

/-- The constant family of a homomorphism. -/
def HomFamily.const {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
    [HopfAlgebra k H'] (π : H →ₐc[k] H') (D : Type u) [CommRing D] [Algebra k D] :
    HomFamily k H' H D where
  hom {T} _ _ _ := pointsComap π T
  pointsMap_hom _ _ _ := rfl

namespace AffineTorsor

/-- **A map along a family of homomorphisms moved by a point of the group** is one along the
conjugate family. -/
theorem HomOver.exists_twist {k H' H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing H'] [HopfAlgebra k H'] {D D₀ : Type u} [CommRing D] [Algebra k D] [CommRing D₀]
    [Algebra k D₀] {χ χ' : HomFamily k H' H D} {ψ : D₀ →ₐ[k] D} {U : AffineTorsor k H D₀}
    {Q : AffineTorsor k H' D} (r : HomOver χ ψ U Q) (u : Points k H D)
    (h : ∀ {T : Type u} [CommRing T] [Algebra k T] (δ : D →ₐ[k] T) (g : Points k H' T),
      χ'.hom δ g = pointsMap k H δ u * χ.hom δ g * (pointsMap k H δ u)⁻¹) :
    ∃ r' : HomOver χ' ψ U Q, r'.toAlgHom =
      U.isAlgebraCoaction.act r.toAlgHom (pointsMap k H Q.baseMap u⁻¹ : Points k H Q.A) := by
  have hv {T : Type u} [CommRing T] [Algebra k T] (x : Q.A →ₐ[k] T) :
      x.comp (U.isAlgebraCoaction.act r.toAlgHom (pointsMap k H Q.baseMap u⁻¹ : Points k H Q.A)) =
        U.isAlgebraCoaction.act (x.comp r.toAlgHom)
          ((pointsMap k H (x.comp Q.baseMap) u)⁻¹ : Points k H T) := by
    rw [U.isAlgebraCoaction.comp_act, ← map_inv]
    rfl
  refine ⟨⟨_, fun {T} _ _ x g => ?_, fun b =>
    (U.isAlgebraCoaction.act_algebraMap U.isTorsor.isInvariantOver _ _ b).trans
      (r.map_algebraMap b)⟩, rfl⟩
  have hx : (Q.isAlgebraCoaction.act x g).comp Q.baseMap = x.comp Q.baseMap := AlgHom.ext fun b =>
    Q.isAlgebraCoaction.act_algebraMap Q.isTorsor.isInvariantOver x g b
  rw [hv, hv, hx, h, r.act_comp, U.isAlgebraCoaction.act_act, U.isAlgebraCoaction.act_act,
    ← Units.val_mul, ← Units.val_mul]
  congr 2
  group

/-- Moved points of two torsors correspond when the points and the group elements do. -/
theorem Hom.act_comp_eq {k H B B' C C' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing C] [Algebra k C] [CommRing C']
    [Algebra k C'] {ψ : B →ₐ[k] B'} {U : AffineTorsor k H B} {U' : AffineTorsor k H B'}
    (t : Hom ψ U U') {y : U.A →ₐ[k] C} {y' : U'.A →ₐ[k] C'} {s : C →ₐ[k] C'}
    (h : y'.comp t.toAlgHom = s.comp y) {u : Points k H C} {u' : Points k H C'}
    (hu : u' = pointsMap k H s u) :
    (U'.isAlgebraCoaction.act y' u').comp t.toAlgHom = s.comp (U.isAlgebraCoaction.act y u) := by
  rw [U.isAlgebraCoaction.act_comp_of_isEquivariant U'.isAlgebraCoaction t.isEquivariant, h,
    U.isAlgebraCoaction.comp_act, hu]
  rfl

end AffineTorsor

end HopfAlgebra

end

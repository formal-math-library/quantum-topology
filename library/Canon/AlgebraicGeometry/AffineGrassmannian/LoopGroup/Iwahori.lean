import Canon.AlgebraicGeometry.Group.Reductive.ChevalleyInvolution
import Canon.RepresentationTheory.GeometricLanglands.AffineFlag
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.RepresentationTheory.Invariants

noncomputable section

open scoped TensorProduct

/-- The map `R[s] → R((t))`, `s ↦ t⁻¹`, realising `R[t⁻¹] ⊆ R((t))` as a map of `k`-algebras.
See more: mirkovic-vilonen-geometric-satake, §2, p.5, prose.
Catalogue: rt-con-opposite-arc-group-g-o-negative-congruence-subgroup. -/
def LaurentSeries.ofPolynomialInvAlgHom (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] :
    Polynomial R →ₐ[k] LaurentSeries R :=
  { Polynomial.eval₂RingHom (HahnSeries.C : R →+* LaurentSeries R) (HahnSeries.single (-1) 1) with
    commutes' := fun r => by
      change Polynomial.eval₂ (HahnSeries.C : R →+* LaurentSeries R) _ (algebraMap k _ r) = _
      rw [Polynomial.algebraMap_apply, Polynomial.eval₂_C, HahnSeries.algebraMap_apply',
        PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C] }

namespace AlgebraicGeometry

open HopfAlgebra

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  {HB : Type*} [CommRing HB] [HopfAlgebra k HB] {HN : Type*} [CommRing HN] [HopfAlgebra k HN]

/-- The opposite arc group `G_O^-(R) = G(R[t⁻¹])` (the variable of `Polynomial R` is `t⁻¹`).
See more: mirkovic-vilonen-geometric-satake, §2, p.5, prose.
Catalogue: rt-con-opposite-arc-group-g-o-negative-congruence-subgroup. -/
abbrev OppositeArcGroup (R : Type*) [CommRing R] [Algebra k R] := Points k H (Polynomial R)

/-- The inclusion `G(R[t⁻¹]) → G(R((t)))`.
See more: mirkovic-vilonen-geometric-satake, §2, p.5, prose.
Catalogue: rt-con-opposite-arc-group-g-o-negative-congruence-subgroup. -/
def OppositeArcGroup.toLoopGroup (R : Type*) [CommRing R] [Algebra k R] :
    OppositeArcGroup k H R →* LoopGroup k H R :=
  pointsMap k H (LaurentSeries.ofPolynomialInvAlgHom k R)

/-- Evaluation at infinity `G(R[t⁻¹]) → G(R)`, `t⁻¹ ↦ 0`.
See more: mirkovic-vilonen-geometric-satake, §2, p.5, prose.
Catalogue: rt-con-opposite-arc-group-g-o-negative-congruence-subgroup. -/
def OppositeArcGroup.evalInfty (R : Type*) [CommRing R] [Algebra k R] :
    OppositeArcGroup k H R →* Points k H R :=
  pointsMap k H
    { Polynomial.constantCoeff (R := R) with
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, Polynomial.algebraMap_apply, OneHom.toFun_eq_coe,
          MonoidHom.toOneHom_coe, MonoidHom.coe_coe, Polynomial.constantCoeff_apply,
          Polynomial.coeff_C_zero] }

/-- The negative congruence subgroup `𝒦_- = ker (ev_∞ : G(R[t⁻¹]) → G(R))`.
See more: mirkovic-vilonen-geometric-satake, §2, p.5, prose.
Catalogue: rt-con-opposite-arc-group-g-o-negative-congruence-subgroup. -/
def negativeCongruenceSubgroup (R : Type*) [CommRing R] [Algebra k R] :
    Subgroup (OppositeArcGroup k H R) :=
  (OppositeArcGroup.evalInfty k H R).ker

/-- The opposite Iwahori subgroup `I^- = {g ∈ G(R[t⁻¹]) | g(∞) ∈ B^-(R)}` of `B^- ⊆ G`; the
Iwahori `I^+` at `t = 0` is `iwahoriSubgroup` of `B^+`.
See more: ginzburg-perverse-loop-group, §6.4, unnumbered (p. 71, prose).
See more: ginzburg-perverse-loop-group, Proof of Proposition 4.3.3, unnumbered.
Catalogue: rt-def-iwahori-subgroup-7. -/
def oppositeIwahoriSubgroup (q : H →ₐc[k] HB) (R : Type*) [CommRing R] [Algebra k R] :
    Subgroup (OppositeArcGroup k H R) :=
  (Points.comap k q R).range.comap (OppositeArcGroup.evalInfty k H R)

/-- The pro-unipotent radical `I⁰ = ev⁻¹(N(R)) ⊆ I ⊆ G(R[[t]])` of the Iwahori of `B`, for
`N ⊆ B ⊆ G` given by `H → H_B → H_N` (`N` the unipotent radical of `B`); `I⁰ = I' = [I, I]`.
See more: bezrukavnikov-two-realizations-affine-hecke, §1.2.1, unnumbered.
See more: frenkel-langlands-loop-groups, §9.4.3, unnumbered, prose.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-group-schemes-g-o-i-g-f-pro-unipotent-radical-i0. -/
def iwahoriProUnipotentRadical (qB : H →ₐc[k] HB) (qN : HB →ₐc[k] HN) (R : Type*) [CommRing R]
    [Algebra k R] : Subgroup (ArcGroup k H R) :=
  iwahoriSubgroup k H (qN.comp qB) R

/-- The image `ev(I) ⊆ G(R)` of a subgroup `I ⊆ G(R[[t]])` under `t ↦ 0`. The Borel `B` arises
this way as the image of the Iwahori subgroup under evaluation at `t = 0`.
See more: bezrukavnikov-two-realizations-affine-hecke, §2.1, unnumbered.
Catalogue: rt-def-unipotent-radicals-n-b-b-b-image-i. -/
def borelOfIwahori {R : Type*} [CommRing R] [Algebra k R] (I : Subgroup (ArcGroup k H R)) :
    Subgroup (Points k H R) :=
  I.map (ArcGroup.evalZero k H R)

namespace AffineGrassmannian

/-- The `G_O^-`-orbit `G_O^- · L_λ ⊆ Gr_G(k)` of the point `t^λ`.
See more: mirkovic-vilonen-geometric-satake, §2, p.5, prose.
Catalogue: rt-con-opposite-arc-group-g-o-negative-congruence-subgroup. -/
def oppositeArcOrbit (lam : H →ₐc[k] LaurentPolynomial k) : Set (AffineGrassmannian k H k) :=
  Set.range fun g : OppositeArcGroup k H k =>
    (QuotientGroup.mk (OppositeArcGroup.toLoopGroup k H k g * tPow k H lam) :
      AffineGrassmannian k H k)

/-- The Iwahori cell `C^λ = I · t^λ ⊆ Gr_G(k)`, `I = I^-` the Iwahori of loops holomorphic
outside the disc with value in `B` at `∞`.
See more: ginzburg-perverse-loop-group, Proof of Proposition 4.3.3, unnumbered.
Catalogue: rt-def-iwahori-subgroup-iwahori-bruhat-decomposition. -/
def iwahoriCell (q : H →ₐc[k] HB) (lam : H →ₐc[k] LaurentPolynomial k) :
    Set (AffineGrassmannian k H k) :=
  Set.range fun g : oppositeIwahoriSubgroup k H q k =>
    (QuotientGroup.mk (OppositeArcGroup.toLoopGroup k H k g * tPow k H lam) :
      AffineGrassmannian k H k)

end AffineGrassmannian

/-- A Cartan anti-involution `θ(g) = σ(g)⁻¹` of the split reductive group `G` with maximal torus
`T`: `σ` a Chevalley involution of `G` (`SplitReductiveGroup.IsChevalleyInvolution`: an
involutive automorphism inverting `T`), so that `θ` fixes `T` pointwise.
See more: ginzburg-perverse-loop-group, §2.3, unnumbered
(p. 26, within the proof of Proposition 2.3.1).
Catalogue: rt-def-cartan-involution-2. -/
structure CartanAntiInvolution {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) where
  /-- The automorphism `σ = θ(·)⁻¹` of `G`, on the Hopf algebra. -/
  toBialgEquiv : H ≃ₐc[k] H
  /-- `σ` is a Chevalley involution: an involution inverting `T`, i.e. `θ` fixes `T`. -/
  isChevalleyInvolution : G.IsChevalleyInvolution toBialgEquiv

variable {k H} in
/-- The anti-homomorphism `θ : G(R) → G(R)ᵐᵒᵖ`, `g ↦ σ(g)⁻¹`; at `R((t))` it is the pointwise `θ`
on the loop group.
See more: ginzburg-perverse-loop-group, §2.3, unnumbered
(p. 26, within the proof of Proposition 2.3.1).
Catalogue: rt-def-cartan-involution-2. -/
def CartanAntiInvolution.toPoints {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Finite ℤ X] [Module.Finite ℤ Y] {G : SplitReductiveGroup k H ι X Y}
    (θ : CartanAntiInvolution k H G) (R : Type*) [CommRing R] [Algebra k R] :
    Points k H R →* (Points k H R)ᵐᵒᵖ :=
  (MulEquiv.inv' (Points k H R)).toMonoidHom.comp
    (Points.comap k (θ.toBialgEquiv : H →ₐc[k] H) R)

end AlgebraicGeometry

/-- The Lie subalgebra `n̂₊ = (n₊ ⊗ 1) ⊕ (g ⊗ t k[[t]]) ⊆ g((t)) = k((t)) ⊗ g`: the image of the
loops `X ∈ k[[t]] ⊗ g` with `X(0) ∈ n₊`. The tensor product carries the module `Algebra.toModule`,
hence Mathlib's base-change bracket; `k[[t]] ⊗ g → k((t)) ⊗ g` and `X ↦ X(0)` are Lie maps.
See more: frenkel-langlands-loop-groups, §9.4.3, unnumbered, prose.
See more: frenkel-gaitsgory-local-geometric-langlands, §5.2, p. 48, unnumbered.
Catalogue: rt-def-lie-subalgebra-n-subgroup-i-g. -/
def LieAlgebra.iwahoriNilradical (k L : Type*) [CommRing k] [LieRing L] [LieAlgebra k L]
    (n : LieSubalgebra k L) :
    LieSubalgebra k (@TensorProduct k _ (LaurentSeries k) L _ _ Algebra.toModule _) :=
  (n.comap ((({ (TensorProduct.lid k L).toLinearMap with
      map_lie' := fun {u v} => by
        refine u.induction_on (by simp only [zero_lie, AddHom.toFun_eq_coe,
          LinearMap.coe_toAddHom, LinearEquiv.coe_coe, map_zero]) (fun a w => ?_)
          (fun _ _ h1 h2 => ?_)
        · refine v.induction_on (by simp only [lie_zero, AddHom.toFun_eq_coe,
            LinearMap.coe_toAddHom, LinearEquiv.coe_coe, map_zero, TensorProduct.lid_tmul])
            (fun b z => ?_) (fun _ _ h1 h2 => ?_)
          · simp only [ExtendScalars.bracket_tmul, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
              LinearEquiv.coe_coe, TensorProduct.lid_tmul, mul_smul, smul_comm a b, lie_smul,
              smul_lie]
          · simp_all only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
              TensorProduct.lid_tmul, smul_lie, lie_add, map_add]
        · simp_all only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
            add_lie, map_add] } :
        @TensorProduct k _ k L _ _ Algebra.toModule _ →ₗ⁅k⁆ L)).comp
      (ExtendScalars.map { PowerSeries.constantCoeff (R := k) with
          commutes' := fun _ => by
            simp only [RingHom.toMonoidHom_eq_coe, PowerSeries.algebraMap_eq,
              OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe,
              PowerSeries.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply] }
        (LieHom.id : L →ₗ⁅k⁆ L)))).map
    (ExtendScalars.map { HahnSeries.ofPowerSeries ℤ k with commutes' := fun _ => rfl }
      (LieHom.id : L →ₗ⁅k⁆ L))

namespace Representation

variable {k Γ V : Type*} [CommRing k] [Group Γ] [AddCommGroup V] [Module k V]

/-- `π` of `G(F)` is tamely ramified (Iwahori-spherical) for the Iwahori `I`: `π^I ≠ 0`.
See more: frenkel-lectures-langlands-cft, §9.7, p. 117, prose.
See more: laumon-1987-fourier-weil, (2.1.4).
Catalogue: rt-def-tamely-ramified-representation. -/
def IsTamelyRamified (ρ : Representation k Γ V) (I : Subgroup Γ) : Prop :=
  Representation.invariants (ρ.comp I.subtype) ≠ ⊥

/-- A representation of the inertia group is tame: the wild inertia `P` acts trivially.
See more: frenkel-lectures-langlands-cft, §9.7, p. 117, prose.
See more: laumon-1987-fourier-weil, (2.1.4).
Catalogue: rt-def-tamely-ramified-representation. -/
def IsTame (ρ : Representation k Γ V) (P : Subgroup Γ) : Prop := P ≤ MonoidHom.ker ρ

end Representation

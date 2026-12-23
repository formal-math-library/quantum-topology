import Canon.RingTheory.HopfAlgebra.Dieudonne
import Canon.AlgebraicGeometry.Group.Multiplicative
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution

noncomputable section

universe u

open CategoryTheory Limits MonObj WithConv TensorProduct

/-- A commutative finite group scheme `N` over a field `k`: a commutative group object in finite
`k`-schemes, recorded by its representing algebra `A(N)`, a finite-dimensional commutative and
cocommutative Hopf algebra over `k` (with `m, e` its algebra and `μ, ε, ι` its cogroup maps).
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-def-finite-group-scheme. -/
structure FiniteCommGroupScheme (k : Type u) [Field k] where
  /-- The representing algebra `A(N)`, so that `N(R) = Alg_k(A(N), R)`. -/
  carrier : Type u
  [commRing : CommRing carrier]
  [hopfAlgebra : HopfAlgebra k carrier]
  [finiteDimensional : FiniteDimensional k carrier]
  [isCocomm : Coalgebra.IsCocomm k carrier]

namespace FiniteCommGroupScheme

variable {k : Type u} [Field k]

attribute [instance] commRing hopfAlgebra finiteDimensional isCocomm

/-- The category `N_k` of commutative finite group schemes over `k`, induced from Mathlib's
`(CommHopfAlgCat k)ᵒᵖ` along `N ↦ A(N)`: a morphism `N ⟶ M` is a map of Hopf algebras
`A(M) → A(N)`.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-def-finite-group-scheme. -/
instance : Category (FiniteCommGroupScheme k) :=
  inferInstanceAs <| Category <| InducedCategory _
    fun N : FiniteCommGroupScheme k => Opposite.op (CommHopfAlgCat.of (CommRingCat.of k) N.carrier)

/-- The fully faithful functor `N_k ⥤ (CommHopfAlgCat k)ᵒᵖ`, `N ↦ A(N)`.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-def-finite-group-scheme. -/
def toHopfAlg : FiniteCommGroupScheme k ⥤ (CommHopfAlgCat (CommRingCat.of k))ᵒᵖ :=
  inducedFunctor _

/-- The Hopf algebra map `A(M) → A(N)` of a morphism `f : N ⟶ M` of `N_k`.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-def-finite-group-scheme. -/
def bialgHom {N M : FiniteCommGroupScheme k} (f : N ⟶ M) : M.carrier →ₐc[k] N.carrier :=
  f.hom.unop.hom

/-- The morphism `N ⟶ M` of `N_k` given by a Hopf algebra map `A(M) → A(N)`.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-def-finite-group-scheme. -/
def ofBialgHom {N M : FiniteCommGroupScheme k} (f : M.carrier →ₐc[k] N.carrier) : N ⟶ M :=
  InducedCategory.homMk (CommHopfAlgCat.ofHom f).op

/-- A morphism `f : N ⟶ M` of `N_k` applies to `A(M)` as its Hopf algebra map `A(M) → A(N)`.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-def-finite-group-scheme. -/
instance {N M : FiniteCommGroupScheme k} : CoeFun (N ⟶ M) fun _ => M.carrier → N.carrier :=
  ⟨fun f => bialgHom f⟩

/-- The functor `N ↦ Spec A(N)` from `N_k` to group schemes over `Spec k`: `toHopfAlg` followed
by Mathlib's `hopfSpec`, hence fully faithful.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-def-finite-group-scheme. -/
def toGrp : FiniteCommGroupScheme k ⥤ Grp (Over (AlgebraicGeometry.Spec (.of k))) :=
  toHopfAlg ⋙ AlgebraicGeometry.hopfSpec (.of k)

/-- The group scheme `Spec A(N)` is commutative, `A(N)` being cocommutative.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-def-finite-group-scheme. -/
instance (N : FiniteCommGroupScheme k) : IsCommMonObj (toGrp.obj N).X :=
  inferInstanceAs (IsCommMonObj ((AlgebraicGeometry.Spec (.of N.carrier)).asOver _))

/-- `N` is étale: `A(N)` is an étale `k`-algebra.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-con-connected-tale-decomposition-of-a-finite-group-scheme. -/
def IsEtale (N : FiniteCommGroupScheme k) : Prop := Algebra.Etale k N.carrier

/-- `N` is infinitesimal (connected): `A(N)` is a local ring, its maximal ideal `ker ε`.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-con-connected-tale-decomposition-of-a-finite-group-scheme. -/
def IsInfinitesimal (N : FiniteCommGroupScheme k) : Prop := IsLocalRing N.carrier

/-- A connected-étale decomposition `N ≅ N^et × N^inf`: an étale `N^et`, an infinitesimal
`N^inf`, and a Hopf algebra isomorphism `A(N) ≅ A(N^et) ⊗ A(N^inf)`.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-con-connected-tale-decomposition-of-a-finite-group-scheme. -/
structure ConnectedEtaleDecomposition (N : FiniteCommGroupScheme k) where
  /-- The étale part `N^et = N / N^inf` (over a perfect field, `Spec A(N)/𝔫`). -/
  etale : FiniteCommGroupScheme k
  /-- The infinitesimal part `N^inf`, the connected component of the identity. -/
  infinitesimal : FiniteCommGroupScheme k
  /-- `A(N^et)` is étale over `k`. -/
  isEtale : etale.IsEtale
  /-- `A(N^inf)` is local. -/
  isInfinitesimal : infinitesimal.IsInfinitesimal
  /-- The isomorphism `N ≅ N^et × N^inf` on representing Hopf algebras. -/
  equiv : N.carrier ≃ₐc[k] etale.carrier ⊗[k] infinitesimal.carrier

/-- A Cartier dual `D(N)` of `N`: a commutative finite group scheme with a `k`-linear isomorphism
`A(D(N)) ≅ A(N)* = Mod_k(A(N), k)`, `x ↦ ⟨x, -⟩`, carrying the multiplication and unit of
`A(D(N))` to `μ*, ε*` (convolution), and the comultiplication, counit and antipode to
`m*, e*, ι*`.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-con-cartier-duality-2. -/
structure CartierDual (N : FiniteCommGroupScheme k) where
  /-- The dual group scheme `D(N)`. -/
  dual : FiniteCommGroupScheme k
  /-- The pairing `A(D(N)) ≅ A(N)*`. -/
  pairing : dual.carrier ≃ₗ[k] Module.Dual k N.carrier
  /-- `⟨x y, a⟩ = ∑ ⟨x, a₁⟩ ⟨y, a₂⟩` for `μ a = ∑ a₁ ⊗ a₂`. -/
  pairing_mul : ∀ x y, toConv (pairing (x * y)) = toConv (pairing x) * toConv (pairing y)
  /-- `⟨1, a⟩ = ε a`. -/
  pairing_one : toConv (pairing 1) = 1
  /-- `⟨Δ x, a ⊗ b⟩ = ⟨x, a b⟩`. -/
  dualDistrib_comul : ∀ x, dualDistrib k N.carrier N.carrier
    (map (pairing : dual.carrier →ₗ[k] Module.Dual k N.carrier) pairing
      (Coalgebra.comul (R := k) x)) = pairing x ∘ₗ LinearMap.mul' k N.carrier
  /-- `ε x = ⟨x, 1⟩`. -/
  counit_eq : ∀ x, Coalgebra.counit (R := k) x = pairing x 1
  /-- `⟨S x, a⟩ = ⟨x, S a⟩`. -/
  pairing_antipode : ∀ x,
    pairing (HopfAlgebra.antipode k x) = pairing x ∘ₗ HopfAlgebra.antipode k

/-- The Cartier dual `D(f) : D(M) ⟶ D(N)` of `f : N ⟶ M`: on representing algebras the transpose
`A(D(N)) ≅ A(N)* → A(M)* ≅ A(D(M))`, `⟨D(f) x, a⟩ = ⟨x, f a⟩`, a Hopf algebra map by the five
pairing laws.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-con-cartier-duality-2. -/
def CartierDual.map {N M : FiniteCommGroupScheme k} (f : N ⟶ M) (DN : N.CartierDual)
    (DM : M.CartierDual) : DM.dual ⟶ DN.dual :=
  let T : DN.dual.carrier →ₗ[k] DM.dual.carrier :=
    DM.pairing.symm.toLinearMap ∘ₗ (bialgHom f).toLinearMap.dualMap ∘ₗ DN.pairing.toLinearMap
  have hT : DM.pairing.toLinearMap ∘ₗ T =
      (bialgHom f).toLinearMap.dualMap ∘ₗ DN.pairing.toLinearMap :=
    LinearMap.ext fun x => by simp [T]
  have hTx (x) : DM.pairing (T x) = DN.pairing x ∘ₗ (bialgHom f).toLinearMap :=
    LinearMap.congr_fun hT x
  have one : T 1 = 1 := DM.pairing.injective <| toConv_injective <| by
    rw [hTx, show DN.pairing 1 = (1 : WithConv (N.carrier →ₗ[k] k)).ofConv from
      congrArg ofConv DN.pairing_one, DM.pairing_one]
    simp only [LinearMap.convOne_def, ofConv_toConv, LinearMap.comp_assoc]
    exact congrArg (fun g => toConv (Algebra.linearMap k k ∘ₗ g))
      (CoalgHomClass.counit_comp (bialgHom f))
  have mul (x y) : T (x * y) = T x * T y := DM.pairing.injective <| toConv_injective <| by
    rw [hTx, DM.pairing_mul, hTx, hTx,
      show DN.pairing (x * y) = (toConv (DN.pairing x) * toConv (DN.pairing y)).ofConv from
        congrArg ofConv (DN.pairing_mul x y)]
    exact congrArg toConv (LinearMap.convMul_comp_coalgHom_distrib _ _ (bialgHom f).toCoalgHom)
  ofBialgHom <| BialgHom.ofAlgHom (AlgHom.ofLinearMap T one mul)
    (AlgHom.ext fun x => by
      change Coalgebra.counit (R := k) (T x) = Coalgebra.counit (R := k) x
      rw [DM.counit_eq, hTx, DN.counit_eq]
      change DN.pairing x (bialgHom f 1) = _
      rw [map_one])
    (AlgHom.ext fun x => by
      change TensorProduct.map T T (Coalgebra.comul (R := k) x) = Coalgebra.comul (R := k) (T x)
      refine (dualDistribEquiv k M.carrier M.carrier).injective.comp
        (TensorProduct.congr DM.pairing DM.pairing).injective ?_
      have hmul : LinearMap.mul' k N.carrier ∘ₗ
          TensorProduct.map (bialgHom f).toLinearMap (bialgHom f).toLinearMap =
            (bialgHom f).toLinearMap ∘ₗ LinearMap.mul' k M.carrier :=
        TensorProduct.ext' fun a b => (map_mul (bialgHom f) a b).symm
      have hdual (t : Module.Dual k N.carrier ⊗[k] Module.Dual k N.carrier) :
          dualDistrib k M.carrier M.carrier
            (TensorProduct.map (bialgHom f).toLinearMap.dualMap
              (bialgHom f).toLinearMap.dualMap t) =
            dualDistrib k N.carrier N.carrier t ∘ₗ
              TensorProduct.map (bialgHom f).toLinearMap (bialgHom f).toLinearMap := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul φ ψ => ext a b; simp [dualDistrib_apply]
        | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, LinearMap.add_comp]
      change dualDistrib k _ _ (TensorProduct.map DM.pairing.toLinearMap DM.pairing.toLinearMap _) =
        dualDistrib k _ _ (TensorProduct.map DM.pairing.toLinearMap DM.pairing.toLinearMap _)
      rw [DM.dualDistrib_comul, hTx, LinearMap.comp_assoc, ← hmul, ← LinearMap.comp_assoc,
        ← DN.dualDistrib_comul, ← hdual, ← LinearMap.comp_apply (TensorProduct.map _ _),
        ← LinearMap.comp_apply (TensorProduct.map _ _), ← map_comp, ← map_comp, hT])

/-- `N` lies in the subcategory `N_{ed}` of `N_k`: `N` is étale (`e = true`, ⸢u⸣) or infinitesimal
(`e = false`, ⸢l⸣), and some Cartier dual `D(N)` is étale (`d = true`) or infinitesimal
(`d = false`).
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-con-four-part-decomposition-n-n-uu-x-n-ul-x-n-lu-x-n-ll-of-a-fin. -/
def IsOfType (e d : Bool) (N : FiniteCommGroupScheme k) : Prop :=
  cond e N.IsEtale N.IsInfinitesimal ∧
    ∃ D : N.CartierDual, cond d D.dual.IsEtale D.dual.IsInfinitesimal

/-- A four-part decomposition `N ≅ N_uu × N_ul × N_lu × N_ll`, `part e d ∈ N_{ed}`.
See more: hazewinkel-formal-groups, (E.4.1)(a), unnumbered, p. 423.
Catalogue: ht-con-four-part-decomposition-n-n-uu-x-n-ul-x-n-lu-x-n-ll-of-a-fin. -/
structure FourPartDecomposition (N : FiniteCommGroupScheme k) where
  /-- The part `N_{ed}`; `true` = ⸢u⸣ (étale), `false` = ⸢l⸣ (infinitesimal). -/
  part : Bool → Bool → FiniteCommGroupScheme k
  /-- Each part lies in its subcategory. -/
  isOfType : ∀ e d, (part e d).IsOfType e d
  /-- The isomorphism `N ≅ (N_uu × N_ul) × (N_lu × N_ll)` on representing Hopf algebras. -/
  equiv : N.carrier ≃ₐc[k] ((part true true).carrier ⊗[k] (part true false).carrier) ⊗[k]
    ((part false true).carrier ⊗[k] (part false false).carrier)

end FiniteCommGroupScheme

namespace HopfAlgebra

/-- The multiplication-by-`n` map `[n] : H → H` of a commutative Hopf algebra, `n ∈ ℤ`: the
`n`-th power of `id` in the convolution group of algebra maps `H → H`; it classifies
`x ↦ x^n` on `Spec H`, and for `n ≥ 0` it is `H → H^{⊗n} → H`.
See more: hopkins-lurie-ambidexterity, Notation 1.3.2, p. 19.
Catalogue: ht-def-n-series-multiplication-by-n-map-of-a-group-scheme. -/
def mulBy (κ H : Type*) [CommSemiring κ] [CommSemiring H] [HopfAlgebra κ H] (n : ℤ) :
    H →ₐ[κ] H :=
  (toConv (AlgHom.id κ H) ^ n).ofConv

end HopfAlgebra

namespace CategoryTheory.Grp

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- Multiplication by `n ∈ ℤ`, `[n] = (𝟙 X)^n : X → X`, on a commutative group object `X`
(a commutative group scheme over `R` when `C = Over (Spec R)`), as a map of group objects.
See more: lurie-ec1, §6, unnumbered opening paragraph, p. 103.
Catalogue: ht-con-n-torsion-subgroup-scheme. -/
def mulBy (X : Grp C) [IsCommMonObj X.X] (n : ℤ) : X ⟶ X := 𝟙 X ^ n

variable [HasEqualizers C]

/-- The `n`-torsion subgroup `X[n] = ker [n]`, the equaliser of `[n]` and `1` in group objects.
See more: lurie-ec1, §6, unnumbered opening paragraph, p. 103.
Catalogue: ht-con-n-torsion-subgroup-scheme. -/
def torsion (X : Grp C) [IsCommMonObj X.X] (n : ℤ) : Grp C := equalizer (mulBy X n) 1

/-- The inclusion `X[n] → X`.
See more: lurie-ec1, §6, unnumbered opening paragraph, p. 103.
Catalogue: ht-con-n-torsion-subgroup-scheme. -/
def torsion.ι (X : Grp C) [IsCommMonObj X.X] (n : ℤ) : torsion X n ⟶ X := equalizer.ι _ _

end CategoryTheory.Grp

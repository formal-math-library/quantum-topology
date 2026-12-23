/-
Local systems of restricted variation given by torsors, and their Frobenius structure.
-/
import Canon.Lemmas.ComplementaryLemmas.FibrePaths.ArtinSchreierTorsor
import Canon.RepresentationTheory.GeometricLanglands.LocSys.ContinuousVariation

/-!
# The local systems of a torsor

A finite étale cover that is a torsor under a finite group `H` gives with every homomorphism from
`H` to a group `G R` a local system of restricted variation, and a lift of the Frobenius to the
cover identifies it with its pullback under the Frobenius.  On the affine line over a field of
characteristic `p` the cover `y ^ p - y = t` is connected, so that every homomorphism from the group
of order `p` is the monodromy of such a local system.

## Main definitions

All names are in `ComplementaryLemmas.FibrePaths`.

* `IsTorsor.localSystem`: the local system of a torsor.
* `IsTorsor.frobeniusIso`: its Frobenius structure.

## Main results

* `IsTorsor.isContinuousVariation_localSystem`: it has restricted variation.
* `exists_lineSystem`: the local systems on the affine line.
* `exists_apply_ne_one`: a non-trivial homomorphism to a general linear group.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

universe w v u

noncomputable section

namespace ComplementaryLemmas.FibrePaths

variable {X : Scheme.{w}} {Y : X.FiniteEtale} {H : Type v} [Group H] {D : H → (Y ⟶ Y)}
  (hD : IsTorsor D) (b : ∀ x : X.GeometricPoint, Fib x Y)

/-- The local system given by a torsor and a homomorphism from its group to `M`. -/
def IsTorsor.localSystem {M : Type u} [Group M] (ψ : H →* M) :
    EtaleGroupoid X ⥤ ActionCategory M PUnit.{u + 1} where
  obj _ := ActionCategory.objEquiv M PUnit PUnit.unit
  map γ := ⟨ψ (hD.cocycle b γ), rfl⟩
  map_id x := Subtype.ext ((congrArg ψ (hD.cocycle_refl b x.point)).trans (map_one ψ))
  map_comp γ δ := Subtype.ext ((congrArg ψ (hD.cocycle_trans b γ δ)).trans (_root_.map_mul ψ _ _))

variable {k : Type u} [Field k] [TopologicalSpace k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {R : CommAlgCat.{u} k} (ψ : H →* G.obj R)

/-- The local system of a torsor has restricted variation. -/
theorem IsTorsor.isContinuousVariation_localSystem [Finite H] :
    IsContinuousVariation (hD.localSystem b ψ) := fun V _ _ _ ρ x v ↦ by
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  have := Fintype.ofFinite H
  let o (h : H) : TensorProduct k R V :=
    (show LinearMap.GeneralLinearGroup R (TensorProduct k R V) from (ρ.app R).hom (ψ h) :
      LinearMap.GeneralLinearGroup R (TensorProduct k R V)).1 v
  have ho : o ∈ finiteContinuousMaps k H (TensorProduct k R V) := by
    classical
    have e : o = ∑ h, fun g ↦ (if g = h then (1 : k) else 0) • o h := by
      ext g
      simp
    rw [e]
    exact Submodule.sum_mem _ fun h _ ↦ Submodule.subset_span
      ⟨⟨fun g ↦ if g = h then 1 else 0, continuous_of_discreteTopology⟩, o h, rfl⟩
  exact finiteContinuousMaps_comp (hD.continuous_cocycle b x.point) ho

variable {F : X ⟶ X} {Φ : Y.left ⟶ Y.left} (hΦ : Φ ≫ proj Y = proj Y ≫ F)
  (hΦD : ∀ h, Φ ≫ (D h).left = (D h).left ≫ Φ)

/-- The identification of the local system of a torsor to which the Frobenius lifts with its
pullback under the Frobenius. -/
def IsTorsor.frobeniusIso {M : Type u} [Group M] (ψ : H →* M) :
    EtaleGroupoid.map F ⋙ hD.localSystem b ψ ≅ hD.localSystem b ψ :=
  NatIso.ofComponents
    (fun x ↦
      { hom := ⟨ψ (hD.shift hΦ b x.point)⁻¹, rfl⟩
        inv := ⟨ψ (hD.shift hΦ b x.point), rfl⟩
        hom_inv_id := Subtype.ext ((_root_.map_mul ψ _ _).symm.trans
          ((congrArg ψ (mul_inv_cancel _)).trans (map_one ψ)))
        inv_hom_id := Subtype.ext ((_root_.map_mul ψ _ _).symm.trans
          ((congrArg ψ (inv_mul_cancel _)).trans (map_one ψ))) })
    fun {x y} γ ↦ Subtype.ext (by
      change ψ (hD.shift hΦ b y.point)⁻¹ * ψ (hD.cocycle b ((EtaleGroupoid.map F).map γ)) =
        ψ (hD.cocycle b γ) * ψ (hD.shift hΦ b x.point)⁻¹
      rw [← _root_.map_mul, ← _root_.map_mul]
      refine congrArg ψ ?_
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hD.cocycle_map_mul hΦ b hΦD, mul_inv_cancel_right])

/-! ### The affine line -/

variable (p : ℕ) [Fact p.Prime] (κ : Type w) [Field κ] [CharP κ p] [Algebra (ZMod p) κ]

/-- **Local systems on the affine line** that are isomorphic to their pullback under the Frobenius:
every homomorphism from the group of order `p` is the monodromy of one, given by the cover
`y ^ p - y = t`. -/
theorem exists_lineSystem (ψ : Multiplicative (ZMod p) →* G.obj R) :
    ∃ (L : EtaleGroupoid _ ⥤ ActionCategory (G.obj R) PUnit.{u + 1})
      (_ : EtaleGroupoid.map (lineFrobenius p κ) ⋙ L ≅ L), IsContinuousVariation L ∧
        ∀ (x : EtaleGroupoid _) (i), ∃ γ : x ⟶ x, (L.map γ).val = ψ i := by
  have := isDomain_coverRing p κ
  have : ConnectedSpace (artinSchreierCover p (Polynomial.X : Polynomial κ)).left :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (ArtinSchreier.CoverRing p Polynomial.X)))
  have hD := isTorsor_coverDeck p (Polynomial.X : Polynomial κ)
  let b (x : (Spec (.of (Polynomial κ))).GeometricPoint) :
      Fib x (artinSchreierCover p (Polynomial.X : Polynomial κ)) := (nonempty_fib x _).some
  refine ⟨hD.localSystem b ψ, hD.frobeniusIso b (coverFrobenius_proj p κ)
    (coverFrobenius_coverDeck p κ) ψ, hD.isContinuousVariation_localSystem b ψ, fun x i ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hD.exists_cocycle_eq b x.point x.point i
  exact ⟨γ, congrArg ψ hγ⟩

omit [TopologicalSpace k] in
variable (k) in
/-- A homomorphism from the group of order `p` to a general linear group that is not trivial. -/
theorem exists_apply_ne_one :
    ∃ ψ : Multiplicative (ZMod p) →* (Module.generalLinearGroupFunctor k
      (MonoidAlgebra k (Multiplicative (ZMod p)))).obj (.of k k), ψ (.ofAdd 1) ≠ 1 := by
  let V := MonoidAlgebra k (Multiplicative (ZMod p))
  let ρ : Multiplicative (ZMod p) →* LinearMap.GeneralLinearGroup k (TensorProduct k k V) :=
    (Units.map (Module.End.baseChangeHom k k V).toMonoidHom).comp
      (Representation.leftRegular k (Multiplicative (ZMod p))).asGroupHom
  refine ⟨ρ, fun h ↦ ?_⟩
  have e := congr(TensorProduct.lid k V ($(congrArg Units.val h)
    (1 ⊗ₜ[k] MonoidAlgebra.single 1 1)))
  change TensorProduct.lid k V (1 ⊗ₜ[k] (Representation.leftRegular k _ (Multiplicative.ofAdd 1)
    (MonoidAlgebra.single 1 1))) = TensorProduct.lid k V (1 ⊗ₜ[k] MonoidAlgebra.single 1 1) at e
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul,
    Representation.ofMulAction_single] at e
  have h' := MonoidAlgebra.single_left_injective one_ne_zero e
  simp at h'

end ComplementaryLemmas.FibrePaths

end

/-
The invariants of the category of a quantum group at a level, from a unitary model.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.UnitaryModelInvariant
import Canon.ReshetikhinTuraev.Tilting.Proofs.Positive
import Canon.Lemmas.TensorCat.QuotientPivotalTwist
import Canon.Lemmas.Tilting.TwistBalanced
import Canon.TensorCat.NegligibleIdeal

/-!
# The invariants of the category of a level

Let `Q` be the quotient of the tilting modules at the root of unity of a level by the negligible
morphisms, with the braiding and the twist of the R-matrix, modular, with simple objects indexed
by the weights of the level.  Given a unitary modular category with positive dimensions that is
braided linear equivalent to `Q`, the invariants of closed oriented 3-manifolds computed in `Q`
have all the properties of the theorem.

## Main results

* `ReshetikhinTuraev.exists_invariant_and_stateSum_levelQuotient`
-/

noncomputable section

open QuantumGroup CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped Manifold ContDiff

universe v u

namespace ReshetikhinTuraev

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {U : Type u} [Category.{v} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
  [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
  [Canon.RibbonCategory U] [Canon.IsModularCategory ℂ U]

/-- The invariant and state sum clauses at a level, from a unitary model of the quotient. -/
theorem exists_invariant_and_stateSum_levelQuotient (hC : C.IsSimple) {k : ℕ} {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index)))
    [Fact C.IsFiniteType]
    [Fact (∀ M, Tilting.isTilting C (s ^ C.index) M → Tilting.isTilting C (s ^ C.index) Mᘁ)]
    [(Tilting.isTilting C (s ^ C.index)).IsMonoidal]
    [BraidedCategory (Tilting.isTilting C (s ^ C.index)).FullSubcategory]
    {θ : 𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory ≅
      𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory}
    {w₀ : List I} (hw : C.IsLongestWord w₀)
    (hb : ∀ (X Y : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (t : (X.obj ⊗ Y.obj).V),
      (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀ t)
    (ht : ∀ (X : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (v : X.obj.V),
      (θ.hom.app X).hom v = RestrictedUq.twist C s X.obj.ρ w₀ v)
    [IsSpherical
      (TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory).Quotient]
    (hmod : TensorCat.IsModular ℂ (TensorIdeal.Quotient.natIsoId
      (TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory) θ))
    (hsimp : ∃ e : C.levelWeights k ≃ TensorCat.SimpleClass
        (TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory).Quotient,
      ∀ x : C.levelWeights k, ∃ T : (Tilting.isTilting C (s ^ C.index)).FullSubcategory,
        Tilting.IsIndecomposableTilting C (s ^ C.index) (x : I → ℤ) T.obj ∧
        Nonempty ((e x).out ≅ (TensorIdeal.negligible ℂ
          (Tilting.isTilting C (s ^ C.index)).FullSubcategory).quotientMonoidalFunctor.1.obj T))
    (hpU : Canon.HasPositiveDimensions U) (hU : Canon.IsUnitary U)
    (F : U ⥤
      (TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory).Quotient)
    [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    let N := TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory
    ∃ w : ℝ, 0 < w ∧
      (w : ℂ) = TensorCat.premodularDim ℂ (TensorIdeal.Quotient.natIsoId N θ) ∧
      (∀ z : ℂ, IsInvariant ℂ (TensorIdeal.Quotient.natIsoId N θ)
          ((√w : ℝ) : ℂ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) z ↔ z = (((√w)⁻¹ : ℝ) : ℂ)) ∧
      ∀ M : BordismB.ClosedOrientedManifold 3,
        ∃ τ : ℂ,
          (∀ z : ℂ, IsInvariant ℂ (TensorIdeal.Quotient.natIsoId N θ)
            ((√w : ℝ) : ℂ) M.carrier M.orientation z ↔ z = τ) ∧
          (∀ M' : BordismB.ClosedOrientedManifold 3,
            M.orientation.Diffeomorphic M'.orientation →
              ∀ z : ℂ, IsInvariant ℂ (TensorIdeal.Quotient.natIsoId N θ)
                ((√w : ℝ) : ℂ) M'.carrier M'.orientation z ↔ z = τ) ∧
          ∀ z : ℂ, StateSum.IsManifoldInvariant ℂ N.Quotient M.carrier M.orientation z ↔
            z = ((‖τ‖ ^ 2 : ℝ) : ℂ) := by
  intro N
  have hθ : θ = TensorCat.pivotalTwist (Tilting.isTilting C (s ^ C.index)).FullSubcategory
      pivotalIso pivotalIso_naturality := by
    refine Iso.ext (NatTrans.ext (funext fun X => ?_))
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    exact (LinearMap.ext (ht X)).trans (RestrictedUq.pivotalTwist_hom_app_hom_val C s _ w₀
      (fun Y => LinearMap.ext (hb Y Y)) X).symm
  refine exists_invariant_and_stateSum_of_unitaryModel (U := U) ?_ hmod (fun X hX => ?_) hpU hU F
  · rw [hθ]
    exact TensorIdeal.Quotient.natIsoId_pivotalTwist N
  obtain ⟨e, he⟩ := hsimp
  obtain ⟨T, hT, ⟨i⟩⟩ := he (e.symm (@TensorCat.SimpleClass.mk _ _ _ X hX))
  rw [Equiv.apply_symm_apply] at i
  obtain ⟨j⟩ := TensorCat.SimpleClass.nonempty_out_mk_iso X
  refine ⟨_, Tilting.sinWeylDim_pos_of_mem_levelWeights C hC k
    (e.symm (@TensorCat.SimpleClass.mk _ _ _ X hX)).2, ?_⟩
  rw [TensorCat.ribbonScalarDim_eq_of_iso ℂ _ (j.symm ≪≫ i),
    Tilting.ribbonScalarDim_quotient_negligible_eq_sinWeylDim C hC hs θ hw hb ht
      (e.symm (@TensorCat.SimpleClass.mk _ _ _ X hX)).2 hT
      (TensorCat.id_ne_zero_of_bijective_algebraMap
        hmod.1.1.unit_end)]

end ReshetikhinTuraev

end

/-
Lemmas only: torsions of products of the circle, or of the torus, as pieces of a covering.
-/
import Canon.Lemmas.CWComplex.TorsionModel
import Canon.Lemmas.CWComplex.TorusPiece

/-!
# Circles and tori as pieces of a covering

Let `q : F → X` be a covering with commutative group `G` and `φ` a homomorphism from `ℤ[G]` to a
field.  Over a subset `B ≅ S¹ × D`, `D` contractible, the torsion of the preimage is
`(φ t - 1)⁻¹`, `t` the monodromy of every curve running once round the circle, and over a subset
`W ≅ (S¹ × S¹) × D` it is `-1` as soon as `φ` is not trivial on the monodromy of the first circle.

* `Topology.RelCWComplex.IsModelTorsion.exists_circle`,
  `Topology.RelCWComplex.IsModelTorsion.torus`.
-/

open CategoryTheory Set AlgebraicTopology Topology MulAction

universe u

namespace Topology.RelCWComplex.IsModelTorsion

variable {F X G : Type u} [TopologicalSpace F] [TopologicalSpace X] [CommGroup G]
  [MulAction G F] [ContinuousConstSMul G F] {q : F → X} {D : Type u} [TopologicalSpace D]
  [ContractibleSpace D] [LocallyPathConnectedSpace D] {K : Type u} [Field K]

/-- **The circle piece**: the monodromy `t` of the circle and the torsion `(φ t - 1)⁻¹`. -/
theorem exists_circle (hq : IsQuotientCoveringMap q G) (φ : MonoidAlgebra ℤ G →+* K) {B : Set X}
    (eB : B ≃ₜ UnitAddCircle × D) :
    ∃ t : G,
      (∀ (L : C(ℝ, F)) (c : G),
        (∀ x : ℝ, ∃ h : q (L x) ∈ B, (eB ⟨q (L x), h⟩).1 = (x : UnitAddCircle)) →
        L 1 = c • L 0 → c = t) ∧
      IsModelTorsion (preimageSubMulAction (fun g e => hq.map_smul g (e := e)) B) φ
        (φ (MonoidAlgebra.of ℤ G t) - 1)⁻¹ := by
  obtain ⟨t, Lp, hLp, ht, P, b, g, hgi, hgs, hτ⟩ :=
    exists_circlePiece (hq.preimageSubMulAction (fun g e => hq.map_smul g (e := e)) B) eB
  refine ⟨t, fun L c hL hc => ?_, P, _, b, g, 1, hgi, hgs,
    ⟨1, fun i hi => Nat.choose_eq_zero_of_lt hi⟩, by simp [hτ φ]⟩
  choose h h₁ using hL
  let γ : C(ℝ, D) := ⟨fun x => (eB ⟨q (L x), h x⟩).2,
    continuous_snd.comp (eB.continuous.comp
      ((hq.continuous.comp L.continuous).subtype_mk _))⟩
  let L' : C(ℝ, F) := ⟨fun x => (Lp (x, γ x)).1, by fun_prop⟩
  have hL' : ∀ x, q (L' x) = q (L x) := fun x => by
    have e : (⟨q (L' x), (Lp (x, γ x)).2⟩ : B) = ⟨q (L x), h x⟩ :=
      eB.injective ((hLp x (γ x)).trans (Prod.ext (h₁ x).symm rfl))
    exact congrArg Subtype.val e
  obtain ⟨g₀, hg₀⟩ := exists_smul_eq_of_comp_eq hq L' L hL'
  have hγ : γ 1 = γ 0 := by
    have e : q (L 1) = q (L 0) := by rw [hc]; exact hq.map_smul c
    exact congrArg (fun z => (eB z).2) (Subtype.ext e : (⟨q (L 1), h 1⟩ : B) = ⟨q (L 0), h 0⟩)
  have e₁ : L' 1 = t • L' 0 := by
    have e := congrArg Subtype.val (ht 0 (γ 0))
    rw [add_zero] at e
    show (Lp (1, γ 1)).1 = t • (Lp (0, γ 0)).1
    rw [hγ]
    exact e
  refine hq.isCancelSMul.right_cancel' c t (L 0) ?_
  rw [← hc, ← hg₀ 1, ← hg₀ 0, e₁, smul_smul, smul_smul, mul_comm]

/-- **The torus piece**: the torsion is `-1` if a curve round the first circle has a monodromy
with image other than one. -/
theorem torus (hq : IsQuotientCoveringMap q G) (φ : MonoidAlgebra ℤ G →+* K) {W : Set X}
    (eW : W ≃ₜ (UnitAddCircle × UnitAddCircle) × D) {y : UnitAddCircle} {d : D} (L : C(ℝ, F))
    (hL : ∀ x : ℝ, ∃ h : q (L x) ∈ W, eW ⟨q (L x), h⟩ = (((x : UnitAddCircle), y), d))
    {c : G} (hc : L 1 = c • L 0) (hφ : φ (MonoidAlgebra.of ℤ G c) ≠ 1) :
    IsModelTorsion (preimageSubMulAction (fun g e => hq.map_smul g (e := e)) W) φ (-1) := by
  obtain ⟨s, t, Lp, hLp, hs, -, P, b, g, hgi, hgs, hτ⟩ :=
    exists_torusPiece (hq.preimageSubMulAction (fun g e => hq.map_smul g (e := e)) W) eW
  choose h h₁ using hL
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  let L' : C(ℝ, F) := ⟨fun x => (Lp ((x, y₀), d)).1, by fun_prop⟩
  have hL' : ∀ x, q (L' x) = q (L x) := fun x => by
    have e : (⟨q (L' x), (Lp ((x, y₀), d)).2⟩ : W) = ⟨q (L x), h x⟩ :=
      eW.injective ((hLp x y₀ d).trans (h₁ x).symm)
    exact congrArg Subtype.val e
  obtain ⟨g₀, hg₀⟩ := exists_smul_eq_of_comp_eq hq L' L hL'
  have e₁ : L' 1 = s • L' 0 := by
    have e := congrArg Subtype.val (hs 0 y₀ d)
    rw [add_zero] at e
    exact e
  have hcs : c = s := by
    refine hq.isCancelSMul.right_cancel' c s (L 0) ?_
    rw [← hc, ← hg₀ 1, ← hg₀ 0, e₁, smul_smul, smul_smul, mul_comm]
  refine ⟨P, _, b, g, 1, hgi, hgs, ⟨2, fun i hi => Nat.choose_eq_zero_of_lt hi⟩, ?_⟩
  rw [hτ φ (Or.inl (hcs ▸ hφ))]
  simp

end Topology.RelCWComplex.IsModelTorsion

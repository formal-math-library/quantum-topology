/-
Lemmas only: torsions of coverings glued along tori, and the surgery formula.
-/
import Canon.Lemmas.CWComplex.SurgeryTorsion.Pieces

/-!
# Gluing along tori and the surgery formula

Let a covering `q : F → X` have commutative group `G`, and let `φ` be a homomorphism from `ℤ[G]`
to a field.  If `X` is the union of a set `A` and of finitely many disjoint pieces `B i` meeting
it in thickened tori with a curve of monodromy not sent to one, the torsion of `F` is the product
of those of `A` and of the pieces.  For pieces which are solid tori, with cores of monodromies
`t i`, this is the surgery formula: `τ(F) = ± τ(A) / ∏ (φ (t i) - 1)`.

* `Topology.RelCWComplex.IsModelTorsion.glueTorusPieces`,
  `Topology.RelCWComplex.IsModelTorsion.glueSolidTori`: gluing along tori, solid tori.
-/

open CategoryTheory Set AlgebraicTopology Topology MulAction

universe u

namespace Topology.RelCWComplex.IsModelTorsion

section General

variable {F X G : Type u} [TopologicalSpace F] [TopologicalSpace X] [CommGroup G]
  [MulAction G F] [ContinuousConstSMul G F] {q : F → X} {K : Type u} [Field K]
  (hq : IsQuotientCoveringMap q G) (φ : MonoidAlgebra ℤ G →+* K) {ι : Type*} [Fintype ι]
  {A : Set X} {B : ι → Set X}

/-- **Gluing along tori**: the torsion of the whole is the product of those of the pieces. -/
theorem glueTorusPieces (hcov : ∀ x, x ∈ interior A ∨ ∃ i, x ∈ interior (B i))
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j)) {D : ι → Type u}
    [∀ i, TopologicalSpace (D i)] [∀ i, ContractibleSpace (D i)]
    [∀ i, LocallyPathConnectedSpace (D i)]
    (eW : ∀ i, ↥(A ∩ B i) ≃ₜ (UnitAddCircle × UnitAddCircle) × D i)
    (y : ι → UnitAddCircle) (d : ∀ i, D i) (L : ι → C(ℝ, F)) (t : ι → G)
    (hL : ∀ i (x : ℝ), ∃ h : q (L i x) ∈ A ∩ B i,
      eW i ⟨q (L i x), h⟩ = (((x : UnitAddCircle), y i), d i))
    (ht : ∀ i, L i 1 = t i • L i 0) (hφ : ∀ i, φ (MonoidAlgebra.of ℤ G (t i)) ≠ 1)
    {τA : K} {τ : ι → K}
    (hA : IsModelTorsion (preimageSubMulAction (fun g e => hq.map_smul g (e := e)) A) φ τA)
    (hB : ∀ i,
      IsModelTorsion (preimageSubMulAction (fun g e => hq.map_smul g (e := e)) (B i)) φ (τ i)) :
    IsModelTorsion F φ (τA * ∏ i, τ i) := by
  have h := gluePieces hq A B hdisj hcov (σ := fun _ => -1) hA hB
    (fun i => torus hq φ (eW i) (L i) (hL i) (ht i) (hφ i)) fun _ => neg_ne_zero.2 one_ne_zero
  have h' := h.sign_mul ((-1) ^ Fintype.card ι)
  push_cast [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h'
  rw [Finset.prod_const, Finset.card_univ] at h'
  rwa [mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 (one_ne_zero (α := K)))),
    mul_one] at h'

/-- **The surgery formula**: gluing solid tori with cores of monodromies `t i` divides the torsion
by the product of the `φ (t i) - 1`. -/
theorem glueSolidTori (hcov : ∀ x, x ∈ interior A ∨ ∃ i, x ∈ interior (B i))
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j)) {D D' : ι → Type u}
    [∀ i, TopologicalSpace (D i)] [∀ i, ContractibleSpace (D i)]
    [∀ i, LocallyPathConnectedSpace (D i)]
    [∀ i, TopologicalSpace (D' i)] [∀ i, ContractibleSpace (D' i)]
    [∀ i, LocallyPathConnectedSpace (D' i)]
    (eB : ∀ i, B i ≃ₜ UnitAddCircle × D i)
    (eW : ∀ i, ↥(A ∩ B i) ≃ₜ (UnitAddCircle × UnitAddCircle) × D' i)
    (hfst : ∀ i (w : ↥(A ∩ B i)), (eB i ⟨w, w.2.2⟩).1 = (eW i w).1.1)
    (L : ι → C(ℝ, F)) (t : ι → G)
    (hL : ∀ i (x : ℝ), ∃ h : q (L i x) ∈ B i, (eB i ⟨q (L i x), h⟩).1 = (x : UnitAddCircle))
    (ht : ∀ i, L i 1 = t i • L i 0) (hφ : ∀ i, φ (MonoidAlgebra.of ℤ G (t i)) ≠ 1)
    {τA : K}
    (hA : IsModelTorsion (preimageSubMulAction (fun g e => hq.map_smul g (e := e)) A) φ τA) :
    IsModelTorsion F φ (τA * ∏ i, (φ (MonoidAlgebra.of ℤ G (t i)) - 1)⁻¹) := by
  choose c hc hτ using fun i => exists_circle hq φ (eB i)
  have htc : ∀ i, t i = c i := fun i => hc i (L i) (t i) (hL i) (ht i)
  -- curves on the tori running once round the cores
  have hW : ∀ i, ∃ (y : UnitAddCircle) (d : D' i) (L' : C(ℝ, F)),
      (∀ x : ℝ, ∃ h : q (L' x) ∈ A ∩ B i,
        eW i ⟨q (L' x), h⟩ = (((x : UnitAddCircle), y), d)) ∧ L' 1 = t i • L' 0 := fun i => by
    obtain ⟨d⟩ := (inferInstance : Nonempty (D' i))
    let γ : C(ℝ, X) :=
      ⟨fun x => ((eW i).symm (((x : UnitAddCircle), 0), d)).1, by fun_prop⟩
    obtain ⟨e₀, he₀⟩ := hq.surjective (γ 0)
    obtain ⟨L', ⟨-, hL'⟩, -⟩ :=
      hq.isCoveringMap.existsUnique_continuousMap_lifts γ 0 e₀ he₀
    replace hL' : ∀ x, q (L' x) = γ x := congrFun hL'
    have hW' : ∀ x : ℝ, ∃ h : q (L' x) ∈ A ∩ B i,
        eW i ⟨q (L' x), h⟩ = (((x : UnitAddCircle), 0), d) := fun x =>
      ⟨hL' x ▸ ((eW i).symm (((x : UnitAddCircle), 0), d)).2,
        (congrArg (eW i) (Subtype.ext (hL' x))).trans ((eW i).apply_symm_apply _)⟩
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (show q (L' 1) = q (L' 0) by
      rw [hL', hL']
      show ((eW i).symm ((((1 : ℝ) : UnitAddCircle), 0), d)).1 = _
      rw [AddCircle.coe_period]
      rfl)
    refine ⟨0, d, L', hW', ?_⟩
    rw [htc, ← hc i L' g (fun x => ?_) hg.symm]
    · exact hg.symm
    obtain ⟨h, e⟩ := hW' x
    exact ⟨h.2, (hfst i ⟨_, h⟩).trans (congrArg (fun p => p.1.1) e)⟩
  choose y d L' hL'' ht' using hW
  exact glueTorusPieces hq φ hcov hdisj eW y d L' t hL'' ht' hφ hA fun i => htc i ▸ hτ i

end General

end Topology.RelCWComplex.IsModelTorsion

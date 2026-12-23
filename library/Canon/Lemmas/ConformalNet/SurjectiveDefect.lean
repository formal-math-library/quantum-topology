/-
Defects between trivial nets.
-/
import Canon.Lemmas.ConformalNet.TwoPoint
import Canon.Lemmas.VonNeumann.StandardForm.Existence

/-!
# Defects between trivial nets

A bicoloured net between trivial nets on separable spaces whose maps are surjective is a defect.

## Main results

* `FieldTheoryResults.ConformalNets.isDefect_of_surjective_map`: defects between trivial nets.
-/

open Set TopologicalSpace VonNeumannAlgebra TomitaTakesaki ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The maps of scalars into a defect between trivial nets have central values. -/
theorem commute_map_scalar {M : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : scalarAlgebra.Elements →ₗ[ℂ] M.Elements} (h : IsOrientedHom p φ)
    (x : scalarAlgebra.Elements) (y : M.Elements) : φ x * y = y * φ x := by
  rw [Net.map_scalar h]
  show (Exchange.value x • (1 : M.Elements)) * y = y * (Exchange.value x • (1 : M.Elements))
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- **A bicoloured net between trivial nets with surjective maps is a defect** when its spaces
are separable. -/
theorem isDefect_of_surjective_map {G : BicolouredNet Net.trivial Net.trivial}
    (hG : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), Function.Surjective (G.map f))
    (hs : ∀ I, SeparableSpace (G.alg I).space) : G.IsDefect := by
  have hgen : ∀ {I K : BiInterval} (f : BiInterval.Emb I K)
      (S : Set ((G.alg K).space →L[ℂ] (G.alg K).space)), S ⊆ (G.alg K).alg →
      (G.alg K).alg.IsGeneratedBy (range (fun x => (G.map f x).1) ∪ S) := fun {I K} f S hS =>
    ⟨union_subset (range_subset_iff.2 fun x => (G.map f x).2) hS, fun N hN z hz =>
      (hG f ⟨z, hz⟩).elim fun x hx => hN (Or.inl ⟨x, congrArg Subtype.val hx⟩)⟩
  refine ⟨fun _ g _ x y => (commute_map_scalar (G.white_oriented g) y _).symm,
    fun _ g _ x y => (commute_map_scalar (G.black_oriented g) y _).symm,
    fun f g _ x y => commute_map_scalar (G.white_oriented f) x _,
    fun f g _ x y => commute_map_scalar (G.black_oriented f) x _,
    fun f g x y => commute_map_scalar (G.white_oriented f) x _,
    fun f g _ => hgen f _ (range_subset_iff.2 fun y => (G.map g y).2),
    fun f g _ => hgen f _ (range_subset_iff.2 fun y => (G.white g y).2),
    fun f g _ => hgen f _ (range_subset_iff.2 fun y => (G.black g y).2),
    fun I m h h' _ => ?_, fun I m h h' _ => ?_⟩
  all_goals
    have := hs I
    obtain ⟨S⟩ := nonempty_standardForm (G.alg I).alg
    have hrep : ∀ (c : ℂ), S.rep (c • 1) = c • (1 : S.space →L[ℂ] S.space) := fun c => by
      rw [map_smul, map_one]
    have hright : ∀ (c : ℂ), (S.right (c • 1)).unop = c • (1 : S.space →L[ℂ] S.space) := fun c => by
      rw [map_smul, map_one, MulOpposite.unop_smul, MulOpposite.unop_one]
    refine ⟨S, ScalarBimodule.act S.space, ScalarBimodule.isNormalMap_act S.space, fun x => ?_,
      fun x => ?_⟩
  · exact (hrep _).symm.trans (congrArg S.rep (Net.map_scalar (G.white_oriented _) x).symm)
  · exact (hright _).symm.trans
      (congrArg (fun z => (S.right z).unop) (Net.map_scalar (G.white_oriented _) x).symm)
  · exact (hrep _).symm.trans (congrArg S.rep (Net.map_scalar (G.black_oriented _) x).symm)
  · exact (hright _).symm.trans
      (congrArg (fun z => (S.right z).unop) (Net.map_scalar (G.black_oriented _) x).symm)

end FieldTheoryResults.ConformalNets

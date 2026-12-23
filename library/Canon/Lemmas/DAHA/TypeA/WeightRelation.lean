/-
The relations of the weight lattice and Cherednik's relations.
-/
import Canon.Lemmas.DAHA.TypeA.CherednikRelations

/-!
# The relations of the weight lattice of `A_n`

The double affine Hecke algebra of `GL_N` has all generators of Cherednik's algebra for the root
system `A_n` but does not satisfy all of its relations.  The missing ones are those of
`DAHA.TypeA.WeightRelation`, no more and no less.

## Main results

* `DAHA.TypeA.forall_weightRelation_iff`: an algebra map respects the relations of the weight
  lattice exactly when the images of the generators satisfy Cherednik's relations.
-/

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {u v : Kˣ}

/-- **The relations of the weight lattice turn the algebra of `GL_N` into Cherednik's algebra for
`A_n`**: an algebra map identifies the two sides of each of them if and only if the images of
`T_1, …, T_n`, of the `X_b` and of `π`, with some `T_0`, satisfy Cherednik's relations. -/
theorem forall_weightRelation_iff (hn : 0 < n) {B : Type*} [Ring B] [_root_.Algebra K B]
    (f : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →ₐ[K] B) :
    let W := Units.map (f : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v →* B)
    (∀ a b, WeightRelation n u v a b → f a = f b) ↔ ∃ T₀ : Bˣ, CherednikRelations u v
      (Fin.cons T₀ fun i => W (tUnit i)) (W.comp xMonomial) (W piUnit) := by
  intro W
  have hX : ∀ k : Fin (n + 1), (xMonomial (.ofAdd (Pi.single k 1)) :
      (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) = Words.lift tUnit xUnit k := fun k => by
    have h := ofLaurent_mon_eps (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v) k
    simp only [scaledOfLaurent, mon, AddMonoidAlgebra.lift_single, one_smul] at h
    exact Units.ext h
  refine ⟨fun h => ⟨W piUnit * W (tUnit (n - 1)) * (W piUnit)⁻¹, ?_⟩, fun ⟨T₀, R⟩ a b hab => ?_⟩
  · refine cherednikRelations_of_words hn (t := fun i => W (tUnit i)) (x := W xUnit)
      (map_words_rels f) (fun i hi => ?_) (fun k => ?_) ?_ ?_
    · have := congrArg f (mk_rel (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v)
        (.quadratic i hi))
      simpa [val_tUnit, W] using this
    · rw [MonoidHom.comp_apply, hX, Words.map_lift]
      rfl
    · rw [MonoidHom.comp_apply, ← liftProd_eq hX]
      exact Units.ext ((h _ _ .prod_x).trans (map_one f))
    · exact (map_pow W _ _).symm.trans (Units.ext ((h _ _ .pi_pow).trans (map_one f)))
  · cases hab with
    | prod_x =>
      rw [liftProd_eq hX]
      exact (congrArg Units.val R.X_one).trans (map_one f).symm
    | pi_pow => exact (congrArg Units.val ((map_pow W _ _).trans R.pi_pow)).trans (map_one f).symm

end DAHA.TypeA

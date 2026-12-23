import Canon.Lemmas.FurtherNotions.LittleCubes.OperadicNerve

/-!
# Maps of operators of a fibrant simplicial coloured operad

If the simplicial sets of operations of a simplicial coloured operad are Kan complexes, then so are
the simplicial sets of maps between two sequences of colours: these are disjoint unions of products
of simplicial sets of operations.

## Main results

* `ComplementaryLemmas.MappingKan.kanComplex_mapSpace`
-/

universe u v

open CategoryTheory Simplicial SimplicialCategory Opposite ColoredOperad ColoredOperad.Tensor
open FurtherNotions.SimplicialOperad

noncomputable section

namespace ComplementaryLemmas.MappingKan

variable {O : SimplicialColoredOperad.{u, v}}

/-- The maps of operators of a fibrant simplicial coloured operad form Kan complexes. -/
theorem kanComplex_mapSpace (hO : O.IsFibrant) (X Y : Operators O) :
    SSet.KanComplex (mapSpace X Y) := by
  refine SSet.KanComplex.iff.2 fun n i f hf ↦ ?_
  let F (j : Fin (n + 2)) (hj : j ≠ i) : atDim X (op ⦋n⦌) ⟶ atDim Y (op ⦋n⦌) :=
    SSet.yonedaEquiv (f j hj)
  have hb : ∃ b, ∀ j hj, (F j hj).base = b := by
    have key : ∀ j k hj hk, j < k → (F j hj).base = (F k hk).base := by
      rcases n with _ | n
      · intro j k hj hk hjk
        omega
      · intro j k hj hk hjk
        have h := (SSet.yonedaEquiv_naturality _ (f j hj)).trans
          ((congrArg SSet.yonedaEquiv (hf j k hj hk hjk)).trans
            (SSet.yonedaEquiv_naturality _ (f k hk)).symm)
        exact congrArg (Hom.base (X := atDim X (op ⦋n⦌)) (Y := atDim Y (op ⦋n⦌))) h
    obtain ⟨j₀, hj₀⟩ := exists_ne i
    refine ⟨(F j₀ hj₀).base, fun j hj ↦ ?_⟩
    rcases lt_trichotomy j j₀ with h | rfl | h
    exacts [key _ _ _ _ h, rfl, (key _ _ _ _ h).symm]
  obtain ⟨b, hb⟩ := hb
  have hμ (j : Fin (n + 2)) (hj : j ≠ i) : ∃ μ : ∀ q : Fin Y.len,
      (O.Mul (fiber b q) (fun l ↦ X.color l.1) (Y.color q)).obj (op ⦋n⦌),
        F j hj = Hom.mk b μ := by
    obtain rfl := hb j hj
    exact ⟨(F j hj).mul, rfl⟩
  choose μ hμ using hμ
  have hc (q : Fin Y.len) :
      SSet.horn.IsCompatible fun j hj ↦ SSet.yonedaEquiv.symm (μ j hj q) := by
    rcases n with _ | n
    · trivial
    · intro j k hj hk hjk
      have h : restrict (SimplexCategory.δ (k.pred (Fin.ne_zero_of_lt hjk))).op (F j hj) =
          restrict (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjk))).op (F k hk) :=
        (SSet.yonedaEquiv_naturality _ (f j hj)).trans
          ((congrArg SSet.yonedaEquiv (hf j k hj hk hjk)).trans
            (SSet.yonedaEquiv_naturality _ (f k hk)).symm)
      rw [hμ, hμ] at h
      exact (SSet.yonedaEquiv_symm_naturality_left _ _).trans ((congrArg SSet.yonedaEquiv.symm
        (congrFun (eq_of_heq (Hom.mk.inj h).2) q)).trans
          (SSet.yonedaEquiv_symm_naturality_left _ _).symm)
  have := fun q : Fin Y.len ↦ hO (fiber b q) (fun l ↦ X.color l.1) (Y.color q)
  choose θ hθ using fun q ↦ (hc q).exists_lift_of_kanComplex
  let φ : atDim X (op ⦋n + 1⦌) ⟶ atDim Y (op ⦋n + 1⦌) := Hom.mk b fun q ↦ SSet.yonedaEquiv (θ q)
  let ψ : Δ[n + 1] ⟶ mapSpace X Y := (SSet.yonedaEquiv (n := ⦋n + 1⦌)).symm φ
  refine ⟨ψ, fun j hj ↦ SSet.yonedaEquiv.injective ((SSet.stdSimplex.yonedaEquiv_δ_comp ψ j).trans
    ((congrArg ((mapSpace X Y).δ j) (Equiv.apply_symm_apply _ φ)).trans
      (Eq.trans ?_ (hμ j hj).symm)))⟩
  refine congrArg (Hom.mk b) (funext fun q ↦ ?_)
  exact (SSet.stdSimplex.yonedaEquiv_δ_comp (θ q) j).symm.trans
    ((congrArg SSet.yonedaEquiv (hθ q j hj)).trans (Equiv.apply_symm_apply _ _))

end ComplementaryLemmas.MappingKan

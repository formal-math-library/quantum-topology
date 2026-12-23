import Canon.AlgebraicTopology.Quasicategory.Monoidal.AlgebraObject.Sanity

universe u
open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite
namespace SSet

/-- At the level of underlying categories the opposite acts as `A ↦ Aᵒᵖ`: the fibre of
`monoidalOpposite q` over the vertex `opObjEquiv.symm v` named by a vertex `v` of `N(Δᵒᵖ)` (over
`[1]`: the underlying category of `A^op`) is the opposite of the fibre of `q` over `v`, up to
iso, for every `q`; the source takes `q` monoidal.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.1.4, unnumbered. -/
theorem nonempty_fiber_monoidalOpposite_iso {X : SSet.{u}} (q : X ⟶ deltaOpNerve.{u})
    (v : deltaOpNerve.{u} _⦋0⦌) :
    Nonempty (fiber (monoidalOpposite q) (opObjEquiv.symm v) ≅ (fiber q v).op) := by
  have h1 : IsPullback (pullback.fst q (const (X := Δ[0]) v)) (pullback.snd q (const v)) q
      (const v) := IsPullback.of_hasPullback _ _
  have : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  have h2 := h1.map opFunctor.{u}
  have hT : IsTerminal ((Δ[0] : SSet.{u}).op) :=
    IsTerminal.isTerminalObj opFunctor.{u} _ stdSimplex.isTerminalObj₀
  let e : (Δ[0] : SSet.{u}).op ≅ Δ[0] := hT.uniqueUpToIso stdSimplex.isTerminalObj₀
  have h3 := IsPullback.of_iso h2 (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (fst' := opFunctor.map (pullback.fst q (const v)))
    (snd' := opFunctor.map (pullback.snd q (const v)) ≫ e.hom)
    (f' := monoidalOpposite q) (g' := const (opObjEquiv.symm v))
    (by simp) (by simp) (by simp [monoidalOpposite]) (by
      ext n x
      simp [opFunctor_map]
      refine (congrArg (fun f => opObjEquiv.symm (deltaOpNerve.{u}.map f v)) ?_).trans
        (op_map _ _ _).symm
      exact Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact ⟨h3.isoPullback.symm⟩

/-- `oblv^Assoc` is valued in `A`: `assocAlgOblv q` factors through the fibre `A = X_[1]` of `q`
over `[1]` (the target in the source), by a map followed by the fibre's inclusion. Holds for
every `q`; the source takes `q` monoidal.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.2.5, unnumbered. -/
theorem exists_assocAlgOblv_factor_fiber {X : SSet.{u}} (q : X ⟶ deltaOpNerve.{u}) :
    ∃ f : (assocAlg q).toSSet ⟶ fiber q (ULift.up (ComposableArrows.mk₀ (op ⦋1⦌))),
      f ≫ pullback.fst _ _ = assocAlgOblv q :=
  ⟨pullback.lift (assocAlgOblv q) (stdSimplex.isTerminalObj₀.from _)
    ((assocAlgOblv_comp q).trans (comp_const _ _).symm), pullback.lift_fst _ _ _⟩

end SSet

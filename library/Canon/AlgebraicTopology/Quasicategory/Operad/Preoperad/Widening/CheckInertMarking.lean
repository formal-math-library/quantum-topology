import Canon.AlgebraicTopology.Quasicategory.Operad.Preoperad

universe u

noncomputable section

namespace InertMarkingRegime

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

/-- For every map `q : Z → A^⊗`, an edge of `Z` that is inert over `N(Fin∗)` through `q` is
marked in `Z♭`. -/
theorem inert_mem_inertMarking (A : InfinityOperad.{u}) {Z : SSet.{u}} (q : Z ⟶ A.toSSet)
    (e : Z _⦋1⦌) (he : IsInertOver (q ≫ A.proj) e) : e ∈ (A.inertMarking q).marked :=
  Or.inl he

/-- For every map `q : Z → A^⊗`, every marked edge of `Z♭` lies over an inert map of `Fin∗`
(through `q`). -/
theorem inertMarking_marked_inert (A : InfinityOperad.{u}) {Z : SSet.{u}} (q : Z ⟶ A.toSSet)
    (e : Z _⦋1⦌) (he : e ∈ (A.inertMarking q).marked) :
    FinPointed.inert ((q ≫ A.proj).app _ e).down.hom := by
  rcases he with h | h
  · exact h.1
  · exact A.toPreoperad.marked_inert (q.app _ e) (Or.inr (degenerate_app_apply h q))

/-- The marking of `Z♭` is exactly the collection `I_Z` of edges of `Z` inert over `N(Fin∗)`
(through `q`) iff every identity edge `s₀z` of `Z` is coCartesian over `N(Fin∗)`. In the source's
regime (`q` a fibration of ∞-operads) the right side holds by HTT 2.4.1.5, which Canon lacks. -/
theorem inertMarking_marked_eq_iff (A : InfinityOperad.{u}) {Z : SSet.{u}} (q : Z ⟶ A.toSSet) :
    (A.inertMarking q).marked = {e | IsInertOver (q ≫ A.proj) e} ↔
      ∀ z : Z _⦋0⦌, IsCocartesianEdge (q ≫ A.proj) (Z.σ 0 z) := by
  constructor
  · intro h z
    have hz : Z.σ 0 z ∈ (A.inertMarking q).marked :=
      (A.inertMarking q).degenerate_subset (Z.σ_mem_degenerate 0 z)
    rw [h] at hz
    exact hz.2
  · intro h
    ext e
    refine ⟨?_, Or.inl⟩
    rintro (he | he)
    · exact he
    refine ⟨inertMarking_marked_inert A q e (Or.inr he), ?_⟩
    have he' : e ∈ Z.degenerate (0 + 1) := he
    rw [degenerate_eq_iUnion_range_σ] at he'
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.1 he'
    obtain rfl : i = 0 := Fin.eq_zero i
    exact h x

/-- At the identity `A^⊗ → A^⊗`, the
marked edges of `Z♭` are those of `A^{⊗,♮}`. -/
theorem inertMarking_id_marked (A : InfinityOperad.{u}) :
    (A.inertMarking (𝟙 A.toSSet)).marked = A.toPreoperad.marked := by
  show {e | IsInertOver (𝟙 A.toSSet ≫ A.proj) e} ∪ A.toSSet.degenerate 1 =
    {e | IsInertOver A.proj e} ∪ A.toSSet.degenerate 1
  rw [Category.id_comp]

/-- When `Z → A^⊗ → N(Fin∗)` is an ∞-operad, every inert map `g` of `Fin∗` out
of the image of a vertex `z` of `Z` is the image of a marked edge of `Z♭` out of `z`. -/
theorem inertMarking_lift_of_isInfinityOperad (A : InfinityOperad.{u}) {Z : SSet.{u}}
    (q : Z ⟶ A.toSSet) (hq : IsInfinityOperad (q ≫ A.proj)) (z : Z _⦋0⦌)
    (g : finPointedNerve.{u} _⦋1⦌) (hg : FinPointed.inert g.down.hom)
    (hz : finPointedNerve.δ 1 g = (q ≫ A.proj).app _ z) :
    ∃ e ∈ (A.inertMarking q).marked, Z.δ 1 e = z ∧ (q ≫ A.proj).app _ e = g := by
  obtain ⟨e, h1, h2, h3⟩ := hq.2.1 z g hg hz
  exact ⟨e, Or.inl ⟨by rw [h2]; exact hg, h3⟩, h1, h2⟩

/-- Off the source's regime: for a vertex `a` of `A^⊗` over `⟨1⟩`, the map `q : Δ⁰ → A^⊗` at `a`
is no fibration of ∞-operads (`Δ⁰ → N(Fin∗)` is no ∞-operad: it has no vertex over `⟨0⟩`), and
`inertMarking` is defined there all the same: it marks every edge of `Δ⁰`. -/
theorem inertMarking_point_probe (A : InfinityOperad.{u}) (a : A.toSSet _⦋0⦌)
    (ha : A.proj.app _ a = finStarVertex 1) :
    ¬ IsInfinityOperad ((const a : (Δ[0] : SSet.{u}) ⟶ A.toSSet) ≫ A.proj) ∧
      (A.inertMarking (const a : (Δ[0] : SSet.{u}) ⟶ A.toSSet)).marked = Set.univ := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x, -, hx, -⟩ := h.2.2.2 0 Fin.elim0 (fun i => i.elim0)
    have h1 : A.proj.app _ ((const a : (Δ[0] : SSet.{u}) ⟶ A.toSSet).app (op ⦋0⦌) x) =
        finPointedNerve.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (finStarVertex 1) :=
      (NatTrans.naturality_apply A.proj _ a).trans (congrArg (finPointedNerve.{u}.map _) ha)
    have h2 := h1.symm.trans hx
    exact absurd (show (1 : ℕ) = 0 from congrArg (fun v => (v.down.obj 0 : ℕ)) h2) (by decide)
  · refine Set.eq_univ_of_forall fun e => Or.inr ?_
    have he : e = (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0) :=
      SSet.stdSimplex.ext _ _ fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [he]
    exact (Δ[0] : SSet.{u}).σ_mem_degenerate 0 _

end InertMarkingRegime

import Canon.AlgebraicTopology.Quasicategory.Operad.Tens.Sanity

universe u
open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed
noncomputable section
namespace SimplexCategory

/-- On the edges that clause (2) of `IsEnrichedString` constrains (`[i', j] ⊆ [i, j]`, same right
end), `Φ_[n]` gives a map `[j - i'] → [j - i]` that keeps the last element.
On these edges, the inertness of `IsEnrichedInertEdge` (inert in `N(Δ)ᵒᵖ`) meets the inertness
over `0 → 0` of the source's weak enrichment (`IsLCutInertEdge`, which also asks that the last
element be kept).
See more: Lurie, Higher Algebra, Definition 4.7.1.6. -/
theorem Po.fibreIntervalFunctor_map_last {n : ℕ} {I J : Po.Fibre n} (h : J ≤ I)
    (hs : J.snd = I.snd) :
    ((Po.fibreIntervalFunctor n).map (homOfLE h)).toOrderHom (Fin.last _) = Fin.last _ := by
  have h₁ := Fin.le_iff_val_le_val.1 (NonemptyInterval.le_def.1 h).1
  have h₃ := Fin.le_iff_val_le_val.1 J.fst_le_snd
  have h₄ : (J.snd : ℕ) = I.snd := congrArg Fin.val hs
  refine Fin.ext ?_
  change ((J.fst : ℕ) + ((J.snd : ℕ) - J.fst)) - I.fst = (I.snd : ℕ) - I.fst
  omega

end SimplexCategory
end

noncomputable section
namespace NegInftySimplexCategory
open AugmentedSimplexCategory

/-- The printed `f(0) = ∞` can only mean `f(0) = -∞`: every natural transformation
`toAugmented ⋙ incl ⟶ 𝟭` sends the point `0` of `[k] ∪ {-∞}` where `collapseAux` sends it
(naturality along `{-∞} → [k - 1] ∪ {-∞}`). That point is `-∞`, which is why the printed
`f(0) = ∞` must be read as `f(0) = -∞`.
See more: Lurie, Higher Algebra. -/
theorem natTrans_app_one_eq_collapseAux (η : toAugmented ⋙ incl ⟶ 𝟭 NegInftySimplexCategory)
    (k : NegInftySimplexCategory) : (η.app k).1 1 = (collapseAux.app k).1 1 := by
  let g : (⟨0⟩ : NegInftySimplexCategory) ⟶ k := ⟨⟨fun _ => 0, monotone_const⟩, rfl⟩
  have h := congrArg (fun e : (toAugmented ⋙ incl).obj ⟨0⟩ ⟶ k => e.1 1) (η.naturality g)
  have h₁ : (collapseAux.app k).1 1 = 0 := by
    change Fin.predAbove (0 : Fin (k.len + 1)) 1 = 0
    rw [← Fin.succ_zero_eq_one', Fin.predAbove_zero_succ]
  exact h.trans h₁.symm

/-- The printed `f(0) = ∞` can only mean `f(0) = -∞`: every natural transformation `jρ ⟶ j`
sends the cone point `0` of `[n + 1] ∪ {-∞}` where `collapse` (`β`) sends it
(naturality along `∅ → [n]`; at `X = ∅` the target is `{-∞}` alone and the claim is trivial).
That point is `-∞`, which is why the printed `f(0) = ∞` must be read as `f(0) = -∞`.
See more: Lurie, Higher Algebra. -/
theorem natTrans_app_one_eq_collapse (η : leftCone ⋙ incl ⟶ incl)
    (X : AugmentedSimplexCategory) : (η.app X).1 1 = (collapse.app X).1 1 := by
  cases X with
  | of x =>
    have h := congrArg (fun e : (leftCone ⋙ incl).obj WithInitial.star ⟶ incl.obj (.of x) =>
      e.1 1) (η.naturality (WithInitial.starInitial.to (WithInitial.of x)))
    have h₁ : (collapse.app (WithInitial.of x)).1 1 = 0 := by
      change Fin.predAbove (0 : Fin (x.len + 2)) 1 = 0
      rw [← Fin.succ_zero_eq_one', Fin.predAbove_zero_succ]
    exact h.trans h₁.symm
  | star =>
    exact Fin.ext ((Nat.lt_one_iff.1 (Fin.isLt _)).trans (Nat.lt_one_iff.1 (Fin.isLt _)).symm)

/-- The map of simplicial sets `N(Δ_+) × Δ² → N(Δ_{-∞})` that `leftConeTriangle`
determines: a `d`-simplex `(c, t)` goes to the chain `i ↦ (leftConeTriangle.obj (t i)).obj (c i)`.
See more: Lurie, Higher Algebra, p. 679, prose. -/
def leftConeTriangleNerveMap :
    nerve AugmentedSimplexCategory ⊗ Δ[2] ⟶ nerve NegInftySimplexCategory where
  app d := ↾fun (x : (nerve AugmentedSimplexCategory).obj d × (Δ[2] : SSet).obj d) =>
    Functor.prod' (SSet.stdSimplex.asOrderHom x.2).monotone.functor x.1 ⋙
      Functor.uncurry.obj leftConeTriangle
  naturality _ _ _ := rfl

/-- The map `N(Δ_+) × Δ² → N(Δ_{-∞})` of `leftConeTriangle` carries the edge `(id_X, 0 → 1)` to
`j(α_X)`.
See more: Lurie, Higher Algebra, p. 679, prose. -/
theorem leftConeTriangleNerveMap_edge01 (X : AugmentedSimplexCategory) :
    (leftConeTriangleNerveMap.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 X), SSet.stdSimplex.objMk ⟨![0, 1], by decide⟩)).hom =
      incl.map (toLeftCone.app X) := by
  change (leftConeTriangle.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))).app X ≫
    (leftConeTriangle.obj 1).map (𝟙 X) = _
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The map `N(Δ_+) × Δ² → N(Δ_{-∞})` of `leftConeTriangle` carries the edge `(id_X, 1 → 2)` to
`β_X`.
See more: Lurie, Higher Algebra, p. 679, prose. -/
theorem leftConeTriangleNerveMap_edge12 (X : AugmentedSimplexCategory) :
    (leftConeTriangleNerveMap.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 X), SSet.stdSimplex.objMk ⟨![1, 2], by decide⟩)).hom =
      collapse.app X := by
  change (leftConeTriangle.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))).app X ≫
    (leftConeTriangle.obj 2).map (𝟙 X) = _
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The map `N(Δ_+) × Δ² → N(Δ_{-∞})` of `leftConeTriangle` carries the edge `(id_X, 0 → 2)` to
the identity of `j(X)`: `β ∘ j(α) = id_j` (`whiskerRight_toLeftCone_comp_collapse`), read on the
map.
See more: Lurie, Higher Algebra, p. 679, prose. -/
theorem leftConeTriangleNerveMap_edge02 (X : AugmentedSimplexCategory) :
    (leftConeTriangleNerveMap.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (𝟙 X), SSet.stdSimplex.objMk ⟨![0, 2], by decide⟩)).hom =
      𝟙 (incl.obj X) := by
  change (leftConeTriangle.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))).app X ≫
    (leftConeTriangle.obj 2).map (𝟙 X) = _
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  exact NatTrans.congr_app whiskerRight_toLeftCone_comp_collapse X

end NegInftySimplexCategory
end

noncomputable section
namespace SSet
open SimplexCategory

/-- `N(Po_f)ᵒᵖ` carries the edge `I → J` of `N(Po_[m])ᵒᵖ` to the edge `Po_f I → Po_f J`.
See more: Lurie, Higher Algebra, Remark 4.7.1.11. -/
theorem poOpEdge_fibreMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) {I J : Po.Fibre m} (h : J ≤ I) :
    (uliftFunctor.map (nerveMap (Po.fibreMap f).monotone.functor.op)).app _ (poOpEdge.{u} h) =
      poOpEdge.{u} ((Po.fibreMap f).monotone h) := by
  refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- For an inert `f : [m] → [n]`, `restrictEnrichedString f` carries enriched `n`-strings to
enriched `m`-strings; it holds for every `p`, `q_C`, `L`, so in particular under the weak
enrichment of the source, where `C = M ×_{Δ¹} {1}` and `L` is the left adjoint.
See more: Lurie, Higher Algebra, Remark 4.7.1.11. -/
theorem IsEnrichedString.restrictEnrichedString {M C : SSet.{u}}
    {p : M ⟶ Δ[1] ⊗ deltaOpNerve.{u}} {qC : C ⟶ deltaOpNerve.{u}} {L : M ⟶ C} {m n : ℕ}
    {f : ⦋m⦌ ⟶ ⦋n⦌} (hf : IsInert f) {τ : (uliftFunctor.obj (nerve (Po.Fibre n)ᵒᵖ) : SSet.{u}) ⟶ M}
    (h : IsEnrichedString p qC L τ) :
    IsEnrichedString p qC L (SSet.restrictEnrichedString f τ) := by
  refine ⟨?_, fun I J hJI hs => ?_, fun I J hJI => ?_⟩
  · rw [SSet.restrictEnrichedString, Category.assoc, h.1]
    exact restrict_enrichedStringBase hf
  · have := h.2.1 _ _ ((Po.fibreMap f).monotone hJI)
      (by show f.toOrderHom J.snd = f.toOrderHom I.snd; rw [hs])
    change IsEnrichedInertEdge p (τ.app _ ((uliftFunctor.map
      (nerveMap (Po.fibreMap f).monotone.functor.op)).app _ (poOpEdge hJI)))
    rw [poOpEdge_fibreMap]
    exact this
  · have := h.2.2 _ _ ((Po.fibreMap f).monotone hJI)
    change IsPlanarInertEdge qC ((τ ≫ L).app _ ((uliftFunctor.map
      (nerveMap (Po.fibreMap f).monotone.functor.op)).app _ (poOpEdge hJI)))
    rw [poOpEdge_fibreMap]
    exact this

/-- For an inert `f`, `enrichedStringRestriction` carries `Str^en_[n]` into `Str^en_[m]` (the
functor `Str^en_[n] → Str^en_[m]` of the source); it holds for every `p`, `q_C`, `L`,
so in particular under the weak enrichment of the source.
See more: Lurie, Higher Algebra, Remark 4.7.1.11. -/
theorem enrichedStrings_le_preimage_enrichedStringRestriction {M C : SSet.{u}}
    (p : M ⟶ Δ[1] ⊗ deltaOpNerve.{u}) (qC : C ⟶ deltaOpNerve.{u}) (L : M ⟶ C) {m n : ℕ}
    {f : ⦋m⦌ ⟶ ⦋n⦌} (hf : IsInert f) :
    enrichedStrings p qC L n ≤
      (enrichedStrings p qC L m).preimage (enrichedStringRestriction p hf) := by
  intro d x hx g
  have h := (hx g).restrictEnrichedString hf
  rw [← toHom_enrichedStringRestriction p hf, NatTrans.naturality_apply] at h
  exact h

end SSet
end

noncomputable section
namespace SSet
open SimplexCategory
variable {M C : SSet.{u}} {p : M ⟶ Δ[1] ⊗ deltaOpNerve.{u}} {qC : C ⟶ deltaOpNerve.{u}}
  {L : M ⟶ C} {σ : (uliftFunctor.obj (nerve (Po.Fibre 1)ᵒᵖ) : SSet.{u}) ⟶ M}

/-- The arrow `σ(i', j) → σ(i, j)`, as we read and formalise clause (2), for
`i < i'`, is not an edge of `N(Po_[n])ᵒᵖ` in Lean. Stated: there is no map `{1} → {0, 1}` in `Po_[1]ᵒᵖ`;
the edge of clause (2) that `IsEnrichedString` constrains is `σ(0, 1) → σ(1, 1)`
(`IsEnrichedString.inert_right`).
See more: Lurie, Higher Algebra, Definition 4.7.1.6. -/
theorem isEmpty_poOpHom_iv11_iv01 : IsEmpty ((op iv11 : (Po.Fibre 1)ᵒᵖ) ⟶ op iv01) :=
  ⟨fun h => absurd (NonemptyInterval.le_def.1 (leOfHom h.unop)).1 (by decide)⟩

end SSet
end

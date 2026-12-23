import Canon.CategoryTheory.SmallObject.RelativeSmall

namespace CategoryTheory

namespace MorphismProperty

open Limits Opposite

universe w u

/-- Under the source's standing hypotheses (`C` cocomplete, `W` a subcategory closed under
transfinite composition), an object `X` is `κ`-small relative to `W` in the library's sense
exactly when, as printed, for every regular cardinal `μ ≥ κ` and every `μ`-sequence `V` all of
whose maps lie in `W`, the natural map from the colimit of the hom-sets `Hom(X, V(i))` to
`Hom(X, colim_μ V)` is a bijection. Regularity is Mathlib's `Cardinal.IsRegular` on both sides.
Regime: the source assumes `C` cocomplete and `C₁` a subcategory closed under transfinite
composition; the library's notion assumes neither, and both are imposed here as binders.
See more: Schwede, Symmetric spectra, §1.1, unnumbered (Relatively small objects), p. 416. -/
theorem isCardinalSmallRelativeTo_iff_printed {C : Type u} [Category.{w} C]
    [HasColimitsOfSize.{w, w} C] (W : MorphismProperty C) [W.IsMultiplicative]
    [W.IsStableUnderTransfiniteComposition.{w}] (X : C) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    W.IsCardinalSmallRelativeTo X κ ↔
      ∀ μ : Cardinal.{w}, μ.IsRegular → κ ≤ μ → ∀ (V : μ.ord.ToType ⥤ C)
        [V.IsWellOrderContinuous], (∀ ⦃i j : μ.ord.ToType⦄ (g : i ⟶ j), W (V.map g)) →
          Function.Bijective (colimit.post V (coyoneda.obj (Opposite.op X))) := by
  constructor
  · intro h μ hμ hκμ V _ hV
    have : Fact μ.IsRegular := ⟨hμ⟩
    have := h μ hκμ V hV
    exact (isIso_iff_bijective _).1 inferInstance
  · intro h μ hμ hκμ V _ hV
    have : IsIso (colimit.post V (coyoneda.obj (Opposite.op X))) :=
      (isIso_iff_bijective _).2 (h μ hμ.out hκμ V hV)
    exact preservesColimit_of_isIso_post (coyoneda.obj (Opposite.op X)) V

/-- In the poset `ℕ`, which is not cocomplete, relative to the empty class of maps (which
contains no identity, so is not a subcategory), the object `0` is `ℵ₀`-small: the library's
notion applies where both standing hypotheses of the source fail. It holds because no
sequence has all its maps in the empty class.
Regime: the source assumes `C` cocomplete and `C₁` a subcategory closed under transfinite
composition; here `C` has no colimit of its identity diagram and the class has no identities.
See more: Schwede, Symmetric spectra, §1.1, unnumbered (Relatively small objects), p. 416. -/
theorem nat_bot_not_source_case_and_isCardinalSmallRelativeTo :
    ¬ HasColimitsOfSize.{0, 0} ℕ ∧ ¬ (⊥ : MorphismProperty ℕ).IsMultiplicative ∧
      @IsCardinalSmallRelativeTo ℕ _ ⊥ 0 Cardinal.aleph0.{0} Cardinal.fact_isRegular_aleph0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.id_mem (0 : ℕ), ?_⟩
  · have hle : colimit (𝟭 ℕ) + 1 ≤ colimit (𝟭 ℕ) := leOfHom (colimit.ι (𝟭 ℕ) _)
    omega
  · intro μ hμ _ F _ hF
    have : Nonempty μ.ord.ToType :=
      Ordinal.nonempty_toType_iff.2 (Cardinal.ord_eq_zero.not.2 hμ.out.ne_zero)
    exact (hF (𝟙 (Classical.arbitrary μ.ord.ToType))).elim

end MorphismProperty

end CategoryTheory

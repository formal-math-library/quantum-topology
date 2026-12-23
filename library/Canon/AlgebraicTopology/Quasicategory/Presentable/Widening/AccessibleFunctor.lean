import Canon.AlgebraicTopology.Quasicategory.Presentable
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Data.ZMod.Defs

open CategoryTheory Limits

namespace CategoryTheory.AccessibleFunctorWidening

/-- The one-object category `SingleObj (ZMod 2)` is `κ`-filtered for every regular cardinal `κ`:
every diagram in it has the cocone all of whose legs are the absorbing idempotent `0`.
See more: Groth, A short course on ∞-categories, p. 37, unnumbered.

Catalogue: ht-def-accessible-functor. -/
theorem isCardinalFiltered_singleObj_zmod_two (κ : Cardinal.{0}) [Fact κ.IsRegular] :
    IsCardinalFiltered (SingleObj (ZMod 2)) κ where
  nonempty_cocone F _ :=
    ⟨{ pt := SingleObj.star (ZMod 2)
       ι :=
        { app := fun _ ↦ (0 : ZMod 2)
          naturality := fun _ _ _ ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, SingleObj.comp_as_mul,
              SingleObj.id_as_one, mul_zero, zero_mul] } }⟩

/-- The identity diagram of `SingleObj (ZMod 2)` has no colimit: every leg of a colimit cocone
would be `0`, so the identity and `0` on the colimit would agree after every leg, and `1 = 0`
would follow in `ZMod 2`.
See more: Groth, A short course on ∞-categories, p. 37, unnumbered.

Catalogue: ht-def-accessible-functor. -/
theorem not_hasColimit_id_singleObj_zmod_two :
    ¬ HasColimit (𝟭 (SingleObj (ZMod 2))) := by
  intro _
  have hι (j : SingleObj (ZMod 2)) :
      colimit.ι (𝟭 (SingleObj (ZMod 2))) j = (0 : ZMod 2) := by
    have h := colimit.w (𝟭 (SingleObj (ZMod 2))) (show j ⟶ j from (0 : ZMod 2))
    rw [SingleObj.comp_as_mul] at h
    rw [← h]
    exact mul_zero (M₀ := ZMod 2) _
  have h10 : (𝟙 (colimit (𝟭 (SingleObj (ZMod 2)))) : ZMod 2) = (0 : ZMod 2) := by
    apply colimit.hom_ext
    intro j
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, hι]
    show (1 : ZMod 2) * 0 = (0 : ZMod 2) * 0
    simp
  have h10' : (1 : ZMod 2) = 0 := h10
  exact absurd h10' (by decide)

/-- `SingleObj (ZMod 2)` admits `κ`-filtered colimits for no regular cardinal `κ`: the source's
standing assumption on the categories `C` and `D` fails there at every `κ`.
See more: Groth, A short course on ∞-categories, p. 37, unnumbered.
Catalogue: ht-def-accessible-functor. -/
theorem not_hasCardinalFilteredColimits_singleObj_zmod_two (κ : Cardinal.{0})
    [Fact κ.IsRegular] : ¬ HasCardinalFilteredColimits (SingleObj (ZMod 2)) κ := by
  intro _
  have := isCardinalFiltered_singleObj_zmod_two κ
  have := HasCardinalFilteredColimits.hasColimitsOfShape (SingleObj (ZMod 2)) κ
    (SingleObj (ZMod 2))
  exact not_hasColimit_id_singleObj_zmod_two inferInstance

/-- The widening of `Functor.IsCardinalAccessible`, at every regular `κ`: the identity functor of
`SingleObj (ZMod 2)` is `κ`-accessible in Mathlib's sense, while its source and target admit no
`κ`-filtered colimits, so it is not `κ`-accessible in the source's sense.
See more: Groth, A short course on ∞-categories, p. 37, unnumbered.
Catalogue: ht-def-accessible-functor. -/
theorem isCardinalAccessible_id_and_not_hasCardinalFilteredColimits (κ : Cardinal.{0})
    [Fact κ.IsRegular] :
    (𝟭 (SingleObj (ZMod 2))).IsCardinalAccessible κ ∧
      ¬ HasCardinalFilteredColimits (SingleObj (ZMod 2)) κ :=
  ⟨inferInstance, not_hasCardinalFilteredColimits_singleObj_zmod_two κ⟩

/-- The same widening for a functor that is not the identity: the constant functor of
`SingleObj (ZMod 2)` at its one object sends the idempotent `0` to the identity; it is
`κ`-accessible in Mathlib's sense at every regular `κ`, over categories that admit no
`κ`-filtered colimits.
See more: Groth, A short course on ∞-categories, p. 37, unnumbered.
Catalogue: ht-def-accessible-functor. -/
theorem isCardinalAccessible_const_and_not_hasCardinalFilteredColimits (κ : Cardinal.{0})
    [Fact κ.IsRegular] :
    ((Functor.const (SingleObj (ZMod 2))).obj (SingleObj.star (ZMod 2))).IsCardinalAccessible κ ∧
      ¬ HasCardinalFilteredColimits (SingleObj (ZMod 2)) κ :=
  ⟨inferInstance, not_hasCardinalFilteredColimits_singleObj_zmod_two κ⟩

/-- The widening of `Functor.IsAccessible`: the identity functor of `SingleObj (ZMod 2)` is
accessible in Mathlib's sense, but for no regular `κ` do its source and target admit `κ`-filtered
colimits that it preserves, so it is accessible in the source's sense for no `κ`.
See more: Groth, A short course on ∞-categories, p. 37, unnumbered.
Catalogue: ht-def-accessible-functor. -/
theorem isAccessible_id_and_not_source_accessible :
    (𝟭 (SingleObj (ZMod 2))).IsAccessible.{0} ∧
      ¬ ∃ (κ : Cardinal.{0}) (_ : Fact κ.IsRegular),
        HasCardinalFilteredColimits (SingleObj (ZMod 2)) κ ∧
          HasCardinalFilteredColimits (SingleObj (ZMod 2)) κ ∧
            (𝟭 (SingleObj (ZMod 2))).IsCardinalAccessible κ := by
  refine ⟨?_, ?_⟩
  · have : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
    exact Functor.isAccessible_of_isCardinalAccessible _ Cardinal.aleph0
  · rintro ⟨κ, _, h, -, -⟩
    exact not_hasCardinalFilteredColimits_singleObj_zmod_two κ h

/-- The printed case back: the category of types admits `κ`-filtered colimits at every regular
`κ`, and its identity functor preserves them, so there the two readings agree.
See more: Groth, A short course on ∞-categories, p. 37, unnumbered.
Catalogue: ht-def-accessible-functor. -/
theorem type_hasCardinalFilteredColimits_and_isCardinalAccessible (κ : Cardinal.{0})
    [Fact κ.IsRegular] :
    HasCardinalFilteredColimits (Type) κ ∧ (𝟭 (Type)).IsCardinalAccessible κ :=
  ⟨inferInstance, inferInstance⟩

end CategoryTheory.AccessibleFunctorWidening

import Canon.Lemmas.ComplementaryLemmas.SegalPrecategory.Cochains

/-!
# Ordered monoids as Segal 2-categories

A commutative monoid `M` is a `2`-category with one object: its `1`-morphisms are the elements of
`M` and its `2`-morphisms from `a` to `b` are the elements `c` with `a + c = b`.  For the natural
numbers there is such an element exactly when `a ≤ b`.

* `isSegalNCategory_monoid`: if only `0` has a negative in `M`, then this is a Segal `2`-category.
* `nonempty_hom_iff`: its `2`-morphisms.
-/

open CategoryTheory Limits Opposite Simplicial SSet SimplicialObject

namespace ComplementaryLemmas.SegalPrecategory

variable {M : Type} [AddCommMonoid M]

instance subsingleton_cocycles_zero : Subsingleton ((cocycles M).obj (op ⦋0⦌)) where
  allEq c d := Subtype.ext (funext fun e ↦ by
    have h : e = SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
    rw [h]
    exact (c.2.1 0).trans (d.2.1 0).symm)

/-- Let `M` be a commutative monoid without units except `0`, for example that of the natural
numbers. The `2`-category with one object, with the elements of `M` as `1`-morphisms and with the
elements `c` with `a + c = b` as `2`-morphisms from `a` to `b` is a Segal `2`-category. -/
theorem isSegalNCategory_monoid (hM : ∀ x y : M, x + y = 0 → x = 0) :
    IsSegalNCategory 2 (twoPrecategory (𝟙 (cocycles M))) := by
  refine isSegalNCategory_twoPrecategory _ (fun n x y e ↦ ?_) fun n k h0 hn ↦ ?_
  · have h1 : ActionCat.elt e.hom + ActionCat.elt e.inv = 0 := congrArg ActionCat.elt e.hom_inv_id
    have h2 : ActionCat.elt e.hom = 0 := Subtype.ext (funext fun j ↦ funext fun z ↦
      Subtype.ext (funext fun s ↦ hM _ (((ActionCat.elt e.inv).1 j z).1 s)
        (congrArg (fun f ↦ (f.1 j z).1 s) h1)))
    have h3 := e.hom.2
    rw [show e.hom.1 = 0 from h2, map_zero, add_zero] at h3
    refine ⟨x, Iso.refl _, congrArg ActionCat.mk h3, ActionCat.hom_ext ?_⟩
    exact (ActionCat.elt_comp_eqToHom _ _).trans
      ((congrArg ActionCat.elt (CategoryTheory.Functor.map_id _ x)).trans h2.symm)
  · have hb := bijective_restrictFamilies_cocycles (M := M) h0 hn
    refine ⟨⟨fun {x y} g ↦ ?_⟩, ⟨fun {x y f g} h ↦ ?_⟩, fun x ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hb.2 (ActionCat.elt g)
      exact ⟨ActionCat.homMk c (hb.1 ((congrArg _ (congrArg (mapFamilies _ _) hc)).trans g.2)),
        ActionCat.hom_ext hc⟩
    · exact ActionCat.hom_ext (hb.1 (congrArg ActionCat.elt h))
    · obtain ⟨z, hz⟩ := hb.2 x.val
      exact ⟨⟨z⟩, congrArg ActionCat.mk hz⟩

/-- The ordered monoid of the natural numbers is a Segal `2`-category. -/
theorem isSegalNCategory_nat : IsSegalNCategory 2 (twoPrecategory (𝟙 (cocycles ℕ))) :=
  isSegalNCategory_monoid fun _ _ h ↦ (Nat.add_eq_zero_iff.1 h).1

/-- The `2`-morphisms of the Segal `2`-category of a monoid: for every two `1`-morphisms, elements
`a` and `b` of the monoid, they are the elements `c` with `a + c = b`. -/
theorem nonempty_hom_iff {M : Type} [AddCommMonoid M]
    (x y : ActionCat ((𝟙 (cocycles M) : cocycles M ⟶ cocycles M).app (op ⦋1⦌)).hom) :
    Nonempty (x ⟶ y) ↔ ∃ c : M, x.val.1 (𝟙 ⦋1⦌) + c = y.val.1 (𝟙 ⦋1⦌) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨(ActionCat.elt f).1 (𝟙 ⦋1⦌), congrArg (fun c : cocycleSubmonoid M ⦋1⦌ ↦ c.1 (𝟙 ⦋1⦌)) f.2⟩
  · rintro ⟨c, hc⟩
    let c' : cocycleSubmonoid M ⦋1⦌ := ⟨(cochainOf c).1, (cochainOf c).2, cochain_add _⟩
    refine ⟨ActionCat.homMk c' (cocycle_ext (M := M) ?_)⟩
    exact (congrArg (x.val.1 (𝟙 ⦋1⦌) + ·) (cochainOf_id c)).trans hc

/-- Every element of the monoid is a `1`-morphism. -/
theorem exists_value_eq {M : Type} [AddCommMonoid M] (a : M) :
    ∃ x : ActionCat ((𝟙 (cocycles M) : cocycles M ⟶ cocycles M).app (op ⦋1⦌)).hom,
      x.val.1 (𝟙 ⦋1⦌) = a :=
  ⟨⟨⟨(cochainOf a).1, (cochainOf a).2, cochain_add _⟩⟩, cochainOf_id a⟩

end ComplementaryLemmas.SegalPrecategory

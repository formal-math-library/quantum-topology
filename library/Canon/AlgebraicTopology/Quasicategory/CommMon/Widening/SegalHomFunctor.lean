import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial SSet

noncomputable section

namespace SegalHomFunctorWidening

/-- The two-element chain `⊥ = 0 < 1 = ⊤`, as a small category in universe `u`.

See more: Lurie, Elliptic Cohomology I, Example 1.3.7, pdf p. 14.
Catalogue: ht-con-induced-commutative-monoid-structure-on-mapping-spaces. -/
abbrev Two : Type u := ULift.{u} (Fin 2)

/-- The constant functor `Fin_* → Two` at `⊥`.

See more: Lurie, Elliptic Cohomology I, Example 1.3.7, pdf p. 14.
Catalogue: ht-con-induced-commutative-monoid-structure-on-mapping-spaces. -/
def constBot : AsSmall.{u} FinBasedSet.Skel ⥤ Two.{u} := (Functor.const _).obj (ULift.up 0)

/-- The comparison functor `h(N Two) ⥤ Two`.

See more: Lurie, Elliptic Cohomology I, Example 1.3.7, pdf p. 14.
Catalogue: ht-con-induced-commutative-monoid-structure-on-mapping-spaces. -/
abbrev twoDesc : hoFunctor.obj (nerve Two.{u}) ⥤ Two.{u} :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj (nerve Two.{u})))

/-- A cone over the empty diagram in `h(N(0 < 1))` with apex `⊥` is not a product cone.

See more: Lurie, Elliptic Cohomology I, Definition 1.3.2, pdf p. 13.
Catalogue: ht-con-induced-commutative-monoid-structure-on-mapping-spaces. -/
theorem not_isProductCone_bot {D : Discrete (Fin 0) ⥤ hoFunctor.obj (nerve Two.{u})}
    (c : Cone D) (hc : twoDesc.obj c.pt = ULift.up 0) : ¬ IsProductCone c := by
  intro h
  obtain ⟨hl⟩ := h (𝟙_ SSet)
  let X := nerve Two.{u}
  let c₀ : X ⟶ (ihom (𝟙_ SSet)).obj X := curry (snd _ _)
  let r : (ihom (𝟙_ SSet.{u})).obj X ⟶ X := (λ_ _).inv ≫ (ihom.ev _).app X
  have hcr : c₀ ≫ r = 𝟙 X := by
    simp only [c₀, r, ← Category.assoc, leftUnitor_inv_naturality]
    rw [Category.assoc, whiskerLeft_curry_ihom_ev_app, ← leftUnitor_hom, Iso.inv_hom_id]
  have key : ∀ y, twoDesc.obj ((hoFunctor.map r).toFunctor.obj
      ((hoFunctor.map c₀).toFunctor.obj y)) = twoDesc.obj y := by
    intro y
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
    exact congrArg nerveEquiv (congrArg (fun f => f.app (op ⦋0⦌) x) hcr)
  let s : Cone (D ⋙ (hoFunctor.map c₀).toFunctor) :=
    { pt := (hoFunctor.map c₀).toFunctor.obj
        (Truncated.HomotopyCategory.mk (nerveEquiv.symm (ULift.up 1)))
      π := { app := fun j => j.as.elim0, naturality := fun j => j.as.elim0 } }
  have hle : twoDesc.obj ((hoFunctor.map r).toFunctor.obj ((hoFunctor.map c₀).toFunctor.obj
      (Truncated.HomotopyCategory.mk (nerveEquiv.symm (ULift.up 1))))) ≤
      twoDesc.obj ((hoFunctor.map r).toFunctor.obj ((hoFunctor.map c₀).toFunctor.obj c.pt)) :=
    leOfHom (twoDesc.map ((hoFunctor.map r).toFunctor.map (hl.lift s)))
  exact absurd (ULift.up_le.1 (((key _).symm.trans_le hle).trans_eq ((key _).trans hc) :
    (ULift.up 1 : Two.{u}) ≤ ULift.up 0)) (by decide)

/-- The instance, (1): for the constant functor `M` at `⊥` of `0 < 1` and `c = ⊤`, the functor
`e_c ∘ M = Hom_{hX}(⊤, M(-))` is defined, and its value at `⟨0⟩` is empty; hence (not proved here) it
is not a
commutative monoid object of `Set`, whose value at `⟨0⟩` is a point.
See more: Lurie, Elliptic Cohomology I, Example 1.3.7, pdf p. 14.
Catalogue: ht-con-induced-commutative-monoid-structure-on-mapping-spaces. -/
theorem segalHomFunctor_constBot_zero_isEmpty :
    IsEmpty ((segalHomFunctor (nerveMap constBot.{0})
      (Truncated.HomotopyCategory.mk (nerveEquiv.symm (ULift.up 1)))).obj
        (show FinBasedSet.Skel from (0 : ℕ))) :=
  ⟨fun f => absurd (ULift.up_le.1
    (leOfHom (twoDesc.map f) : (ULift.up 1 : Two.{0}) ≤ ULift.up 0)) (by decide)⟩

/-- The dropped hypothesis fails at the instance, (2): the constant functor at `⊥` of `0 < 1` is
not a commutative monoid object (its value at `⟨0⟩` is not terminal).
See more: Lurie, Elliptic Cohomology I, Example 1.3.7, pdf p. 14.
Catalogue: ht-con-induced-commutative-monoid-structure-on-mapping-spaces. -/
theorem not_isSegalCommMonoid_constBot : ¬ IsSegalCommMonoid (nerveMap constBot.{0}) :=
  fun h => not_isProductCone_bot _ rfl (h 0)

/-- The apex of a product cone over the empty diagram is terminal in `hX` (the case `K = 𝟙` of the
definition, read back through the retraction `X^𝟙 ⟶ X`).

See more: Lurie, Elliptic Cohomology I, Example 1.3.7, pdf p. 14.
Catalogue: ht-con-induced-commutative-monoid-structure-on-mapping-spaces. -/
theorem unique_hom_of_isProductCone {X : SSet.{u}} {D : Discrete (Fin 0) ⥤ hoFunctor.obj X}
    (c : Cone D) (h : IsProductCone c) (y : hoFunctor.obj X) : Nonempty (Unique (y ⟶ c.pt)) := by
  obtain ⟨hl⟩ := h (𝟙_ SSet)
  let c₀ : X ⟶ (ihom (𝟙_ SSet)).obj X := curry (snd _ _)
  let r : (ihom (𝟙_ SSet.{u})).obj X ⟶ X := (λ_ _).inv ≫ (ihom.ev _).app X
  have hcr : c₀ ≫ r = 𝟙 X := by
    simp only [c₀, r, ← Category.assoc, leftUnitor_inv_naturality]
    rw [Category.assoc, whiskerLeft_curry_ihom_ev_app, ← leftUnitor_hom, Iso.inv_hom_id]
  let F := (hoFunctor.map c₀).toFunctor
  let G := (hoFunctor.map r).toFunctor
  have hFG : F ⋙ G = 𝟭 _ := by
    have e : hoFunctor.map c₀ ≫ hoFunctor.map r = 𝟙 _ := by
      rw [← Functor.map_comp, hcr, CategoryTheory.Functor.map_id]
    exact congrArg Cat.Hom.toFunctor e
  have key (g : y ⟶ c.pt) : g = eqToHom (Functor.congr_obj hFG y).symm ≫ G.map (F.map g) ≫
      eqToHom (Functor.congr_obj hFG c.pt) := by
    have := Functor.congr_hom hFG g
    simp only [Functor.comp_map, Functor.id_map] at this
    rw [this]
    simp only [Functor.id_obj, Functor.comp_obj, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
  let s : Cone (D ⋙ F) :=
    { pt := F.obj y, π := { app := fun j => j.as.elim0, naturality := fun j => j.as.elim0 } }
  refine ⟨{ default := eqToHom (Functor.congr_obj hFG y).symm ≫ G.map (hl.lift s) ≫
      eqToHom (Functor.congr_obj hFG c.pt), uniq := fun g => ?_ }⟩
  rw [key g, hl.hom_ext (f := F.map g) (f' := hl.lift s) fun j => j.as.elim0]

/-- The printed case given back: for a commutative monoid object `M`, `e_c ∘ M` sends `⟨0⟩` to a
point (`Hom_{hX}(c, M⟨0⟩)` has exactly one element), as a commutative monoid object of `Set` must.
See more: Lurie, Elliptic Cohomology I, Example 1.3.7, pdf p. 14.
Catalogue: ht-con-induced-commutative-monoid-structure-on-mapping-spaces. -/
theorem segalHomFunctor_zero_unique {X : SSet.{0}}
    (M : nerve (AsSmall.{0} FinBasedSet.Skel) ⟶ X) (hM : IsSegalCommMonoid M)
    (c : hoFunctor.obj X) :
    Nonempty (Unique ((segalHomFunctor M c).obj (show FinBasedSet.Skel from (0 : ℕ)))) :=
  unique_hom_of_isProductCone _ (hM 0) c

end SegalHomFunctorWidening

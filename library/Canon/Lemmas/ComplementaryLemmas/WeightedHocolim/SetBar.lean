import Canon.AlgebraicTopology.SimplicialObject.TwoSidedBar

/-!
# The two-sided bar construction of a presheaf of sets

For a presheaf of sets `G` on a small category `D` and a functor `F` on `D`, the object of
`n`-simplices of the bar construction `B_•(G, D, F)` is the coproduct of one copy of `F(d₀)` for
each string `d₀ ⟶ ⋯ ⟶ dₙ` and each element of `G(dₙ)`. This file describes maps out of it and the
simplicial operators on these copies.

## Main definitions

* `ComplementaryLemmas.setBar`: the bar construction.
* `ComplementaryLemmas.setBarι`: the inclusion of one copy.

## Main results

* `ComplementaryLemmas.setBarι_map`: the simplicial operators.
-/

universe w v u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace ComplementaryLemmas

variable {M : Type u} [Category.{v} M] [HasCoproducts.{w} M] {D : Type w} [SmallCategory D]

/-- The two-sided bar construction `B_•(G, D, F)` for a presheaf of sets `G`. -/
abbrev setBar (G : Dᵒᵖ ⥤ Type w) (F : D ⥤ M) : SimplicialObject M :=
  SimplicialObject.twoSidedBar sigmaConst.flip G F

variable {G : Dᵒᵖ ⥤ Type w} {n : ℕ}

/-- The copy of `F(d₀)` at a string and an element over its last object. -/
def setBarι (F : D ⥤ M) (c : ComposableArrows D n) (x : G.obj (op (c.obj (Fin.last n)))) :
    F.obj (c.obj 0) ⟶ (setBar G F) _⦋n⦌ :=
  Limits.Sigma.ι (fun _ : G.obj (op (c.obj (Fin.last n))) => F.obj (c.obj 0)) x ≫
    Limits.Sigma.ι (fun c : ComposableArrows D n =>
      (G.prod F ⋙ Functor.uncurry.obj sigmaConst.flip).obj (op (c.obj (Fin.last n)), c.obj 0)) c

variable {F : D ⥤ M}

/-- Maps out of the bar construction are equal if they agree on all copies. -/
theorem setBar_hom_ext {A : M} {f g : (setBar G F) _⦋n⦌ ⟶ A}
    (h : ∀ (c : ComposableArrows D n) (x : G.obj (op (c.obj (Fin.last n)))),
      setBarι F c x ≫ f = setBarι F c x ≫ g) : f = g :=
  Limits.Sigma.hom_ext _ _ fun c => Limits.Sigma.hom_ext _ _ fun x =>
    (Category.assoc _ _ _).symm.trans ((h c x).trans (Category.assoc _ _ _))

/-- The map out of the bar construction that is given on each copy. -/
def setBarDesc {A : M}
    (f : ∀ c : ComposableArrows D n, G.obj (op (c.obj (Fin.last n))) → (F.obj (c.obj 0) ⟶ A)) :
    (setBar G F) _⦋n⦌ ⟶ A :=
  Limits.Sigma.desc fun c => Limits.Sigma.desc (f c)

/-- The map given on each copy has the given restrictions. -/
theorem setBarι_desc {A : M}
    (f : ∀ c : ComposableArrows D n, G.obj (op (c.obj (Fin.last n))) → (F.obj (c.obj 0) ⟶ A))
    (c : ComposableArrows D n) (x : G.obj (op (c.obj (Fin.last n)))) :
    setBarι F c x ≫ setBarDesc f = f c x :=
  (Category.assoc _ _ _).trans
    ((whisker_eq _ (Limits.Sigma.ι_desc (fun c => Limits.Sigma.desc (f c)) c)).trans
      (Limits.Sigma.ι_desc (f c) x))

/-- A map of index sets and a map of objects act on coproducts of copies. -/
theorem ι_uncurry_sigmaConst_map {X Y : Type w} {A B : M} (g : X ⟶ Y) (f : A ⟶ B) (x : X) :
    Limits.Sigma.ι (fun _ : X => A) x ≫
        (Functor.uncurry.obj sigmaConst.flip).map (Prod.mkHom g f) =
      f ≫ Limits.Sigma.ι (fun _ : Y => B) (g x) := by
  simp

/-- A simplicial operator takes the copy at a string to the copy at the string that it selects. -/
theorem setBarι_map (c : ComposableArrows D n) (x : G.obj (op (c.obj (Fin.last n)))) {m : ℕ}
    (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    setBarι F c x ≫ (setBar G F).map θ.op =
      F.map (c.map (homOfLE (Fin.zero_le _))) ≫
        setBarι F (c.whiskerLeft θ.toOrderHom.monotone.functor)
          (G.map (c.map (homOfLE (Fin.le_last _))).op x) := by
  refine (Category.assoc _ _ _).trans (Eq.trans (whisker_eq _ (Limits.Sigma.ι_desc _ c)) ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (eq_whisker
    (ι_uncurry_sigmaConst_map _ _ x) _) ?_)
  exact Category.assoc _ _ _

end ComplementaryLemmas

end

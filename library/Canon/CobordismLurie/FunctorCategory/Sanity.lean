import Canon.CobordismLurie.FunctorCategory
import Canon.HigherCat.Cell
import Canon.HigherCat.Cell.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Tests for the maps of the universal property of the functor category

* The forward map restricts: its value at a point `e` of the level `k` is the restriction along
  the map `Δ(k) → E` that classifies `e`, and on a strict transformation `A × E → C` it takes the
  value of that transformation at the image of a cell of `Δ(k)`, with a higher simplex of `E_k`
  read as the parameter.
* The backward map restricts along the quotient maps: it commutes with evaluation at every point
  of `E`, and on evaluations it sends a cell of `Δ(k)` to its class in `Θ(k)`.
* Both maps of the zigzag are natural in `E`.
* The forward map depends on the simplex it restricts along, and in two directions the backward
  map is no bijection.
* For `E` a representable the forward map is a weak equivalence, and at the multi-index of the
  objects the backward map is one too.
* Both maps are forced: there is only one natural map from the representables to the walking
  cells, only one natural pairing of `Δ(k)` with `E_k` into `E`, and only one map out of `Δ(k)`
  with a given value at the identity cell.
* In one direction the variant with representables is the functor category itself. In two
  directions it is not: at the multi-index `(0, 1)` it has cells that do not come from the functor
  category, whose cells there are degenerate.
-/

namespace CobordismLurie

namespace FunctorCategorySanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

universe u

variable {n : ℕ}

/-- The forward map at a point `e` of the level `k` is the levelwise restriction at the
degenerate simplices of `e`. -/
theorem restrictAlongSimplices_evalAt_app (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ) (e : (E.obj k) _⦋0⦌)
    (Δ : SimplexCategoryᵒᵖ)
    (φ : (coherentNat (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E))
      (Functor.uncurry.obj C)).obj Δ) :
    (coherentNat.evalAt (F := E) k e).app Δ ((restrictAlongSimplices A C E).app Δ φ) =
      ((restrictLevel A C E).app k).app Δ ((E.obj k).map (Δ.unop.const ⦋0⦌ 0).op e, φ) := by
  refine congrArg (((restrictLevel A C E).app k).app Δ) (Prod.ext ?_ ?_)
  · exact congrArg (fun t : E.obj k ⟶ E.obj k => t.app Δ ((E.obj k).map (Δ.unop.const ⦋0⦌ 0).op e))
      (E.map_id k)
  · exact congrArg (fun t => t φ) (congrArg ConcreteCategory.hom
      ((coherentNat (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E))
        (Functor.uncurry.obj C)).map_id Δ))

/-- The value of the forward map at a point `e` of the level `k` is the restriction along the map
from the representable of `k` that classifies `e`. -/
theorem restrictAlongSimplices_evalAt (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ) (e : (E.obj k) _⦋0⦌) :
    restrictAlongSimplices A C E ≫ coherentNat.evalAt (F := E) k e =
      coherentNat.precomp (Functor.uncurry.obj A ◁ Functor.whiskerLeft
        (CategoryTheory.Prod.snd SegalGamma _) (representable.desc (a := k.unop) e))
        (Functor.uncurry.obj C) := by
  ext Δ φ
  refine (restrictAlongSimplices_evalAt_app A C E k e Δ φ).trans (Subtype.ext ?_)
  funext m σ
  ext r x
  obtain ⟨⟨a, f⟩, t, s⟩ := x
  refine congrArg (fun y => (φ.1 m σ).app r ((a, y), t, s)) ?_
  have h : SSet.yonedaEquiv.symm ((E.obj k).map (Δ.unop.const ⦋0⦌ 0).op e) =
      (SSet.const e : SSet.stdSimplex.obj Δ.unop ⟶ E.obj k) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  change (E.map (ULift.down (α := σ.left.2.unop ⟶ k.unop) f).op).app r
      ((SSet.yonedaEquiv.symm ((E.obj k).map (Δ.unop.const ⦋0⦌ 0).op e)).app r s) = _
  rw [h]
  exact NatTrans.naturality_apply
    (E.map (ULift.down (α := σ.left.2.unop ⟶ k.unop) f).op) (r.unop.const ⦋0⦌ 0).op e

/-- On a strict transformation `α : A × E → C` the forward map gives, at a point `e` of the level
`k` and a cell `f` of the representable of `k`, the value of `α` at `(a, E(f) e)`. -/
theorem restrictAlongSimplices_ofNatTrans (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n)
    (α : Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E) ⟶
      Functor.uncurry.obj C)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (e : (E.obj k) _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (a : ((Functor.uncurry.obj A).obj d) _⦋0⦌) (f : d.2.unop ⟶ k.unop) :
    (coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
          (representableFunctor.{u} n).obj k.unop)) d ⟨a, ULift.up f⟩).app (op ⦋0⦌)
        ((restrictAlongSimplices A C E ≫ coherentNat.evalAt (F := E) k e).app (op ⦋0⦌)
          (coherentNat.ofNatTrans α)) =
      (α.app d).app (op ⦋0⦌) (a, (E.map f.op).app (op ⦋0⦌) e) := by
  rw [restrictAlongSimplices_evalAt]
  refine (congrArg (fun t => t.app (op ⦋0⦌) (coherentNat.ofNatTrans α))
    (coherentNat.precomp_evalAt _ d _)).trans ?_
  rw [coherentNat.evalAt_ofNatTrans]
  refine congrArg (fun y => (α.app d).app (op ⦋0⦌) (a, y)) ?_
  have h0 : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  change (E.obj d.2).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op
    ((E.map f.op).app (op ⦋0⦌) e) = _
  rw [h0, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The map out of `E` to which the forward map sends a transformation is strictly natural in the
multi-index: the image of every vertex is a strict transformation. -/
theorem exists_ofNatTrans_eq_restrictAlongSimplices (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n)
    (φ : coherentNat (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E))
      (Functor.uncurry.obj C) _⦋0⦌) :
    ∃ ψ : E ⟶ uncollapsedFun A C,
      (restrictAlongSimplices A C E).app (op ⦋0⦌) φ = coherentNat.ofNatTrans ψ := by
  refine ⟨{ app := fun k => lift (𝟙 (E.obj k)) (SSet.const φ)
            naturality := fun k k' h => rfl } ≫ restrictLevel A C E, ?_⟩
  let N := coherentNat (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E))
    (Functor.uncurry.obj C)
  have key := coherentNat.restrict_app_vertex (F := E)
    (F' := E ⊗ (Functor.const _).obj N) (S := N) (fun k => 𝟙 (E.obj k ⊗ N))
    (constPairing_natural E N) (C := uncollapsedFun A C)
    (coherentNat.ofNatTrans (restrictLevel A C E)) φ
  apply Subtype.ext
  unfold restrictAlongSimplices
  refine key.trans ?_
  funext m σ
  ext r x
  change ((restrictLevel A C E).app σ.right).app r
      ((E.map σ.hom).app r x.1, (SSet.const φ : _ ⟶ _).app r x.2.2) =
    ((restrictLevel A C E).app σ.right).app r
      ((E.map σ.hom).app r x.1, (SSet.const φ : _ ⟶ _).app r ((E.map σ.hom).app r x.1))
  rfl

/-- On simplices of every dimension the forward map reads the simplex of `E` as a parameter: for
a strict transformation `α`, a simplex `e` of `E_k` goes to the family that takes a simplex
`(a, f)` of `A × Δ(k)` and a simplex `s` of the parameter to `α (a, E(f) (e ∘ s))`. -/
theorem restrictAlongSimplices_higher (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n)
    (α : Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E) ⟶
      Functor.uncurry.obj C)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ) (e : (E.obj k).obj q)
    (t : (Δ[0] : SSet.{u}).obj q) (v : (Δ[0] : SSet.{u}).obj q)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (r : SimplexCategoryᵒᵖ)
    (a : ((Functor.uncurry.obj A).obj d).obj r) (f : d.2.unop ⟶ k.unop)
    (t' : (Δ[0] : SSet.{u}).obj r) (s : (SSet.stdSimplex.obj q.unop : SSet.{u}).obj r) :
    (((((restrictAlongSimplices A C E).app (op ⦋0⦌) (coherentNat.ofNatTrans α)).1 0
        (ComposableArrows.mk₀ k)).app q (e, t, v)).1 0 (ComposableArrows.mk₀ d)).app r
        ((a, ULift.up f), t', s) =
      (α.app d).app r (a, (E.map f.op).app r ((SSet.yonedaEquiv.symm e).app r s)) := by
  have key : ∀ (K : SSet.{u})
      (x : ((Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E)).obj d ⊗
        Δ[0] ⊗ K).obj r),
      (CoherentFamily.ofNatTrans α K 0 (ComposableArrows.mk₀ d)).app r x =
        (α.app d).app r x.1 := fun K x => by
    have h := (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E)).map_id d
    exact congrArg (fun T => (α.app d).app r (T.app r x.1)) h
  refine (key _ _).trans (congrArg ((α.app d).app r) ?_)
  refine Prod.ext rfl ?_
  have h0 : SSet.yonedaEquiv.symm ((E.map (𝟙 k)).app q e) = SSet.yonedaEquiv.symm e := by
    rw [E.map_id]
    rfl
  exact congrArg (fun T : (SSet.stdSimplex.obj q.unop : SSet.{u}) ⟶ E.obj k =>
    (E.map f.op).app r (T.app r s)) h0

/-- The backward map restricts along the quotient: it commutes with evaluation at every point of
`E`, and a cell of the representable is read at its class in the walking cell. -/
theorem toUncollapsedMaps_evalAt (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ) (e : (E.obj k) _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (a : ((Functor.uncurry.obj A).obj d) _⦋0⦌) (f : d.2.unop ⟶ k.unop) :
    toUncollapsedMaps A C E ≫ coherentNat.evalAt (F := E) k e ≫
        coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
          (representableFunctor.{u} n).obj k.unop)) d ⟨a, ULift.up f⟩ =
      coherentNat.evalAt (F := E) k e ≫
        coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
          (NUpleSimplicialSpace.cell.{u} n).obj k.unop)) d ⟨a, ULift.up (Quot.mk _ f)⟩ := by
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (coherentNat.postcomp_evalAt (toUncollapsedFun A C) k e)).trans ((Category.assoc _ _ _).trans
      (congrArg (coherentNat.evalAt (F := E) k e ≫ ·) (coherentNat.precomp_evalAt _ d _))))

/-- The forward map is natural in `E`: restricting first along a map `g : E' → E` and then to the
simplices of `E'` is restricting to the simplices of `E` and composing with `g`. -/
theorem restrictAlongSimplices_natural (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {E E' : NUpleSimplicialSpace.{u} n} (g : E' ⟶ E) :
    restrictAlongSimplices A C E ≫ coherentNat.precomp g (uncollapsedFun A C) =
      coherentNat.precomp (Functor.uncurry.obj A ◁ Functor.whiskerLeft
          (CategoryTheory.Prod.snd SegalGamma _) g) (Functor.uncurry.obj C) ≫
        restrictAlongSimplices A C E' := by
  ext Δ φ
  refine Subtype.ext ?_
  funext m σ
  ext r ⟨e, t, s⟩
  refine Subtype.ext ?_
  funext m' σ'
  ext r' ⟨⟨a, f⟩, t', s'⟩
  refine congrArg (fun y : (E.obj σ'.left.2).obj r' => (φ.1 m' σ').app r' ((a, y), t', _))
    (?_ : (E.map (ULift.down (α := σ'.left.2.unop ⟶ σ.right.unop) f).op).app r'
        ((SSet.yonedaEquiv.symm ((E.map σ.hom).app r ((g.app σ.left).app r e))).app r' s') =
      (g.app σ'.left.2).app r'
        ((E'.map (ULift.down (α := σ'.left.2.unop ⟶ σ.right.unop) f).op).app r'
          ((SSet.yonedaEquiv.symm ((E'.map σ.hom).app r e)).app r' s')))
  rw [← NatTrans.comp_app_apply (g.app σ.left), ← g.naturality, NatTrans.comp_app_apply,
    show SSet.yonedaEquiv.symm ((g.app σ.right).app r ((E'.map σ.hom).app r e)) =
        SSet.yonedaEquiv.symm ((E'.map σ.hom).app r e) ≫ g.app σ.right from
      SSet.yonedaEquiv.symm_apply_eq.2 (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]),
    NatTrans.comp_app_apply, ← NatTrans.comp_app_apply (g.app σ.right), ← g.naturality,
    NatTrans.comp_app_apply]

/-- The backward map is natural in `E`. -/
theorem toUncollapsedMaps_natural (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {E E' : NUpleSimplicialSpace.{u} n} (g : E' ⟶ E) :
    toUncollapsedMaps A C E ≫ coherentNat.precomp g (uncollapsedFun A C) =
      coherentNat.precomp g (symmMonoidalFun A C) ≫ toUncollapsedMaps A C E' :=
  coherentNat.precomp_postcomp g (toUncollapsedFun A C)

/-- In one direction the walking cells are the representables: the quotient maps are
bijections. -/
theorem bijective_cellQuotient_one (k l : Fin 1 → SimplexCategory) :
    Function.Bijective ((((cellQuotient.{u} 1).app k).app (op l)).app (op ⦋0⦌)) := by
  refine ⟨fun f g h => ?_, ?_⟩
  · obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    exact congrArg ULift.up (congrArg
      (Quot.lift (fun f => f) fun _ _ h => MonoidalFunSanity.eq_of_cellRel_one h)
      (congrArg ULift.down h))
  · rintro ⟨⟨f⟩⟩
    exact ⟨ULift.up f, rfl⟩

/-- In one direction the quotient maps are isomorphisms, naturally in the multi-index. -/
theorem isIso_cellQuotient_one : IsIso (cellQuotient.{u} 1) := by
  have h : ∀ (k : Fin 1 → SimplexCategory) (l : (Fin 1 → SimplexCategory)ᵒᵖ)
      (c : SimplexCategoryᵒᵖ), IsIso ((((cellQuotient.{u} 1).app k).app l).app c) := fun k l c =>
    (isIso_iff_bijective _).2 (bijective_cellQuotient_one k l.unop)
  have h' : ∀ (k : Fin 1 → SimplexCategory), IsIso ((cellQuotient.{u} 1).app k) := fun k => by
    have : ∀ l, IsIso (((cellQuotient.{u} 1).app k).app l) := fun l => by
      have := h k l
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- With one direction the variant with representables gives back the functor category. -/
theorem isIso_toUncollapsedFun_one (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) :
    IsIso (toUncollapsedFun A C) := by
  have := isIso_cellQuotient_one.{u}
  have : ∀ k, IsIso ((toUncollapsedFun A C).app k) := fun _ => MonoidalFunSanity.isIso_precomp _ _
  exact NatIso.isIso_of_isIso_app _

/-- With one direction the backward map is invertible, so the zigzag is a single map. -/
theorem isIso_toUncollapsedMaps_one (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    (E : NUpleSimplicialSpace.{u} 1) : IsIso (toUncollapsedMaps A C E) := by
  have := isIso_toUncollapsedFun_one A C
  refine ⟨coherentNat.postcomp E (inv (toUncollapsedFun A C)), ?_, ?_⟩
  · exact (coherentNat.postcomp_comp _ _ _).symm.trans
      ((congrArg _ (IsIso.hom_inv_id _)).trans (coherentNat.postcomp_id _ _))
  · exact (coherentNat.postcomp_comp _ _ _).symm.trans
      ((congrArg _ (IsIso.inv_hom_id _)).trans (coherentNat.postcomp_id _ _))

/-- At the multi-index of the objects the variant agrees with the functor category in every number
of directions: the quotient is invertible there. -/
theorem isIso_toUncollapsedFun_app_zeroIndex (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    IsIso ((toUncollapsedFun A C).app (op (zeroIndex n))) := by
  have h : IsIso ((cellQuotient.{u} n).app (zeroIndex n)) := by
    have : ∀ l q, IsIso ((((cellQuotient.{u} n).app (zeroIndex n)).app l).app q) := fun l q => by
      rw [isIso_iff_bijective]
      refine ⟨fun x y _ => congrArg ULift.up (funext fun _ => Subsingleton.elim _ _), ?_⟩
      rintro ⟨y⟩
      induction y using Quot.inductionOn with
      | _ f => exact ⟨ULift.up f, rfl⟩
    have : ∀ l, IsIso (((cellQuotient.{u} n).app (zeroIndex n)).app l) := fun l =>
      NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  exact MonoidalFunSanity.isIso_precomp _ _

/-- The constant `Γ`-object at a point. -/
abbrev pointGamma (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  (Functor.const _).obj (NUpleSimplicialSpace.const n Δ[0])

/-- The constant `Γ`-object at the representable of `(0, 1)`: two objects in the second
direction joined by an arrow, which is not degenerate. -/
abbrev arrowGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  (Functor.const _).obj ((representableFunctor 2).obj ![⦋0⦌, ⦋1⦌])

/-- The cell of the multi-index `(0, 1)` given by the identity of the representable. -/
def arrowTrans : Functor.uncurry.obj (pointGamma 2) ⊗
      (CategoryTheory.Prod.snd SegalGamma _ ⋙ (representableFunctor 2).obj ![⦋0⦌, ⦋1⦌]) ⟶
    Functor.uncurry.obj arrowGamma where
  app _ := snd _ _
  naturality _ _ _ := by
    simp

/-- A strict transformation that factors coherently through a map of source diagrams
takes equal values at vertices with equal images. -/
theorem app_eq_of_precomp_eq {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}} {β : F' ⟶ F}
    {α : F' ⟶ G} {χ : coherentNat F G _⦋0⦌}
    (hχ : (coherentNat.precomp β G).app (op ⦋0⦌) χ = coherentNat.ofNatTrans α) (d : D)
    {x y : F'.obj d _⦋0⦌} (h : (β.app d).app (op ⦋0⦌) x = (β.app d).app (op ⦋0⦌) y) :
    (α.app d).app (op ⦋0⦌) x = (α.app d).app (op ⦋0⦌) y := by
  have key : ∀ z : F'.obj d _⦋0⦌, (α.app d).app (op ⦋0⦌) z =
      (coherentNat.evalAt d ((β.app d).app (op ⦋0⦌) z)).app (op ⦋0⦌) χ := fun z =>
    ((coherentNat.evalAt_ofNatTrans α d z).symm.trans (congrArg _ hχ.symm)).trans
      (congrArg (fun t => t.app (op ⦋0⦌) χ) (coherentNat.precomp_evalAt β d z))
  rw [key x, key y, h]

/-- In two directions the variant with representables is larger than the functor category: at
the multi-index `(0, 1)` the identity of the representable does not come from a cell of the
functor category. -/
theorem not_surjective_toUncollapsedFun_two :
    ¬ Function.Surjective
      (((toUncollapsedFun (pointGamma 2) arrowGamma).app (op ![⦋0⦌, ⦋1⦌])).app (op ⦋0⦌)) := by
  intro h
  obtain ⟨χ, hχ⟩ := h (coherentNat.ofNatTrans arrowTrans)
  have hrel : NUpleSimplicialSpace.CellRel (𝟙 (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory))
      (fun _ => SimplexCategory.const _ _ 0) :=
    ⟨0, fun j hj => by
      obtain rfl : j = 0 := Fin.le_zero_iff.1 hj
      exact SimplexCategory.isTerminalZero.hom_ext _ _,
      0, SimplexCategory.isTerminalZero.hom_ext _ _⟩
  have h1 := app_eq_of_precomp_eq
    (x := ((SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{0}) _⦋0⦌),
      ULift.up (𝟙 (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory))))
    (y := ((SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{0}) _⦋0⦌),
      ULift.up (fun _ => SimplexCategory.const _ _ 0)))
    hχ ((1 : ℕ), op ![⦋0⦌, ⦋1⦌])
    (Prod.ext rfl (congrArg ULift.up (Quot.sound hrel)))
  have h2 := congrArg (fun g : ULift.{0} ((![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) ⟶ ![⦋0⦌, ⦋1⦌]) =>
    ((g.down 1).toOrderHom 1 : ℕ)) h1
  exact absurd (show (1 : ℕ) = 0 from h2) Nat.one_ne_zero

/-- In two directions the backward map is no bijection: for `E` the variant itself the identity
is not the composite of a coherent map to the functor category with the quotients. -/
theorem not_surjective_toUncollapsedMaps_two :
    ¬ Function.Surjective ((toUncollapsedMaps (pointGamma 2) arrowGamma
        (uncollapsedFun (pointGamma 2) arrowGamma)).app (op ⦋0⦌)) := by
  intro h
  obtain ⟨χ, hχ⟩ := h (coherentNat.ofNatTrans (𝟙 _))
  refine not_surjective_toUncollapsedFun_two fun z => ?_
  have h1 := congrArg (fun t => t.app (op ⦋0⦌) χ)
    (coherentNat.postcomp_evalAt (F := uncollapsedFun (pointGamma 2) arrowGamma)
      (toUncollapsedFun (pointGamma 2) arrowGamma) (op ![⦋0⦌, ⦋1⦌]) z)
  exact ⟨(coherentNat.evalAt (F := uncollapsedFun (pointGamma 2) arrowGamma)
      (op ![⦋0⦌, ⦋1⦌]) z).app (op ⦋0⦌) χ,
    h1.symm.trans ((congrArg _ hχ).trans (coherentNat.evalAt_ofNatTrans (𝟙 _) _ z))⟩

/-- The forward map reads the simplex of `E`: for `E` the representable of `(0, 1)` and the
projection to it, the identity cell and the constant cell at the first vertex are sent to
different values. -/
theorem restrictAlongSimplices_reads_simplex :
    let e : ((((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]).obj (op ![⦋0⦌, ⦋1⦌])) _⦋0⦌) :=
      ULift.up (𝟙 _)
    let value := fun f : (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) ⟶ ![⦋0⦌, ⦋1⦌] =>
      (coherentNat.evalAt (F := Functor.uncurry.obj (pointGamma 2) ⊗
          (CategoryTheory.Prod.snd SegalGamma _ ⋙ (representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]))
          ((1 : ℕ), op ![⦋0⦌, ⦋1⦌])
          ⟨(SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{0}) _⦋0⦌), ULift.up f⟩).app (op ⦋0⦌)
        ((restrictAlongSimplices (pointGamma 2) arrowGamma
            ((representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌]) ≫
          coherentNat.evalAt (F := (representableFunctor.{0} 2).obj ![⦋0⦌, ⦋1⦌])
            (op ![⦋0⦌, ⦋1⦌]) e).app (op ⦋0⦌) (coherentNat.ofNatTrans arrowTrans))
    value (𝟙 _) ≠ value (fun _ => SimplexCategory.const _ _ 0) := by
  intro e value h
  have hv : ∀ f : (![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) ⟶ ![⦋0⦌, ⦋1⦌],
      value f = ULift.up (f ≫ 𝟙 _) := fun f =>
    restrictAlongSimplices_ofNatTrans (pointGamma 2) arrowGamma _ arrowTrans (op ![⦋0⦌, ⦋1⦌]) e
      ((1 : ℕ), op ![⦋0⦌, ⦋1⦌]) (SSet.stdSimplex.obj₀Equiv.symm 0) f
  rw [hv, hv] at h
  have h2 := congrArg (fun g : ULift.{0} ((![⦋0⦌, ⦋1⦌] : Fin 2 → SimplexCategory) ⟶ ![⦋0⦌, ⦋1⦌]) =>
    ((g.down 1).toOrderHom 1 : ℕ)) h
  exact absurd (show (1 : ℕ) = 0 from h2) Nat.one_ne_zero

/-- Two morphisms with one class in a walking cell agree in a direction before which the
first is nowhere constant. -/
theorem apply_eq_of_class_eq {l k : Fin n → SimplexCategory} {f f' : l ⟶ k}
    (h : Quot.mk NUpleSimplicialSpace.CellRel f = Quot.mk NUpleSimplicialSpace.CellRel f')
    {i : Fin n} (hf : ∀ j < i, ∀ c, f j ≠ (l j).const (k j) c) : f' i = f i := by
  let P : Quot (NUpleSimplicialSpace.CellRel (l := l) (k := k)) → Prop :=
    Quot.lift (fun a => ∀ j ≤ i, a j = f j) fun a b ⟨i₀, hab, c, hc⟩ => propext (by
      rcases le_or_gt i i₀ with hi | hi
      · exact forall₂_congr fun j hj => by rw [hab j (hj.trans hi)]
      · exact ⟨fun ha => absurd ((ha i₀ hi.le).symm.trans hc) (hf i₀ hi c),
          fun hb => absurd ((hb i₀ hi.le).symm.trans ((hab i₀ le_rfl).symm.trans hc)) (hf i₀ hi c)⟩)
  exact (h ▸ (fun _ _ => rfl : P (Quot.mk _ f)) : P (Quot.mk _ f')) i le_rfl

/-- The quotient is the only natural map from the representables to the walking cells. -/
theorem cellQuotient_unique (τ : representableFunctor.{u} n ⟶ NUpleSimplicialSpace.cell.{u} n) :
    τ = cellQuotient.{u} n := by
  let c : ∀ k : Fin n → SimplexCategory, Quot (NUpleSimplicialSpace.CellRel (l := k) (k := k)) :=
    fun k => (((τ.app k).app (op k)).app (op ⦋0⦌) (ULift.up (𝟙 k))).down
  -- the values of `τ` are the images of `c`
  have hl : ∀ {k l : Fin n → SimplexCategory} (f : l ⟶ k),
      ((τ.app k).app (op l)).app (op ⦋0⦌) (ULift.up f) =
        ULift.up (((NUpleSimplicialSpace.cellSet n).obj k).map f.op (c k)) := fun {k l} f => by
    have := congrArg (fun t => t.app (op ⦋0⦌) (ULift.up (𝟙 k))) ((τ.app k).naturality f.op)
    refine Eq.trans ?_ this
    exact congrArg (((τ.app k).app (op l)).app (op ⦋0⦌))
      (congrArg ULift.up (Category.comp_id f).symm)
  -- hence the representatives of `c` commute with every morphism of multi-indices
  have hk : ∀ {k k' : Fin n → SimplexCategory} (h : k' ⟶ k) {g : k ⟶ k} {g' : k' ⟶ k'},
      c k = Quot.mk _ g → c k' = Quot.mk _ g' →
        Quot.mk NUpleSimplicialSpace.CellRel (g' ≫ h) = Quot.mk _ (h ≫ g) := by
    intro k k' h g g' eg eg'
    have h1 := congrArg (fun t => ((t.app (op k')).app (op ⦋0⦌) (ULift.up (𝟙 k'))))
      (τ.naturality h)
    have h2 : ((τ.app k).app (op k')).app (op ⦋0⦌) (ULift.up (𝟙 k' ≫ h)) =
        ULift.up (((NUpleSimplicialSpace.cellSet n).map h).app (op k') (c k')) := h1
    rw [Category.id_comp, hl, eg, eg'] at h2
    exact (congrArg ULift.down h2).symm
  have key : ∀ (i : Fin n) (k : Fin n → SimplexCategory) (g : k ⟶ k), c k = Quot.mk _ g →
      (∀ j < i, (k j).len ≠ 0) → g i = 𝟙 (k i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      intro k g eg hne
      apply SimplexCategory.Hom.ext
      ext v : 2
      let k' : Fin n → SimplexCategory := fun j => if j < i then k j else ⦋0⦌
      let h : k' ⟶ k := fun j => if hj : j < i then eqToHom (if_pos hj)
        else SimplexCategory.const _ _ (if e : i = j then e ▸ v else 0)
      obtain ⟨g', eg'⟩ : ∃ g', c k' = Quot.mk _ g' :=
        Quot.inductionOn (motive := fun x => ∃ g', x = Quot.mk _ g') (c k') fun g' => ⟨g', rfl⟩
      have hne' : ∀ j < i, (k' j).len ≠ 0 := fun j hj => by
        simp only [k', if_pos hj]
        exact hne j hj
      have hg : ∀ j < i, g' j = 𝟙 (k' j) := fun j hj =>
        ih j hj k' g' eg' fun m hm => hne' m (hm.trans hj)
      have hi : g' i = 𝟙 (k' i) := by
        have e : k' i = ⦋0⦌ := if_neg (lt_irrefl i)
        generalize g' i = a
        revert a
        rw [e]
        exact fun a => SimplexCategory.isTerminalZero.hom_ext _ _
      have e0 := apply_eq_of_class_eq (hk h eg eg') (i := i) fun j hj d e => by
        change g' j ≫ h j = _ at e
        rw [hg j hj, Category.id_comp, show h j = eqToHom (if_pos hj) from dif_pos hj] at e
        have hinv : (k j).const (k' j) 0 ≫ (eqToHom (if_pos hj) : k' j ⟶ k j) = _ :=
          congrArg ((k j).const (k' j) 0 ≫ ·) e
        have h2 : (eqToHom (if_pos hj).symm : k j ⟶ k' j) ≫ eqToHom (if_pos hj) =
            (k j).const (k j) d := by
          rw [e]
          rfl
        rw [eqToHom_trans, eqToHom_refl] at h2
        have h3 := fun x : Fin ((k j).len + 1) =>
          congrArg (fun t : k j ⟶ k j => t.toOrderHom x) h2
        have h4 : (0 : Fin ((k j).len + 1)) = Fin.last _ := (h3 0).trans (h3 (Fin.last _)).symm
        exact hne j hj (congrArg Fin.val h4).symm
      have e1 : h i ≫ g i = h i := by
        refine Eq.trans e0 ?_
        change g' i ≫ h i = _
        rw [hi, Category.id_comp]
      have e2 : h i = SimplexCategory.const _ _ v :=
        (dif_neg (lt_irrefl i)).trans (congrArg _ (dif_pos rfl))
      rw [e2] at e1
      exact congrArg (fun t : k' i ⟶ k i => t.toOrderHom 0) e1
  have hc : ∀ k, c k = Quot.mk _ (𝟙 k) := fun k => by
    obtain ⟨g, eg⟩ : ∃ g, c k = Quot.mk _ g :=
      Quot.inductionOn (motive := fun x => ∃ g, x = Quot.mk _ g) (c k) fun g => ⟨g, rfl⟩
    rw [eg]
    by_cases h0 : ∃ i, (k i).len = 0
    · obtain ⟨i, hi, hmin⟩ : ∃ i, (k i).len = 0 ∧ ∀ j < i, (k j).len ≠ 0 := by
        obtain ⟨i, hi, hmin⟩ := WellFounded.has_min wellFounded_lt {i | (k i).len = 0} h0
        exact ⟨i, hi, fun j hj e => hmin j e hj⟩
      refine Quot.sound ⟨i, fun j hj => key j k g eg fun m hm => hmin m (hm.trans_le hj), 0, ?_⟩
      have : Subsingleton (Fin ((k i).len + 1)) := Fin.subsingleton_iff_le_one.2 (by omega)
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim _ _))
    · exact congrArg _ (funext fun i => key i k g eg fun j _ e => h0 ⟨j, e⟩)
  ext k l q x
  obtain ⟨f⟩ := x
  have e := congrArg (fun t => t (ULift.up f)) (congrArg ConcreteCategory.hom
    (((τ.app k).app l).naturality (q.unop.const ⦋0⦌ 0).op))
  refine e.trans ?_
  refine (hl (k := k) (l := l.unop) f).trans (congrArg ULift.up ?_)
  rw [hc]
  exact congrArg (Quot.mk _) (Category.comp_id f)

/-- The backward map is forced: whatever natural family of maps from the representables to the
walking cells one restricts along, the result is `toUncollapsedMaps`. -/
theorem toUncollapsedMaps_eq_of_natural (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n)
    (τ : representableFunctor.{u} n ⟶ NUpleSimplicialSpace.cell.{u} n)
    (T : symmMonoidalFun A C ⟶ uncollapsedFun A C)
    (hT : ∀ k, T.app k = coherentNat.precomp (Functor.uncurry.obj A ◁ Functor.whiskerLeft
      (CategoryTheory.Prod.snd SegalGamma _) (τ.app k.unop)) (Functor.uncurry.obj C)) :
    coherentNat.postcomp E T = toUncollapsedMaps A C E := by
  rw [show T = toUncollapsedFun A C from
    NatTrans.ext (funext fun k => by rw [hT k, cellQuotient_unique τ]; rfl)]
  rfl

/-- There is only one pairing `Δ(k)_l × E_k → E_l` that is natural in the multi-indices `l` and `k`
and in `E`: it sends `(f, e)` to `E(f) e` in every simplicial degree. -/
theorem representablePairing_forced
    (P : ∀ (E : NUpleSimplicialSpace.{u} n) (k l : (Fin n → SimplexCategory)ᵒᵖ),
      ((representableFunctor.{u} n).obj k.unop).obj l ⊗ E.obj k ⟶ E.obj l)
    (hl : ∀ E (k : (Fin n → SimplexCategory)ᵒᵖ) {l l' : (Fin n → SimplexCategory)ᵒᵖ} (h : l ⟶ l'),
      ((representableFunctor.{u} n).obj k.unop).map h ▷ E.obj k ≫ P E k l' = P E k l ≫ E.map h)
    (hk : ∀ E {k k' : (Fin n → SimplexCategory)ᵒᵖ} (h : k ⟶ k')
      (l : (Fin n → SimplexCategory)ᵒᵖ),
      ((representableFunctor.{u} n).map h.unop).app l ▷ E.obj k ≫ P E k l =
        ((representableFunctor.{u} n).obj k'.unop).obj l ◁ E.map h ≫ P E k' l)
    (hE : ∀ {E E' : NUpleSimplicialSpace.{u} n} (g : E ⟶ E') k l,
      P E k l ≫ g.app l = _ ◁ g.app k ≫ P E' k l)
    (E : NUpleSimplicialSpace.{u} n) (k l : (Fin n → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ)
    (f : l.unop ⟶ k.unop) (e : (E.obj k).obj q) :
    (P E k l).app q (ULift.up f, e) = (E.map f.op).app q e := by
  let R : (Fin n → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} n := representableFunctor.{u} n
  let cell {a b : Fin n → SimplexCategory} (x : b ⟶ a) (q : SimplexCategoryᵒᵖ) :
      ((R.obj a).obj (op b)).obj q := ULift.up x
  -- on the representable the identity cell is fixed
  have hg : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ),
      (P (R.obj k.unop) k k).app q (ULift.up (𝟙 _), ULift.up (𝟙 _)) = cell (𝟙 k.unop) q := by
    intro k q
    let g : k.unop ⟶ k.unop := ((P (R.obj k.unop) k k).app q
      (ULift.up (𝟙 _), ULift.up (𝟙 _))).down
    have h0 : ∀ h : zeroIndex n ⟶ k.unop, h ≫ g = h := fun h => by
      have e1 : (P (R.obj k.unop) k (op (zeroIndex n))).app q
          (ULift.up (h ≫ 𝟙 _), cell (𝟙 k.unop) q) = cell (h ≫ g) q :=
        congrArg (fun t => t.app q (ULift.up (𝟙 k.unop), cell (𝟙 k.unop) q))
          (hl (R.obj k.unop) k h.op)
      have e2 : (P (R.obj k.unop) k (op (zeroIndex n))).app q
          (ULift.up (𝟙 _ ≫ h), cell (𝟙 k.unop) q) =
            (P (R.obj k.unop) (op (zeroIndex n)) (op (zeroIndex n))).app q
              (ULift.up (𝟙 _), cell (h ≫ 𝟙 k.unop) q) :=
        congrArg (fun t => t.app q (ULift.up (𝟙 (zeroIndex n)), cell (𝟙 k.unop) q))
          (hk (R.obj k.unop) h.op (op (zeroIndex n)))
      let g₀ : zeroIndex n ⟶ zeroIndex n :=
        ((P (R.obj (zeroIndex n)) (op (zeroIndex n)) (op (zeroIndex n))).app q
          (ULift.up (𝟙 _), cell (𝟙 (zeroIndex n)) q)).down
      have e3 : cell (g₀ ≫ h) q =
          (P (R.obj k.unop) (op (zeroIndex n)) (op (zeroIndex n))).app q
            (ULift.up (𝟙 _), cell (𝟙 _ ≫ h) q) :=
        congrArg (fun t => t.app q (ULift.up (𝟙 (zeroIndex n)), cell (𝟙 (zeroIndex n)) q))
          (hE (R.map h) (op (zeroIndex n)) (op (zeroIndex n)))
      rw [Category.comp_id] at e1
      rw [Category.id_comp, Category.comp_id] at e2
      rw [Category.id_comp, show g₀ = 𝟙 _ from
        funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _, Category.id_comp] at e3
      exact congrArg ULift.down (e1.symm.trans (e2.trans e3.symm))
    refine congrArg ULift.up (funext fun i => ?_)
    ext v : 3
    have := congrArg (fun t : (zeroIndex n ⟶ k.unop) => (t i).toOrderHom 0)
      (h0 fun j => SimplexCategory.const _ _ (if e : i = j then e ▸ v else 0))
    simp [g] at this
    exact this
  -- a simplex of the parameter is fixed
  have hS : ∀ (k l : (Fin n → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ) (f : l.unop ⟶ k.unop),
      (P ((Functor.const _).obj (SSet.stdSimplex.obj q.unop)) k l).app q
          (ULift.up f, SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj q.unop : SSet.{u}))) =
        SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj q.unop : SSet.{u})) := by
    intro k l q f
    let D : SimplexCategory → NUpleSimplicialSpace.{u} n := fun a =>
      (Functor.const _).obj (SSet.stdSimplex.obj a)
    let v := SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj q.unop : SSet.{u}))
    let θ : (SSet.stdSimplex.obj q.unop : SSet.{u}).obj q :=
      (P (D q.unop) k l).app q (ULift.up f, v)
    have hv : ∀ i : ⦋0⦌ ⟶ q.unop, (SSet.stdSimplex.obj q.unop : SSet.{u}).map i.op θ =
        (SSet.stdSimplex.obj q.unop : SSet.{u}).map i.op v := fun i => by
      have e1 : (P (D q.unop) k l).app (op ⦋0⦌)
          (ULift.up f, (SSet.stdSimplex.obj q.unop : SSet.{u}).map i.op v) =
            (SSet.stdSimplex.obj q.unop : SSet.{u}).map i.op θ :=
        NatTrans.naturality_apply ((P (D q.unop) k l)) i.op
          ((ULift.up f, v) : (((representableFunctor.{u} n).obj k.unop).obj l ⊗
            (D q.unop).obj k).obj q)
      let p : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}).obj (op ⦋0⦌) :=
        SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}))
      have e2 : (SSet.stdSimplex.map i).app (op ⦋0⦌)
            ((P (D ⦋0⦌) k l).app (op ⦋0⦌) (ULift.up f, p)) =
          (P (D q.unop) k l).app (op ⦋0⦌) (ULift.up f, (SSet.stdSimplex.map i).app (op ⦋0⦌) p) :=
        congrArg (fun t => t.app (op ⦋0⦌) (ULift.up f, p))
          (hE ((Functor.const _).map (SSet.stdSimplex.map i) : D ⦋0⦌ ⟶ D q.unop) k l)
      have hp : (SSet.stdSimplex.map i).app (op ⦋0⦌) p =
          (SSet.stdSimplex.obj q.unop : SSet.{u}).map i.op v := by
        apply SSet.stdSimplex.ext
        intro x
        rfl
      rw [← e1, ← hp, ← e2]
      exact congrArg ((SSet.stdSimplex.map i).app (op ⦋0⦌))
        (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
    apply SSet.stdSimplex.objEquiv.injective
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
    have := congrArg (fun t => (SSet.stdSimplex.objEquiv t).toOrderHom 0)
      (hv (SimplexCategory.const _ _ x))
    exact this
  -- the map that classifies `e`
  let D : NUpleSimplicialSpace.{u} n := (Functor.const _).obj (SSet.stdSimplex.obj q.unop)
  let g : R.obj k.unop ⊗ D ⟶ E :=
    { app := fun l => (R.obj k.unop).obj l ◁ SSet.yonedaEquiv.symm e ≫ representablePairing E k l
      naturality := fun l l' h => by
        ext r ⟨x, s⟩
        exact congrArg (fun t => t.app r (x, (SSet.yonedaEquiv.symm e).app r s))
          (representablePairing_natural E k h) }
  let v := SSet.yonedaEquiv (𝟙 (SSet.stdSimplex.obj q.unop : SSet.{u}))
  have he : (g.app k).app q (cell (𝟙 k.unop) q, v) = e := by
    change (E.map (𝟙 k)).app q ((SSet.yonedaEquiv.symm e).app q v) = e
    rw [E.map_id]
    exact SSet.yonedaEquiv.apply_symm_apply e
  have h1 : (P E k l).app q (ULift.up f, e) =
      (g.app l).app q ((P (R.obj k.unop ⊗ D) k l).app q (ULift.up f, (cell (𝟙 k.unop) q, v))) := by
    have := congrArg (fun t => t.app q (ULift.up f, (cell (𝟙 k.unop) q, v))) (hE g k l)
    exact ((congrArg (fun z => (P E k l).app q (ULift.up f, z)) he).symm.trans this.symm)
  have hy : (P (R.obj k.unop ⊗ D) k l).app q (ULift.up f, (cell (𝟙 k.unop) q, v)) =
      (cell f q, v) := by
    refine Prod.ext ?_ ?_
    · refine (congrArg (fun t => t.app q (ULift.up f, (cell (𝟙 k.unop) q, v)))
        (hE (fst (R.obj k.unop) D) k l)).trans ?_
      refine (congrArg (fun z => (P (R.obj k.unop) k l).app q (z, cell (𝟙 k.unop) q))
        (congrArg ULift.up (Category.comp_id f).symm)).trans ?_
      refine (congrArg (fun t => t.app q (ULift.up (𝟙 k.unop), cell (𝟙 k.unop) q))
        (hl (R.obj k.unop) k f.op)).trans ?_
      refine (congrArg (fun z => ((R.obj k.unop).map f.op).app q z) (hg k q)).trans ?_
      exact congrArg ULift.up (Category.comp_id f)
    · refine (congrArg (fun t => t.app q (ULift.up f, (cell (𝟙 k.unop) q, v)))
        (hE (snd (R.obj k.unop) D) k l)).trans ?_
      exact hS k l q f
  rw [h1, hy]
  exact congrArg ((E.map f.op).app q) (SSet.yonedaEquiv.apply_symm_apply e)

/-- The forward map is forced on every simplex: along whatever pairing `Δ(k)_l × E_k → E_l`
natural in the multi-indices and in `E` one restricts a strict transformation, the result is
`restrictAlongSimplices`. -/
theorem restrictAlongSimplices_forced
    (P : ∀ (E : NUpleSimplicialSpace.{u} n) (k l : (Fin n → SimplexCategory)ᵒᵖ),
      ((representableFunctor.{u} n).obj k.unop).obj l ⊗ E.obj k ⟶ E.obj l)
    (hl : ∀ E (k : (Fin n → SimplexCategory)ᵒᵖ) {l l' : (Fin n → SimplexCategory)ᵒᵖ} (h : l ⟶ l'),
      ((representableFunctor.{u} n).obj k.unop).map h ▷ E.obj k ≫ P E k l' = P E k l ≫ E.map h)
    (hk : ∀ E {k k' : (Fin n → SimplexCategory)ᵒᵖ} (h : k ⟶ k')
      (l : (Fin n → SimplexCategory)ᵒᵖ),
      ((representableFunctor.{u} n).map h.unop).app l ▷ E.obj k ≫ P E k l =
        ((representableFunctor.{u} n).obj k'.unop).obj l ◁ E.map h ≫ P E k' l)
    (hE : ∀ {E E' : NUpleSimplicialSpace.{u} n} (g : E ⟶ E') k l,
      P E k l ≫ g.app l = _ ◁ g.app k ≫ P E' k l)
    (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (E : NUpleSimplicialSpace.{u} n)
    (α : Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙ E) ⟶
      Functor.uncurry.obj C)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ) (e : (E.obj k).obj q)
    (t : (Δ[0] : SSet.{u}).obj q) (v : (Δ[0] : SSet.{u}).obj q)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (r : SimplexCategoryᵒᵖ)
    (a : ((Functor.uncurry.obj A).obj d).obj r) (f : d.2.unop ⟶ k.unop)
    (t' : (Δ[0] : SSet.{u}).obj r) (s : (SSet.stdSimplex.obj q.unop : SSet.{u}).obj r) :
    (((((restrictAlongSimplices A C E).app (op ⦋0⦌) (coherentNat.ofNatTrans α)).1 0
        (ComposableArrows.mk₀ k)).app q (e, t, v)).1 0 (ComposableArrows.mk₀ d)).app r
        ((a, ULift.up f), t', s) =
      (α.app d).app r (a, (P E k d.2).app r (ULift.up f, (SSet.yonedaEquiv.symm e).app r s)) := by
  rw [representablePairing_forced P hl hk hE]
  exact restrictAlongSimplices_higher A C E α k q e t v d r a f t' s

/-- The backward map is forced at points: whatever natural map from the representables to the
walking cells one reads cells through, evaluation after `toUncollapsedMaps` is evaluation there. -/
theorem toUncollapsedMaps_evalAt_of_natural
    (τ : representableFunctor.{u} n ⟶ NUpleSimplicialSpace.cell.{u} n)
    (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (E : NUpleSimplicialSpace.{u} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (e : (E.obj k) _⦋0⦌)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (a : ((Functor.uncurry.obj A).obj d) _⦋0⦌) (f : d.2.unop ⟶ k.unop) :
    toUncollapsedMaps A C E ≫ coherentNat.evalAt (F := E) k e ≫
        coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
          (representableFunctor.{u} n).obj k.unop)) d ⟨a, ULift.up f⟩ =
      coherentNat.evalAt (F := E) k e ≫
        coherentNat.evalAt (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma _ ⋙
          (NUpleSimplicialSpace.cell.{u} n).obj k.unop)) d
          ⟨a, ((τ.app k.unop).app d.2).app (op ⦋0⦌) (ULift.up f)⟩ := by
  rw [cellQuotient_unique τ]
  exact toUncollapsedMaps_evalAt A C E k e d a f

/-- The forward map is forced: at a point `e` of the level `k` it is restriction along every map
`Δ(k) → E` that sends the identity cell to `e`. -/
theorem restrictAlongSimplices_eq_of_natural (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (E : NUpleSimplicialSpace.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ) (e : (E.obj k) _⦋0⦌)
    (g : (representableFunctor.{u} n).obj k.unop ⟶ E)
    (hg : (g.app k).app (op ⦋0⦌) (ULift.up (𝟙 k.unop)) = e) :
    restrictAlongSimplices A C E ≫ coherentNat.evalAt (F := E) k e =
      coherentNat.precomp (Functor.uncurry.obj A ◁ Functor.whiskerLeft
        (CategoryTheory.Prod.snd SegalGamma _) g) (Functor.uncurry.obj C) := by
  have h : g = representable.desc (a := k.unop) e := by
    ext l q x
    obtain ⟨f⟩ := x
    subst hg
    let x₀ : ((((representableFunctor.{u} n).obj k.unop).obj l).obj (op ⦋0⦌) : Type u) :=
      ULift.up (f : l.unop ⟶ k.unop)
    have h1 := NatTrans.naturality_apply (g.app l) (q.unop.const ⦋0⦌ 0).op x₀
    refine h1.trans (congrArg ((E.obj l).map (q.unop.const ⦋0⦌ 0).op) ?_)
    have h2 := congrArg (fun t => t.app (op ⦋0⦌) (ULift.up (𝟙 k.unop))) (g.naturality f.op)
    refine Eq.trans ?_ h2
    exact congrArg ((g.app l).app (op ⦋0⦌)) (congrArg ULift.up (Category.comp_id f).symm)
  rw [h]
  exact restrictAlongSimplices_evalAt A C E k e

/-- For `E` the representable of any multi-index the forward map is a weak equivalence, for all
`A` and `C`: the zigzag begins with an equivalence in the basic case of the universal property. -/
theorem isWeakEquivalence_restrictAlongSimplices_representable
    (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (a : Fin n → SimplexCategory) :
    IsWeakEquivalence (restrictAlongSimplices A C ((representableFunctor.{u} n).obj a)) := by
  refine IsWeakEquivalence.of_comp_right
    (CellSanity.isWeakEquivalence_evalAt_representable a (uncollapsedFun A C)) ?_
  refine (?_ : IsWeakEquivalence (restrictAlongSimplices A C ((representableFunctor.{u} n).obj a) ≫
    coherentNat.evalAt (F := (representableFunctor.{u} n).obj a) (op a) (ULift.up (𝟙 a))))
  rw [restrictAlongSimplices_eq_of_natural A C _ (op a) (ULift.up (𝟙 a)) (𝟙 _) rfl,
    Functor.whiskerLeft_id', MonoidalCategory.whiskerLeft_id, coherentNat.precomp_id]
  exact isWeakEquivalence_id _

/-- For `E` the representable of the multi-index of the objects both maps of the zigzag are weak
equivalences, so there it is an equivalence of the two sides. -/
theorem isWeakEquivalence_zigzag_zeroIndex (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    IsWeakEquivalence
        (restrictAlongSimplices A C ((representableFunctor.{u} n).obj (zeroIndex n))) ∧
      IsWeakEquivalence
        (toUncollapsedMaps A C ((representableFunctor.{u} n).obj (zeroIndex n))) := by
  refine ⟨isWeakEquivalence_restrictAlongSimplices_representable A C _, ?_⟩
  refine IsWeakEquivalence.of_comp_right
    (CellSanity.isWeakEquivalence_evalAt_representable (zeroIndex n) (uncollapsedFun A C)) ?_
  have := isIso_toUncollapsedFun_app_zeroIndex A C
  refine Eq.mpr (congrArg IsWeakEquivalence (coherentNat.postcomp_evalAt
    (F := (representableFunctor.{u} n).obj (zeroIndex n)) (toUncollapsedFun A C)
    (op (zeroIndex n)) (ULift.up (𝟙 (zeroIndex n))))) ?_
  exact (CellSanity.isWeakEquivalence_evalAt_representable (zeroIndex n)
    (symmMonoidalFun A C)).comp (isWeakEquivalence_of_isIso _)

end FunctorCategorySanity

end CobordismLurie

/-
The restriction of a diagram that is written by a collage.
-/
import Canon.HigherCat.AlgUple
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Algebra

/-!
# The restriction of a diagram that is written by a collage

Let a diagram of the chains of elements of `[N]` be written by a collage on `[N]`.  Its restriction
along a monotone map from `[M]` to `[N]` is written by the restriction of the collage.

* `ComparisonTheorems.TCPresentation.chainShapeMap`: the chains of elements of `[M]` as chains of elements
  of `[N]`.
* `ComparisonTheorems.TCPresentation.PointReading.restrict`: the restriction.
-/

universe u w u₁ u₂ v₁ v₂

open CategoryTheory Simplicial SSet Canon Published2.DuskinNerve InfinityCat

namespace ComparisonTheorems.TCPresentation

section

variable {k : Type w} [Field k] {M N : ℕ}

/-- The chains of elements of `[M]` as chains of elements of `[N]`, along a monotone map. -/
abbrev chainShapeMap (g : ⦋M⦌ ⟶ ⦋N⦌) : chainShape.{u} M ⟶ chainShape N :=
  (NDelta.overFunctor.{u} 1).map fun _ => g

/-- The maps of chains do not depend on the set in which the chains lie. -/
theorem chainMap_map (g : ⦋M⦌ ⟶ ⦋N⦌) {s s' : (chainShape.{u} M) _⦋0⦌} (e : Edge s s') :
    chainMap (e.map (chainShapeMap g)) = chainMap e := by
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨s', rfl⟩ := nerveEquiv.symm.surjective s'
  obtain ⟨e, rfl⟩ := nerve.edgeMk_surjective e
  exact (congrArg (fun f => (f.unop.left 0).toOrderHom) (nerve.homEquiv_edgeMk_map_nerveMap e
    (Over.map ((DeltaN.lift.{u} 1).map fun _ => g)).op)).trans
      (congrArg (fun f => (f.unop.left 0).toOrderHom) (nerve.homEquiv_edgeMk e)).symm

/-- The restriction of points does not depend on the set in which the indices lie. -/
theorem restrictTo_restrict {P P' Q R : Type} [Preorder P] [Preorder P'] [Preorder Q] [Preorder R]
    (B : Collage k P) (g : P' →o P) {x : Q →o P'} {y : R →o P'} {t t' : R →o Q} (ht : t' = t)
    (h : x.comp t = y) (h' : (g.comp x).comp t' = g.comp y) :
    restrictTo B t' h' = restrictTo (B.restrict g) t h := by
  subst ht h
  rfl

/-- The points of the restriction of a collage. -/
theorem pointDiagram_map (g : ⦋M⦌ ⟶ ⦋N⦌) (B : Collage k (Fin (N + 1)))
    {s s' : (chainShape.{u} M) _⦋0⦌} (e : Edge s s') :
    (pointDiagram B).map (e.map (chainShapeMap g)) =
      (pointDiagram (B.restrict g.toOrderHom)).map e :=
  restrictTo_restrict B g.toOrderHom (chainMap_map g e) _ _

end

section

variable {A₀ A₁ A₂ : Type u₁} [Category.{v₁} A₀] [Category.{v₁} A₁] [Category.{v₁} A₂]
  {T₀ T₁ T₂ : Type u₂} [Category.{v₂} T₀] [Category.{v₂} T₁] [Category.{v₂} T₂]
  {S₀ : A₀ ⥤ T₀} {S₁ : A₁ ⥤ T₁} {S₂ : A₂ ⥤ T₂} {e : T₀ ⥤ T₁} {f : T₁ ⥤ T₂} {g : T₀ ⥤ T₂}

/-- An isomorphism with a composite, for an equal functor. -/
def isoOfEq {a a' : A₀ ⥤ A₁} (h : a = a') (i : S₀ ⋙ e ≅ a ⋙ S₁) : S₀ ⋙ e ≅ a' ⋙ S₁ :=
  i ≪≫ eqToIso (congrArg (· ⋙ S₁) h)

/-- Compatible isomorphisms with equal functors instead of the given ones. -/
theorem isoOfEq_comp (c : e ⋙ f ≅ g) {a a' : A₀ ⥤ A₁} {b b' : A₁ ⥤ A₂} {d d' : A₀ ⥤ A₂}
    (ha : a = a') (hb : b = b') (hd : d = d') (h : a ⋙ b = d) (h' : a' ⋙ b' = d')
    (i : S₀ ⋙ e ≅ a ⋙ S₁) (j : S₁ ⋙ f ≅ b ⋙ S₂) (l : S₀ ⋙ g ≅ d ⋙ S₂) {p : A₀}
    (H : c.hom.app (S₀.obj p) ≫ l.hom.app p =
      f.map (i.hom.app p) ≫ j.hom.app (a.obj p) ≫ S₂.map ((eqToIso h).hom.app p)) :
    c.hom.app (S₀.obj p) ≫ (isoOfEq hd l).hom.app p = f.map ((isoOfEq ha i).hom.app p) ≫
      (isoOfEq hb j).hom.app (a'.obj p) ≫ S₂.map ((eqToIso h').hom.app p) := by
  subst ha hb hd
  simpa [isoOfEq] using H

end

section

variable {k : Type w} [Field k] {M N : ℕ}

/-- The restriction of a diagram that is read by a collage is read by the restriction of the
collage. -/
def CellReading.restrict {B : Collage k (Fin (N + 1))}
    {X : Diagram (chainShape.{w + 2} N) (RexOp.{w} k)} (ρ : CellReading B X) (g : ⦋M⦌ ⟶ ⦋N⦌) :
    CellReading (B.restrict g.toOrderHom) (X.comap (chainShapeMap g)) where
  size_eq s := ρ.size_eq ((chainShapeMap g).app _ s)
  cell s := ρ.cell ((chainShapeMap g).app _ s)
  isRightExactLinear_cell s := ρ.isRightExactLinear_cell ((chainShapeMap g).app _ s)
  isEquivalence_cell s := ρ.isEquivalence_cell ((chainShapeMap g).app _ s)

section

variable {B : Collage k (Fin (N + 1))} {X : Diagram (chainShape.{w + 2} N) (RexOp.{w} k)}
  (ρ : PointReading B X) (g : ⦋M⦌ ⟶ ⦋N⦌) {s s' s'' : (chainShape.{w + 2} M) _⦋0⦌}

/-- The 1-cells of the restriction of a diagram that is written by a collage restrict points. -/
def PointReading.restrictRestrictIso (e : Edge s s') :
    (ρ.toCellReading.restrict g).spine s ⋙ (totalDiagram (X.comap (chainShapeMap g))).map e ≅
      (pointDiagram (B.restrict g.toOrderHom)).map e ⋙ (ρ.toCellReading.restrict g).spine s' :=
  isoOfEq (pointDiagram_map g B e) (ρ.restrictIso (e.map (chainShapeMap g)))

/-- The reading of the 1-cells of the restriction is compatible with composition. -/
theorem PointReading.restrictRestrictIso_comp {e : Edge s s'} {f : Edge s' s''} {h : Edge s s''}
    (t : Edge.CompStruct e f h) (p : (pointDiagram (B.restrict g.toOrderHom)).obj s) :
    ((totalDiagram (X.comap (chainShapeMap g))).comp t).hom.app
        (((ρ.toCellReading.restrict g).spine s).obj p) ≫ (ρ.restrictRestrictIso g h).hom.app p =
      ((totalDiagram (X.comap (chainShapeMap g))).map f).map
          ((ρ.restrictRestrictIso g e).hom.app p) ≫
        (ρ.restrictRestrictIso g f).hom.app
            (((pointDiagram (B.restrict g.toOrderHom)).map e).obj p) ≫
          ((ρ.toCellReading.restrict g).spine s'').map
            (((pointDiagram (B.restrict g.toOrderHom)).comp t).hom.app p) := by
  have H := isoOfEq_comp ((totalDiagram X).comp (t.map (chainShapeMap g)))
    (pointDiagram_map g B e) (pointDiagram_map g B f) (pointDiagram_map g B h)
    (restrictTo_comp B _ _ (chainMap_comp (t.map (chainShapeMap g))) _)
    (restrictTo_comp (B.restrict g.toOrderHom) _ _ (chainMap_comp t) _)
    (ρ.restrictIso (e.map (chainShapeMap g))) (ρ.restrictIso (f.map (chainShapeMap g)))
    (ρ.restrictIso (h.map (chainShapeMap g))) (ρ.restrictIso_comp (t.map (chainShapeMap g)) p)
  refine Eq.trans ?_ (H.trans ?_)
  · refine congrArg₂ (· ≫ ·) ?_ ?_ <;> rfl
  · refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_)
    · rfl
    · rfl
    · exact congrArg (ρ.spine ((chainShapeMap g).app _ s'')).map rfl

/-- The restriction of a diagram that is written by a collage is written by the restriction of the
collage. -/
def PointReading.restrict : PointReading (B.restrict g.toOrderHom) (X.comap (chainShapeMap g)) where
  toCellReading := ρ.toCellReading.restrict g
  restrictIso e := ρ.restrictRestrictIso g e
  restrictIso_comp t p := ρ.restrictRestrictIso_comp g t p

end

end

end ComparisonTheorems.TCPresentation

import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Natural

/-!
# Maps out of inverse images that compose

Maps of modules over two composable maps of schemes compose to a map over the composite.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsPullbackComp`.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}} {g : X ⟶ Y} {g' : Y ⟶ Z} {g'' : X ⟶ Z} {e : g ≫ g' = g''}
  {M : Z.Modules} {M' : Y.Modules} {M'' : X.Modules}

/-- Maps that compose over two maps of schemes in turn.  A regular definition, so that terms with
differently spelled schemes are compared argument by argument. -/
def IsPullbackComp (g : X ⟶ Y) (g' : Y ⟶ Z) (e : g ≫ g' = g'') (a' : (pullback g').obj M ⟶ M')
    (a : (pullback g).obj M' ⟶ M'') (a'' : (pullback g'').obj M ⟶ M'') : Prop :=
  (pullback g).map a' ≫ a = (pullbackCompCongrIso e M).hom ≫ a''

/-- Equal maps compose alike. -/
theorem IsPullbackComp.congr {a' b' : (pullback g').obj M ⟶ M'} {a b : (pullback g).obj M' ⟶ M''}
    {a'' b'' : (pullback g'').obj M ⟶ M''} (h : IsPullbackComp g g' e b' b b'') (h' : a' = b')
    (h₁ : a = b) (h'' : a'' = b'') : IsPullbackComp g g' e a' a a'' := by
  subst h' h₁ h''; exact h

/-- Maps compose exactly when they do so with the two identifications of inverse images. -/
theorem isPullbackComp_iff {a' : (pullback g').obj M ⟶ M'} {a : (pullback g).obj M' ⟶ M''}
    {a'' : (pullback g'').obj M ⟶ M''} : IsPullbackComp g g' e a' a a'' ↔
      (pullback g).map a' ≫ a =
        (pullbackComp g g').hom.app M ≫ (pullbackCongr e).hom.app M ≫ a'' := by
  rw [IsPullbackComp, pullbackCompCongrIso_hom, Category.assoc]

/-- The equation of maps that compose, with the two identifications of inverse images. -/
theorem IsPullbackComp.map_comp {a' : (pullback g').obj M ⟶ M'} {a : (pullback g).obj M' ⟶ M''}
    {a'' : (pullback g'').obj M ⟶ M''} (h : IsPullbackComp g g' e a' a a'') :
    (pullback g).map a' ≫ a =
      (pullbackComp g g').hom.app M ≫ (pullbackCongr e).hom.app M ≫ a'' :=
  isPullbackComp_iff.1 h

/-- Maps that compose to a map over the composite of two maps of schemes. -/
theorem isPullbackComp_rfl {a' : (pullback g').obj M ⟶ M'} {a : (pullback g).obj M' ⟶ M''}
    {a'' : (pullback (g ≫ g')).obj M ⟶ M''}
    (h : (pullback g).map a' ≫ a = (pullbackComp g g').hom.app M ≫ a'') :
    IsPullbackComp g g' rfl a' a a'' := by
  rw [IsPullbackComp, h, pullbackCompCongrIso]
  simp [pullbackCongr]

end AlgebraicGeometry.Scheme.Modules

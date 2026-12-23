import Canon.CobordismLurie.SegalDiagram

/-!
# Any quasi-inverse composes with the same coherence

In a diagram of categories with invertible spine functors the composition is one quasi-inverse of
the pairs functor followed by the long edge. Another quasi-inverse is a functor `H` on pairs with
an isomorphism from `H` on the short edges to the long edge. The comparison of the two respects
foldings over every 2-simplex, so it carries whiskerings, associators and unitors to the ones
that `H` determines.

## Main results

* `CobordismLurie.IsSegalDiagram.compareComp_foldWith`: the comparison respects foldings.
* `CobordismLurie.IsSegalDiagram.assocIso_foldWith`, `leftIso_foldWith`, `rightIso_foldWith`: it
  carries the associator and the unitors to those determined by the other quasi-inverse.
* `CobordismLurie.IsSegalDiagram.assocIso_unique`: they are determined by this property.
-/

universe v u w

open CategoryTheory CategoryTheory.Prod Simplicial Opposite

namespace CobordismLurie.IsSegalDiagram

open LabelledSimplex

variable {O : Type w} {P : (LabelledSimplex O)ᵒᵖ ⥤ Cat.{v, u}}
  (H : ∀ a b c : O, level P (pair a b) × level P (pair b c) ⥤ level P (pair a c))
  (e : ∀ a b c : O, pairFunctor P a b c ⋙ H a b c ≅ pr P (edge₀₂ a b c))

variable {t : LabelledSimplex O} {a b c d : O} {ea : pair a b ⟶ t} {eb : pair b c ⟶ t}
  {ec : pair a c ⟶ t}

/-- Folding over a 2-simplex by another quasi-inverse. -/
noncomputable def foldWith (s : TriangleOn ea eb ec) {W : level P t} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ⟶ (pr P ea).obj W) (iy : y ⟶ (pr P eb).obj W) :
    (H a b c).obj (x, y) ⟶ (pr P ec).obj W :=
  (H a b c).map (ix ×ₘ iy) ≫
    (eqToIso (show (pr P ea).prod' (pr P eb) ⋙ H a b c =
        pr P s.map ⋙ pairFunctor P a b c ⋙ H a b c by
          rw [pr_comp _ _ s.fst_eq, pr_comp _ _ s.snd_eq]; rfl) ≪≫
      Functor.isoWhiskerLeft (pr P s.map) (e a b c) ≪≫
        (cmp _ _ s.long_eq).symm).hom.app W

/-- Folding by another quasi-inverse commutes with morphisms into the two sides. -/
theorem map_comp_foldWith (s : TriangleOn ea eb ec) {W : level P t}
    {x x' : level P (pair a b)} {y y' : level P (pair b c)} (f : x ⟶ x') (g : y ⟶ y')
    (ix : x' ⟶ (pr P ea).obj W) (iy : y' ⟶ (pr P eb).obj W) :
    (H a b c).map (f ×ₘ g) ≫ foldWith H e s ix iy = foldWith H e s (f ≫ ix) (g ≫ iy) := by
  rw [foldWith, foldWith, ← Category.assoc, ← Functor.map_comp]
  rfl

/-- Folding two isomorphisms by a quasi-inverse gives an isomorphism. -/
instance isIso_foldWith (s : TriangleOn ea eb ec) {W : level P t} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ⟶ (pr P ea).obj W) (iy : y ⟶ (pr P eb).obj W) [IsIso ix]
    [IsIso iy] : IsIso (foldWith H e s ix iy) := by
  have : IsIso (ix ×ₘ iy) := (asIso ix).prod (asIso iy) |>.isIso_hom
  unfold foldWith
  infer_instance

variable (hP : IsSegalDiagram P)

/-- The comparison of the composition with another quasi-inverse: the natural isomorphism that
restricts on the short edges to the two comparisons with the long edge. -/
noncomputable def compareComp (a b c : O) : hP.compFunctor a b c ≅ H a b c :=
  have := hP.isEquivalence_pairFunctor a b c
  ((Functor.whiskeringLeft _ _ (level P (pair a c))).obj (pairFunctor P a b c)).preimageIso
    (hP.pairIso a b c ≪≫ (e a b c).symm)

/-- The comparison restricted to the short edges. -/
theorem compareComp_app (a b c : O) (W : level P (triple a b c)) :
    (compareComp H e hP a b c).hom.app ((pairFunctor P a b c).obj W) ≫ (e a b c).hom.app W =
      (hP.pairIso a b c).hom.app W := by
  have := hP.isEquivalence_pairFunctor a b c
  have h := congrArg (fun z => z.app W)
    (Functor.map_preimage ((Functor.whiskeringLeft _ _ (level P (pair a c))).obj
      (pairFunctor P a b c)) (hP.pairIso a b c ≪≫ (e a b c).symm).hom)
  rw [show (compareComp H e hP a b c).hom.app ((pairFunctor P a b c).obj W) =
    (hP.pairIso a b c ≪≫ (e a b c).symm).hom.app W from h]
  simp

/-- The comparison carries a folding to the folding by the other quasi-inverse. -/
theorem compareComp_foldWith (s : TriangleOn ea eb ec) {W : level P t} {x : level P (pair a b)}
    {y : level P (pair b c)} (ix : x ⟶ (pr P ea).obj W) (iy : y ⟶ (pr P eb).obj W) :
    (compareComp H e hP a b c).hom.app (x, y) ≫ foldWith H e s ix iy = hP.fold s ix iy := by
  rw [foldWith, fold, ← Category.assoc, ← (compareComp H e hP a b c).hom.naturality (ix ×ₘ iy),
    Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have hS : ((pr P ea).obj W, (pr P eb).obj W) =
      (pairFunctor P a b c).obj ((pr P s.map).obj W) := by
    rw [pr_comp _ _ s.fst_eq, pr_comp _ _ s.snd_eq]; rfl
  simp only [splitIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  rw [NatTrans.congr (compareComp H e hP a b c).hom hS, ← compareComp_app H e hP a b c]
  simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The comparison commutes with whiskering on either side. -/
theorem compareComp_whisker {x x' : level P (pair a b)} {y y' : level P (pair b c)}
    (f : x ⟶ x') (g : y ⟶ y') :
    (hP.compFunctor a b c).map (f ×ₘ g) ≫ (compareComp H e hP a b c).hom.app (x', y') =
      (compareComp H e hP a b c).hom.app (x, y) ≫ (H a b c).map (f ×ₘ g) :=
  (compareComp H e hP a b c).hom.naturality (f ×ₘ g)

/-- Conjugated by the comparison, the associator compares the two foldings by the other
quasi-inverse over every 3-simplex. -/
theorem assocIso_foldWith {ez : pair c d ⟶ t} {eab : pair a c ⟶ t} {ebc : pair b d ⟶ t}
    {eabc : pair a d ⟶ t} (s₁ : TriangleOn ea eb eab) (s₂ : TriangleOn eb ez ebc)
    (s₃ : TriangleOn eab ez eabc) (s₄ : TriangleOn ea ebc eabc) {W : level P t}
    {x : level P (pair a b)} {y : level P (pair b c)} {z : level P (pair c d)}
    (ix : x ⟶ (pr P ea).obj W) (iy : y ⟶ (pr P eb).obj W) (iz : z ⟶ (pr P ez).obj W) :
    (hP.assocIso x y z).hom ≫ (compareComp H e hP a b d).hom.app _ ≫
        (H a b d).map (𝟙 x ×ₘ (compareComp H e hP b c d).hom.app (y, z)) ≫
          foldWith H e s₄ ix (foldWith H e s₂ iy iz) =
      (compareComp H e hP a c d).hom.app _ ≫
        (H a c d).map ((compareComp H e hP a b c).hom.app (x, y) ×ₘ 𝟙 z) ≫
          foldWith H e s₃ (foldWith H e s₁ ix iy) iz := by
  rw [map_comp_foldWith, map_comp_foldWith, compareComp_foldWith H e hP s₂,
    compareComp_foldWith H e hP s₁, Category.id_comp, Category.id_comp,
    compareComp_foldWith H e hP s₄, compareComp_foldWith H e hP s₃]
  exact hP.assocIso_fold s₁ s₂ s₃ s₄ ix iy iz

/-- An associator for the other quasi-inverse that compares its two foldings at one 3-simplex
with edges isomorphic to three 1-morphisms is the associator conjugated by the comparison. -/
theorem assocIso_unique {ez : pair c d ⟶ t} {eab : pair a c ⟶ t} {ebc : pair b d ⟶ t}
    {eabc : pair a d ⟶ t} (s₁ : TriangleOn ea eb eab) (s₂ : TriangleOn eb ez ebc)
    (s₃ : TriangleOn eab ez eabc) (s₄ : TriangleOn ea ebc eabc) {W : level P t}
    {x : level P (pair a b)} {y : level P (pair b c)} {z : level P (pair c d)}
    (ix : x ≅ (pr P ea).obj W) (iy : y ≅ (pr P eb).obj W) (iz : z ≅ (pr P ez).obj W)
    (α : (H a c d).obj ((H a b c).obj (x, y), z) ⟶ (H a b d).obj (x, (H b c d).obj (y, z)))
    (hα : α ≫ foldWith H e s₄ ix.hom (foldWith H e s₂ iy.hom iz.hom) =
      foldWith H e s₃ (foldWith H e s₁ ix.hom iy.hom) iz.hom) :
    (compareComp H e hP a c d).hom.app _ ≫
        (H a c d).map ((compareComp H e hP a b c).hom.app (x, y) ×ₘ 𝟙 z) ≫ α =
      (hP.assocIso x y z).hom ≫ (compareComp H e hP a b d).hom.app _ ≫
        (H a b d).map (𝟙 x ×ₘ (compareComp H e hP b c d).hom.app (y, z)) := by
  rw [← cancel_mono (foldWith H e s₄ ix.hom (foldWith H e s₂ iy.hom iz.hom))]
  simp only [Category.assoc]
  rw [hα]
  exact (assocIso_foldWith H e hP s₁ s₂ s₃ s₄ ix.hom iy.hom iz.hom).symm

variable (base : ∀ a : O, level P (point a))

/-- The comparison carries the left unitor to the one read off the degeneracies by the other
quasi-inverse. -/
theorem leftIso_foldWith {f : pair a b ⟶ t} (w : point a ⟶ t) (hw : pos w 0 = pos f 0)
    (s : TriangleOn (degen a ≫ w) f f) {W : level P t} {x : level P (pair a b)}
    (ix : x ⟶ (pr P f).obj W) :
    (compareComp H e hP a a b).hom.app (unitObj base a, x) ≫
        foldWith H e s (hP.baseIso base w W).hom ix =
      (hP.leftIso base x).hom ≫ ix :=
  (compareComp_foldWith H e hP s _ _).trans (hP.leftIso_fold base w hw s ix).symm

/-- The comparison carries the right unitor to the one read off the degeneracies by the other
quasi-inverse. -/
theorem rightIso_foldWith {f : pair a b ⟶ t} (w : point b ⟶ t) (hw : pos w 0 = pos f 1)
    (s : TriangleOn f (degen b ≫ w) f) {W : level P t} {x : level P (pair a b)}
    (ix : x ⟶ (pr P f).obj W) :
    (compareComp H e hP a b b).hom.app (x, unitObj base b) ≫
        foldWith H e s ix (hP.baseIso base w W).hom =
      (hP.rightIso base x).hom ≫ ix :=
  (compareComp_foldWith H e hP s _ _).trans (hP.rightIso_fold base w hw s ix).symm

end CobordismLurie.IsSegalDiagram

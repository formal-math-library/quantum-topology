import Canon.LanglandsStatement.Hecke.BaseChange
import Canon.LanglandsStatement.Hecke.Twist.Sanity
import Canon.Lemmas.LanglandsStatement.Hecke.OriginBaseChange
import Canon.Lemmas.LanglandsStatement.Hecke.RootBaseChange

/-!
# Tests of the base change of the twisted Hecke correspondence

The maps over `h` and `h'` commute with base change, the map over `r` does not see it, the tuple
of a point goes to its image, and negations of roots go to negations.  Base change along an identity
is the identity and along a composite the composite, and its squares with `T' ⟶ T` are cartesian, on
points and on their morphisms.

For the multiplicative group and the origin of the affine line, base change takes a point to the
modification of the trivial bundle by the coordinate, keeps a root that is not trivial, and misses
the points over another tuple.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open DerivedGeometry

namespace LanglandsStatement.HeckeBaseChangeSanity

/-- Base change keeps the root with its square. -/
theorem rootGerbeBaseChange_square :
    ∀ (k : Type u) (_ : CommRing k) (W T T' : ClassicalPrestack k) (M : StackLine W)
      (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) (P : ((squareRootGerbe M).prod T').obj)
      (x y : P.fst.root),
      ((rootGerbeBaseChange M t).obj P).fst.square x y = P.fst.square x y :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G)) {H : ClassicalPrestack k}
  (ρ : StackLine H) (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory)
  {T T' : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
  (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory)
  (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X G ι)))

omit L ρ r g t φ in
/-- Base change keeps the square of the first root of a pair. -/
theorem heckeGerbeBaseChange_square :
    ∀ {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
      {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G)) {H : ClassicalPrestack k}
      (ρ : StackLine H) (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory)
      {T T' : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
      (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory) (P : (heckeGerbe L ρ r (t.comp g)).obj)
      (x y : P.fst.fst.root),
      ((heckeGerbeBaseChange L ρ r g t).obj P).fst.fst.square x y = P.fst.fst.square x y := by
  intros
  rfl

/-- The map over `h` commutes with base change. -/
theorem source_comm :
    (heckeGerbeSource L ρ r (t.comp g)).toFunctor ⋙ (rootGerbeBaseChange L t).toFunctor =
      (heckeGerbeBaseChange L ρ r g t).toFunctor ⋙ (heckeGerbeSource L ρ r g).toFunctor :=
  rfl

/-- The map over `h'` commutes with base change. -/
theorem target_comm :
    (heckeGerbeTarget L ρ r (t.comp g) φ).toFunctor ⋙ (rootGerbeBaseChange L t).toFunctor =
      (heckeGerbeBaseChange L ρ r g t).toFunctor ⋙ (heckeGerbeTarget L ρ r g φ).toFunctor :=
  rfl

/-- The map over `r` is that of the base-changed point. -/
theorem local_comm :
    (heckeGerbeBaseChange L ρ r g t).toFunctor ⋙ (heckeGerbeLocal L ρ r g).toFunctor =
      (heckeGerbeLocal L ρ r (t.comp g)).toFunctor :=
  rfl

/-- Base change along the identity changes no point of the product with the gerbe. -/
theorem rootGerbeBaseChange_id {W : ClassicalPrestack k} (M : StackLine W)
    (P : ((squareRootGerbe M).prod T).obj) :
    ((rootGerbeBaseChange M (BasedFunctor.id T.toBasedCategory)).obj P).fst = P.fst ∧
      ((rootGerbeBaseChange M (BasedFunctor.id T.toBasedCategory)).obj P).snd = P.snd :=
  ⟨rfl, rfl⟩

/-- Base change of the product with the gerbe along an identity is the identity, and along a
composite the composite. -/
theorem rootGerbeBaseChange_functorial {W T'' : ClassicalPrestack k} (M : StackLine W)
    (t' : T''.toBasedCategory ⥤ᵇ T'.toBasedCategory) :
    rootGerbeBaseChange M (BasedFunctor.id T.toBasedCategory) = BasedFunctor.id _ ∧
      rootGerbeBaseChange M (t'.comp t) =
        (rootGerbeBaseChange M t').comp (rootGerbeBaseChange M t) :=
  ⟨LanglandsStatement.rootGerbeBaseChange_id M, rootGerbeBaseChange_comp M t t'⟩

/-- Base change of the gerbe of pairs of roots along an identity is the identity, and along a
composite the composite. -/
theorem heckeGerbeBaseChange_functorial {T'' : ClassicalPrestack k}
    (t' : T''.toBasedCategory ⥤ᵇ T'.toBasedCategory) :
    heckeGerbeBaseChange L ρ r g (BasedFunctor.id T.toBasedCategory) = BasedFunctor.id _ ∧
      heckeGerbeBaseChange L ρ r g (t'.comp t) =
        (heckeGerbeBaseChange L ρ r (t.comp g) t').comp (heckeGerbeBaseChange L ρ r g t) :=
  ⟨heckeGerbeBaseChange_id L ρ r g, heckeGerbeBaseChange_comp L ρ r g t t'⟩

/-- **The square over `T' ⟶ T` is cartesian**: a root with a point of `T'` is a root with a point of
`T` and a point of `T'` above it, and so for morphisms. -/
theorem rootGerbeBaseChange_cartesian {W : ClassicalPrestack k} (M : StackLine W) :
    (Function.Bijective fun P : ((squareRootGerbe M).prod T').obj =>
        (⟨((rootGerbeBaseChange M t).obj P, P.snd), rfl⟩ :
          {p : ((squareRootGerbe M).prod T).obj × T'.obj // p.1.snd = t.obj p.2})) ∧
      ∀ P Q : ((squareRootGerbe M).prod T').obj, Function.Bijective fun m : P ⟶ Q =>
        (⟨((rootGerbeBaseChange M t).map m, m.snd), rfl⟩ :
          {p : ((rootGerbeBaseChange M t).obj P ⟶ (rootGerbeBaseChange M t).obj Q) ×
            (P.snd ⟶ Q.snd) // p.1.snd = t.map p.2}) :=
  ⟨bijective_rootGerbeBaseChange_obj M t, bijective_rootGerbeBaseChange_map M t⟩

/-- **The square over `T' ⟶ T` is cartesian**: a pair of roots over `T'` is one over `T` with a
point of `T'` above its point of `T`, and so for morphisms. -/
theorem heckeGerbeBaseChange_cartesian :
    (Function.Bijective fun P : (heckeGerbe L ρ r (t.comp g)).obj =>
        (⟨((heckeGerbeBaseChange L ρ r g t).obj P, P.snd), rfl⟩ :
          {p : (heckeGerbe L ρ r g).obj × T'.obj // p.1.snd = t.obj p.2})) ∧
      ∀ P Q : (heckeGerbe L ρ r (t.comp g)).obj, Function.Bijective fun m : P ⟶ Q =>
        (⟨((heckeGerbeBaseChange L ρ r g t).map m, m.snd), rfl⟩ :
          {p : ((heckeGerbeBaseChange L ρ r g t).obj P ⟶ (heckeGerbeBaseChange L ρ r g t).obj Q) ×
            (P.snd ⟶ Q.snd) // p.1.snd = t.map p.2}) :=
  ⟨bijective_heckeGerbeBaseChange_obj L ρ r g t, bijective_heckeGerbeBaseChange_map L ρ r g t⟩

/-- A point of the base change goes to the pair of roots and the image of its point of `T'`. -/
theorem heckeGerbeBaseChange_obj (P : (heckeGerbe L ρ r (t.comp g)).obj) :
    (heckeGerbeRoots L ρ r g).obj ((heckeGerbeBaseChange L ρ r g t).obj P) =
        (heckeGerbeRoots L ρ r (t.comp g)).obj P ∧
      ((heckeGerbeSource L ρ r g).obj ((heckeGerbeBaseChange L ρ r g t).obj P)).snd =
        t.obj ((heckeGerbeSource L ρ r (t.comp g)).obj P).snd :=
  ⟨rfl, rfl⟩

/-- Negation of either root of a point goes to negation of that root of its image. -/
theorem heckeGerbeBaseChange_neg (P : (heckeGerbe L ρ r (t.comp g)).obj) :
    (heckeGerbeBaseChange L ρ r g t).map (heckeGerbeNegFst L ρ r (t.comp g) P) =
        heckeGerbeNegFst L ρ r g ((heckeGerbeBaseChange L ρ r g t).obj P) ∧
      (heckeGerbeBaseChange L ρ r g t).map (heckeGerbeNegSnd L ρ r (t.comp g) P) =
        heckeGerbeNegSnd L ρ r g ((heckeGerbeBaseChange L ρ r g t).obj P) :=
  ⟨ClassicalPrestack.FiberProductPoint.Hom.ext rfl (t.map_id _),
    ClassicalPrestack.FiberProductPoint.Hom.ext rfl (t.map_id _)⟩

/-- Negation of a root in the product with `T'` goes to negation of its image. -/
theorem rootGerbeBaseChange_neg {W : ClassicalPrestack k} (M : StackLine W)
    (P : ((squareRootGerbe M).prod T').obj) :
    (rootGerbeBaseChange M t).map (prodNeg M T' P) =
      prodNeg M T ((rootGerbeBaseChange M t).obj P) :=
  ClassicalPrestack.FiberProductPoint.Hom.ext rfl (t.map_id _)

/-- A point over `T` with a point of `T'` over its point of `T` comes from the base change. -/
theorem exists_preimage (Q : (heckeGerbe L ρ r g).obj) (b : T'.obj) (hb : t.obj b = Q.snd) :
    ∃ P : (heckeGerbe L ρ r (t.comp g)).obj,
      (heckeGerbeBaseChange L ρ r g t).obj P = Q := by
  obtain ⟨a, c, i, hi⟩ := Q
  dsimp only at hb
  subst hb
  exact ⟨⟨a, b, i, hi⟩, rfl⟩

/-- Over the rationals, with no points to modify at, the base-changed gerbe has a point. -/
theorem exists_point : ∃ P : (heckeGerbe
    (StackLine.trivial (bunStack HeckeTwistSanity.ratPoint HeckeTwistSanity.ratGroup))
    (StackLine.trivial HeckeTwistSanity.ratHecke)
    (BasedFunctor.id HeckeTwistSanity.ratHecke.toBasedCategory)
    ((BasedFunctor.id (pointsStack HeckeTwistSanity.ratPoint PEmpty.{1}).toBasedCategory).comp
      (BasedFunctor.id (pointsStack HeckeTwistSanity.ratPoint PEmpty.{1}).toBasedCategory))).obj,
    Nonempty ((heckeGerbeBaseChange _ _ _ _ _).obj P ⟶ (heckeGerbeBaseChange _ _ _ _ _).obj P) := by
  obtain ⟨P, -⟩ := HeckeTwistSanity.exists_heckeGerbe_neg_ne_id
  exact ⟨⟨P.fst, P.snd, P.iso, P.isHomLift⟩, ⟨𝟙 _⟩⟩

section Origin

open BeilinsonDrinfeldLineWitness SatakeTheory
open scoped MonObj

/-- The trivial line on the bundles over the affine line for the multiplicative group. -/
abbrev bunLine : StackLine (bunStack line mult) :=
  StackLine.trivial _

/-- The trivial line on their modifications at one point. -/
abbrev heckeLine : StackLine (heckeStack line mult PUnit.{1}) :=
  StackLine.trivial _

/-- The identity of the stack of modifications. -/
abbrev heckeId := BasedFunctor.id (heckeStack line mult PUnit.{1}).toBasedCategory

/-- The identity of the points of the affine line. -/
abbrev pointsId := BasedFunctor.id (pointsStack line PUnit.{1}).toBasedCategory

/-- **The modification by the coordinate.**  For the multiplicative group, base change along the
origin of the affine line takes a point of the gerbe to that modification of the trivial bundle at
the origin, which no isomorphism turns into the identity. -/
theorem exists_eq_originModification :
    ∃ (P : (heckeGerbe bunLine heckeLine heckeId (lineOrigin.comp pointsId)).obj)
        (s : graphsComplement lineOriginTuple ⟶ mult),
      let Q := (heckeGerbeBaseChange bunLine heckeLine heckeId pointsId lineOrigin).obj P
      Q.fst.fst.point = originModification s ∧ Q.snd = lineOrigin.obj (CommAlgCat.of ℚ ℚ) ∧
        IsEmpty (originModification 1 ⟶ originModification s) :=
  exists_heckeGerbeBaseChange_eq_originModification

/-- Base change along the origin misses a point over another tuple, up to isomorphism. -/
theorem exists_isEmpty_hom :
    ∃ Q : (heckeGerbe bunLine heckeLine heckeId pointsId).obj,
      ∀ P, IsEmpty
        ((heckeGerbeBaseChange bunLine heckeLine heckeId pointsId lineOrigin).obj P ⟶ Q) :=
  exists_isEmpty_hom_heckeGerbeBaseChange

/-- **A root that is not trivial**: over the nodal cubic the trivial line has one, and base change
along the origin of the affine line keeps it so, with the origin as its point. -/
theorem exists_root_not_trivial :
    ∃ P : ((squareRootGerbe (StackLine.trivial (ClassicalPrestack.base ground))).prod
        (ClassicalPrestack.base ground)).obj,
      let Q := (rootGerbeBaseChange _ lineOrigin).obj P
      let R := (ClassicalPrestack.base ground).p.obj Q.fst.point
      IsEmpty (Q.fst.root ≃ₗ[R] R) ∧
        Q.snd = lineOrigin.obj (CommAlgCat.of ℚ (NodalCubic.coordinateRing ℚ)) :=
  exists_rootGerbeBaseChange_not_trivial

end Origin

end LanglandsStatement.HeckeBaseChangeSanity

end

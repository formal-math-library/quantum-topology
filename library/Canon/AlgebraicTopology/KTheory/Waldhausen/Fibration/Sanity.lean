import Canon.AlgebraicTopology.KTheory.Waldhausen.Fibration
import Canon.AlgebraicTopology.KTheory.Waldhausen.Pair.Sanity
import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Constant
import Canon.Lemmas.ComplementaryLemmas.PairDiagrams.Witnesses.Values
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Functors that classify fibrations of pairs

Every pair coCartesian fibration is classified by a functor to the infinity-category of pairs, the
values of the functor are the fibres with their ingressive edges, and the functor determines the
fibration.  The same holds for pair Cartesian fibrations and functors on the opposite of the base.
The constant functor at a pair classifies the projection of a product with this pair.
-/

namespace ComplementaryLemmas.PairFibration

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory

/-! ### Pair coCartesian fibrations -/

/-- Every pair coCartesian fibration is classified by a functor. -/
theorem exists_coclassified {X B : Pair.{u}} {p : X ⟶ B} (hp : p.IsPairCocartesianFibration) :
    ∃ F, p.IsCoclassifiedBy F :=
  exists_isCoclassifiedBy hp

/-- A functor determines the pair coCartesian fibration that it classifies. -/
theorem unique_coclassified {X X' B : Pair.{u}} {p : X ⟶ B} {p' : X' ⟶ B}
    {F : SSet.uliftFunctor.{u + 1, u}.obj B.carrier ⟶ PairInfty.{u}} (hp : p.IsCoclassifiedBy F)
    (hp' : p'.IsCoclassifiedBy F) : ∃ g : X.carrier ⟶ X'.carrier, g ≫ p'.hom = p.hom ∧
      InfinityCat.IsEquivalence g ∧ ∀ a, X.ingressive.mem a ↔ X'.ingressive.mem (g.app _ a) := by
  have := X.quasicategory
  have := X'.quasicategory
  obtain ⟨g, hg, hi⟩ := exists_isEquivalenceOver_of_isCoclassifiedBy
    (InfinityCat.areNaturallyEquivalent_refl F) hp hp'
  exact ⟨g, hg.1, hg.isEquivalence, hi⟩

/-- The values of the functor of a pair coCartesian fibration are the fibres. -/
theorem value_coclassified {X B : Pair.{u}} {p : X ⟶ B}
    {F : SSet.uliftFunctor.{u + 1, u}.obj B.carrier ⟶ PairInfty.{u}} (hp : p.IsCoclassifiedBy F)
    (s : B.carrier _⦋0⦌) :
    ∃ g : (PairInfty.obj (F.app _ ⟨s⟩)).carrier ⟶ fiber p.hom s, InfinityCat.IsEquivalence g ∧
      ∀ a, (PairInfty.obj (F.app _ ⟨s⟩)).ingressive.mem a ↔
        (Pair.fibreIngressive p s).mem (g.app _ a) :=
  exists_value_of_isCoclassifiedBy hp s

/-- The constant functor at a pair classifies the projection of the product with this pair. -/
theorem coclassified_const (S : SSet.{u}) [S.Quasicategory] (P : Pair.{u}) :
    (prodPairFst (Pair.minimal S) P).IsCoclassifiedBy (SSet.const (pairVertex P)) :=
  isCoclassifiedBy_const P S

/-- The ingressive edges of the values matter: the constant functor with value the arrow `0 → 1`,
taken as ingressive, does not classify the product with this arrow when only the identities are
ingressive. -/
theorem not_coclassified (S : SSet.{0}) [S.Quasicategory] (s : S _⦋0⦌) :
    ¬ (prodPairFst (Pair.minimal S) (Pair.minimal (nerve (Fin 2)))).IsCoclassifiedBy
      (SSet.const (pairVertex (Pair.maximal (nerve (Fin 2))))) := by
  intro h
  have := quasicategory_prod S (nerve (Fin 2))
  obtain ⟨g, -, hg, hi⟩ := unique_coclassified (coclassified_const S _) h
  have inv {C : SSet.{0}} [C.Quasicategory] (e : C _⦋1⦌) :
      IsEquivalenceEdge e ↔ C.IsInvertibleEdge e :=
    (isInvertibleEdge_iff_isIso_homMk (Edge.mk' e)).symm
  let a : (nerve (Fin 2)) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  let b : (S ⊗ nerve (Fin 2) : SSet.{0}) _⦋1⦌ := (S.σ 0 s, a)
  have hb := (hi b).1 ⟨(inv _).2 (InfinityCat.isInvertibleEdge_σ s), trivial⟩
  have hgb : (S ⊗ nerve (Fin 2) : SSet.{0}).IsInvertibleEdge (g.app _ b) :=
    InfinityCat.isInvertibleEdge_mk ((inv (C := S) _).1 hb.1) ((inv (C := nerve (Fin 2)) _).1 hb.2)
  obtain ⟨c, -⟩ := (hg.isInvertibleEdge_of_map (Edge.mk' b) ((InfinityCat.isInvertibleEdge_iff_edge
    (X := S ⊗ nerve (Fin 2)) _).2 hgb)).map (snd S (nerve (Fin 2)))
  exact absurd (leOfHom (nerve.homEquiv c)) (by decide : ¬ (1 : Fin 2) ≤ 0)

/-! ### Pair Cartesian fibrations -/

/-- Every pair Cartesian fibration is classified by a functor. -/
theorem exists_classified {X B : Pair.{u}} {p : X ⟶ B} (hp : p.IsPairCartesianFibration) :
    ∃ F, p.IsClassifiedBy F :=
  exists_isClassifiedBy hp

/-- A functor determines the pair Cartesian fibration that it classifies. -/
theorem unique_classified {X X' B : Pair.{u}} {p : X ⟶ B} {p' : X' ⟶ B}
    {F : SSet.uliftFunctor.{u + 1, u}.obj B.carrier.op ⟶ PairInfty.{u}} (hp : p.IsClassifiedBy F)
    (hp' : p'.IsClassifiedBy F) : ∃ g : X.carrier ⟶ X'.carrier, g ≫ p'.hom = p.hom ∧
      InfinityCat.IsEquivalence g ∧ ∀ a, X.ingressive.mem a ↔ X'.ingressive.mem (g.app _ a) :=
  exists_isEquivalence_of_isClassifiedBy hp hp'

/-- The values of the functor of a pair Cartesian fibration are the fibres, not their opposites. -/
theorem value_classified {X B : Pair.{u}} {p : X ⟶ B}
    {F : SSet.uliftFunctor.{u + 1, u}.obj B.carrier.op ⟶ PairInfty.{u}} (hp : p.IsClassifiedBy F)
    (s : B.carrier _⦋0⦌) :
    ∃ g : (PairInfty.obj (F.app _ ⟨opObjEquiv.symm s⟩)).carrier ⟶ fiber p.hom s,
      InfinityCat.IsEquivalence g ∧
        ∀ a, (PairInfty.obj (F.app _ ⟨opObjEquiv.symm s⟩)).ingressive.mem a ↔
          (Pair.fibreIngressive p s).mem (g.app _ a) :=
  exists_value_of_isClassifiedBy hp s

/-- The constant functor at a pair classifies the projection of the product with this pair. -/
theorem classified_const (S : SSet.{u}) [S.Quasicategory] (P : Pair.{u}) :
    (prodPairFst (Pair.minimal S) P).IsClassifiedBy (SSet.const (pairVertex P)) :=
  isClassifiedBy_const P S

/-! ### The infinity-category of pairs -/

/-- The maps of the simplicial category of pairs form the mapping spaces of pairs. -/
theorem nonempty_mapSpace_iso (P Q : Pair.{u}) :
    Nonempty ((pairCategory.hom P Q : SSet.{u}) ≅ Pair.mapSpace P Q) := by
  have := Q.quasicategory
  have : (sHom P.carrier Q.carrier).Quasicategory :=
    inferInstanceAs ((ihom P.carrier).obj Q.carrier).Quasicategory
  let S : Set ((sHom P.carrier Q.carrier) _⦋0⦌) :=
    {F | ∀ e, P.ingressive.mem e → Q.ingressive.mem ((homOfVertex F).app _ e)}
  have : (P.funPair Q).toSSet.Quasicategory := InfinityCat.quasicategory_fullSubcomplex S
  refine ⟨{
    hom := Subcomplex.lift (Subcomplex.lift ((pairCategory.hom P Q).ι ≫
      (InfinityCat.core (sHom P.carrier Q.carrier)).ι) ?_) ?_
    inv := Subcomplex.lift (Subcomplex.lift ((P.funPair Q).toSSet.isoCore.ι ≫
      (P.funPair Q).ι) ?_) ?_
    hom_inv_id := rfl
    inv_hom_id := rfl }⟩
  · rintro d _ ⟨x, rfl⟩
    exact x.2
  · rintro d _ ⟨x, rfl⟩ e
    exact ⟨trivial, (InfinityCat.isInvertibleEdge_iff_edge (Edge.mk' _)).1
      (InfinityCat.isInvertibleEdge_fullSubcomplex (P := S) _ (x.1.2 e))⟩
  · rintro d _ ⟨x, rfl⟩ e
    obtain ⟨I⟩ := (x.2 e).2
    exact (InfinityCat.isInvertibleEdge_iff_edge (Edge.mk' _)).2
      ⟨(I.map (P.funPair Q).ι).ofEq rfl⟩
  · rintro d _ ⟨x, rfl⟩
    exact x.1.2

/-- The opposite of a pair has the pair itself as its opposite pair. -/
theorem unop_pairOp_mem_iff (P : Pair.{u}) (e : P.carrier _⦋1⦌) :
    (PairStructure.unop (C := P.carrier) (pairOp P).ingressive).mem e ↔ P.ingressive.mem e :=
  PairSanity.unop_mem_iff _ e

/-- Every diagram of pairs has an opposite, and any two opposites of it are equivalent. -/
theorem exists_opposite {K : SSet.{u + 1}} (F : K ⟶ PairInfty.{u}) :
    ∃ G, IsOppositeDiagram F G ∧
      ∀ G', IsOppositeDiagram F G' → InfinityCat.AreNaturallyEquivalent G G' := by
  obtain ⟨G, hG⟩ := exists_isOppositeDiagram F
  exact ⟨G, hG, fun _ hG' => areNaturallyEquivalent_of_isOppositeDiagram hG hG'⟩

/-- The values of the opposite of a diagram are the opposites of its values. -/
theorem obj_opposite {K : SSet.{u + 1}} {F G : K ⟶ PairInfty.{u}} (h : IsOppositeDiagram F G)
    (k : K _⦋0⦌) : PairInfty.obj (G.app _ k) = pairOp (PairInfty.obj (F.app _ k)) :=
  obj_of_isOppositeDiagram h k

end ComplementaryLemmas.PairFibration

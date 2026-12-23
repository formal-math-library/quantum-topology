import Canon.Lemmas.ComplementaryLemmas.EtalePush.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Traces of finite flat morphisms

## Main definitions

* `ComplementaryLemmas.IsTrace`: a map `q_* G → F` of étale sheaves is the trace of the finite flat
  morphism `q`, with respect to a pull-back `F → q_* G`.

## Main results

* `ComplementaryLemmas.IsTrace.comp_eq`: the trace of a pull-back is its multiple by the degree.
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- An open subscheme `W` of an étale `Y`-scheme `U`, as an étale `Y`-scheme. -/
abbrev etaleOpen (U : Y.Etale) (W : U.left.Opens) : Y.Etale :=
  have : AlgebraicGeometry.Etale U.hom := U.prop
  Etale.mk (W.ι ≫ U.hom)

/-- The inclusion `W → U`. -/
abbrev etaleOpen.ι (U : Y.Etale) (W : U.left.Opens) : etaleOpen U W ⟶ U :=
  MorphismProperty.Over.homMk W.ι rfl

/-- Let `q : Y → X` be finite and flat and `u : F → q_* G` a map of étale sheaves (a pull-back of
sections). The *trace* `t : q_* G → F` of `q` is the map with the following property. Let `V` be
étale over `X`, let `W ⊆ V ×_X Y` be open and closed, of constant rank `d` over `V`, and let `s` be
a section of `F` over `V`. Then `t` takes the section that is `u s` on `W` and `0` off `W` to
`d s`. -/
def IsTrace (q : Y ⟶ X) {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (u : F ⟶ (etalePush q).obj G)
    (t : (etalePush q).obj G ⟶ F) : Prop :=
  ∀ (V : X.Etale) (W W' : (q.etaleBaseChange.obj V).left.Opens), IsCompl W W' → ∀ d : ℕ,
    (∀ v, (W.ι ≫ pullback.fst V.hom q).finrank v = d) →
    ∀ (s : F.obj.obj (op V)) (r : G.obj.obj (op (q.etaleBaseChange.obj V))),
      G.obj.map (etaleOpen.ι _ W).op r = G.obj.map (etaleOpen.ι _ W).op (u.hom.app (op V) s) →
      G.obj.map (etaleOpen.ι _ W').op r = 0 → t.hom.app (op V) r = d • s

/-- An étale sheaf has only the zero section on the empty scheme. -/
lemma subsingleton_of_isEmpty (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (U : Y.Etale)
    [IsEmpty U.left] : Subsingleton (G.obj.obj (op U)) := by
  have h : (⊥ : Sieve U) ∈ Y.smallEtaleTopology U :=
    (mem_smallEtaleTopology_iff _).2 fun x ↦ isEmptyElim x
  exact AddCommGrpCat.subsingleton_of_isZero (Sheaf.isTerminalOfBotCover G U h).isZero

/-- The rank of a finite flat morphism on its whole source. -/
lemma finrank_top_comp (f : Y ⟶ X) [IsFinite f] [Flat f] (x : X) :
    ((⊤ : Y.Opens).ι ≫ f).finrank x = f.finrank x :=
  have : IsIso (⊤ : Y.Opens).ι := inferInstanceAs (IsIso Y.topIso.hom)
  congrFun (Scheme.Hom.finrank_comp_left_of_isIso _ _) x

variable {q : Y ⟶ X} {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} {u : F ⟶ (etalePush q).obj G}
    {t : (etalePush q).obj G ⟶ F}

/-- The trace of a pull-back is the multiple by the degree. -/
theorem IsTrace.comp_eq (h : IsTrace q u t) [IsFinite q] [Flat q] {d : ℕ}
    (hd : ∀ x, q.finrank x = d) : u ≫ t = d • 𝟙 F := by
  ext V s
  have : IsFinite (pullback.fst V.unop.hom q) := MorphismProperty.pullback_fst _ _ ‹_›
  have : Flat (pullback.fst V.unop.hom q) := MorphismProperty.pullback_fst _ _ ‹_›
  have : IsEmpty (etaleOpen (q.etaleBaseChange.obj V.unop) ⊥).left := ⟨fun x ↦ x.2⟩
  refine (h V.unop ⊤ ⊥ isCompl_top_bot d (fun v ↦ ?_) s (u.hom.app V s) rfl
    ((subsingleton_of_isEmpty G _).elim _ _)).trans ?_
  · exact (finrank_top_comp (pullback.fst V.unop.hom q) v).trans
      ((Scheme.Hom.finrank_pullback_fst _ _ _).trans (hd _))
  · have e : (sheafToPresheaf _ AddCommGrpCat.{u}).map (d • 𝟙 F) = d • 𝟙 F.obj := by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
      rfl
    change _ = ((sheafToPresheaf _ AddCommGrpCat.{u}).map (d • 𝟙 F)).app V s
    rw [e, NatTrans.app_nsmul]
    rfl

end ComplementaryLemmas

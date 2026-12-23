/-
Maps from the families of disc-like open subsets of an interval to truth values.
-/
import Canon.FactorizationHomology.IntervalOperad
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.FactorizationHomology.IntervalCoCartesian
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.TruthValuesFibration
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Truth-valued invariants of disc-like open subsets of an interval

A property `φ` of sets of real numbers that is inherited by larger sets gives a map from the
simplicial set of finite families of disc-like open subsets of an interval `J` to the
symmetric monoidal ∞-category of truth values, whose tensor product is the disjunction: a
family `(U_i)` is sent to the family `(φ U_i)`.

## Main definitions and results

* `FactorizationHomology.IntervalOp.ofPred φ hφ`: the map of the property `φ`.
* `FactorizationHomology.IntervalOp.isSymMonFunctor_ofPred`: it is a symmetric monoidal functor
  when a finite union has the property only if one of its members has it.
* `FactorizationHomology.IntervalOp.isInvertibleEdge_map_inclEdge_ofPred_iff`: it sends the
  edge of an inclusion `U ⊆ U'` to an invertible edge exactly when `φ U'` implies `φ U`.
* `FactorizationHomology.IntervalOp.exists_isColimitCocone_ofPred`,
  `FactorizationHomology.IntervalOp.val_iff_of_isColimitCocone_ofPred`: the colimit of its
  values on the disc-like open subsets is the truth value of "some disc-like open subset has
  the property".
* `FactorizationHomology.IntervalOp.isColimitCocone_whiskerRight_ofPred_iff`: the same for the
  restriction of a cocone to a full subcategory of the disc-like open subsets.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
  InfinityCat

namespace InfinityCat

universe v u

variable {A B : Type u} [Category.{v} A] [Category.{v} B]

/-- The nerve of a functor sends the edge of a morphism `g` to an invertible edge exactly when
the functor sends `g` to an isomorphism. -/
theorem isInvertibleEdge_edgeMk_map_nerveMap_iff (F : A ⥤ B) {x y : A} (g : x ⟶ y) :
    IsInvertibleEdge ((nerve.edgeMk g).map (nerveMap F)) ↔ IsIso (F.map g) := by
  have h : ((nerve.edgeMk g).map (nerveMap F)).edge = (nerve.edgeMk (F.map g)).edge :=
    nerveMap_app_mk₁ F g
  exact ⟨fun hg => isIso_of_isInvertibleEdge_edgeMk _ (isInvertibleEdge_of_edge_eq h hg),
    fun hg => isInvertibleEdge_of_edge_eq h.symm (isInvertibleEdge_edgeMk_of_isIso _)⟩

/-- A morphism of one-member families of truth values over the identity of `⟨1⟩` is an
isomorphism exactly when the truth value of its target implies that of its source. -/
theorem PropFam.isIso_iff_of_index_eq_some {p p' : Fin 1 → Prop}
    (f : PropFam.of.{u} p ⟶ PropFam.of p') (hf : f.1 = some) :
    IsIso f ↔ (p' 0 → p 0) := by
  constructor
  · intro h hp'
    have h1 : (inv f).1 0 = some 0 := by
      have := congrArg (fun k : PropFam.of.{u} p' ⟶ PropFam.of p' => k.1 0) (IsIso.inv_hom_id f)
      change ((inv f).1 0).bind f.1 = some 0 at this
      rw [hf] at this
      rcases hx : (inv f).1 0 with _ | a
      · rw [hx] at this
        exact absurd this (by simp)
      · exact congrArg some (Subsingleton.elim a 0)
    exact (inv f).2 0 0 h1 hp'
  · intro h
    refine ⟨⟨some, fun a b hab ha => ?_⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact h ha
    · funext a
      change (f.1 a).bind some = some a
      rw [hf]
      rfl
    · funext a
      change (some a).bind f.1 = some a
      rw [hf]
      rfl

/-- In the underlying ∞-category of truth values a diagram `D` has a cocone with vertex `x`
as soon as the value of every vertex of the diagram implies the value of `x`; it need not be a
colimit cocone. -/
theorem PropFam.exists_cocone_of_forall {K : SSet.{u}}
    (D : K ⟶ (underlying PropFam.proj.{u} : SSet.{u}))
    (x : (underlying PropFam.proj.{u} : SSet.{u}) _⦋0⦌)
    (hx : ∀ k : K _⦋0⦌, PropFam.val (D.app _ k) → PropFam.val x) :
    ∃ h : K ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u} : SSet.{u}), ι₀ ≫ h = D ∧ ι₁ ≫ h = const x := by
  let h : K ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u} : SSet.{u}) :=
    PropFam.lift (fun v => (stdSimplex.obj₀Equiv v.2 = 0 ∧ PropFam.val (D.app _ v.1)) ∨
      (stdSimplex.obj₀Equiv v.2 = 1 ∧ PropFam.val x)) (by
      intro E
      have hle := stdSimplex_δ_one_le_δ_zero E.2
      have key : ∀ a b : Fin 2, a ≤ b →
          (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by decide
      rintro (⟨ha, hv⟩ | ⟨ha, hv⟩)
      · rcases key _ _ hle with ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨ha', -⟩
        · refine Or.inl ⟨hb, ?_⟩
          have := PropFam.val_mono (D.app _ E.1)
          rw [← δ_naturality_apply, ← δ_naturality_apply] at this
          exact this hv
        · exact Or.inr ⟨hb, hx _ hv⟩
        · exact absurd (ha.symm.trans ha') (by decide)
      · rcases key _ _ hle with ⟨ha', -⟩ | ⟨ha', -⟩ | ⟨-, hb⟩
        · exact absurd (ha.symm.trans ha') (by decide)
        · exact absurd (ha.symm.trans ha') (by decide)
        · exact Or.inr ⟨hb, hv⟩)
  refine ⟨h, PropFam.hom_ext fun v => (PropFam.val_lift_app _ _ _).trans ?_,
    PropFam.hom_ext fun v => (PropFam.val_lift_app _ _ _).trans ?_⟩
  · constructor
    · rintro (⟨-, hv⟩ | ⟨h', -⟩)
      · exact hv
      · have h'' : (0 : Fin 2) = 1 :=
          (rfl : stdSimplex.obj₀Equiv (ι₀.app (op ⦋0⦌) v).2 = 0).symm.trans h'
        exact absurd h'' (by decide)
    · exact fun hv => Or.inl ⟨rfl, hv⟩
  · rw [const_app_vertex]
    constructor
    · rintro (⟨h', -⟩ | ⟨-, hv⟩)
      · have h'' : (1 : Fin 2) = 0 :=
          (rfl : stdSimplex.obj₀Equiv (ι₁.app (op ⦋0⦌) v).2 = 1).symm.trans h'
        exact absurd h'' (by decide)
      · exact hv
    · exact fun hv => Or.inr ⟨rfl, hv⟩

end InfinityCat

namespace FactorizationHomology

namespace IntervalOp

variable {J : Set ℝ} (φ : Set ℝ → Prop) (hφ : ∀ ⦃U V : Set ℝ⦄, U ⊆ V → φ U → φ V)

/-- The functor from the finite families of disc-like open subsets of `J` to the finite
families of truth values given by a property `φ` of sets of real numbers that is inherited by
larger sets: the family `(U_i)` is sent to the family `(φ U_i)`, with the same maps of index
sets. -/
def Fam.predFunctor : Fam.{0} J ⥤ PropFam.{1} where
  obj X := PropFam.of fun i => φ (X.mem i)
  map f := ⟨f.down.1, fun i j hij hi => hφ (f.down.2.2 i j hij) hi⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map from the simplicial set of families of disc-like open subsets of `J` to the
symmetric monoidal ∞-category of truth values given by a property `φ` inherited by larger
sets. -/
def ofPred : (IntervalOp.{0} J).1 ⟶ nerve PropFam.{1} :=
  nerveMap (Fam.predFunctor φ hφ)

/-- The map of a property lies over the nerve of pointed finite sets. -/
theorem ofPred_comp_proj : ofPred (J := J) φ hφ ≫ PropFam.proj.{1} = IntervalOp.proj J :=
  rfl

/-- The map of a property that a finite union has only if one of its members has it is a
symmetric monoidal functor to truth values: disjoint unions go to disjunctions and the empty
set goes to the false proposition. -/
theorem isSymMonFunctor_ofPred
    (hadd : ∀ {k : ℕ} (I : Fin k → Set ℝ), φ (⋃ i, I i) → ∃ i, φ (I i)) :
    IsSymMonFunctor (IntervalOp.proj J) PropFam.proj.{1} (ofPred φ hφ) := by
  refine ⟨ofPred_comp_proj φ hφ, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hY := (Fam.isCoCartesianEdge_mk₁_iff f).1 he
  refine (congrArg (IsCoCartesianEdge PropFam.proj.{1})
    (nerveMap_app_mk₁ (Fam.predFunctor φ hφ) f)).mpr ?_
  have key : ∀ (α : Fin X.card → Option (Fin Y.card)) (j : Fin Y.card),
      Y.mem j = Fam.pushMem X α j → φ (Y.mem j) → ∃ i, α i = some j ∧ φ (X.mem i) := by
    intro α j hYj hj
    have h : Y.mem j = ⋃ i, if α i = some j then X.mem i else ∅ :=
      hYj.trans (Fam.pushMem_eq_iUnion_ite X α j)
    obtain ⟨i, hi⟩ := hadd _ (h ▸ hj)
    by_cases hij : α i = some j
    · have e : (if α i = some j then X.mem i else ∅) = X.mem i := if_pos hij
      exact ⟨i, hij, e ▸ hi⟩
    · have e : (if α i = some j then X.mem i else ∅) = ∅ := if_neg hij
      have hemp : φ ∅ := e ▸ hi
      have hun : (⋃ i : Fin 0, (i.elim0 : Set ℝ)) = ∅ := iUnion_of_empty _
      obtain ⟨i₀, -⟩ := hadd (k := 0) (fun i => i.elim0) (hun.symm ▸ hemp)
      exact i₀.elim0
  exact PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => key f.down.1 j (hY j) hj

variable {φ} in
/-- The map of a property sends the edge of an inclusion `U ⊆ U'` of disc-like open subsets to
an invertible edge of truth values exactly when `φ U'` implies `φ U`. -/
theorem isInvertibleEdge_map_inclEdge_ofPred_iff {U U' : Set ℝ} (hU : IsDiscLike J U)
    (hU' : IsDiscLike J U') (h : U ⊆ U') :
    IsInvertibleEdge ((inclEdge.{0} hU hU' h).map (ofPred φ hφ)) ↔ (φ U' → φ U) :=
  (isInvertibleEdge_edgeMk_map_nerveMap_iff (Fam.predFunctor φ hφ) _).trans
    (PropFam.isIso_iff_of_index_eq_some (p := fun _ => φ U) (p' := fun _ => φ U') _ rfl)

/-- The diagram of the values of the map of a property on the disc-like open subsets of `J`
lies over the pointed set `⟨1⟩`. -/
theorem nerveMap_single_comp_ofPred_comp_proj :
    (nerveMap (Disc.single.{0} J) ≫ ofPred φ hφ) ≫ PropFam.proj.{1} = SSet.const (NFin.pt 1) :=
  nerveMap_const (J := Disc.{0} J) (FinPtd.of.{1} 1)

/-- The diagram of the values of the map of a property on the disc-like open subsets of `J`,
as a diagram in the underlying ∞-category of truth values. -/
noncomputable def discDiagram :
    nerve (Disc.{0} J) ⟶ (underlying PropFam.proj.{1} : SSet.{1}) :=
  Subcomplex.lift (nerveMap (Disc.single.{0} J) ≫ ofPred φ hφ)
    (range_le_fibre PropFam.proj (NFin.pt 1) _ (nerveMap_single_comp_ofPred_comp_proj φ hφ))

/-- The diagram `discDiagram φ hφ`, followed by the inclusion of the underlying ∞-category of truth
values, is the map of the property `φ` on the one-member families of disc-like open subsets of `J`.
-/
theorem discDiagram_ι :
    discDiagram (J := J) φ hφ ≫ (underlying PropFam.proj.{1}).ι =
      nerveMap (Disc.single.{0} J) ≫ ofPred φ hφ :=
  Subcomplex.lift_ι _ _

/-- The truth value of the diagram at a disc-like open subset `U` is `φ U`. -/
theorem val_discDiagram_app (k : (nerve (Disc.{0} J)) _⦋0⦌) :
    PropFam.val ((discDiagram φ hφ).app _ k) ↔ φ (nerveEquiv k).down.1 :=
  ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨(0 : Fin 1), hx⟩⟩

/-- The values of the map of a property on the disc-like open subsets of `J` have a colimit in
truth values: a cocone under them is a colimit cocone as soon as the truth value of its vertex
is that of "some disc-like open subset of `J` has the property". -/
theorem exists_isColimitCocone_ofPred
    (x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌)
    (hx : PropFam.val x ↔ ∃ U, IsDiscLike J U ∧ φ U) :
    ∃ h : nerve (Disc.{0} J) ⊗ Δ[1] ⟶ (underlying PropFam.proj.{1} : SSet.{1}),
      ι₀ ≫ h ≫ (underlying PropFam.proj.{1}).ι = nerveMap (Disc.single.{0} J) ≫ ofPred φ hφ ∧
        IsColimitCocone h x := by
  obtain ⟨h, h0, hcol⟩ := (PropFam.exists_isColimitCocone_iff (discDiagram φ hφ) x).2
    (hx.trans ⟨fun ⟨U, hU, hφU⟩ => ⟨nerveEquiv.symm ⟨⟨U, hU⟩⟩,
      (val_discDiagram_app φ hφ _).2 hφU⟩, fun ⟨k, hk⟩ => ⟨(nerveEquiv k).down.1,
      (nerveEquiv k).down.2, (val_discDiagram_app φ hφ k).1 hk⟩⟩)
  exact ⟨h, by rw [← Category.assoc, h0, discDiagram_ι], hcol⟩

/-- Under the values of the map of a property on the disc-like open subsets of `J` there is a
cocone in truth values with vertex `x` as soon as every value implies the value of `x`; it need
not be a colimit cocone. -/
theorem exists_cocone_ofPred (x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌)
    (hx : ∀ U, IsDiscLike J U → φ U → PropFam.val x) :
    ∃ h : nerve (Disc.{0} J) ⊗ Δ[1] ⟶ (underlying PropFam.proj.{1} : SSet.{1}),
      ι₀ ≫ h ≫ (underlying PropFam.proj.{1}).ι = nerveMap (Disc.single.{0} J) ≫ ofPred φ hφ ∧
        ι₁ ≫ h = const x := by
  obtain ⟨h, h0, h1⟩ := PropFam.exists_cocone_of_forall (discDiagram φ hφ) x fun k hk =>
    hx _ (nerveEquiv k).down.2 ((val_discDiagram_app φ hφ k).1 hk)
  exact ⟨h, by rw [← Category.assoc, h0, discDiagram_ι], h1⟩

/-- If a cocone under the values of the map of a property on the disc-like open subsets of `J`
is a colimit cocone in truth values, then the truth value of its vertex is that of "some
disc-like open subset of `J` has the property". -/
theorem val_iff_of_isColimitCocone_ofPred
    {h : nerve (Disc.{0} J) ⊗ Δ[1] ⟶ (underlying PropFam.proj.{1} : SSet.{1})}
    {x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌}
    (h0 : ι₀ ≫ h ≫ (underlying PropFam.proj.{1}).ι =
      nerveMap (Disc.single.{0} J) ≫ ofPred φ hφ)
    (hcol : IsColimitCocone h x) : PropFam.val x ↔ ∃ U, IsDiscLike J U ∧ φ U := by
  have h0' : ι₀ ≫ h = discDiagram φ hφ := by
    rw [← cancel_mono (underlying PropFam.proj.{1}).ι, Category.assoc, h0, discDiagram_ι]
  refine ((PropFam.exists_isColimitCocone_iff (discDiagram φ hφ) x).1 ⟨h, h0', hcol⟩).trans
    ⟨fun ⟨k, hk⟩ => ⟨(nerveEquiv k).down.1, (nerveEquiv k).down.2,
      (val_discDiagram_app φ hφ k).1 hk⟩, fun ⟨U, hU, hφU⟩ => ⟨nerveEquiv.symm ⟨⟨U, hU⟩⟩,
      (val_discDiagram_app φ hφ _).2 hφU⟩⟩

/-- A cocone under the values of the map of a property on the disc-like open subsets of `J`,
restricted to those that have a property `P`, is a colimit cocone in truth values exactly when
the truth value of its vertex holds only if some disc-like open subset with `P` has the
property `φ`. -/
theorem isColimitCocone_whiskerRight_ofPred_iff (P : ObjectProperty (Disc.{0} J))
    {h : nerve (Disc.{0} J) ⊗ Δ[1] ⟶ (underlying PropFam.proj.{1} : SSet.{1})}
    {x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌}
    (h0 : ι₀ ≫ h ≫ (underlying PropFam.proj.{1}).ι =
      nerveMap (Disc.single.{0} J) ≫ ofPred φ hφ)
    (h1 : ι₁ ≫ h = const x) :
    IsColimitCocone (nerveMap P.ι ▷ Δ[1] ≫ h) x ↔
      (PropFam.val x → ∃ U : Disc.{0} J, P U ∧ φ U.down.1) := by
  have h0' : ι₀ ≫ h = discDiagram φ hφ := by
    rw [← cancel_mono (underlying PropFam.proj.{1}).ι, Category.assoc, h0, discDiagram_ι]
  rw [PropFam.isColimitCocone_iff, ι₁_comp_assoc, h1, ι₀_comp_assoc, h0']
  refine ⟨fun ⟨_, hx⟩ hv => ?_, fun hx => ⟨rfl, fun hv => ?_⟩⟩
  · obtain ⟨k, hk⟩ := hx hv
    exact ⟨(nerveEquiv k).obj, (nerveEquiv k).property, (val_discDiagram_app φ hφ _).1 hk⟩
  · obtain ⟨U, hU, hφU⟩ := hx hv
    exact ⟨nerveEquiv.symm ⟨U, hU⟩, (val_discDiagram_app φ hφ _).2 hφU⟩

end IntervalOp

end FactorizationHomology

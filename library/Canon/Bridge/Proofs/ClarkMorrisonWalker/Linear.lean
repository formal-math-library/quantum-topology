/-
The linear category of disoriented cobordisms, in the two parts of the library.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelationGluing

/-!
# The linear category in both forms

Reading surfaces in the other form is a fully faithful linear functor from `DisCob R ω` to
combinations of dotted cobordisms of the other form modulo its dotted relations.

## Main results

* `ClarkMorrisonWalker.toOtherDisCob`, full and faithful;
* `ClarkMorrisonWalker.toOtherDisCob_map_ofSurface`;
* `ClarkMorrisonWalker.exists_relabelling`: every smoothing of the other form is one of this form
  relabelled.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

attribute [local instance] DisorientedSmoothing.circleFintype DisorientedSmoothing.sourceFintype
  DisorientedSmoothing.sinkFintype

open CategoryTheory Sum
open Canon.ClarkMorrisonWalker (Relabelling DisorientedLocalCob relationSubmodule relationHom
  dottedDisorientedRelations DottedDisorientedCobordism)

/-- The sources, sinks and intervals of a smoothing of the other form. -/
def ofOtherSmoothing (W : Canon.ClarkMorrisonWalker.DisorientedSmoothing) :
    DisorientedSmoothing where
  Circle := W.Circle
  Source := {m : W.Mark // W.isSink m = false}
  Sink := {m : W.Mark // W.isSink m = true}
  interval :=
    { toFun := fun x => (⟨(W.interval (x.1.1, x.2)).1,
        by rw [W.isSink_interval, x.1.2]; rfl⟩, (W.interval (x.1.1, x.2)).2)
      invFun := fun x => (⟨(W.interval (x.1.1, x.2)).1,
        by rw [W.isSink_interval, x.1.2]; rfl⟩, (W.interval (x.1.1, x.2)).2)
      left_inv := fun ⟨⟨m, hm⟩, b⟩ => by simp [W.interval_interval (m, b)]
      right_inv := fun ⟨⟨m, hm⟩, b⟩ => by simp [W.interval_interval (m, b)] }

/-- Every smoothing of the other form is one of this form relabelled. -/
theorem exists_relabelling (W : Canon.ClarkMorrisonWalker.DisorientedSmoothing) :
    ∃ S : DisorientedSmoothing, Nonempty (Relabelling S.toOther W) := by
  refine ⟨ofOtherSmoothing W, ⟨⟨Equiv.refl _, Equiv.ofBijective (Sum.elim Subtype.val Subtype.val)
    ⟨?_, ?_⟩, ?_, ?_⟩⟩⟩
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩) (⟨n, hn⟩ | ⟨n, hn⟩) h <;> cases (h : m = n) <;>
      first | rfl | simp [hm] at hn
  · intro m
    rcases h : W.isSink m
    · exact ⟨inl ⟨m, h⟩, rfl⟩
    · exact ⟨inr ⟨m, h⟩, rfl⟩
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩) <;> exact hm
  · rintro ⟨⟨m, hm⟩ | ⟨m, hm⟩, b⟩ <;> rfl

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Composites of five, bracketed in two ways. -/
theorem comp_regroup {C : Type*} [Category C] {A B D E F G : C} (a : A ⟶ B) (l : B ⟶ D)
    (m : D ⟶ E) (u : E ⟶ F) (b : F ⟶ G) :
    a ≫ (l ≫ m ≫ u) ≫ b = (a ≫ l) ≫ m ≫ u ≫ b := by
  simp only [Category.assoc]

/-- A combination vanishes in this form when and only when it does in the other. -/
theorem freeFunctor_map_mem_iff {X Y : Free R DisorientedSmoothing} (z : X ⟶ Y) :
    (freeFunctor R).map z ∈ relationSubmodule (dottedDisorientedRelations R ω)
        ((freeFunctor R).obj X) ((freeFunctor R).obj Y) ↔
      z ∈ relationSpan (localRelations R ω) X Y := by
  constructor
  · intro hz
    suffices H : ∀ w ∈ relationSubmodule (dottedDisorientedRelations R ω)
        ((freeFunctor R).obj X) ((freeFunctor R).obj Y),
        ∃ v ∈ relationSpan (localRelations R ω) X Y, (freeFunctor R).map v = w by
      obtain ⟨v, hv, e⟩ := H _ hz
      rwa [← (freeFunctor R).map_injective e]
    intro w hw
    induction hw using Submodule.span_induction with
    | zero => exact ⟨0, zero_mem _, (freeFunctor R).map_zero _ _⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨u, hu, rfl⟩, v, hv, rfl⟩ := And.intro ha hb
      exact ⟨u + v, add_mem hu hv, (freeFunctor R).map_add⟩
    | smul c a _ ha =>
      obtain ⟨u, hu, rfl⟩ := ha
      exact ⟨c • u, Submodule.smul_mem _ c hu, Functor.map_smul _ _ _⟩
    | mem a ha =>
      obtain ⟨r', hr', T', f', g', rfl⟩ := ha
      obtain ⟨r, hr, κ, hκ⟩ := (exists_gluesAlike ω).2 r' hr'
      obtain ⟨T, ⟨τ⟩⟩ := exists_relabelling T'
      obtain ⟨f, hf⟩ := (freeFunctor R).map_surjective
        (X := X) (Y := Free.of R (T.disjointUnion r.1))
        (f' ≫ lowerHom R ((unionRelabelling T r.1).trans (τ.disjointUnion κ)))
      obtain ⟨g, hg⟩ := (freeFunctor R).map_surjective (X := Free.of R T) (Y := Y)
        (upperHom R τ ≫ g')
      refine ⟨f ≫ glueRelation T r ≫ g, Submodule.subset_span ⟨r, hr, T, f, g, rfl⟩, ?_⟩
      refine ((freeFunctor R).map_comp _ _).trans ((congrArg ((freeFunctor R).map f ≫ ·)
        ((freeFunctor R).map_comp _ _)).trans ?_)
      refine (congrArg₂ (fun a b => a ≫ (freeFunctor R).map (glueRelation T r) ≫ b) hf hg).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => f' ≫ z ≫ g') (hκ T T' τ).1).symm
      exact (comp_regroup _ _ _ _ _).symm
  · intro hz
    induction hz using Submodule.span_induction with
    | zero => rw [Functor.map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [Functor.map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [Functor.map_smul]; exact Submodule.smul_mem _ c ha
    | mem a ha =>
      obtain ⟨r, hr, T, f, g, rfl⟩ := ha
      obtain ⟨r', hr', κ, hκ⟩ := (exists_gluesAlike ω).1 r hr
      refine Submodule.subset_span ⟨r', hr', T.toOther,
        (freeFunctor R).map f ≫ lowerInv R ((unionRelabelling T r.1).trans
          ((Relabelling.refl T.toOther).disjointUnion κ)),
        upperInv R (Relabelling.refl T.toOther) ≫ (freeFunctor R).map g, ?_⟩
      refine ((freeFunctor R).map_comp _ _).trans ((congrArg ((freeFunctor R).map f ≫ ·)
        ((freeFunctor R).map_comp _ _)).trans ?_)
      refine (congrArg (fun z => (freeFunctor R).map f ≫ z ≫ (freeFunctor R).map g)
        (hκ T T.toOther (Relabelling.refl T.toOther)).2).trans ?_
      exact comp_regroup _ _ _ _ _

instance : (DisCob.classFunctor R ω).Full :=
  inferInstanceAs ((CategoryTheory.Quotient.functor (relationRel ω)).Full)

variable (R ω) in
/-- The linear category of this form as that of the other. -/
def toOtherDisCob : DisCob R ω ⥤ DisorientedLocalCob (dottedDisorientedRelations R ω) :=
  CategoryTheory.Quotient.lift _
    (freeFunctor R ⋙ CategoryTheory.Quotient.functor (relationHom (dottedDisorientedRelations R ω)))
    fun X Y f g h => (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).2 (by
      show _ - _ ∈ _
      rw [← Functor.map_sub]
      exact (freeFunctor_map_mem_iff (f - g)).2 h)

instance : (toOtherDisCob R ω).Additive where
  map_add {X Y} {x y} := by
    obtain ⟨a, rfl⟩ := (DisCob.classFunctor R ω).map_surjective
      (X := Free.of R (DisCob.smoothing X)) (Y := Free.of R (DisCob.smoothing Y)) x
    obtain ⟨b, rfl⟩ := (DisCob.classFunctor R ω).map_surjective
      (X := Free.of R (DisCob.smoothing X)) (Y := Free.of R (DisCob.smoothing Y)) y
    have := CategoryTheory.Quotient.functor_additive
      (relationHom (dottedDisorientedRelations R ω))
      (DisorientedLocalCob.relationHom_add (dottedDisorientedRelations R ω))
    exact (congrArg (toOtherDisCob R ω).map
        ((DisCob.classFunctor R ω).map_add (f := a) (g := b)).symm).trans
      ((congrArg (fun z => (CategoryTheory.Quotient.functor
        (relationHom (dottedDisorientedRelations R ω))).map z)
          ((freeFunctor R).map_add (f := a) (g := b))).trans
          (CategoryTheory.Quotient.functor
            (relationHom (dottedDisorientedRelations R ω))).map_add)

instance : (toOtherDisCob R ω).Linear R where
  map_smul {X Y} x c := by
    obtain ⟨a, rfl⟩ := (DisCob.classFunctor R ω).map_surjective
      (X := Free.of R (DisCob.smoothing X)) (Y := Free.of R (DisCob.smoothing Y)) x
    refine (congrArg (fun z => (CategoryTheory.Quotient.functor
      (relationHom (dottedDisorientedRelations R ω))).map z) (Functor.map_smul _ _ _)).trans ?_
    rfl

instance : (toOtherDisCob R ω).Full where
  map_surjective {X Y} y := by
    obtain ⟨b, rfl⟩ := (CategoryTheory.Quotient.functor
      (relationHom (dottedDisorientedRelations R ω))).map_surjective y
    obtain ⟨a, rfl⟩ := (freeFunctor R).map_surjective (X := X.as) (Y := Y.as) b
    exact ⟨(DisCob.classFunctor R ω).map a, rfl⟩

instance : (toOtherDisCob R ω).Faithful where
  map_injective {X Y x y} h := by
    obtain ⟨a, rfl⟩ := (DisCob.classFunctor R ω).map_surjective
      (X := Free.of R (DisCob.smoothing X)) (Y := Free.of R (DisCob.smoothing Y)) x
    obtain ⟨b, rfl⟩ := (DisCob.classFunctor R ω).map_surjective
      (X := Free.of R (DisCob.smoothing X)) (Y := Free.of R (DisCob.smoothing Y)) y
    refine (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).2 ((freeFunctor_map_mem_iff _).1 ?_)
    rw [Functor.map_sub]
    exact (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h

/-- The class of a surface goes to the class of its reading. -/
theorem toOtherDisCob_map_ofSurface {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) :
    (toOtherDisCob R ω).map (DisCob.ofSurface Y) = DisorientedLocalCob.ofSurface Y.toOther := by
  refine congrArg (fun z => (CategoryTheory.Quotient.functor
    (relationHom (dottedDisorientedRelations R ω))).map z) ((freeFunctor_map _).trans ?_)
  exact Finsupp.mapDomain_single.trans (congrArg (fun f => Finsupp.single f 1) (toOtherCob_mk Y))

end ClarkMorrisonWalker

end

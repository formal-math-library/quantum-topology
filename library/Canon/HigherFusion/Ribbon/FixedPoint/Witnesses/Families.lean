import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Subdiagram
import Canon.Lemmas.CobordismLurie.Equivariant.Kan

/-!
# Families of simplices of a diagram

The families of simplices of a diagram of simplicial sets that are indexed by a diagram of sets form
a simplicial set.  If the diagram is injectively fibrant, it is a Kan complex, and restriction to
fewer indices is a Kan fibration.

## Main definition

* `Supplements.familySpace W`: the simplicial sets of families of simplices of `W`.

## Main results

* `Supplements.fibration_familySpace`
* `Supplements.rlp_monomorphisms_familySpace`: when restriction lifts against monomorphisms.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HomotopicalAlgebra
open Published3 (IsInjectivelyFibrant)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace Supplements

variable {C : Type} [SmallCategory C] {W : C ⥤ SSet.{0}} {T : C ⥤ Type} {L : SSet.{0}}

/-- The simplicial sets of the families of simplices of a diagram that are indexed by diagrams of
sets. -/
abbrev familySpace (W : C ⥤ SSet.{0}) : (C ⥤ Type)ᵒᵖ ⥤ SSet.{0} :=
  coyoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.flip (W : C ⥤ SimplexCategoryᵒᵖ ⥤ Type))

open Classical in
/-- Restriction of families to fewer indices lifts against the inclusions of subcomplexes that are
weak equivalences. -/
theorem hasLiftingProperty_familySpace (hW : IsInjectivelyFibrant W) (G : Subfunctor T)
    {E : L.Subcomplex} (hE : IsWeakEquivalence E.ι) :
    HasLiftingProperty E.ι ((familySpace W).map G.ι.op) := by
  refine ⟨fun {u v} sq => ?_⟩
  let a {m : SimplexCategoryᵒᵖ} (l : L.obj m) (hl : l ∈ E.obj m) (w : C) (t : T.obj w) :
      (W.obj w).obj m := (show T ⟶ W.flip.obj m from u.app m ⟨l, hl⟩).app w t
  let b {m : SimplexCategoryᵒᵖ} (l : L.obj m) (w : C) (t : T.obj w) (ht : t ∈ G.obj w) :
      (W.obj w).obj m := (show G.toFunctor ⟶ W.flip.obj m from v.app m l).app w ⟨t, ht⟩
  have key {m : SimplexCategoryᵒᵖ} {l : L.obj m} (hl : l ∈ E.obj m) {w : C} {t : T.obj w}
      (ht : t ∈ G.obj w) : a l hl w t = b l w t ht :=
    congrArg (fun f : E.toSSet ⟶ (familySpace W).obj (op G.toFunctor) =>
      (show G.toFunctor ⟶ W.flip.obj m from f.app m ⟨l, hl⟩).app w ⟨t, ht⟩) sq.w
  let V : C ⥤ SSet.{0} := (T ⋙ Functor.const SimplexCategoryᵒᵖ) ⋙ tensorLeft L
  let G' (w : C) : SSet.Subcomplex ((Functor.const SimplexCategoryᵒᵖ).obj (T.obj w)) :=
    { obj := fun _ => {t | t ∈ G.obj w}
      map := fun _ _ h => h }
  have hS {w w' : C} (g : w ⟶ w') :
      E.unionProd (G' w) ≤ (E.unionProd (G' w')).preimage (V.map g) := fun m c hc =>
    hc.imp (fun h => ⟨trivial, G.map g h.2⟩) id
  let φ (w : C) (m : SimplexCategoryᵒᵖ) (l : L.obj m) (t : T.obj w)
      (hc : l ∈ E.obj m ∨ t ∈ G.obj w) : (W.obj w).obj m :=
    if h : l ∈ E.obj m then a l h w t else b l w t (hc.resolve_left h)
  have hφ {w : C} {m : SimplexCategoryᵒᵖ} (l : L.obj m) (t : T.obj w) (h : t ∈ G.obj w) :
      φ w m l t (Or.inr h) = b l w t h := by
    by_cases h' : l ∈ E.obj m
    · exact (dif_pos h').trans (key h' h)
    · exact dif_neg h'
  have hc {w : C} {m : SimplexCategoryᵒᵖ} (c : (E.unionProd (G' w)).obj m) :
      c.1.1 ∈ E.obj m ∨ c.1.2 ∈ G.obj w :=
    ((SSet.Subcomplex.mem_unionProd_iff _ _ _).1 c.2).symm
  let f : subdiagram V (fun w => E.unionProd (G' w)) hS ⟶ W :=
    { app w :=
        { app m := ↾fun c => φ w m c.1.1 c.1.2 (hc c)
          naturality m m' θ := by
            refine ConcreteCategory.hom_ext _ _ fun c => ?_
            obtain h | h := hc c
            · refine (dif_pos (E.map θ h)).trans (Eq.trans ?_
                (congrArg ((W.obj w).map θ) (dif_pos h).symm))
              exact congrArg (fun z : T ⟶ W.flip.obj m' => z.app w c.1.2)
                (NatTrans.naturality_apply u θ ⟨c.1.1, h⟩)
            · refine (hφ _ _ h).trans (Eq.trans ?_
                (congrArg ((W.obj w).map θ) (hφ _ _ h).symm))
              exact congrArg (fun z : G.toFunctor ⟶ W.flip.obj m' => z.app w ⟨c.1.2, h⟩)
                (NatTrans.naturality_apply v θ c.1.1) }
      naturality w w' g := by
        refine NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun c => ?_
        obtain h | h := hc c
        · refine (dif_pos h).trans (Eq.trans ?_ (congrArg ((W.map g).app m) (dif_pos h).symm))
          exact NatTrans.naturality_apply (show T ⟶ W.flip.obj m from u.app m ⟨c.1.1, h⟩) g c.1.2
        · refine (hφ _ _ (G.map g h)).trans (Eq.trans ?_
            (congrArg ((W.map g).app m) (hφ _ _ h).symm))
          exact NatTrans.naturality_apply (show G.toFunctor ⟶ W.flip.obj m from v.app m c.1.1) g
            ⟨c.1.2, h⟩ }
  obtain ⟨k, hk⟩ := hW (subdiagram.ι (V := V) (S := fun w => E.unionProd (G' w)) hS)
    (fun w => hE.unionProd_ι (G' w)) f
  have hk' {w : C} {m : SimplexCategoryᵒᵖ} (l : L.obj m) (t : T.obj w)
      (h : l ∈ E.obj m ∨ t ∈ G.obj w) : (k.app w).app m (l, t) = φ w m l t h :=
    congrArg (fun z => (z.app w).app m
      ⟨(l, t), (SSet.Subcomplex.mem_unionProd_iff E (G' w) (l, t)).2 h.symm⟩) hk
  refine ⟨⟨{ app m := ↾fun l =>
               { app w := ↾fun t => (k.app w).app m (l, t)
                 naturality w w' g := ?_ }
             naturality m m' θ := ?_ }, ?_, ?_⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun t => ?_
    exact congrArg (fun z => z.app m ((l, t) : L.obj m × T.obj w)) (k.naturality g)
  · refine ConcreteCategory.hom_ext _ _ fun l => NatTrans.ext <| funext fun w =>
      ConcreteCategory.hom_ext _ _ fun t => ?_
    exact NatTrans.naturality_apply (k.app w) θ ((l, t) : L.obj m × T.obj w)
  · refine NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun l =>
      NatTrans.ext <| funext fun w => ConcreteCategory.hom_ext _ _ fun t => ?_
    exact (hk' _ _ (Or.inl l.2)).trans (dif_pos l.2)
  · refine NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun l =>
      NatTrans.ext <| funext fun w => ConcreteCategory.hom_ext _ _ fun t => ?_
    exact (hk' _ _ (Or.inr t.2)).trans (hφ _ _ t.2)

/-- Restriction of families to a subdiagram is a Kan fibration. -/
theorem fibration_familySpace (hW : IsInjectivelyFibrant W) (G : Subfunctor T) :
    Fibration ((familySpace W).map G.ι.op) := by
  rw [fibration_iff]
  rintro _ _ _ h
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  exact hasLiftingProperty_familySpace hW G
    (.of_anodyneExtensions (SSet.anodyneExtensions.horn_ι i))

/-- The families of simplices of an injectively fibrant diagram form a Kan complex. -/
theorem kanComplex_familySpace (hW : IsInjectivelyFibrant W) (T : C ⥤ Type) :
    SSet.KanComplex ((familySpace W).obj (op T)) := by
  refine CobordismLurie.Equivariant.kanComplex_of_hornFilling fun n i f => ?_
  have := hasLiftingProperty_familySpace hW (⊥ : Subfunctor T) (E := Λ[n + 1, i])
    (.of_anodyneExtensions (SSet.anodyneExtensions.horn_ι i))
  let v : Δ[n + 1] ⟶ (familySpace W).obj (op (⊥ : Subfunctor T).toFunctor) :=
    { app m := ↾fun _ =>
        { app w := ↾fun t => t.2.elim
          naturality w w' g := ConcreteCategory.hom_ext _ _ fun t => t.2.elim }
      naturality m m' θ := ConcreteCategory.hom_ext _ _ fun l => NatTrans.ext <| funext fun w =>
        ConcreteCategory.hom_ext _ _ fun t => t.2.elim }
  have sq : CommSq f Λ[n + 1, i].ι ((familySpace W).map (⊥ : Subfunctor T).ι.op) v :=
    ⟨NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _ fun l => NatTrans.ext <|
      funext fun w => ConcreteCategory.hom_ext _ _ fun t => t.2.elim⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- Restriction of families to a subdiagram lifts against monomorphisms when it is a weak
equivalence. -/
theorem rlp_monomorphisms_familySpace (hW : IsInjectivelyFibrant W) {G : Subfunctor T}
    (h : IsWeakEquivalence ((familySpace W).map G.ι.op)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp ((familySpace W).map G.ι.op) := fun _ _ i hi => by
  have := (MorphismProperty.monomorphisms.iff i).1 hi
  have := fibration_familySpace hW G
  have := kanComplex_familySpace hW T
  have := kanComplex_familySpace hW G.toFunctor
  exact hasLiftingProperty_of_fibration_of_isWeakEquivalence h i

/-- The families that are indexed by the arrows from an object are the simplices of its value. -/
theorem isWeakEquivalence_familySpace_coyoneda {c c' : C} {f : c ⟶ c'}
    (hf : IsWeakEquivalence (W.map f)) :
    IsWeakEquivalence ((familySpace W).map (coyoneda.map f.op).op) := by
  let ev (c : C) : (familySpace W).obj (op (coyoneda.obj (op c))) ⟶ W.obj c :=
    { app m := ↾coyonedaEquiv (F := W.flip.obj m) }
  have (c : C) : IsIso (ev c) := by
    have (m : SimplexCategoryᵒᵖ) : IsIso ((ev c).app m) :=
      (isIso_iff_bijective _).2 coyonedaEquiv.bijective
    exact NatIso.isIso_of_isIso_app _
  refine .of_comp_right (isWeakEquivalence_of_isIso (ev c')) ?_
  have h : (familySpace W).map (coyoneda.map f.op).op ≫ ev c' = ev c ≫ W.map f :=
    NatTrans.ext <| funext fun m => ConcreteCategory.hom_ext _ _
      fun (z : coyoneda.obj (op c) ⟶ W.flip.obj m) =>
        (congrArg (z.app c') ((Category.comp_id f).trans (Category.id_comp f).symm)).trans
          (NatTrans.naturality_apply z f (𝟙 c))
  exact h ▸ (isWeakEquivalence_of_isIso (ev c)).comp hf

end Supplements

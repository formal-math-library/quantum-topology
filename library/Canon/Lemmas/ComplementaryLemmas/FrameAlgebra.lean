import Canon.InfinityCat.PrLModules
import Canon.Lemmas.FurtherTheory.InfinityCat.MarkedTruthModule
import Canon.Lemmas.InfinityCat.SectionEdges

/-!
# Frames as commutative algebras among presentable infinity-categories

In a frame the minimum of finitely many elements preserves least upper bounds in each variable.  So
a frame whose nerve is presentable is a commutative algebra among presentable infinity-categories.

## Main definitions and results

* `ComplementaryLemmas.FrameAlgebra.algebra`: the algebra of a frame.
* `ComplementaryLemmas.FrameAlgebra.exists_isEquivalence`: its infinity-category is the nerve.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.FrameAlgebra

variable {L : Type u} [Order.Frame L]

/-- Maps to the nerve of a frame are determined by their values at vertices. -/
theorem hom_ext_vertices {A : SSet.{u}} {f g : A ⟶ nerve L}
    (h : ∀ v : A _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  refine NatTrans.ext (funext fun ⟨d⟩ => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine CategoryTheory.Functor.ext
    (F := ((f.app _ s : (nerve L).obj (op d)) : ComposableArrows L d.len))
    (fun i => ?_) fun i j _ => Subsingleton.elim _ _
  have hf := NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ d i).op s
  have hg := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ d i).op s
  exact congrArg (fun t : ComposableArrows L 0 => t.obj 0) (hf.symm.trans ((h _).trans hg))

/-- The minimum of a finite family of elements. -/
def meet {ι : Type} [Fintype ι] : piSSet (fun _ : ι => nerve L) ⟶ nerve L where
  app _ := ↾fun x => Monotone.functor (f := fun t => Finset.univ.inf fun i => (x i).obj t)
    fun _ _ hst => Finset.le_inf fun i _ =>
      (Finset.inf_le (Finset.mem_univ i)).trans (leOfHom ((x i).map (homOfLE hst)))
  naturality _ _ _ := rfl

/-- What lies below the minimum of a family. -/
theorem le_meet_iff {ι : Type} [Fintype ι] (x : (piSSet (fun _ : ι => nerve L)) _⦋0⦌) (c : L) :
    c ≤ nerveEquiv (meet.app _ x) ↔ ∀ i, c ≤ nerveEquiv (x i) :=
  Finset.le_inf_iff.trans ⟨fun h i => h i (Finset.mem_univ i), fun h i _ => h i⟩

/-- The minimum of a family preserves small colimits in each variable. -/
theorem preservesColimitsSeparately_meet {ι : Type} [Fintype ι] [DecidableEq ι] :
    PreservesColimitsSeparately.{w} (meet (L := L) (ι := ι)) := by
  intro i x
  let r : L := Finset.univ.inf fun q : {i' // i' ≠ i} => nerveEquiv (x q.1 q.2)
  have hg : Monotone fun v : L => v ⊓ r := fun a b h => inf_le_inf_right r h
  have e : piSSetInsert (X := fun _ : ι => nerve L) i x ≫ meet = nerveMap hg.functor := by
    refine hom_ext_vertices fun v => nerveEquiv.injective (eq_of_forall_le_iff fun c => ?_)
    refine (le_meet_iff _ c).trans (Iff.trans ?_ (show c ≤ nerveEquiv v ∧
      (∀ q : {i' // i' ≠ i}, c ≤ nerveEquiv (x q.1 q.2)) ↔ c ≤ nerveEquiv v ⊓ r from
        (le_inf_iff.trans (and_congr_right' (Finset.le_inf_iff.trans
          ⟨fun h q => h q (Finset.mem_univ q), fun h q _ => h q⟩))).symm))
    have hself := ConcreteCategory.congr_hom (congr_app
      (piSSetInsert_proj_self (X := fun _ : ι => nerve L) i x) (op ⦋0⦌)) v
    have hne : ∀ i' (h : i' ≠ i),
        ((piSSetInsert (X := fun _ : ι => nerve L) i x).app (op ⦋0⦌) v) i' = x i' h :=
      fun i' h => (ConcreteCategory.congr_hom (congr_app
        (piSSetInsert_proj_of_ne (X := fun _ : ι => nerve L) i x h) (op ⦋0⦌)) v).trans
          (InitialVertex.const_app_zero _ _)
    refine ⟨fun h => ⟨(h i).trans_eq (congrArg nerveEquiv hself), fun q =>
      (h q.1).trans_eq (congrArg nerveEquiv (hne q.1 q.2))⟩, fun h i' => ?_⟩
    by_cases hi : i' = i
    · subst hi
      exact h.1.trans_eq (congrArg nerveEquiv hself).symm
    · exact (h.2 ⟨i', hi⟩).trans_eq (congrArg nerveEquiv (hne i' hi)).symm
  rw [e]
  refine OrderedMonoidModule.preservesSmallColimits_nerveMap hg fun S b hb => ?_
  obtain rfl := hb.sSup_eq
  refine ⟨?_, fun c hc => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact inf_le_inf_right r (hb.1 hs)
  · rw [sSup_inf_eq]
    exact iSup₂_le fun s hs => hc ⟨s, hs, rfl⟩

variable (hL : InfinityCat.IsPresentable.{w} (nerve L))

/-- The frame as a presentable infinity-category. -/
def frame : PresentableObj.{w, u} :=
  ⟨nerve L, inferInstance, hL⟩

/-- The families of copies of the frame with the minima as operations. -/
def functor : FinPtd.{u + 1} ⥤ PresentableFamily.subcategory.{w, u}.Obj where
  obj n := ⟨n.card, fun _ => frame hL⟩
  map {m n} f := PrLTensor.familyHom (fun _ => frame hL) (fun _ => frame hL) f
    (fun j => meet (ι := {i // (show Fin m.card → Option (Fin n.card) from f) i = some j}))
    fun _ => preservesColimitsSeparately_meet
  map_id n := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_)))
    apply (homEquiv' _ _).symm.injective
    refine ((homEquiv' _ _).symm_apply_apply _).trans
      (Eq.trans ?_ (CatFamily.operation_id (PresentableFamily.toCatFamily
        (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n.card, fun _ => frame hL⟩)) j).symm)
    refine hom_ext_vertices fun x => nerveEquiv.injective (eq_of_forall_le_iff fun c => ?_)
    refine (le_meet_iff x c).trans ⟨fun h => h ⟨j, rfl⟩, ?_⟩
    rintro h ⟨i, hi⟩
    obtain rfl : i = j := Option.some.inj hi
    exact h
  map_comp {l m n} f g := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun k => Subtype.ext ?_)))
    apply (homEquiv' _ _).symm.injective
    refine ((homEquiv' _ _).symm_apply_apply _).trans
      (Eq.trans ?_ (CatFamily.operation_comp
        (PrLTensor.familyHom (fun _ => frame hL) (fun _ => frame hL)
          (show Fin l.card → Option (Fin m.card) from f) (fun _ => meet)
          fun _ => preservesColimitsSeparately_meet).1
        (PrLTensor.familyHom (fun _ => frame hL) (fun _ => frame hL)
          (show Fin m.card → Option (Fin n.card) from g) (fun _ => meet)
          fun _ => preservesColimitsSeparately_meet).1 k).symm)
    refine hom_ext_vertices fun x => nerveEquiv.injective (eq_of_forall_le_iff fun c => ?_)
    refine (le_meet_iff x c).trans (Iff.trans ?_ (le_meet_iff _ c).symm)
    constructor
    · exact fun h p => (le_meet_iff _ c).2 fun q =>
        h ⟨q.1, Option.bind_eq_some_iff.2 ⟨p.1, q.2, p.2⟩⟩
    · intro h i
      obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
      exact (le_meet_iff _ c).1 (h ⟨j, hk⟩) ⟨i.1, hj⟩

/-- The section of the operad given by the minima. -/
def sectionMap : NFin.{u + 1} ⟶ PrLTensor.{w, u} :=
  ({ app := fun d => ↾fun x => (x : (nerve FinPtd.{u + 1}).obj d) ⋙ functor hL
     naturality := fun _ _ _ => rfl } :
    NFin.{u + 1} ⟶ nerve PresentableFamily.subcategory.{w, u}.Obj) ≫
      CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj

/-- The section lies over pointed finite sets. -/
theorem sectionMap_proj : sectionMap hL ≫ PrLTensor.proj = 𝟙 _ := by
  ext d x
  refine (Conjunction.proj_app d _).trans ?_
  exact (CoherentNerve.toNerveApp_ofOrderFunctor Conjunction.isConstantOnEdges_index _ _).trans rfl

/-- Over an inert map the minima are strictly coCartesian. -/
theorem isStrictlyCoCartesian_map {m n : FinPtd.{u + 1}} (f : m ⟶ n) (hf : FinPtd.IsInert f) :
    CoherentNerve.IsStrictlyCoCartesian Conjunction.index.{w, u} ((functor hL).map f) := by
  choose s hs _ using fun j => hf j
  have e : (functor hL).map f = FurtherTheory.inertProjection (fun _ => frame hL)
      (show Fin m.card → Option (Fin n.card) from f) hf s hs := by
    unfold FurtherTheory.inertProjection
    dsimp only [functor]
    congr 1
    funext j
    refine hom_ext_vertices fun x => nerveEquiv.injective (eq_of_forall_le_iff fun c => ?_)
    refine (le_meet_iff x c).trans ⟨fun h => h ⟨s j, hs j⟩, ?_⟩
    rintro hx ⟨i, hi⟩
    obtain rfl : i = s j := (hf j).unique hi (hs j)
    exact hx
  exact e ▸ FurtherTheory.isStrictlyCoCartesian_inertProjection _ _ hf s hs

/-- The section is a map of operads. -/
theorem isOperadMap_sectionMap :
    IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj (sectionMap hL) := by
  refine ⟨sectionMap_proj hL, fun e he => ⟨?_, ?_⟩⟩
  · have h := ConcreteCategory.congr_hom (congr_app (sectionMap_proj hL) (op ⦋1⦌)) e
    exact h.symm ▸ he.1
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hf : FinPtd.IsInert f := he.1
    have h := CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ Conjunction.index
      Conjunction.isConstantOnEdges_index PrLTensor.proj.{w, u} Conjunction.proj_app _
      (isStrictlyCoCartesian_map hL f hf)
    have e' : (sectionMap hL).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((functor hL).map f)) :=
      congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact e'.symm ▸ h

/-- The commutative algebra of a frame. -/
def algebra :
    (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌ :=
  sectionVertex (π := PrLTensor.proj.{w, u}) (m := 𝟙 NFin.{u + 1})
    (P := IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u})
    (sectionMap hL) (sectionMap_proj hL) (isOperadMap_sectionMap hL)

/-- The infinity-category of the algebra of a frame is its nerve. -/
theorem exists_isEquivalence : ∃ F : nerve L ⟶ PrLTensor.moduleCategory (algebra hL)
    (regularModule PrLTensor.proj (algebra hL)), IsEquivalence F := by
  have e : algebraSection PrLTensor.proj.{w, u} (algebra hL) = sectionMap hL :=
    homVertexEquiv_symm_sectionVertex _ _ _
  have h : PrLTensor.moduleCategory (algebra hL) (regularModule PrLTensor.proj (algebra hL)) =
      piSSet fun _ : Fin 1 => nerve L := by
    change
      (CatInfty.obj ((PrLTensor.algebraDiagram (algebra hL)).app (op ⦋0⦌) ⟨NFin.pt 1⟩)).obj = _
    rw [PrLTensor.algebraDiagram, e]
    rfl
  let f : nerve L ⟶ piSSet fun _ : Fin 1 => nerve L := piSSetLift fun _ => 𝟙 _
  have : IsIso f := ⟨piSSetProj (0 : Fin 1), rfl, piSSet_hom_ext fun i => by
    rw [Subsingleton.elim i 0]
    rfl⟩
  exact h ▸ ⟨f, isEquivalence_of_isIso f⟩

end ComplementaryLemmas.FrameAlgebra

end

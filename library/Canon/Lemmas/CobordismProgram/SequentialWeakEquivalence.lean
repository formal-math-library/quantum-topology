import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.Anodyne
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-!
# Sequential colimits of weak homotopy equivalences of simplicial sets

The map of colimits induced by a levelwise weak homotopy equivalence of sequences of simplicial
sets is a weak homotopy equivalence, with no hypothesis on the maps of the two sequences.  A map
of sequences is factored, stage by stage, as a map whose latching maps are anodyne extensions
followed by a levelwise Kan fibration; the colimit of the first is anodyne, and a colimit of
trivial fibrations is a trivial fibration because the boundary of a simplex is finite.

## Main results

* `CobordismProgram.exists_factorization_sequence`: the factorisation.
* `CobordismProgram.isWeakEquivalence_of_isColimit`: colimits of weak homotopy equivalences.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace CobordismProgram

open HigherCat

section General

variable {X Y : SSet.{u}}

/-- Every map of simplicial sets is an anodyne extension followed by a Kan fibration. -/
theorem exists_anodyne_fibration (f : X ⟶ Y) :
    ∃ (Z : SSet.{u}) (i : X ⟶ Z) (p : Z ⟶ Y),
      i ≫ p = f ∧ SSet.anodyneExtensions i ∧ Fibration p := by
  let D := MorphismProperty.factorizationData SSet.modelCategoryQuillen.J.{u}.rlp.llp
    SSet.modelCategoryQuillen.J.{u}.rlp f
  exact ⟨D.Z, D.i, D.p, D.fac, D.hi,
    (SSet.modelCategoryQuillen.fibration_iff _).2 D.hp⟩

/-- The source of a Kan fibration over a Kan complex is a Kan complex. -/
theorem kanComplex_of_fibration (p : X ⟶ Y) [Fibration p] [SSet.KanComplex Y] :
    SSet.KanComplex X := by
  have h : Fibration (p ≫ terminal.from Y) := by
    rw [fibration_iff]
    exact (fibrations SSet.{u}).comp_mem _ _ ((fibration_iff _).1 inferInstance)
      ((fibration_iff _).1 ((isFibrant_iff Y).1 inferInstance))
  exact (isFibrant_iff X).2
    ((terminalIsTerminal.hom_ext _ _ : p ≫ terminal.from Y = terminal.from X) ▸ h)

end General

variable {F G : ℕ ⥤ SSet.{u}}

/-- A sequence over `G` under `F` is latched anodyne when its first map out of `F` and all maps
out of the pushouts of the previous stage along `F` are anodyne extensions. -/
structure IsLatchedAnodyne {C : ℕ ⥤ SSet.{u}} (j : F ⟶ C) : Prop where
  /-- The first stage is an anodyne extension. -/
  zero : SSet.anodyneExtensions (j.app 0)
  /-- The latching maps are anodyne extensions. -/
  succ : ∀ n, SSet.anodyneExtensions (pushout.desc (j.app (n + 1)) (C.map (homOfLE n.le_succ))
    (j.naturality (homOfLE n.le_succ)) : pushout (F.map (homOfLE n.le_succ)) (j.app n) ⟶ _)

/-- A factorisation of the `n`-th stage of a map of sequences as an anodyne extension followed by
a Kan fibration. -/
structure FactoredStage (f : F ⟶ G) (n : ℕ) where
  /-- The middle simplicial set. -/
  obj : SSet.{u}
  /-- The anodyne extension. -/
  incl : F.obj n ⟶ obj
  /-- The Kan fibration. -/
  proj : obj ⟶ G.obj n
  fac : incl ≫ proj = f.app n
  anodyne : SSet.anodyneExtensions incl
  fibration : Fibration proj

/-- A factored stage extends to a factored next stage with anodyne latching map. -/
theorem FactoredStage.exists_next {f : F ⟶ G} {n : ℕ} (S : FactoredStage f n) :
    ∃ (T : FactoredStage f (n + 1)) (s : S.obj ⟶ T.obj)
      (w : F.map (homOfLE n.le_succ) ≫ T.incl = S.incl ≫ s),
      s ≫ T.proj = S.proj ≫ G.map (homOfLE n.le_succ) ∧
        SSet.anodyneExtensions (pushout.desc T.incl s w) := by
  obtain ⟨Z, i, q, e, hi, hq⟩ := exists_anodyne_fibration
    (pushout.desc (f.app (n + 1)) (S.proj ≫ G.map (homOfLE n.le_succ))
      (by rw [f.naturality, ← reassoc_of% S.fac]) :
        pushout (F.map (homOfLE n.le_succ)) S.incl ⟶ G.obj (n + 1))
  refine ⟨⟨Z, pushout.inl _ _ ≫ i, q, by rw [Category.assoc, e, pushout.inl_desc],
      SSet.anodyneExtensions.comp_mem _ _ (MorphismProperty.pushout_inl _ _ S.anodyne) hi, hq⟩,
    pushout.inr _ _ ≫ i, pushout.condition_assoc i, ?_, ?_⟩
  · rw [Category.assoc, e, pushout.inr_desc]
  · convert hi using 1
    exact pushout.hom_ext (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)

/-- Every map of sequences of simplicial sets factors as a map with anodyne latching maps,
anodyne at every stage, followed by a Kan fibration at every stage. -/
theorem exists_factorization_sequence (f : F ⟶ G) :
    ∃ (C : ℕ ⥤ SSet.{u}) (j : F ⟶ C) (p : C ⟶ G), j ≫ p = f ∧ IsLatchedAnodyne j ∧
      (∀ n, SSet.anodyneExtensions (j.app n)) ∧ ∀ n, Fibration (p.app n) := by
  choose next step hw hp hanodyne using fun n (S : FactoredStage f n) => S.exists_next
  obtain ⟨Z, i, q, e, hi, hq⟩ := exists_anodyne_fibration (f.app 0)
  let stage : ∀ n, FactoredStage f n := fun n => Nat.rec ⟨Z, i, q, e, hi, hq⟩ next n
  let s : ∀ n, (stage n).obj ⟶ (stage (n + 1)).obj := fun n => step n (stage n)
  let C : ℕ ⥤ SSet.{u} := Functor.ofSequence (X := fun n => (stage n).obj) s
  have hC : ∀ n, C.map (homOfLE n.le_succ) = s n := Functor.ofSequence_map_homOfLE_succ s
  let j : F ⟶ C := NatTrans.ofSequence (fun n => (stage n).incl) fun n =>
    (hw n (stage n)).trans (congrArg _ (hC n).symm)
  let p : C ⟶ G := NatTrans.ofSequence (fun n => (stage n).proj) fun n =>
    (congrArg (· ≫ (stage (n + 1)).proj) (hC n)).trans (hp n (stage n))
  refine ⟨C, j, p, NatTrans.ext (funext fun n => (stage n).fac),
    ⟨(stage 0).anodyne, fun n => ?_⟩, fun n => (stage n).anodyne, fun n => (stage n).fibration⟩
  suffices H : ∀ (t : (stage n).obj ⟶ (stage (n + 1)).obj), t = s n →
      ∀ w, SSet.anodyneExtensions (pushout.desc (stage (n + 1)).incl t w :
        pushout (F.map (homOfLE n.le_succ)) (stage n).incl ⟶ _) from
    H _ (hC n) _
  rintro t rfl w
  exact hanodyne n (stage n)

/-- The map of colimits induced by a map of sequences with anodyne latching maps is an anodyne
extension. -/
theorem IsLatchedAnodyne.anodyne_of_isColimit {C : ℕ ⥤ SSet.{u}} {j : F ⟶ C}
    (hj : IsLatchedAnodyne j) {c : Cocone F} (hc : IsColimit c) {d : Cocone C} (hd : IsColimit d)
    (m : c.pt ⟶ d.pt) (hm : ∀ n, c.ι.app n ≫ m = j.app n ≫ d.ι.app n) :
    SSet.anodyneExtensions m := by
  intro E B q hq
  refine ⟨fun {top bottom} sq => ?_⟩
  let Lift (n : ℕ) := {l : C.obj n ⟶ E //
    j.app n ≫ l = c.ι.app n ≫ top ∧ l ≫ q = d.ι.app n ≫ bottom}
  have w : ∀ n, (c.ι.app n ≫ top) ≫ q = j.app n ≫ d.ι.app n ≫ bottom := fun n => by
    rw [Category.assoc, sq.w, reassoc_of% (hm n)]
  let base : Lift 0 :=
    have sq₀ : CommSq (c.ι.app 0 ≫ top) (j.app 0) q (d.ι.app 0 ≫ bottom) := ⟨w 0⟩
    have := hj.zero q hq
    ⟨sq₀.lift, sq₀.fac_left, sq₀.fac_right⟩
  have hext : ∀ n (l : Lift n), ∃ l' : Lift (n + 1), C.map (homOfLE n.le_succ) ≫ l'.1 = l.1 := by
    intro n l
    let f' := pushout.desc (j.app (n + 1)) (C.map (homOfLE n.le_succ))
      (j.naturality (homOfLE n.le_succ))
    have sq' : CommSq (pushout.desc (c.ι.app (n + 1) ≫ top) l.1
        (by rw [l.2.1, reassoc_of% (c.w (homOfLE n.le_succ))])) f' q
        (d.ι.app (n + 1) ≫ bottom) := ⟨by
      apply pushout.hom_ext
      · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc]
        exact w (n + 1)
      · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, l.2.2, reassoc_of% (d.w _)]⟩
    have := hj.succ n q hq
    exact ⟨⟨sq'.lift,
      (pushout.inl_desc_assoc _ _ _ _).symm.trans
        ((congrArg _ sq'.fac_left).trans (pushout.inl_desc _ _ _)), sq'.fac_right⟩,
      (pushout.inr_desc_assoc _ _ _ _).symm.trans
        ((congrArg _ sq'.fac_left).trans (pushout.inr_desc _ _ _))⟩
  choose next hnext using hext
  let l : ∀ n, Lift n := fun n => Nat.rec base next n
  let e : Cocone C :=
    { pt := E
      ι := NatTrans.ofSequence (fun n => (l n).1) fun n =>
        (hnext n (l n)).trans (Category.comp_id _).symm }
  exact ⟨⟨{
    l := hd.desc e
    fac_left := hc.hom_ext fun n => by
      rw [reassoc_of% (hm n), hd.fac]
      exact (l n).2.1
    fac_right := hd.hom_ext fun n => by
      rw [← Category.assoc, hd.fac]
      exact (l n).2.2 }⟩⟩

/-- A colimit of a sequence of trivial fibrations is a trivial fibration. -/
theorem rlp_boundary_of_isColimit (p : F ⟶ G)
    (hp : ∀ n, SSet.modelCategoryQuillen.I.rlp (p.app n)) {c : Cocone F} (hc : IsColimit c)
    {d : Cocone G} (hd : IsColimit d) (m : c.pt ⟶ d.pt)
    (hm : ∀ n, c.ι.app n ≫ m = p.app n ≫ d.ι.app n) :
    SSet.modelCategoryQuillen.I.rlp m := by
  rintro _ _ _ ⟨k⟩
  refine ⟨fun {top bottom} sq => ?_⟩
  have (X : SSet.{u}) [X.Finite] :
      PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op X)) :=
    preservesFilteredColimitsOfSize_shrink _
  obtain ⟨i, (a : _ ⟶ F.obj i), (ha : a ≫ c.ι.app i = top)⟩ :=
    Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (coyoneda.obj (op (∂Δ[k] : SSet.{u}))) hc) top
  obtain ⟨i', (b : _ ⟶ G.obj i'), (hb : b ≫ d.ι.app i' = bottom)⟩ :=
    Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (coyoneda.obj (op (Δ[k] : SSet.{u}))) hd) bottom
  have h : (a ≫ p.app i) ≫ d.ι.app i = (∂Δ[k].ι ≫ b) ≫ d.ι.app i' := by
    rw [Category.assoc, ← hm i, reassoc_of% ha, sq.w, Category.assoc, hb]
  obtain ⟨r, u, v, (e : (a ≫ p.app i) ≫ G.map u = (∂Δ[k].ι ≫ b) ≫ G.map v)⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff _
      (isColimitOfPreserves (coyoneda.obj (op (∂Δ[k] : SSet.{u}))) hd)).1 h
  have := hp r _ (SSet.modelCategoryQuillen.boundary_ι_mem_I k)
  have sq' : CommSq (a ≫ F.map u) ∂Δ[k].ι (p.app r) (b ≫ G.map v) :=
    ⟨by rw [Category.assoc, p.naturality, ← Category.assoc, e, Category.assoc]⟩
  exact ⟨⟨{
    l := sq'.lift ≫ c.ι.app r
    fac_left := by
      rw [← Category.assoc, sq'.fac_left, Category.assoc, c.w, ha]
    fac_right := by
      rw [Category.assoc, hm, ← Category.assoc, sq'.fac_right, Category.assoc, d.w, hb] }⟩⟩

/-- The map of colimits induced by a levelwise weak homotopy equivalence of sequences of
simplicial sets is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isColimit (f : F ⟶ G) (hf : ∀ n, IsWeakEquivalence (f.app n))
    {c : Cocone F} (hc : IsColimit c) {d : Cocone G} (hd : IsColimit d) (m : c.pt ⟶ d.pt)
    (hm : ∀ n, c.ι.app n ≫ m = f.app n ≫ d.ι.app n) : IsWeakEquivalence m := by
  obtain ⟨G', k, q, -, hk, hka, hq⟩ := exists_factorization_sequence
    ({ app := fun n => terminal.from (G.obj n)
       naturality := fun _ _ _ => terminalIsTerminal.hom_ext _ _ } :
      G ⟶ (Functor.const ℕ).obj (⊤_ _))
  have hG' : ∀ n, SSet.KanComplex (G'.obj n) := fun n =>
    (isFibrant_iff _).2
      ((terminalIsTerminal.hom_ext _ _ : q.app n = terminal.from (G'.obj n)) ▸ hq n)
  obtain ⟨C, j, p, fac, hj, hja, hp⟩ := exists_factorization_sequence (f ≫ k)
  have hpt : ∀ n, SSet.modelCategoryQuillen.I.rlp (p.app n) := by
    intro n
    have := hG' n
    have := hp n
    have := kanComplex_of_fibration (p.app n)
    have hw : IsWeakEquivalence (p.app n) := by
      refine (IsWeakEquivalence.of_anodyneExtensions (hja n)).of_comp_left ?_
      rw [← NatTrans.comp_app, fac]
      exact (hf n).comp (IsWeakEquivalence.of_anodyneExtensions (hka n))
    rintro _ _ _ ⟨i⟩
    exact hasLiftingProperty_of_fibration_of_isWeakEquivalence hw _
  let mk' : d.pt ⟶ colimit G' := hd.desc ((Cocone.precompose k).obj (colimit.cocone G'))
  let mj : c.pt ⟶ colimit C := hc.desc ((Cocone.precompose j).obj (colimit.cocone C))
  let mp : colimit C ⟶ colimit G' := colimMap p
  have e : m ≫ mk' = mj ≫ mp := hc.hom_ext fun n => by
    rw [reassoc_of% (hm n), hd.fac, ← Category.assoc, hc.fac]
    simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, colimit.cocone_ι, Category.assoc, mp,
      ι_colimMap]
    rw [← Category.assoc, ← Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app, fac]
  have hmp : IsWeakEquivalence mp := by
    refine isWeakEquivalence_of_rlp_monomorphisms ?_
    rw [SSet.rlp_monomorphisms]
    exact rlp_boundary_of_isColimit p hpt (colimit.isColimit C) (colimit.isColimit G') mp
      fun n => ι_colimMap p n
  have h : IsWeakEquivalence (m ≫ mk') := by
    rw [e]
    exact (IsWeakEquivalence.of_anodyneExtensions
        (hj.anodyne_of_isColimit hc (colimit.isColimit C) mj
      fun n => hc.fac _ n)).comp hmp
  exact (IsWeakEquivalence.of_anodyneExtensions
      (hk.anodyne_of_isColimit hd (colimit.isColimit G') mk'
    fun n => hd.fac _ n)).of_comp_right h

end CobordismProgram

import Canon.Lemmas.ComplementaryLemmas.DualFibration.Dual
import Canon.Lemmas.ComplementaryLemmas.DualFibration.Invariance
import Canon.Lemmas.InfinityCat.SectionsUniversalArrow.RelativeNerve
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Transport in a fibration and in its dual

The fibres of the relative nerve of a diagram `F` of infinity-categories and of its dual are the
values of `F`.  A coCartesian edge from `a` to `b` over a morphism exhibits `b` as the transport of
`a`.  Then there is a Cartesian edge of the dual from `b` to `a` over the opposite morphism.

## Main results

* `ComplementaryLemmas.isCoCartesianFibration_of_relativeNerve`,
  `ComplementaryLemmas.isCartesianFibration_of_dual`: maps that are equivalent to the two fibrations.
* `ComplementaryLemmas.exists_transport_dual`: they have the same fibres and the same transport.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open InfinityCat.Monadicity (homEdge lastValue valueIncl)
open Export (relativeNerve RelativeNerveSimplex)

noncomputable section

namespace ComplementaryLemmas

/-- The Cartesian edges of the opposite of a coCartesian fibration are the opposites of the
coCartesian edges. -/
theorem isCartesianEdge_op_iff {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCoCartesianFibration p)
    (x : X.op _⦋1⦌) :
    SSet.IsCartesianEdge (opFunctor.map p) x ↔ IsCoCartesianEdge p (opObjEquiv x) :=
  (isCartesianEdge_iff_isCoCartesianEdge_op x).trans
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
      (.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p).symm⟩)
      (opObjEquiv.symm x)).symm

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- A coCartesian edge of a relative nerve is a morphism of the index category and an equivalence
from the image of its source to its target. -/
theorem exists_equivalence_of_isCoCartesianEdge (hF : ∀ i, Quasicategory (F.obj i))
    {d : (relativeNerve F) _⦋1⦌} (hd : IsCoCartesianEdge (relativeNerve.proj F) d) {i j : I}
    {a : (F.obj i) _⦋0⦌} {b : (F.obj j) _⦋0⦌}
    (h₁ : (relativeNerve F).δ 1 d = (valueIncl F i).app _ a)
    (h₀ : (relativeNerve F).δ 0 d = (valueIncl F j).app _ b) :
    ∃ (φ : i ⟶ j) (ε : Edge ((F.map φ).app _ a) b),
      (relativeNerve.proj F).app _ d = homEdge φ ∧ Nonempty ε.InvStruct := by
  have hi : (show RelativeNerveSimplex F ⦋1⦌ from d).chain.obj 0 = i :=
    congrArg (fun t : RelativeNerveSimplex F ⦋0⦌ => t.chain.obj 0) h₁
  have hj : (show RelativeNerveSimplex F ⦋1⦌ from d).chain.obj (Fin.last 1) = j :=
    congrArg (fun t : RelativeNerveSimplex F ⦋0⦌ => t.chain.obj 0) h₀
  subst hi hj
  let s : RelativeNerveSimplex F ⦋1⦌ := d
  let c : ComposableArrows I 1 := s.chain
  let φ : c.obj 0 ⟶ c.obj (Fin.last 1) := c.map (homOfLE (Fin.zero_le _))
  let ε : (F.obj (c.obj (Fin.last 1))) _⦋1⦌ := lastValue s rfl
  have hε₁ : (F.obj _).δ 1 ε = (F.map φ).app _ a := by
    refine (Monadicity.δ_lastValue s 1 φ rfl rfl ?_).trans ?_
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact congrArg ((F.map φ).app _)
        ((Monadicity.lastValue_congr h₁ _ _).trans (Monadicity.lastValue_valueIncl _ a))
  have hε₀ : (F.obj _).δ 0 ε = b := by
    refine (Monadicity.δ_lastValue s 0 (𝟙 _) rfl rfl ?_).trans ?_
    · exact (c.map_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) _) _).trans
        ((Monadicity.lastValue_congr h₀ _ _).trans (Monadicity.lastValue_valueIncl _ b))
  obtain ⟨h⟩ := Monadicity.isInvertibleEdge_lastValue hF hd rfl
  exact ⟨φ, Edge.mk ε hε₁ hε₀, ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm,
    SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := Edge.mk _ rfl rfl) rfl ⟨h⟩⟩

/-- An equivalence from `b` to the image of `a` is a Cartesian edge of the dual from `b` to `a`. -/
theorem exists_isCartesianEdge_of_equivalence (hF : ∀ i, Quasicategory (F.obj i)) {S : SSet.{u}}
    (e : nerve I ⟶ S) [IsIso e] {i j : I} (φ : i ⟶ j) {a : (F.obj i) _⦋0⦌} {b : (F.obj j) _⦋0⦌}
    (ε : Edge b ((F.map φ).app _ a)) (hε : Nonempty ε.InvStruct) :
    ∃ d : (relativeNerve (F ⋙ opFunctor)).op _⦋1⦌,
      SSet.IsCartesianEdge (opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ e)) d ∧
      (opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ e)).app _ d =
        opObjEquiv.symm (e.app _ (homEdge φ)) ∧
      (relativeNerve (F ⋙ opFunctor)).op.δ 1 d = (opValueIncl F j).app _ b ∧
      (relativeNerve (F ⋙ opFunctor)).op.δ 0 d = (opValueIncl F i).app _ a := by
  have hF' (i : I) : Quasicategory ((F ⋙ opFunctor).obj i) :=
    have := hF i
    SSet.JoyalHorn.quasicategory_op
  have he : ((F ⋙ opFunctor).obj j).δ 1 (opObjEquiv.symm ε.edge) =
      ((F ⋙ opFunctor).map φ).app _ (opObjEquiv.symm a) :=
    (SSet.op_δ (F.obj j) 1 _).trans (congrArg opObjEquiv.symm ε.tgt_eq)
  have he₀ : ((F ⋙ opFunctor).obj j).δ 0 (opObjEquiv.symm ε.edge) = opObjEquiv.symm b :=
    (SSet.op_δ (F.obj j) 0 _).trans (congrArg opObjEquiv.symm ε.src_eq)
  obtain ⟨h₁, h₀⟩ := δ_nerveEdge φ _ _ he
  refine ⟨opObjEquiv.symm (nerveEdge φ _ _ he), ?_, ?_, ?_, ?_⟩
  · refine (isCartesianEdge_op_iff (Monadicity.isCoCartesianFibration_proj_comp hF' e) _).2
      (Monadicity.isCoCartesianEdge_comp_iso e (Monadicity.isCoCartesianEdge_proj hF' _ ?_))
    exact SSet.JoyalHorn.nonempty_invStruct_of_edge_eq
      (e := Edge.mk' (X := (F.obj j).op) (opObjEquiv.symm ε.edge))
      ((Monadicity.lastValue_rfl (F := F ⋙ opFunctor) (nerveEdge φ _ _ he)).trans
        (((F ⋙ opFunctor).obj j).map_id_apply _ _)).symm
      (SSet.JoyalHorn.isEquivalenceEdge_op
        (SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := ε) rfl hε))
  · rfl
  · rw [SSet.op_δ]
    exact h₀.trans (congrArg ((valueIncl (F ⋙ opFunctor) j).app _) he₀)
  · rw [SSet.op_δ]
    exact h₁

/-- The fibres of a relative nerve and of its dual are both the values of the diagram. -/
theorem exists_fibreMap_dual (hF : ∀ i, Quasicategory (F.obj i)) {S : SSet.{u}} (e : nerve I ⟶ S)
    [IsIso e] (v : S _⦋0⦌) :
    ∃ f : (fibre (relativeNerve.proj F ≫ e) v : SSet.{u}) ⟶
        (fibre (opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ e)) (opObjEquiv.symm v) :
          SSet.{u}),
      IsEquivalence f ∧ ∀ x, ∃ (i : I) (a : (F.obj i) _⦋0⦌),
        x.1 = (valueIncl F i).app _ a ∧ (f.app _ x).1 = (opValueIncl F i).app _ a := by
  obtain ⟨c, rfl⟩ : ∃ c, e.app _ c = v :=
    ⟨_, ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id e) _) v⟩
  obtain ⟨i, rfl⟩ : ∃ i, Monadicity.objVertex i = c :=
    ⟨ComposableArrows.left (show ComposableArrows I 0 from c), ComposableArrows.ext₀ rfl⟩
  have := hF i
  have := (isEquivalence_of_isIso (Monadicity.fibreValueIso F e i).hom).2.1
  refine ⟨(Monadicity.fibreValueIso F e i).inv ≫ (dualFibreIso F e i).hom,
    isEquivalence_of_isIso _, fun x => ⟨i, (Monadicity.fibreValueIso F e i).inv.app _ x, ?_, rfl⟩⟩
  exact (congrArg Subtype.val (ConcreteCategory.congr_hom
    (NatTrans.congr_app (Monadicity.fibreValueIso F e i).inv_hom_id _) x)).symm

/-- The values of a diagram are infinity-categories if its relative nerve is an inner fibration. -/
theorem quasicategory_value {S : SSet.{u}} (e : nerve I ⟶ S) [IsIso e]
    (h : InnerFibration (relativeNerve.proj F ≫ e)) (i : I) : Quasicategory (F.obj i) :=
  have := quasicategory_fibre (relativeNerve.proj F ≫ e) (e.app _ (Monadicity.objVertex i))
  quasicategory_of_iso (Monadicity.fibreValueIso F e i).symm

/-- A self-map that is equivalent to the identity over the base moves each object of a fibre within
its equivalence class. -/
theorem exists_edge_fibre {Z B A : SSet.{u}} {p : Z ⟶ B} {h : Z ⟶ Z} (h₀ : h ≫ p = p)
    (hh : AreNaturallyEquivalentOver p h (𝟙 Z)) {v : B _⦋0⦌} (κ : A ≅ (fibre p v : SSet.{u}))
    [Quasicategory A] (s : A _⦋0⦌) : ∃ (t : A _⦋0⦌) (ε : Edge t s), Nonempty ε.InvStruct ∧
      h.app _ (κ.hom.app _ s).1 = (κ.hom.app _ t).1 := by
  have h₁ : fibreMap (𝟙 Z) (Category.id_comp p) v = 𝟙 _ := by
    rw [← cancel_mono (fibre p v).ι, Straightening.fibreMap_ι, Category.comp_id, Category.id_comp]
  have hn := (((AreNaturallyEquivalentOver.fibreMap (hF := h₀) (hG := Category.id_comp p) hh
    v).comp_left κ.hom).comp_right κ.inv)
  rw [h₁, Category.comp_id, κ.hom_inv_id] at hn
  obtain ⟨ε, hε⟩ := hn.exists_edge s
  refine ⟨_, ε, ?_, ?_⟩
  · exact SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := Edge.mk' ε.edge) rfl
      ((isInvertibleEdge_iff_edge ε).1 hε)
  · exact congrArg Subtype.val (Iso.inv_hom_id_apply (κ.app (op ⦋0⦌))
      ((fibreMap h h₀ v).app _ (κ.hom.app _ s))).symm

section Equivalence

variable {S V T : SSet.{u}} {e : nerve I ⟶ S} [IsIso e] {q : V ⟶ S} {r : T ⟶ S.op}
  {a : V ⟶ relativeNerve F} {b : T ⟶ (relativeNerve (F ⋙ opFunctor)).op}

/-- A map that is equivalent over the base to a relative nerve is a coCartesian fibration. -/
theorem isCoCartesianFibration_of_relativeNerve
    (ha : IsEquivalenceOver q (relativeNerve.proj F ≫ e) a) : IsCoCartesianFibration q :=
  have : Quasicategory S := quasicategory_of_iso (asIso e)
  have ⟨_, hg, _⟩ := exists_inverse_over ha
  hg.isCoCartesianFibration (Monadicity.isCoCartesianFibration_proj_comp
    (quasicategory_value e (innerFibration_right ha)) e)

/-- A map that is equivalent over the base to a dual is a Cartesian fibration. -/
theorem isCartesianFibration_of_dual (hF : ∀ i, Quasicategory (F.obj i))
    (hb : IsEquivalenceOver r (opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ e)) b) :
    SSet.IsCartesianFibration r :=
  have : Quasicategory S := quasicategory_of_iso (asIso e)
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have ⟨_, hg, _⟩ := exists_inverse_over hb
  isCartesianFibration_of_isEquivalenceOver hg (isCartesianFibration_dual F e hF)

/-- **A fibration and its dual have the same fibres and the same transport.**  An object and its
image in the dual belong to equivalent objects of a value of the diagram. -/
theorem exists_transport_dual (ha : IsEquivalenceOver q (relativeNerve.proj F ≫ e) a)
    (hb : IsEquivalenceOver r (opFunctor.map (relativeNerve.proj (F ⋙ opFunctor) ≫ e)) b) :
    ∃ f : ∀ v : S _⦋0⦌, (fibre q v : SSet.{u}) ⟶ (fibre r (opObjEquiv.symm v) : SSet.{u}),
      (∀ v, IsEquivalence (f v)) ∧ (∀ {v w : S _⦋0⦌} (x : (fibre q v : SSet.{u}) _⦋0⦌)
        (y : (fibre q w : SSet.{u}) _⦋0⦌) (d : Edge x.1 y.1), IsCoCartesianEdge q d.edge →
        ∃ d' : Edge ((f w).app _ y).1 ((f v).app _ x).1, SSet.IsCartesianEdge r d'.edge ∧
          r.app _ d'.edge = opObjEquiv.symm (q.app _ d.edge)) ∧
      ∀ {v : S _⦋0⦌} (x : (fibre q v : SSet.{u}) _⦋0⦌),
        ∃ (i : I) (t s : (F.obj i) _⦋0⦌) (ε : Edge t s), Nonempty ε.InvStruct ∧
          b.app _ ((f v).app _ x).1 = (opValueIncl F i).app _ t ∧
          a.app _ x.1 = (valueIncl F i).app _ s := by
  have := innerFibration_left ha
  have := innerFibration_right ha
  have := innerFibration_left hb
  have := innerFibration_right hb
  have hF := quasicategory_value e (innerFibration_right ha)
  have : Quasicategory S := quasicategory_of_iso (asIso e)
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (relativeNerve F) :=
    quasicategory_of_innerFibration (relativeNerve.proj F ≫ e)
  obtain ⟨g, hg, hgb⟩ := exists_inverse_over hb
  choose K hK hK' using exists_fibreMap_dual hF e
  refine ⟨fun v => fibreMap a ha.1 v ≫ K v ≫ fibreMap g hg.1 (opObjEquiv.symm v), fun v =>
    (ha.isEquivalence_fibreMap v).comp ((hK v).comp (hg.isEquivalence_fibreMap _)),
    fun {v w} x y d hd => ?_, fun {v} x => ?_⟩
  rotate_left
  · obtain ⟨i, s, hs, hs'⟩ := hK' v ((fibreMap a ha.1 v).app _ x)
    obtain rfl : e.app _ (Monadicity.objVertex i) = v := by
      refine Eq.trans ?_ ((vertex_mem_fibre_iff q v x.1).1 x.2)
      exact (congrArg (fun z => e.app _ ((relativeNerve.proj F).app _ z)) hs).symm.trans
        (congrArg (fun m => m.app _ x.1) ha.1)
    have := hF i
    obtain ⟨t, ε, hε, ht⟩ := exists_edge_fibre (by rw [Category.assoc, hb.1, hg.1]) hgb
      (dualFibreIso F e i) s
    exact ⟨i, t, s, ε, hε, (congrArg (fun z => (g ≫ b).app _ z) hs').trans ht, hs⟩
  obtain ⟨i, s, hs, hs'⟩ := hK' v ((fibreMap a ha.1 v).app _ x)
  obtain ⟨j, t, ht, ht'⟩ := hK' w ((fibreMap a ha.1 w).app _ y)
  have hd₁ : IsCoCartesianEdge (relativeNerve.proj F ≫ e) (a.app _ d.edge) := by
    have : InnerFibration (a ≫ relativeNerve.proj F ≫ e) := by rw [ha.1]; infer_instance
    rw [FoundationalLemmas.isCoCartesianEdge_app_iff ha.isEquivalence, ha.1]
    exact hd
  have hd₂ : IsCoCartesianEdge (relativeNerve.proj F) (a.app _ d.edge) := by
    have := Monadicity.isCoCartesianEdge_comp_iso (inv e) hd₁
    rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this
  obtain ⟨φ, ε, hφ, ⟨hε⟩⟩ := exists_equivalence_of_isCoCartesianEdge hF hd₂ (a := s) (b := t)
    ((δ_naturality_apply a 1 d.edge).symm.trans ((congrArg (a.app _) d.src_eq).trans hs))
    ((δ_naturality_apply a 0 d.edge).symm.trans ((congrArg (a.app _) d.tgt_eq).trans ht))
  obtain ⟨d', hc, hq', h₁, h₀⟩ := exists_isCartesianEdge_of_equivalence hF e φ hε.inv
    ⟨ε, hε.invHomId, hε.homInvId⟩
  refine ⟨Edge.mk (g.app _ d')
    ((δ_naturality_apply g 1 d').symm.trans (congrArg (g.app _) (h₁.trans ht'.symm)))
    ((δ_naturality_apply g 0 d').symm.trans (congrArg (g.app _) (h₀.trans hs'.symm))),
    (isCartesianEdge_app_iff hg d').2 hc, ?_⟩
  refine (congrArg (fun m => m.app _ d') hg.1).trans (hq'.trans (congrArg opObjEquiv.symm ?_))
  rw [← hφ]
  exact congrArg (fun m => m.app _ d.edge) ha.1

end Equivalence

end ComplementaryLemmas

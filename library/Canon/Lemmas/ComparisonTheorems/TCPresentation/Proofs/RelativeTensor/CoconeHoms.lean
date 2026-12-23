/-
Modifications of cocones under the bar construction and transformations of balanced functors.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.RelativeTensor.BalancedCocones

/-!
# Modifications of cocones and transformations of balanced functors

The balanced functor of a cocone under the bar construction determines the cocone: the modifications
of cocones are the transformations of their balanced functors.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Canon Limits Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

/-- The transport of a 2-cell between cocones under a restricted diagram, for another name of the
edge. -/
theorem Diagrams.transport_eq_cellAt {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B]
    {X : Diagrams L B} {Z : B} {g : K ⟶ L} {F G : restrictObj g X ⟶ const K Z} {x y : K _⦋0⦌}
    (E : Edge x y) {e : Edge (g.app _ x) (g.app _ y)} (h : E.map g = e) (θ : leg F y ⟶ leg G y) :
    transport F G E θ = (cellAt F E h).inv ≫ X.as.map e ◁ θ ≫ (cellAt G E h).hom := by
  subst h
  rfl

/-- A natural transformation, conjugated by the images of two morphisms. -/
theorem map_comp_comp_inv_comp {A E : Type*} [Category A] [Category E] {L L' : A ⥤ E} (N : L ⟶ L')
    {a b c : A} (f : a ⟶ b) (g : b ⟶ c) {w w' : E} (i : L.obj c ≅ w) (j : L'.obj c ⟶ w') :
    (L.map f ≫ L.map g ≫ i.hom) ≫ i.inv ≫ N.app c ≫ j =
      N.app a ≫ L'.map f ≫ L'.map g ≫ j := by
  simp

section Values

variable {k : Type w} [Field k] {B : Collage k (Fin 3)}

/-- Families over the two steps of the chain `0, 1, 2` are pairs. -/
instance : (pairSpine B).IsEquivalence where
  faithful := ⟨fun h => Prod.ext (congrFun h 0) (congrFun h 1)⟩
  full := ⟨fun f => ⟨(f 0, f 1), funext fun i => match i with
    | 0 => rfl
    | 1 => rfl⟩⟩
  essSurj := Functor.essSurj_of_surj fun s => ⟨(s 0, s 1), funext fun i => match i with
    | 0 => rfl
    | 1 => rfl⟩

/-- The functor from cells over the steps of a chain to the members is an equivalence. -/
theorem isEquivalence_total {N r : ℕ} {B : Collage k (Fin (N + 1))}
    {X : Diagram (chainShape.{w + 2} N) (RexOp.{w} k)} (ρ : CellReading B X)
    (x : Fin (r + 1) →o Fin (N + 1)) : (ρ.total x).IsEquivalence := by
  have : (spine (B.restrict x) ⋙ ρ.total x).IsEquivalence := ρ.isEquivalence_spine (chainVertex x)
  exact Functor.isEquivalence_of_comp_left (spine (B.restrict x)) (ρ.total x)

variable {X : Diagrams (chainShape.{w + 2} 2) (RexOp.{w} k)} (ρ : PointReading B X.as)
  {D : RexCat.{w, w, w + 1} k}
  {F G : Diagrams.restrictObj barInclusion X ⟶ Diagrams.const barShape (RexOp.one D)}

/-- A 2-cell between the 1-cells of two cocones at the chain `0, 1, 2`, on pairs of cells. -/
def pairHom (θ : Diagrams.leg F (barVertex isBarChain_id) ⟶ Diagrams.leg G _) :
    pairLeg ρ F ⟶ pairLeg ρ G :=
  Functor.whiskerLeft (pairSpine B ⋙ ρ.total OrderHom.id)
    (Functor.whiskerRight θ.natTrans (Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0))

/-- The transport of a 2-cell between cocones to a longer chain, at a point, is its value on the
cells of a cut. -/
theorem cut_transport (θ : Diagrams.leg F (barVertex isBarChain_id) ⟶ Diagrams.leg G _) {r : ℕ}
    {x : Fin (r + 1) →o Fin 3} (hx : IsBarChain x) (u : Fin 3 →o Fin (r + 1))
    (h : x.comp u = OrderHom.id) (h₀ : u 0 = 0) (h₁ : u 2 = Fin.last r)
    (e : CollagePoint (B.restrict x)) :
    (cut ρ F hx u h h₀ h₁).hom.app e ≫
        (Diagrams.transport F G (barEdge hx isBarChain_id u h h₀ h₁) θ).natTrans.app
          ((ρ.spine (chainVertex x)).obj e) (0 : Fin 1) =
      (pairHom ρ θ).app ((cutPair B u h).obj e) ≫ (cut ρ G hx u h h₀ h₁).hom.app e := by
  rw [Diagrams.transport_eq_cellAt _ (barEdge_map hx isBarChain_id u h h₀ h₁)]
  exact congrFun (map_comp_comp_inv_comp θ.natTrans ((ρ.total OrderHom.id).map
    ((cutPairIso B u h).hom.app e)) ((ρ.restrictIsoTo x u h).inv.app e)
    ((natIso (Diagrams.cellAt F (barEdge hx isBarChain_id u h h₀ h₁) (barEdge_map ..))).app
      ((ρ.spine (chainVertex x)).obj e)) _) 0

/-- Two morphisms that correspond to each other along two pairs of isomorphisms. -/
theorem trans_symm_hom_comp_eq_iff {E : Type*} [Category E] {a a' b b' w w' : E} (i : a ≅ w)
    (i' : a' ≅ w') (j : b ≅ w) (j' : b' ≅ w') {p : a ⟶ a'} {q : b ⟶ b'} {S T : w ⟶ w'}
    (hS : j.hom ≫ S = q ≫ j'.hom) (hT : i.hom ≫ T = p ≫ i'.hom) :
    (i ≪≫ j.symm).hom ≫ q = p ≫ (i' ≪≫ j'.symm).hom ↔ S = T := by
  have h₁ : S = j.inv ≫ q ≫ j'.hom := by rw [← hS, Iso.inv_hom_id_assoc]
  have h₂ : T = i.inv ≫ p ≫ i'.hom := by rw [← hT, Iso.inv_hom_id_assoc]
  rw [h₁, h₂, Iso.eq_inv_comp, ← cancel_mono j'.hom]
  simp

/-- The transports of a 2-cell between cocones along the two inclusions of `0, 1, 2` in `0, 1, 1, 2`
agree if and only if it is compatible with the balancings. -/
theorem transport_eq_iff (θ : Diagrams.leg F (barVertex isBarChain_id) ⟶ Diagrams.leg G _) :
    Diagrams.transport F G (barEdge isBarChain_barOne _ cutFst barOne_comp_cutFst rfl rfl) θ =
        Diagrams.transport F G (barEdge isBarChain_barOne _ cutSnd barOne_comp_cutSnd rfl rfl) θ ↔
      ∀ e : CollagePoint (B.restrict barOne),
        (legBalancing ρ F).hom.app ((triple B).obj e) ≫
            (pairHom ρ θ).app ((mulSnd B).obj ((triple B).obj e)) =
          (pairHom ρ θ).app ((mulFst B).obj ((triple B).obj e)) ≫
            (legBalancing ρ G).hom.app ((triple B).obj e) := by
  let τ (u : Fin 3 →o Fin 4) (h : barOne.comp u = OrderHom.id) (h₀ : u 0 = 0) (h₁ : u 2 = 3)
      (e : CollagePoint (B.restrict barOne)) :=
    (Diagrams.transport F G (barEdge isBarChain_barOne isBarChain_id u h h₀ h₁) θ).natTrans.app
      ((ρ.spine (chainVertex barOne)).obj e) (0 : Fin 1)
  have hτ {P : Triple B ⥤ _} {u : Fin 3 →o Fin 4} {h : barOne.comp u = OrderHom.id} (h₀ : u 0 = 0)
      (h₁ : u 2 = 3) (N : triple B ⋙ P ≅ cutPair B u h) (e : CollagePoint (B.restrict barOne)) :
      ((Functor.isoWhiskerRight N (pairLeg ρ F) ≪≫
          cut ρ F isBarChain_barOne u h h₀ h₁).app e).hom ≫ τ u h h₀ h₁ e =
        (pairHom ρ θ).app (P.obj ((triple B).obj e)) ≫
          ((Functor.isoWhiskerRight N (pairLeg ρ G) ≪≫
            cut ρ G isBarChain_barOne u h h₀ h₁).app e).hom :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (cut_transport ρ θ isBarChain_barOne u h h₀ h₁ e)).trans
        ((pairHom ρ θ).naturality_assoc (N.hom.app e) _))
  have key (e : CollagePoint (B.restrict barOne)) :
      (pointBalancing ρ F).hom.app e ≫ (pairHom ρ θ).app ((mulSnd B).obj ((triple B).obj e)) =
          (pairHom ρ θ).app ((mulFst B).obj ((triple B).obj e)) ≫ (pointBalancing ρ G).hom.app e ↔
        τ cutFst barOne_comp_cutFst rfl rfl e = τ cutSnd barOne_comp_cutSnd rfl rfl e :=
    trans_symm_hom_comp_eq_iff _ _ _ _ (hτ rfl rfl (mulSndIso B) e) (hτ rfl rfl (mulFstIso B) e)
  simp only [legBalancing_app, key]
  refine ⟨fun h e => congrArg (fun η => RexOp.Hom₂.natTrans η |>.app
    ((ρ.spine (chainVertex barOne)).obj e) (0 : Fin 1)) h, fun h => RexOp.hom₂_ext ?_⟩
  have := ρ.isEquivalence_spine (chainVertex barOne)
  refine ((Functor.whiskeringLeft _ _ _).obj (ρ.spine (chainVertex barOne))).map_injective
    (NatTrans.ext (funext fun e => funext fun j => ?_))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact h e

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

/-- The triples of cells of points are all triples. -/
theorem exists_triple_eq (p : Triple B) : ∃ e, (triple B).obj e = p := by
  obtain ⟨e, he⟩ := exists_spine_eq (B := B.restrict barOne) fun i => match i with
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2
  exact ⟨e, Prod.ext (congrFun he 0) (Prod.ext (congrFun he 1) (congrFun he 2))⟩

/-- The transformation of balanced functors that a modification of cocones is. -/
noncomputable def balancedHom (hF : IsActiveCocone F) (hG : IsActiveCocone G) (α : F ⟶ G) :
    balancedLeg ρ F hF ⟶ balancedLeg ρ G hG where
  toNatTrans := Functor.curry.map (pairHom ρ (α.app (barVertex isBarChain_id)))
  comm m c n := by
    obtain ⟨e, he⟩ := exists_triple_eq (B := B) (m, c, n)
    have h := (transport_eq_iff ρ (α.app (barVertex isBarChain_id))).1
      ((Diagrams.transport_app α _).trans (Diagrams.transport_app α _).symm) e
    rw [he] at h
    exact h

/-- **Modifications of cocones are transformations of balanced functors.** -/
theorem bijective_balancedHom (hF : IsActiveCocone F) (hG : IsActiveCocone G) :
    Function.Bijective (balancedHom ρ hF hG) := by
  let curry := Functor.currying (C := B.Cell 0 1 (by decide)) (D := B.Cell 1 2 (by decide))
    (E := D) |>.fullyFaithfulInverse
  have := isEquivalence_total ρ.toCellReading (OrderHom.id : Fin 3 →o Fin 3)
  have : (pairSpine B ⋙ ρ.total OrderHom.id).IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ (pairSpine B) (ρ.total OrderHom.id) inferInstance this
  have h₁ (η : pairLeg ρ F ⟶ pairLeg ρ G) :
      ∃! θ : Diagrams.leg F (barVertex isBarChain_id) ⟶ Diagrams.leg G _, pairHom ρ θ = η := by
    obtain ⟨θ, hθ, h⟩ := RexOp.Hom.existsUnique_whiskerLeft_multi_eq
      (pairSpine B ⋙ ρ.total OrderHom.id) (funext fun i => (hF i).trans (hG i).symm) η
    exact ⟨θ, NatTrans.ext (funext hθ), fun θ' h' => h θ' fun e => NatTrans.congr_app h' e⟩
  have h₂ (α : F ⟶ G) := Diagrams.existsUnique_hom_bar (α.app (barVertex isBarChain_id))
    ((Diagrams.transport_app α _).trans (Diagrams.transport_app α _).symm)
  refine ⟨fun α β h => (h₂ β).unique ((h₁ _).unique (curry.map_injective ?_) rfl) rfl, fun η => ?_⟩
  · exact congrArg BalancedTransformation.toNatTrans h
  · obtain ⟨θ, hθ, -⟩ := h₁ (curry.preimage η.toNatTrans)
    have hη : (Functor.curry.map (pairHom ρ θ) : legFunctor ρ F ⟶ _) = η.toNatTrans := by
      rw [hθ]
      exact curry.map_preimage _
    have h := (transport_eq_iff ρ θ).2 fun e => by
      have h := η.comm ((triple B).obj e).1 ((triple B).obj e).2.1 ((triple B).obj e).2.2
      rw [← hη] at h
      exact h
    obtain ⟨α, hα, -⟩ := Diagrams.existsUnique_hom_bar θ h
    refine ⟨α, BalancedFunctor.hom_ext ?_⟩
    subst hα
    exact hη

end Values

end ComparisonTheorems.TCPresentation

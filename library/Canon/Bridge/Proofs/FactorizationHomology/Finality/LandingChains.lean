import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingTerminal

/-!
# Slices landing in the images of a chain of arrows

For arrows to a vertex `y` of a coherent nerve that cancel and each of which factors through the
later ones, the simplices of the slice landing in their images contract onto the simplex of the
arrows, along the simplices obtained by sending the later vertices through the arrows.

## Main definitions

* `SSet.coneSlice.Arrow.comp`, `SSet.coneSlice.chainContract`, `SSet.coneSlice.arrowChain`

## Main results

* `SSet.coneSlice.map_chainContract`
* `SSet.coneSlice.leg_chainContract_mem`, `SSet.coneSlice.chainContract_mem_landing`
* `SSet.coneSlice.chainContract_mem_fullSlice`
* `SSet.coneSlice.chainContract_zero`
* `SSet.coneSlice.chainContract_arrowChain`

See more: Lurie, *Higher algebra*, proof of Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CoherentNerve
open CartesianMonoidalCategory (fst snd)
open CategoryTheory.SimplicialNerve.HornFilling (pt le_of_chain)

universe w v

noncomputable section

namespace SSet.coneSlice

variable {C : Type w} [Category.{v} C] [SimplicialCategory C] {m m' L : SimplexCategoryᵒᵖ}

theorem sComp_constSimplex {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (L : SimplexCategoryᵒᵖ) :
    sComp (constSimplex f L) (constSimplex g L) = constSimplex (f ≫ g) L :=
  sHomComp_constSimplex f g L

/-- An arrow to the source of an arrow, followed by that arrow. -/
def Arrow.comp {B : C} (D : Arrow B) (E : Arrow D.obj) : Arrow B where
  obj := E.obj
  hom := E.hom ≫ D.hom
  injective X L f f' h := E.injective X L (D.injective X L (by
    simpa only [sComp_assoc, sComp_constSimplex] using h))

theorem Arrow.comp_refl {B : C} (D : Arrow B) : D.comp (Arrow.refl D.obj) = D := by
  obtain ⟨o, f, hf⟩ := D
  simp [Arrow.comp, Arrow.refl]

theorem Arrow.refl_comp {B : C} (E : Arrow B) : (Arrow.refl B).comp E = E := by
  obtain ⟨o, f, hf⟩ := E
  simp [Arrow.comp, Arrow.refl]

variable {τ : (SimplicialNerve C).obj m} {D : ∀ a : Fin (m.unop.len + 1), Arrow (τ.obj (pt a))}
  {E : ∀ a : Fin (m.unop.len + 1), Arrow (D a).obj}

theorem Lifts.comp (h : Lifts τ D) (h' : Lifts (lift τ D h) E) :
    Lifts τ fun a ↦ (D a).comp (E a) := fun a b L p ↦ by
  refine ⟨h'.app p, ?_⟩
  show sComp _ (constSimplex ((E b).hom ≫ (D b).hom) L) =
    sComp (constSimplex ((E a).hom ≫ (D a).hom) L) _
  rw [← sComp_constSimplex, ← sComp_constSimplex, sComp_assoc, ← h.app_spec, ← sComp_assoc,
    ← sComp_assoc]
  exact congrArg (sComp · _) (h'.app_spec p)

/-- A simplex on the sources of arrows to the sources of arrows is that of the composite
arrows. -/
theorem lift_lift (h : Lifts τ D) (h' : Lifts (lift τ D h) E) :
    lift (lift τ D h) E h' = lift τ (fun a ↦ (D a).comp (E a)) (h.comp h') :=
  simplex_ext (fun _ ↦ rfl) fun a b L p ↦ heq_of_eq <| (h.comp h').eq_app (a := a) (b := b) <| by
    show sComp (h'.app p) (constSimplex ((E b).hom ≫ (D b).hom) L) =
      sComp (constSimplex ((E a).hom ≫ (D a).hom) L) (value τ p)
    rw [← sComp_constSimplex, ← sComp_constSimplex, sComp_assoc, ← h.app_spec, ← sComp_assoc,
      ← sComp_assoc]
    exact congrArg (sComp · _) (h'.app_spec p)

variable {y : (SimplicialNerve C) _⦋0⦌}

/-- The collapse of the vertices at which a time is `1` onto the last vertex. -/
abbrev collapseAt {k : SimplexCategory} (t : k ⟶ ⦋1⦌) :
    Fin (k.len + 1 + 1) →o Fin (k.len + 1 + 1) :=
  (overVertex.collapseExtend t).toOrderHom

/-- The arrows of a chain at the vertices moved to the last one, identities elsewhere. -/
def chainCorner (G : Fin (m.unop.len + 1) → Arrow (point y)) (σ : (overVertex y).obj m)
    (e : (Δ[1] : SSet.{max w v}).obj m) :
    ∀ b : Fin (m.unop.len + 1 + 1), Arrow ((base σ e).obj (pt b)) :=
  Fin.lastCases (Arrow.refl _) fun a ↦
    if h : collapseAt (stdSimplex.objEquiv e) a.castSucc = Fin.last _ then
      (G a).ofEq (base_obj_of_eq_last σ h).symm
    else Arrow.refl _

variable {G : Fin (m.unop.len + 1) → Arrow (point y)} {σ : (overVertex y).obj m}
  {e : (Δ[1] : SSet.{max w v}).obj m}

theorem chainCorner_last : chainCorner G σ e (Fin.last _) = Arrow.refl _ :=
  Fin.lastCases_last

theorem chainCorner_moved {a : Fin (m.unop.len + 1)}
    (h : collapseAt (stdSimplex.objEquiv e) a.castSucc = Fin.last _) :
    chainCorner G σ e a.castSucc ≍ G a :=
  (heq_of_eq ((Fin.lastCases_castSucc a).trans (dif_pos h))).trans (Arrow.ofEq_heq _ _)

theorem chainCorner_fixed {a : Fin (m.unop.len + 1)}
    (h : collapseAt (stdSimplex.objEquiv e) a.castSucc ≠ Fin.last _) :
    chainCorner G σ e a.castSucc = Arrow.refl _ :=
  (Fin.lastCases_castSucc a).trans (dif_neg h)

theorem collapseAt_of_ne {k : SimplexCategory} {t : k ⟶ ⦋1⦌} {a : Fin (k.len + 1)}
    (h : collapseAt t a.castSucc ≠ Fin.last _) :
    collapseAt t a.castSucc = a.castSucc ∧ t.toOrderHom a = 0 := by
  by_cases ht : t.toOrderHom a = 0
  · exact ⟨(overVertex.collapseExtend_castSucc _ a).trans (if_pos ht), ht⟩
  · exact absurd ((overVertex.collapseExtend_castSucc _ a).trans (if_neg ht)) h

/-- Arrows each of which factors through the later ones. -/
def IsArrowChain (G : Fin (m.unop.len + 1) → Arrow (point y)) : Prop :=
  ∀ a b, a ≤ b → ∀ L, constSimplex (G a).hom L ∈ (factorPart (G b) (G a).obj).obj L

/-- The simplices that factor through the arrows of a chain where the time moves them. -/
def FactorsChain (G : Fin (m.unop.len + 1) → Arrow (point y)) (σ : (overVertex y).obj m)
    (e : (Δ[1] : SSet.{max w v}).obj m) : Prop :=
  ∀ (a b : Fin (m.unop.len + 1)) (L : SimplexCategoryᵒᵖ)
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L),
    (stdSimplex.objEquiv e).toOrderHom a = 0 →
      collapseAt (stdSimplex.objEquiv e) b.castSucc = Fin.last _ →
      leg σ p ∈ (factorPart (G b) _).obj L

theorem comp_mem_factorPart {A B : C} (eA : A = point y) (eB : B = point y) {D : Arrow A}
    {D' : Arrow B} {E E' : Arrow (point y)} (hD : D ≍ E) (hD' : D' ≍ E')
    (hEE' : constSimplex E.hom L ∈ (factorPart E' E.obj).obj L)
    {f : (SimplicialCategory.sHom A B).obj L} (hf : f ≍ sId A L) :
    sComp (constSimplex D.hom L) f ∈ (factorPart D' D.obj).obj L := by
  subst eA eB
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hD'
  obtain rfl := eq_of_heq hf
  rwa [sComp_id]

theorem lifts_chainCorner (hG : IsArrowChain G) (h : FactorsChain G σ e) :
    Lifts (m := op ⦋m.unop.len + 1⦌) (base σ e) (chainCorner G σ e) := by
  intro a b L p
  induction b using Fin.lastCases with
  | last =>
    rw [chainCorner_last]
    exact ⟨sComp (constSimplex (chainCorner G σ e a).hom L) (value (base σ e) p),
      (congrArg (sComp _) (constSimplex_id _ L)).trans (sComp_id _)⟩
  | cast b =>
    by_cases hb : collapseAt (stdSimplex.objEquiv e) b.castSucc = Fin.last _
    · induction a using Fin.lastCases with
      | last => exact absurd (le_of_chain p) (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        let q : SimplicialNerve.HornFilling.Chain.{v}
            (collapseAt (stdSimplex.objEquiv e) a.castSucc)
            (collapseAt (stdSimplex.objEquiv e) b.castSucc) L :=
          ((SimplicialThickening.functor (collapseAt (stdSimplex.objEquiv e)).uliftMap).map
            (pt _) (pt _)).app L p
        by_cases ha : collapseAt (stdSimplex.objEquiv e) a.castSucc = Fin.last _
        · refine comp_mem_factorPart (base_obj_of_eq_last σ ha) (base_obj_of_eq_last σ hb)
            (chainCorner_moved ha) (chainCorner_moved hb)
            (hG a b (Fin.castSucc_le_castSucc_iff.1 (le_of_chain p)) L) ?_
          have key : ∀ {c c' : Fin (m.unop.len + 1 + 1)} (_ : c = c')
              (q : SimplicialNerve.HornFilling.Chain.{v} c c' L),
              value σ.1 q ≍ sId (σ.1.obj (pt c)) L := by
            rintro c _ rfl q
            exact heq_of_eq (value_self σ.1 q)
          exact key (ha.trans hb.symm) q
        · rw [chainCorner_fixed ha]
          refine Set.mem_of_eq_of_mem
            ((congrArg (sComp · _) (constSimplex_id _ L)).trans (sId_comp _)) ?_
          obtain ⟨ha', ht⟩ := collapseAt_of_ne ha
          obtain ⟨q', hq'⟩ := value_heq_leg_of_eq σ hb q
          refine (mem_factorPart_of_heq (base_obj_of_eq_last σ hb) (chainCorner_moved hb) hq').2 ?_
          have key : ∀ {c : Fin (m.unop.len + 1 + 1)} (_ : c = a.castSucc)
              (q : SimplicialNerve.HornFilling.Chain.{v} c (Fin.last _) L),
              leg σ q ∈ (factorPart (G b) _).obj L := by
            rintro c rfl q
            exact h a b L q ht hb
          exact key ha' q'
    · rw [chainCorner_fixed hb]
      exact ⟨sComp (constSimplex (chainCorner G σ e a).hom L) (value (base σ e) p),
        (congrArg (sComp _) (constSimplex_id _ L)).trans (sComp_id _)⟩

/-- The simplex running from the vertices before a time through the sources of the arrows. -/
def chainContract (G : Fin (m.unop.len + 1) → Arrow (point y)) (σ : (overVertex y).obj m)
    (e : (Δ[1] : SSet.{max w v}).obj m) (hG : IsArrowChain G) (h : FactorsChain G σ e) :
    (overVertex y).obj m :=
  ⟨lift (m := op ⦋m.unop.len + 1⦌) (base σ e) (chainCorner G σ e) (lifts_chainCorner hG h),
    vertex_ext <| (congrArg Arrow.obj chainCorner_last).trans
      (base_obj_of_eq_last σ (overVertex.collapseExtend_last _))⟩

theorem IsArrowChain.restrict (hG : IsArrowChain G) (g : m ⟶ m') :
    IsArrowChain fun a ↦ G (g.unop.toOrderHom a) :=
  fun _ _ hab ↦ hG _ _ (g.unop.toOrderHom.monotone hab)

theorem collapseAt_comp_iff {k k' : SimplexCategory} (g : k' ⟶ k) (t : k ⟶ ⦋1⦌)
    (a : Fin (k'.len + 1)) :
    collapseAt (g ≫ t) a.castSucc = Fin.last _ ↔
      collapseAt t (g.toOrderHom a).castSucc = Fin.last _ := by
  simp only [collapseAt, overVertex.collapseExtend_castSucc]
  show (if t.toOrderHom (g.toOrderHom a) = 0 then _ else _) = _ ↔
    (if t.toOrderHom (g.toOrderHom a) = 0 then _ else _) = _
  split_ifs <;> simp [(Fin.castSucc_lt_last _).ne]

theorem map_chainContract (g : m ⟶ m') (hG : IsArrowChain G) (h : FactorsChain G σ e)
    (h' : FactorsChain (fun a ↦ G (g.unop.toOrderHom a)) ((overVertex y).map g σ)
      ((Δ[1] : SSet.{max w v}).map g e)) :
    (overVertex y).map g (chainContract G σ e hG h) =
      chainContract (fun a ↦ G (g.unop.toOrderHom a)) ((overVertex y).map g σ)
        ((Δ[1] : SSet.{max w v}).map g e) (hG.restrict g) h' := by
  refine Subtype.ext ((map_lift (overVertex.extendLast g.unop).op _).trans ?_)
  refine lift_congr (base_map g σ e) (fun a ↦ ?_) _ _
  have hobj : (base σ e).obj (pt ((overVertex.extendLast g.unop).toOrderHom a)) =
      (base ((overVertex y).map g σ) ((Δ[1] : SSet.{max w v}).map g e)).obj (pt a) :=
    congrArg (fun z : (SimplicialNerve C).obj (op ⦋m'.unop.len + 1⦌) ↦ z.obj (pt a))
      (base_map g σ e)
  revert hobj
  induction a using Fin.lastCases with
  | last =>
    show _ → chainCorner G σ e ((overVertex.extendLast g.unop).toOrderHom (Fin.last _)) ≍ _
    rw [overVertex.extendLast_last, chainCorner_last, chainCorner_last]
    exact congr_arg_heq Arrow.refl
  | cast a =>
    show _ → chainCorner G σ e ((overVertex.extendLast g.unop).toOrderHom a.castSucc) ≍ _
    rw [overVertex.extendLast_castSucc]
    intro hobj
    by_cases hc : collapseAt (stdSimplex.objEquiv e) (g.unop.toOrderHom a).castSucc = Fin.last _
    · exact (chainCorner_moved hc).trans
        (chainCorner_moved (G := fun a ↦ G (g.unop.toOrderHom a))
          ((collapseAt_comp_iff g.unop (stdSimplex.objEquiv e) a).2 hc)).symm
    · exact (heq_of_eq (chainCorner_fixed hc)).trans ((congr_arg_heq Arrow.refl hobj).trans
        (heq_of_eq (chainCorner_fixed (G := fun a ↦ G (g.unop.toOrderHom a))
          (σ := (overVertex y).map g σ) (e := (Δ[1] : SSet.{max w v}).map g e)
          (mt (collapseAt_comp_iff g.unop (stdSimplex.objEquiv e) a).1 hc)).symm))

theorem factorsChain_oneTime (G : Fin (m.unop.len + 1) → Arrow (point y))
    (σ : (overVertex y).obj m) : FactorsChain G σ (oneTime.{max w v} m) :=
  fun _ _ _ _ ht ↦ absurd ht (by simp [oneTime])

theorem chainContract_one (hG : IsArrowChain G) (σ' : (overVertex y).obj m)
    (h : FactorsChain G σ e) (h' : FactorsChain G σ' (oneTime.{max w v} m))
    (he : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 1) :
    chainContract G σ e hG h = chainContract G σ' (oneTime.{max w v} m) hG h' := by
  obtain rfl : e = oneTime.{max w v} m := stdSimplex.objEquiv.injective <| by
    rw [Equiv.apply_symm_apply]
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext he))
  have hb : (overVertex.collapse y).app m (σ, oneTime.{max w v} m) =
      (overVertex.collapse y).app m (σ', oneTime.{max w v} m) :=
    (overVertex.collapse_app_one y σ _ fun i ↦ by simp [oneTime]).trans
      (overVertex.collapse_app_one y σ' _ fun i ↦ by simp [oneTime]).symm
  refine Subtype.ext (lift_congr (congrArg Subtype.val hb) (fun b ↦ ?_) _ _)
  induction b using Fin.lastCases with
  | last =>
    rw [chainCorner_last, chainCorner_last]
    exact congr_arg_heq Arrow.refl (congrArg (fun z : (overVertex y).obj m ↦ z.1.obj (pt _)) hb)
  | cast a =>
    have hc : collapseAt (stdSimplex.objEquiv (oneTime.{max w v} m)) a.castSucc = Fin.last _ :=
      (overVertex.collapseExtend_castSucc _ a).trans (if_neg (by simp [oneTime]))
    exact (chainCorner_moved hc).trans (chainCorner_moved hc).symm

/-- The simplex of the arrows of a chain in the slice. -/
def arrowChain (G : Fin (m.unop.len + 1) → Arrow (point y)) (hG : IsArrowChain G) :
    (overVertex y).obj m :=
  chainContract G ((overVertex y).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
    (overVertex.idVertex y)) (oneTime.{max w v} m) hG (factorsChain_oneTime G _)

theorem collapseExtend_comp_one.{u'} (t : m.unop ⟶ ⦋1⦌) :
    overVertex.collapseExtend t ≫
        overVertex.collapseExtend (stdSimplex.objEquiv (oneTime.{u'} m)) =
      overVertex.collapseExtend (stdSimplex.objEquiv (oneTime.{u'} m)) := by
  have h₁ : ∀ i, (overVertex.collapseExtend (stdSimplex.objEquiv
      (oneTime.{u'} m))).toOrderHom i = Fin.last _ := fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact overVertex.collapseExtend_last _
    | cast a => exact (overVertex.collapseExtend_castSucc _ a).trans (if_neg (by simp [oneTime]))
  ext i : 3
  exact (h₁ _).trans (h₁ i).symm

theorem Arrow.comp_congr {A A' : C} (e : A = A') {D : Arrow A} {D' : Arrow A'} (hD : D ≍ D')
    {E : Arrow D.obj} {E' : Arrow D'.obj} (hE : E ≍ E') : D.comp E ≍ D'.comp E' := by
  subst e
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hE
  rfl

/-- The simplex of the arrows of a chain stays itself under the contraction. -/
theorem chainContract_arrowChain (hG : IsArrowChain G)
    (h : FactorsChain G (arrowChain G hG) e) :
    chainContract G (arrowChain G hG) e hG h = arrowChain G hG := by
  let σ₀ : (overVertex y).obj m :=
    (overVertex y).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (overVertex.idVertex y)
  let τ₀ := base σ₀ (oneTime.{max w v} m)
  let φ : ⦋m.unop.len + 1⦌ ⟶ ⦋m.unop.len + 1⦌ := overVertex.collapseExtend (stdSimplex.objEquiv e)
  let D₀ := chainCorner G σ₀ (oneTime.{max w v} m)
  have hl : Lifts (m := op ⦋m.unop.len + 1⦌) τ₀ D₀ :=
    lifts_chainCorner hG (factorsChain_oneTime G σ₀)
  have hτ : (SimplicialNerve C).map φ.op τ₀ = τ₀ := by
    show (SimplicialNerve C).map φ.op ((SimplicialNerve C).map _ σ₀.1) =
      (SimplicialNerve C).map _ σ₀.1
    rw [← Functor.map_comp_apply, ← op_comp, collapseExtend_comp_one]
  have hbase : base (arrowChain G hG) e = lift ((SimplicialNerve C).map φ.op τ₀)
      (fun a ↦ D₀ (φ.toOrderHom a)) (hl.restrict φ.op) :=
    map_lift φ.op hl
  refine Subtype.ext ?_
  let E : ∀ a, Arrow (D₀ (φ.toOrderHom a)).obj := fun a ↦ chainCorner G (arrowChain G hG) e a
  have hE : Lifts (lift ((SimplicialNerve C).map φ.op τ₀) (fun a ↦ D₀ (φ.toOrderHom a))
      (hl.restrict φ.op)) E := lifts_chainCorner hG h
  refine (lift_congr hbase (fun a ↦ HEq.rfl) (lifts_chainCorner hG h) hE).trans ?_
  refine (lift_lift (hl.restrict φ.op) hE).trans ?_
  refine lift_congr hτ (fun a ↦ ?_) _ _
  have hτobj : ((SimplicialNerve C).map φ.op τ₀).obj (pt a) = τ₀.obj (pt a) :=
    congrArg (fun z : (SimplicialNerve C).obj (op ⦋m.unop.len + 1⦌) ↦ z.obj (pt a)) hτ
  induction a using Fin.lastCases with
  | last =>
    have e₁ : φ.toOrderHom (Fin.last _) = Fin.last _ := overVertex.collapseExtend_last _
    show (D₀ (φ.toOrderHom (Fin.last _))).comp (E (Fin.last _)) ≍ D₀ (Fin.last _)
    have hEl : E (Fin.last _) = Arrow.refl _ := chainCorner_last
    rw [hEl, Arrow.comp_refl]
    exact congr_arg_heq D₀ e₁
  | cast a =>
    show (D₀ (φ.toOrderHom a.castSucc)).comp (E a.castSucc) ≍ D₀ a.castSucc
    by_cases hc : collapseAt (stdSimplex.objEquiv e) a.castSucc = Fin.last _
    · have h₁ : D₀ (φ.toOrderHom a.castSucc) = D₀ (φ.toOrderHom a.castSucc) := rfl
      have hD : D₀ (φ.toOrderHom a.castSucc) ≍ Arrow.refl (point y) := by
        have : D₀ (φ.toOrderHom a.castSucc) ≍ D₀ (Fin.last _) := congr_arg_heq D₀ hc
        exact this.trans ((heq_of_eq chainCorner_last).trans (congr_arg_heq Arrow.refl
          (base_obj_of_eq_last σ₀ (overVertex.collapseExtend_last _))))
      refine (Arrow.comp_congr (base_obj_of_eq_last σ₀ ?_) hD
        ((chainCorner_moved hc).trans HEq.rfl)).trans ?_
      · show collapseAt (stdSimplex.objEquiv (oneTime.{max w v} m)) (φ.toOrderHom a.castSucc) =
          Fin.last _
        rw [hc]
        exact overVertex.collapseExtend_last _
      rw [Arrow.refl_comp]
      exact (chainCorner_moved ((overVertex.collapseExtend_castSucc _ a).trans
        (if_neg (by simp [oneTime])))).symm
    · have hEa : E a.castSucc = Arrow.refl _ := chainCorner_fixed hc
      rw [hEa, Arrow.comp_refl]
      exact congr_arg_heq D₀ (collapseAt_of_ne hc).1

/-- At time `0` the contraction is the identity. -/
theorem chainContract_zero (hG : IsArrowChain G) (h : FactorsChain G σ e)
    (he : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 0) : chainContract G σ e hG h = σ := by
  refine Subtype.ext ((lift_refl (fun b ↦ ?_) _).trans ?_)
  · induction b using Fin.lastCases with
    | last => exact chainCorner_last
    | cast a =>
      refine chainCorner_fixed fun hb ↦ (Fin.castSucc_lt_last a).ne ?_
      exact ((overVertex.collapseExtend_castSucc _ a).trans (if_pos (he a))).symm.trans hb
  · show (SimplicialNerve C).map _ σ.1 = σ.1
    refine (congrArg (fun f ↦ (SimplicialNerve C).map (Quiver.Hom.op f) σ.1) ?_).trans
      ((SimplicialNerve C).map_id_apply _ _)
    ext i : 3
    induction i using Fin.lastCases with
    | last => exact overVertex.collapseExtend_last _
    | cast i =>
      show (overVertex.collapseExtend _).toOrderHom i.castSucc = i.castSucc
      rw [overVertex.collapseExtend_castSucc]
      exact if_pos (he i)

/-- The values of the contracted simplex from a vertex to the last one land in the image of an
arrow through which the arrow at the vertex factors if it is moved, and the old values do
otherwise. -/
theorem leg_chainContract_mem {E : Arrow (point y)} (hG : IsArrowChain G)
    (h : FactorsChain G σ e) (a : Fin (m.unop.len + 1))
    (hσ : ∀ (L : SimplexCategoryᵒᵖ)
      (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L),
      (stdSimplex.objEquiv e).toOrderHom a = 0 → leg σ p ∈ (factorPart E _).obj L)
    (hE : (stdSimplex.objEquiv e).toOrderHom a = 1 → ∀ L,
      constSimplex (G a).hom L ∈ (factorPart E (G a).obj).obj L) {L : SimplexCategoryᵒᵖ}
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L) :
    leg (chainContract G σ e hG h) p ∈ (factorPart E _).obj L := by
  have hl := lifts_chainCorner hG h
  let f := hl.app (a := a.castSucc) (b := Fin.last _) p
  refine (mem_of_heq (P := factorPart E) (f' := castHom rfl
    ((congrArg Arrow.obj chainCorner_last).trans
      (base_obj_of_eq_last σ (overVertex.collapseExtend_last _))) f) rfl
    ((leg_heq _ p).trans (castHom_heq _ _ _).symm)).2 ?_
  have hspec := hl.app_spec (a := a.castSucc) (b := Fin.last _) p
  let φ := collapseAt (stdSimplex.objEquiv e)
  let q : SimplicialNerve.HornFilling.Chain.{v} (φ a.castSucc) (φ (Fin.last _)) L :=
    ((SimplicialThickening.functor φ.uliftMap).map (pt _) (pt _)).app L p
  have key : ∀ {A B : C} (D : Arrow A) (hB : B = point y) {D' : Arrow B} (_ : D' = Arrow.refl B)
      (eo : D'.obj = point y) (u : (SimplicialCategory.sHom A B).obj L)
      (f : (SimplicialCategory.sHom D.obj D'.obj).obj L),
      sComp f (constSimplex D'.hom L) = sComp (constSimplex D.hom L) u →
      castHom rfl eo f = castHom rfl hB (sComp (constSimplex D.hom L) u) := by
    intro A B D hB D' hD' eo u f hf
    subst hD' hB
    have hf' : f = sComp (constSimplex D.hom L) u :=
      ((sComp_id f).symm.trans (congrArg (sComp f) (constSimplex_id _ L)).symm).trans hf
    subst hf'
    rfl
  rw [key (chainCorner G σ e a.castSucc)
    (base_obj_of_eq_last σ (overVertex.collapseExtend_last _)) chainCorner_last _ _ f hspec]
  have key₀ : ∀ {A B : C} (hA : A = point y) (hB : B = point y) {D : Arrow A}
      {E' : Arrow (point y)} (_ : D ≍ E'),
      constSimplex E'.hom L ∈ (factorPart E E'.obj).obj L →
      ∀ (u : (SimplicialCategory.sHom A B).obj L), u ≍ sId A L →
      castHom rfl hB (sComp (constSimplex D.hom L) u) ∈ (factorPart E D.obj).obj L := by
    intro A B hA hB D E' hD hmem u hu
    subst hA hB
    obtain rfl := eq_of_heq hD
    obtain rfl := eq_of_heq hu
    show sComp _ (sId _ L) ∈ _
    rwa [sComp_id]
  have key₁ : ∀ {A B : C} (hB : B = point y) (u : (SimplicialCategory.sHom A B).obj L)
      {D : Arrow A} (_ : D = Arrow.refl A) (u' : (SimplicialCategory.sHom A (point y)).obj L),
      u ≍ u' → u' ∈ (factorPart E A).obj L →
      castHom rfl hB (sComp (constSimplex D.hom L) u) ∈ (factorPart E D.obj).obj L := by
    intro A B hB u D hD u' huu' hu'
    subst hD hB
    obtain rfl := eq_of_heq huu'
    show sComp (constSimplex (𝟙 _) L) u ∈ _
    rw [constSimplex_id, sId_comp]
    exact hu'
  obtain ⟨ht, hca⟩ | ⟨ht, hca⟩ := collapseExtend_castSucc_or.{max w v} e a
  · obtain ⟨q', hq'⟩ := value_heq_leg_of_eq σ (overVertex.collapseExtend_last _) q
    refine key₁ _ _ (chainCorner_fixed fun h ↦ (Fin.castSucc_lt_last a).ne (hca.symm.trans h))
      (leg σ q') (hq'.trans HEq.rfl) ?_
    have : ∀ {c : Fin (m.unop.len + 1 + 1)} (_ : c = a.castSucc)
        (r : SimplicialNerve.HornFilling.Chain.{v} c (Fin.last _) L),
        leg σ r ∈ (factorPart E _).obj L := by
      rintro c rfl r
      exact hσ L r ht
    exact this hca q'
  · refine key₀ (base_obj_of_eq_last σ hca) _ (chainCorner_moved hca) (hE ht L) _ ?_
    have : ∀ {c c' : Fin (m.unop.len + 1 + 1)} (_ : c = c')
        (r : SimplicialNerve.HornFilling.Chain.{v} c c' L),
        value σ.1 r ≍ sId (σ.1.obj (pt c)) L := by
      rintro c _ rfl r
      exact heq_of_eq (value_self σ.1 r)
    exact this (hca.trans (overVertex.collapseExtend_last _).symm) q

/-- The contracted simplex lands in the image of an arrow through which the moved arrows factor
and the unmoved values to the last vertex do. -/
theorem chainContract_mem_landing {E : Arrow (point y)} (hG : IsArrowChain G)
    (h : FactorsChain G σ e)
    (hσ : ∀ (a : Fin (m.unop.len + 1)) (L : SimplexCategoryᵒᵖ)
      (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L),
      (stdSimplex.objEquiv e).toOrderHom a = 0 → leg σ p ∈ (factorPart E _).obj L)
    (hE : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 1 → ∀ L,
      constSimplex (G a).hom L ∈ (factorPart E (G a).obj).obj L) :
    chainContract G σ e hG h ∈ (landing (factorPart E)).obj m :=
  fun a _ p ↦ leg_chainContract_mem hG h a (hσ a) (hE a) p

theorem Arrow.obj_eq_of_heq {A A' : C} (e : A = A') {D : Arrow A} {D' : Arrow A'} (h : D ≍ D') :
    D.obj = D'.obj := by
  subst e
  rw [eq_of_heq h]

/-- The contracted simplex has the sources of the arrows or the old vertices as vertices. -/
theorem chainContract_mem_fullSlice {Q : (SimplicialNerve C) _⦋0⦌ → Prop} (hG : IsArrowChain G)
    (h : FactorsChain G σ e) (hQ : ∀ a z, point z = (G a).obj → Q z)
    (hσ : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 0 →
      Q ((overVertex.forget y).app _ ((overVertex y).map (SimplexCategory.const ⦋0⦌ _ a).op σ))) :
    chainContract G σ e hG h ∈ (overVertex.fullSlice y Q).obj m := by
  intro a
  show Q _
  rw [overVertex.forget_map_const]
  obtain ⟨ht, hca⟩ | ⟨-, hca⟩ := collapseExtend_castSucc_or.{max w v} e a
  · refine (congrArg Q ?_).mpr (hσ a ht)
    rw [overVertex.forget_map_const]
    refine vertex_ext ?_
    show (chainCorner G σ e a.castSucc).obj = _
    rw [chainCorner_fixed fun h ↦ (Fin.castSucc_lt_last a).ne (hca.symm.trans h)]
    exact congrArg (fun c ↦ σ.1.obj (pt c)) hca
  · refine hQ a _ ?_
    show (chainCorner G σ e a.castSucc).obj = _
    exact Arrow.obj_eq_of_heq (base_obj_of_eq_last σ hca) (chainCorner_moved hca)

end SSet.coneSlice

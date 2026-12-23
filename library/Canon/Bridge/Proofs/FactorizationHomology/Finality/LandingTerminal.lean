import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomFibre
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal

/-!
# Slices landing in the image of an arrow

In the slice over a vertex `y` of a coherent nerve the simplices whose maps to the last vertex
factor through an arrow `g` to `y` that cancels contract onto the edge of `g`, inside every full
part containing the source of `g`.  So this part has the diagonal property.

## Main definitions

* `SSet.coneSlice.Arrow`, `SSet.coneSlice.factorPart`, `SSet.coneSlice.lift`,
  `SSet.coneSlice.contract`

## Main results

* `SSet.coneSlice.isDiagonalEquivalence_landing_factorPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CoherentNerve
open CartesianMonoidalCategory (fst snd)
open CategoryTheory.SimplicialNerve.HornFilling (pt le_of_chain)

universe w v

noncomputable section

namespace SSet.coneSlice

variable {C : Type w} [Category.{v} C] [SimplicialCategory C] {m m' L L' : SimplexCategoryᵒᵖ}

/-- An arrow to an object which cancels in composition with simplices of mapping objects. -/
structure Arrow (B : C) where
  /-- The source. -/
  obj : C
  /-- The arrow. -/
  hom : obj ⟶ B
  injective : ∀ (X : C) (L : SimplexCategoryᵒᵖ),
    Function.Injective fun f : (SimplicialCategory.sHom X obj).obj L ↦
      sComp f (constSimplex hom L)

/-- The identity as such an arrow. -/
def Arrow.refl (B : C) : Arrow B where
  obj := B
  hom := 𝟙 B
  injective _ L f f' h := by
    simpa only [constSimplex_id, sComp_id] using h

/-- An arrow to an equal object. -/
def Arrow.ofEq {B B' : C} (e : B = B') (D : Arrow B) : Arrow B' :=
  e ▸ D

theorem Arrow.ofEq_heq {B B' : C} (e : B = B') (D : Arrow B) : D.ofEq e ≍ D := by
  subst e
  rfl

theorem Arrow.ofEq_obj {B B' : C} (e : B = B') (D : Arrow B) : (D.ofEq e).obj = D.obj := by
  subst e
  rfl

/-- The maps that factor through an arrow. -/
def factorPart {B : C} (D : Arrow B) (A : C) : (SimplicialCategory.sHom A B).Subcomplex where
  obj L := {f | ∃ f', sComp f' (constSimplex D.hom L) = f}
  map {L L'} u := by
    rintro _ ⟨f', rfl⟩
    exact ⟨(SimplicialCategory.sHom A D.obj).map u f',
      ((sComp_map u f' _).trans (congrArg (sComp _) (map_constSimplex _ u))).symm⟩

variable (τ : (SimplicialNerve C).obj m)
  (D : ∀ a : Fin (m.unop.len + 1), Arrow (τ.obj (pt a)))

/-- The values of a simplex factor through arrows to its objects. -/
def Lifts : Prop :=
  ∀ (a b : Fin (m.unop.len + 1)) (L : SimplexCategoryᵒᵖ)
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L),
    sComp (constSimplex (D a).hom L) (value τ p) ∈ (factorPart (D b) (D a).obj).obj L

variable {τ D}

/-- The factored value on a chain of paths. -/
def Lifts.app (h : Lifts τ D) {a b : Fin (m.unop.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L) :
    (SimplicialCategory.sHom (D a).obj (D b).obj).obj L :=
  (h a b L p).choose

theorem Lifts.app_spec (h : Lifts τ D) {a b : Fin (m.unop.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L) :
    sComp (h.app p) (constSimplex (D b).hom L) =
      sComp (constSimplex (D a).hom L) (value τ p) :=
  (h a b L p).choose_spec

theorem Lifts.eq_app (h : Lifts τ D) {a b : Fin (m.unop.len + 1)}
    {p : SimplicialNerve.HornFilling.Chain.{v} a b L}
    {f : (SimplicialCategory.sHom (D a).obj (D b).obj).obj L}
    (hf : sComp f (constSimplex (D b).hom L) = sComp (constSimplex (D a).hom L) (value τ p)) :
    f = h.app p :=
  (D b).injective _ L (hf.trans (h.app_spec p).symm)

/-- The simplex on the sources of arrows which they carry to a simplex. -/
def lift (τ : (SimplicialNerve C).obj m) (D : ∀ a : Fin (m.unop.len + 1), Arrow (τ.obj (pt a)))
    (h : Lifts τ D) : (SimplicialNerve C).obj m :=
  (show Diagram fun a : ULift.{v} (Fin (m.unop.len + 1)) ↦ (D a.down).obj from
  { app := fun a b L p ↦ h.app (a := a.down) (b := b.down) p
    app_map := fun a b L L' u p ↦ by
      refine (h.eq_app ?_).symm
      rw [← map_constSimplex (D b.down).hom u, ← sComp_map, h.app_spec, sComp_map,
        map_constSimplex]
      exact congrArg (sComp _) (NatTrans.naturality_apply (τ.map _ _) u p).symm
    app_id := fun a L ↦ by
      refine (h.eq_app ?_).symm
      rw [sId_comp]
      exact ((congrArg (sComp _) (value_self τ _)).trans (sComp_id _)).symm
    app_comp := fun a c b L p q ↦ by
      refine (h.eq_app ?_).symm
      rw [sComp_assoc, h.app_spec, ← sComp_assoc, h.app_spec, sComp_assoc]
      exact congrArg (sComp _) (value_concat τ p q).symm }).toFunctor

theorem lift_congr {τ' : (SimplicialNerve C).obj m}
    {D' : ∀ a : Fin (m.unop.len + 1), Arrow (τ'.obj (pt a))} (e : τ = τ')
    (hD : ∀ a, D a ≍ D' a) (h : Lifts τ D) (h' : Lifts τ' D') :
    lift τ D h = lift τ' D' h' := by
  subst e
  obtain rfl : D = D' := funext fun a ↦ eq_of_heq (hD a)
  rfl

theorem Lifts.restrict (g : m ⟶ m') (h : Lifts τ D) :
    Lifts ((SimplicialNerve C).map g τ) fun a ↦ D (g.unop.toOrderHom a) :=
  fun a b L p ↦ h _ _ L
    (((SimplicialThickening.functor g.unop.toOrderHom.uliftMap).map (pt a) (pt b)).app L p)

theorem map_lift (g : m ⟶ m') (h : Lifts τ D) :
    (SimplicialNerve C).map g (lift τ D h) =
      lift ((SimplicialNerve C).map g τ) (fun a ↦ D (g.unop.toOrderHom a)) (h.restrict g) :=
  simplex_ext (fun _ ↦ rfl) fun _ _ _ _ ↦
    heq_of_eq ((h.restrict g).eq_app (h.app_spec _))

theorem lift_refl (hD : ∀ a, D a = Arrow.refl _) (h : Lifts τ D) : lift τ D h = τ := by
  obtain rfl : D = fun a ↦ Arrow.refl _ := funext hD
  refine simplex_ext (fun _ ↦ rfl) fun a b L p ↦ heq_of_eq ?_
  refine ((sComp_id (h.app p)).symm.trans ?_).trans (sId_comp (value τ p))
  exact ((congrArg (sComp (h.app p)) (constSimplex_id _ L)).symm.trans (h.app_spec p)).trans
    (congrArg (sComp · (value τ p)) (constSimplex_id _ L))

variable {y : (SimplicialNerve C) _⦋0⦌} (G : Arrow (point y))

/-- The simplex of the slice in the cylinder at a time. -/
abbrev base (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m) :
    (SimplicialNerve C).obj (op ⦋m.unop.len + 1⦌) :=
  ((overVertex.collapse y).app m (σ, e)).1

theorem base_obj_of_eq_last (σ : (overVertex y).obj m) {e : (Δ[1] : SSet.{max w v}).obj m}
    {b : Fin (m.unop.len + 1 + 1)}
    (hb : (overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom b = Fin.last _) :
    (base σ e).obj (pt b) = point y :=
  (congrArg (fun c ↦ σ.1.obj (pt c)) hb).trans (last_obj σ)

open Classical in
/-- The arrow at the vertices moved to the last one, identities elsewhere. -/
def corner (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m)
    (b : Fin (m.unop.len + 1 + 1)) : Arrow ((base σ e).obj (pt b)) :=
  if h : b ≠ Fin.last _ ∧
      (overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom b = Fin.last _ then
    G.ofEq (base_obj_of_eq_last σ h.2).symm
  else Arrow.refl _

theorem corner_heq (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m)
    {b : Fin (m.unop.len + 1 + 1)} (hb : b ≠ Fin.last _)
    (hφ : (overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom b = Fin.last _) :
    corner G σ e b ≍ G :=
  (heq_of_eq (dif_pos ⟨hb, hφ⟩)).trans (Arrow.ofEq_heq _ _)

theorem corner_eq_refl (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m)
    {b : Fin (m.unop.len + 1 + 1)} (hb : ¬(b ≠ Fin.last _ ∧
      (overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom b = Fin.last _)) :
    corner G σ e b = Arrow.refl _ :=
  dif_neg hb

/-- The simplices whose maps to the last vertex factor through the arrow before a time. -/
def FactorsBefore (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m) : Prop :=
  ∀ (a : Fin (m.unop.len + 1)) (L : SimplexCategoryᵒᵖ)
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L),
    (stdSimplex.objEquiv e).toOrderHom a = 0 → leg σ p ∈ (factorPart G _).obj L

variable {G}

theorem value_heq_leg_of_eq (σ : (overVertex y).obj m) {c c' : Fin (m.unop.len + 1 + 1)}
    (hc' : c' = Fin.last _) (q : SimplicialNerve.HornFilling.Chain.{v} c c' L) :
    ∃ q' : SimplicialNerve.HornFilling.Chain.{v} c (Fin.last _) L, value σ.1 q ≍ leg σ q' := by
  subst hc'
  exact ⟨q, (leg_heq σ q).symm⟩

/-- What factors through an arrow does so from and to equal objects. -/
theorem mem_factorPart_of_heq {A B : C} (eB : B = point y) {D : Arrow B} (hD : D ≍ G)
    {f : (SimplicialCategory.sHom A B).obj L} {f' : (SimplicialCategory.sHom A (point y)).obj L}
    (hf : f ≍ f') : f ∈ (factorPart D A).obj L ↔ f' ∈ (factorPart G A).obj L := by
  subst eB
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hf
  rfl

theorem sId_mem_factorPart {A B : C} (eA : A = B) {D : Arrow A} {D' : Arrow B} (hD : D ≍ D')
    {f : (SimplicialCategory.sHom A B).obj L} (hf : f ≍ sId A L) :
    sComp (constSimplex D.hom L) f ∈ (factorPart D' D.obj).obj L := by
  subst eA
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hf
  exact ⟨sId _ L, (sId_comp _).trans (sComp_id _).symm⟩

theorem lifts_corner {σ : (overVertex y).obj m} {e : (Δ[1] : SSet.{max w v}).obj m}
    (h : FactorsBefore G σ e) : Lifts (m := op ⦋m.unop.len + 1⦌) (base σ e) (corner G σ e) := by
  intro a b L p
  let φ := (overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom
  by_cases hb : b ≠ Fin.last _ ∧ φ b = Fin.last _
  · rw [show corner G σ e b = G.ofEq (base_obj_of_eq_last σ hb.2).symm from dif_pos hb]
    by_cases ha : a ≠ Fin.last _ ∧ φ a = Fin.last _
    · rw [show corner G σ e a = G.ofEq (base_obj_of_eq_last σ ha.2).symm from dif_pos ha]
      refine sId_mem_factorPart ((base_obj_of_eq_last σ ha.2).trans
        (base_obj_of_eq_last σ hb.2).symm) ((Arrow.ofEq_heq _ _).trans (Arrow.ofEq_heq _ _).symm) ?_
      let q : SimplicialNerve.HornFilling.Chain.{v} (φ a) (φ b) L :=
        ((SimplicialThickening.functor φ.uliftMap).map (pt a) (pt b)).app L p
      show value σ.1 q ≍ _
      have key : ∀ {c c' : Fin (m.unop.len + 1 + 1)} (_ : c = c')
          (q : SimplicialNerve.HornFilling.Chain.{v} c c' L),
          value σ.1 q ≍ sId (σ.1.obj (pt c)) L := by
        rintro c _ rfl q
        exact heq_of_eq (value_self σ.1 q)
      exact key (ha.2.trans hb.2.symm) q
    · rw [show corner G σ e a = Arrow.refl _ from dif_neg ha]
      refine Set.mem_of_eq_of_mem
        ((congrArg (sComp · _) (constSimplex_id _ L)).trans (sId_comp _)) ?_
      have ha' : a ≠ Fin.last _ := fun e' ↦
        hb.1 (le_antisymm (Fin.le_last _) (e' ▸ le_of_chain p))
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 ha'
      have hφ : φ a.castSucc ≠ Fin.last _ := fun e' ↦ ha ⟨ha', e'⟩
      have ht : (stdSimplex.objEquiv e).toOrderHom a = 0 := by
        by_contra ht
        exact hφ ((overVertex.collapseExtend_castSucc _ a).trans (if_neg ht))
      have hca : φ a.castSucc = a.castSucc :=
        (overVertex.collapseExtend_castSucc _ a).trans (if_pos ht)
      obtain ⟨q', hq'⟩ := value_heq_leg_of_eq σ hb.2
        (((SimplicialThickening.functor φ.uliftMap).map (pt a.castSucc) (pt b)).app L p)
      refine (mem_factorPart_of_heq (base_obj_of_eq_last σ hb.2) (Arrow.ofEq_heq _ _) hq').2 ?_
      have key : ∀ {c : Fin (m.unop.len + 1 + 1)} (_ : c = a.castSucc)
          (q : SimplicialNerve.HornFilling.Chain.{v} c (Fin.last _) L),
          leg σ q ∈ (factorPart G _).obj L := by
        rintro c rfl q
        exact h a L q ht
      exact key hca q'
  · rw [show corner G σ e b = Arrow.refl _ from dif_neg hb]
    exact ⟨sComp (constSimplex (corner G σ e a).hom L) (value (base σ e) p),
      (congrArg (sComp _) (constSimplex_id _ L)).trans (sComp_id _)⟩

theorem corner_last (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m) :
    corner G σ e (Fin.last _) = Arrow.refl _ :=
  dif_neg fun h ↦ h.1 rfl

/-- The simplex running from the vertices before a time through the source of the arrow. -/
def contract (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m)
    (h : FactorsBefore G σ e) : (overVertex y).obj m :=
  ⟨lift (m := op ⦋m.unop.len + 1⦌) (base σ e) (corner G σ e) (lifts_corner h), vertex_ext <|
    (congrArg Arrow.obj (corner_last σ e)).trans
      (base_obj_of_eq_last σ (overVertex.collapseExtend_last _))⟩

theorem base_map (g : m ⟶ m') (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m) :
    (SimplicialNerve C).map (overVertex.extendLast g.unop).op (base σ e) =
      base ((overVertex y).map g σ) ((Δ[1] : SSet.{max w v}).map g e) := by
  show (SimplicialNerve C).map _ ((SimplicialNerve C).map _ σ.1) =
    (SimplicialNerve C).map _ ((SimplicialNerve C).map _ σ.1)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  exact congrArg (fun f ↦ (SimplicialNerve C).map (Quiver.Hom.op f) σ.1)
    (overVertex.extendLast_comp_collapseExtend g.unop (stdSimplex.objEquiv e))

theorem map_contract (g : m ⟶ m') (σ : (overVertex y).obj m)
    (e : (Δ[1] : SSet.{max w v}).obj m) (h : FactorsBefore G σ e)
    (h' : FactorsBefore G ((overVertex y).map g σ) ((Δ[1] : SSet.{max w v}).map g e)) :
    (overVertex y).map g (contract σ e h) =
      contract ((overVertex y).map g σ) ((Δ[1] : SSet.{max w v}).map g e) h' := by
  refine Subtype.ext ((map_lift (overVertex.extendLast g.unop).op _).trans ?_)
  refine lift_congr (base_map g σ e) (fun a ↦ ?_) _ _
  let φ := (overVertex.extendLast g.unop).toOrderHom
  have hiff : (φ a ≠ Fin.last _ ∧
      (overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom (φ a) = Fin.last _) ↔
      (a ≠ Fin.last _ ∧ (overVertex.collapseExtend (stdSimplex.objEquiv
        ((Δ[1] : SSet.{max w v}).map g e))).toOrderHom a = Fin.last _) := by
    induction a using Fin.lastCases with
    | last => exact iff_of_false (fun h ↦ h.1 (overVertex.extendLast_last g.unop)) fun h ↦ h.1 rfl
    | cast a =>
      show ((overVertex.extendLast g.unop).toOrderHom a.castSucc ≠ _ ∧ _) ↔ _
      simp only [φ]
      rw [overVertex.extendLast_castSucc, overVertex.collapseExtend_castSucc,
        overVertex.collapseExtend_castSucc]
      show (_ ∧ (if (stdSimplex.objEquiv e).toOrderHom (g.unop.toOrderHom a) = 0 then _ else _) =
        _) ↔ (_ ∧ (if (stdSimplex.objEquiv e).toOrderHom (g.unop.toOrderHom a) = 0 then _ else _) =
        _)
      split_ifs <;> simp [(Fin.castSucc_lt_last _).ne]
  show corner G σ e (φ a) ≍ corner G _ _ a
  have hobj : (base σ e).obj (pt (φ a)) =
      (base ((overVertex y).map g σ) ((Δ[1] : SSet.{max w v}).map g e)).obj (pt a) :=
    congrArg (fun z : (SimplicialNerve C).obj (op ⦋m'.unop.len + 1⦌) ↦ z.obj (pt a))
      (base_map g σ e)
  by_cases hc : φ a ≠ Fin.last _ ∧
      (overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom (φ a) = Fin.last _
  · exact (corner_heq G σ e hc.1 hc.2).trans
      (corner_heq G _ _ (hiff.1 hc).1 (hiff.1 hc).2).symm
  · exact (heq_of_eq (corner_eq_refl G σ e hc)).trans ((congr_arg_heq Arrow.refl hobj).trans
      (heq_of_eq (corner_eq_refl G _ _ (mt hiff.2 hc))).symm)

/-- The contracted simplices land in the image of the arrow. -/
theorem contract_mem_landing (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m)
    (h : FactorsBefore G σ e) : contract σ e h ∈ (landing (factorPart G)).obj m := by
  intro a L p
  have hl := lifts_corner h
  let f := hl.app (a := a.castSucc) (b := Fin.last _) p
  refine (mem_of_heq (P := factorPart G) (f' := castHom rfl
    ((congrArg Arrow.obj (corner_last σ e)).trans
      (base_obj_of_eq_last σ (overVertex.collapseExtend_last _))) f) rfl
    ((leg_heq _ p).trans (castHom_heq _ _ _).symm)).2 ?_
  have hspec := hl.app_spec (a := a.castSucc) (b := Fin.last _) p
  let φ := (overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom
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
      ((sComp_id f).symm.trans (congrArg (sComp f) (constSimplex_id _ L).symm)).trans hf
    subst hf'
    rfl
  rw [key (corner G σ e a.castSucc) (base_obj_of_eq_last σ (overVertex.collapseExtend_last _))
    (corner_last σ e) _ _ f hspec]
  have key₀ : ∀ {A B : C} (hA : A = point y) (hB : B = point y) {D : Arrow A} (_ : D ≍ G)
      (u : (SimplicialCategory.sHom A B).obj L), u ≍ sId A L →
      castHom rfl hB (sComp (constSimplex D.hom L) u) ∈ (factorPart G D.obj).obj L := by
    intro A B hA hB D hD u hu
    subst hA hB
    obtain rfl := eq_of_heq hD
    obtain rfl := eq_of_heq hu
    exact ⟨sId _ L, (sId_comp _).trans (sComp_id _).symm⟩
  have key₁ : ∀ {A B : C} (hB : B = point y) (u : (SimplicialCategory.sHom A B).obj L)
      {D : Arrow A} (_ : D = Arrow.refl A) (u' : (SimplicialCategory.sHom A (point y)).obj L),
      u ≍ u' → u' ∈ (factorPart G A).obj L →
      castHom rfl hB (sComp (constSimplex D.hom L) u) ∈ (factorPart G D.obj).obj L := by
    intro A B hB u D hD u' huu' hu'
    subst hD hB
    obtain rfl := eq_of_heq huu'
    show sComp (constSimplex (𝟙 _) L) u ∈ _
    rw [constSimplex_id, sId_comp]
    exact hu'
  by_cases ht : (stdSimplex.objEquiv e).toOrderHom a = 0
  · have hca : φ a.castSucc = a.castSucc :=
      (overVertex.collapseExtend_castSucc _ a).trans (if_pos ht)
    obtain ⟨q', hq'⟩ := value_heq_leg_of_eq σ (overVertex.collapseExtend_last _) q
    refine key₁ _ _ (dif_neg fun h ↦ (Fin.castSucc_lt_last a).ne (hca.symm.trans h.2)) (leg σ q')
      (hq'.trans HEq.rfl) ?_
    have : ∀ {c : Fin (m.unop.len + 1 + 1)} (_ : c = a.castSucc)
        (r : SimplicialNerve.HornFilling.Chain.{v} c (Fin.last _) L),
        leg σ r ∈ (factorPart G _).obj L := by
      rintro c rfl r
      exact h a L r ht
    exact this hca q'
  · have hca : φ a.castSucc = Fin.last _ :=
      (overVertex.collapseExtend_castSucc _ a).trans (if_neg ht)
    refine key₀ (base_obj_of_eq_last σ hca) _
      (corner_heq G σ e (Fin.castSucc_lt_last a).ne hca) _ ?_
    have : ∀ {c c' : Fin (m.unop.len + 1 + 1)} (_ : c = c')
        (r : SimplicialNerve.HornFilling.Chain.{v} c c' L),
        value σ.1 r ≍ sId (σ.1.obj (pt c)) L := by
      rintro c _ rfl r
      exact heq_of_eq (value_self σ.1 r)
    exact this (hca.trans (overVertex.collapseExtend_last _).symm) q

theorem contract_zero (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m)
    (h : FactorsBefore G σ e) (he : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 0) :
    contract σ e h = σ := by
  refine Subtype.ext ((lift_refl (fun b ↦ ?_) _).trans ?_)
  · refine dif_neg fun hb ↦ ?_
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 hb.1
    exact (Fin.castSucc_lt_last a).ne
      (((overVertex.collapseExtend_castSucc _ a).trans (if_pos (he a))).symm.trans hb.2)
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

variable (G) (Q : (SimplicialNerve C) _⦋0⦌ → Prop)

/-- The time `1`. -/
abbrev oneTime.{u} (m : SimplexCategoryᵒᵖ) : (Δ[1] : SSet.{u}).obj m :=
  stdSimplex.objEquiv.{u}.symm (SimplexCategory.const _ _ 1)

theorem factorsBefore_oneTime (σ : (overVertex y).obj m) :
    FactorsBefore G σ (oneTime.{max w v} m) :=
  fun a L p ht ↦ absurd ht (by simp [oneTime])

/-- The edge of the arrow, as a vertex of the slice. -/
def arrowVertex : (overVertex y) _⦋0⦌ :=
  contract (overVertex.idVertex y) (oneTime.{max w v} (op ⦋0⦌)) (factorsBefore_oneTime G _)

/-- At time `1` every simplex is contracted to the edge of the arrow. -/
theorem contract_one (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m)
    (h : FactorsBefore G σ e) (he : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 1) :
    contract σ e h =
      (overVertex y).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (arrowVertex G) := by
  obtain rfl : e = oneTime.{max w v} m := stdSimplex.objEquiv.injective <| by
    rw [Equiv.apply_symm_apply]
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext he))
  have h' : FactorsBefore G ((overVertex y).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      (overVertex.idVertex y)) ((Δ[1] : SSet.{max w v}).map
      (SimplexCategory.const m.unop ⦋0⦌ 0).op (oneTime.{max w v} (op ⦋0⦌))) := fun a L p ht ↦
    absurd ht (by
      show ¬((stdSimplex.objEquiv (oneTime.{max w v} (op ⦋0⦌))).toOrderHom 0 = 0)
      simp [oneTime])
  rw [arrowVertex, map_contract (h' := h')]
  let g : op ⦋0⦌ ⟶ m := (SimplexCategory.const m.unop ⦋0⦌ 0).op
  have hb : (overVertex.collapse y).app m (σ, oneTime.{max w v} m) = (overVertex.collapse y).app m
      ((overVertex y).map g (overVertex.idVertex y),
        (Δ[1] : SSet.{max w v}).map g (oneTime.{max w v} (op ⦋0⦌))) :=
    (overVertex.collapse_app_one y σ _ fun i ↦ by simp [oneTime]).trans
      (overVertex.collapse_app_one y _ _ fun i ↦ by
        show (stdSimplex.objEquiv (oneTime.{max w v} (op ⦋0⦌))).toOrderHom 0 = 1
        simp [oneTime]).symm
  refine Subtype.ext (lift_congr (congrArg Subtype.val hb) (fun b ↦ ?_) _ _)
  by_cases hbl : b = Fin.last _
  · subst hbl
    rw [corner_last, corner_last]
    exact congr_arg_heq Arrow.refl (congrArg (fun z : (overVertex y).obj m ↦ z.1.obj (pt _)) hb)
  · obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 hbl
    refine (corner_heq G _ _ (Fin.castSucc_lt_last a).ne ?_).trans
      (corner_heq G _ _ (Fin.castSucc_lt_last a).ne ?_).symm
    all_goals
      refine (overVertex.collapseExtend_castSucc _ a).trans (if_neg ?_)
      show ¬((stdSimplex.objEquiv (oneTime.{max w v} (op ⦋0⦌))).toOrderHom 0 = 0)
      simp [oneTime]

/-- The part of the slice landing in the image of the arrow. -/
abbrev arrowPart : (overVertex y).Subcomplex :=
  landing (factorPart G) ⊓ overVertex.fullSlice y Q

variable {Q} (hQ : ∀ z, point z = G.obj → Q z)

include hQ in
theorem contract_mem (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m)
    (h : FactorsBefore G σ e)
    (hσ : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 0 →
      Q ((overVertex.forget y).app _ ((overVertex y).map (SimplexCategory.const ⦋0⦌ _ a).op σ))) :
    contract σ e h ∈ (arrowPart G Q).obj m := by
  refine ⟨contract_mem_landing σ e h, fun a ↦ ?_⟩
  show Q _
  rw [overVertex.forget_map_const]
  show Q ((SimplicialNerve C).map _ (contract σ e h).1)
  by_cases ht : (stdSimplex.objEquiv e).toOrderHom a = 0
  · have e' := (overVertex.collapseExtend_castSucc (stdSimplex.objEquiv e) a).trans (if_pos ht)
    refine (congrArg Q ?_).mpr (hσ a ht)
    rw [overVertex.forget_map_const]
    refine vertex_ext ?_
    show (corner G σ e a.castSucc).obj = _
    rw [show corner G σ e a.castSucc = Arrow.refl _ from
      dif_neg fun h ↦ (Fin.castSucc_lt_last a).ne (e'.symm.trans h.2)]
    exact congrArg (fun c ↦ σ.1.obj (pt c)) e'
  · refine hQ _ ?_
    show (corner G σ e a.castSucc).obj = _
    rw [show corner G σ e a.castSucc = G.ofEq _ from dif_pos ⟨(Fin.castSucc_lt_last a).ne,
      (overVertex.collapseExtend_castSucc _ a).trans (if_neg ht)⟩]
    exact Arrow.ofEq_obj _ _

theorem obj_eq_of_heq {A : C} (eA : A = point y) {D : Arrow A} (hD : D ≍ G) : D.obj = G.obj := by
  subst eA
  rw [eq_of_heq hD]

theorem heq_of_refl_refl {A B : C} {D : Arrow A} {D' : Arrow B} (hD : D = Arrow.refl A)
    (hD' : D' = Arrow.refl B) {f : (SimplicialCategory.sHom D.obj D'.obj).obj L}
    {u : (SimplicialCategory.sHom A B).obj L}
    (h : sComp f (constSimplex D'.hom L) = sComp (constSimplex D.hom L) u) : f ≍ u := by
  subst hD hD'
  exact heq_of_eq (((sComp_id f).symm.trans (((congrArg (sComp f) (constSimplex_id _ L)).symm.trans
    h).trans (congrArg (sComp · u) (constSimplex_id _ L)))).trans (sId_comp u))

theorem heq_sId_of_refl {A B : C} {D : Arrow A} (hD : D = Arrow.refl A) (eA : A = G.obj)
    (eB : B = point y) {D' : Arrow B} (hD' : D' ≍ G)
    {f : (SimplicialCategory.sHom D.obj D'.obj).obj L} {u : (SimplicialCategory.sHom A B).obj L}
    (h : sComp f (constSimplex D'.hom L) = sComp (constSimplex D.hom L) u)
    (hu : u ≍ constSimplex G.hom L) : f ≍ sId G.obj L := by
  subst hD eA eB
  obtain rfl := eq_of_heq hD'
  obtain rfl := eq_of_heq hu
  exact heq_of_eq (D'.injective _ L (h.trans (congrArg (sComp · _) (constSimplex_id _ L))))

theorem heq_sId_of_arrow {A B : C} (eA : A = point y) {D : Arrow A} (hD : D ≍ G)
    (eB : B = point y) {D' : Arrow B} (hD' : D' ≍ G)
    {f : (SimplicialCategory.sHom D.obj D'.obj).obj L} {u : (SimplicialCategory.sHom A B).obj L}
    (h : sComp f (constSimplex D'.hom L) = sComp (constSimplex D.hom L) u)
    (hu : u ≍ sId (point y) L) : f ≍ sId G.obj L := by
  subst eA eB
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hD'
  obtain rfl := eq_of_heq hu
  exact heq_of_eq (D'.injective _ L (h.trans ((sComp_id _).trans (sId_comp _).symm)))

theorem heq_constSimplex_of_arrow {A B : C} (eA : A = point y) {D : Arrow A} (hD : D ≍ G)
    (eB : B = point y) {D' : Arrow B} (hD' : D' = Arrow.refl B)
    {f : (SimplicialCategory.sHom D.obj D'.obj).obj L} {u : (SimplicialCategory.sHom A B).obj L}
    (h : sComp f (constSimplex D'.hom L) = sComp (constSimplex D.hom L) u)
    (hu : u ≍ sId (point y) L) : f ≍ constSimplex G.hom L := by
  subst eA hD' eB
  obtain rfl := eq_of_heq hD
  obtain rfl := eq_of_heq hu
  exact heq_of_eq (((sComp_id f).symm.trans ((congrArg (sComp f) (constSimplex_id _ L)).symm.trans
    h)).trans (sComp_id _))

/-- A property of the values on all chains between two vertices holds between equal ones. -/
theorem heq_value_of_eq
    {P : ∀ {A B : C}, (SimplicialCategory.sHom A B).obj L → Prop} (σ : (overVertex y).obj m)
    {c c' d d' : Fin (m.unop.len + 1 + 1)} (ec : c = d) (ec' : c' = d')
    (q : SimplicialNerve.HornFilling.Chain.{v} c c' L)
    (hP : ∀ q : SimplicialNerve.HornFilling.Chain.{v} d d' L, P (value σ.1 q)) :
    P (value σ.1 q) := by
  subst ec ec'
  exact hP q

/-- The vertices before a time are the source of the arrow, with identities between them and
the arrow to the last vertex. -/
structure IsArrowBefore (σ : (overVertex y).obj m) (e : (Δ[1] : SSet.{max w v}).obj m) : Prop where
  obj_eq : ∀ a, (stdSimplex.objEquiv e).toOrderHom a = 0 → σ.1.obj (pt a.castSucc) = G.obj
  value_eq : ∀ (a b : Fin (m.unop.len + 1)) (L : SimplexCategoryᵒᵖ)
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc b.castSucc L),
    (stdSimplex.objEquiv e).toOrderHom a = 0 → (stdSimplex.objEquiv e).toOrderHom b = 0 →
      value σ.1 p ≍ sId G.obj L
  leg_eq : ∀ (a : Fin (m.unop.len + 1)) (L : SimplexCategoryᵒᵖ)
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L),
    (stdSimplex.objEquiv e).toOrderHom a = 0 → value σ.1 p ≍ constSimplex G.hom L

theorem collapseExtend_castSucc_or.{u} (e : (Δ[1] : SSet.{u}).obj m)
    (a : Fin (m.unop.len + 1)) :
    (stdSimplex.objEquiv e).toOrderHom a = 0 ∧
        (overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom a.castSucc = a.castSucc ∨
      (stdSimplex.objEquiv e).toOrderHom a = 1 ∧
        (overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom a.castSucc = Fin.last _ := by
  rcases Fin.exists_fin_two.1 ⟨(stdSimplex.objEquiv e).toOrderHom a, rfl⟩ with h | h
  · exact Or.inl ⟨h, (overVertex.collapseExtend_castSucc _ a).trans (if_pos h)⟩
  · exact Or.inr ⟨h, (overVertex.collapseExtend_castSucc _ a).trans
      (if_neg (by rw [h]; decide))⟩

/-- The contracted simplex of one given by the arrow before a time is given by it at all
vertices. -/
theorem IsArrowBefore.contract {σ : (overVertex y).obj m} {e : (Δ[1] : SSet.{max w v}).obj m}
    (hσ : IsArrowBefore G σ e) (h : FactorsBefore G σ e) (e' : (Δ[1] : SSet.{max w v}).obj m) :
    IsArrowBefore G (SSet.coneSlice.contract σ e h) e' := by
  let φ := (overVertex.collapseExtend (stdSimplex.objEquiv e)).toOrderHom
  let hl := lifts_corner h
  have harrow : ∀ {a : Fin (m.unop.len + 1)}, φ a.castSucc = Fin.last _ →
      corner G σ e a.castSucc ≍ G := fun {a} ↦
    corner_heq G σ e (Fin.castSucc_lt_last a).ne
  have hrefl : ∀ {a : Fin (m.unop.len + 1)}, φ a.castSucc = a.castSucc →
      corner G σ e a.castSucc = Arrow.refl _ := fun {a} ha ↦
    corner_eq_refl G σ e fun hb ↦ (Fin.castSucc_lt_last a).ne (ha.symm.trans hb.2)
  have hbase : ∀ {a : Fin (m.unop.len + 1)}, φ a.castSucc = a.castSucc →
      (base σ e).obj (pt a.castSucc) = σ.1.obj (pt a.castSucc) := fun {a} ha ↦
    congrArg (fun c ↦ σ.1.obj (pt c)) ha
  have hlast : corner G σ e (Fin.last _) = Arrow.refl _ := corner_last σ e
  refine ⟨fun a _ ↦ ?_, fun a b L p _ _ ↦ ?_, fun a L p _ ↦ ?_⟩
  · show (corner G σ e a.castSucc).obj = G.obj
    obtain ⟨ha, ha'⟩ | ⟨-, ha'⟩ := collapseExtend_castSucc_or.{max w v} e a
    · exact (congrArg Arrow.obj (hrefl ha')).trans ((hbase ha').trans (hσ.obj_eq a ha))
    · exact obj_eq_of_heq G (base_obj_of_eq_last σ ha') (harrow ha')
  · show hl.app p ≍ _
    have hspec := hl.app_spec p
    obtain ⟨ha, ha'⟩ | ⟨ha, ha'⟩ := collapseExtend_castSucc_or.{max w v} e a
    · obtain ⟨hb, hb'⟩ | ⟨-, hb'⟩ := collapseExtend_castSucc_or.{max w v} e b
      · refine (heq_of_refl_refl (hrefl ha') (hrefl hb') hspec).trans ?_
        refine heq_value_of_eq (P := fun f ↦ f ≍ sId G.obj L) σ ha' hb' _ ?_
        exact fun q ↦ hσ.value_eq a b L q ha hb
      · refine heq_sId_of_refl G (hrefl ha') ((hbase ha').trans (hσ.obj_eq a ha))
          (base_obj_of_eq_last σ hb') (harrow hb') hspec ?_
        exact heq_value_of_eq (P := fun f ↦ f ≍ constSimplex G.hom L) σ ha' hb' _
          fun q ↦ hσ.leg_eq a L q ha
    · have hb' : φ b.castSucc = Fin.last _ := le_antisymm (Fin.le_last _) (ha'.symm.trans_le
        (φ.monotone (le_of_chain p)))
      refine heq_sId_of_arrow G (base_obj_of_eq_last σ ha') (harrow ha')
        (base_obj_of_eq_last σ hb') (harrow hb') hspec ?_
      exact heq_value_of_eq (P := fun f ↦ f ≍ sId (point y) L) σ ha' hb' _
        fun q ↦ (heq_of_eq (value_self σ.1 q)).trans (sId_heq (last_obj σ))
  · show hl.app p ≍ _
    have hspec := hl.app_spec p
    obtain ⟨ha, ha'⟩ | ⟨-, ha'⟩ := collapseExtend_castSucc_or.{max w v} e a
    · refine (heq_of_refl_refl (hrefl ha') hlast hspec).trans ?_
      exact heq_value_of_eq (P := fun f ↦ f ≍ constSimplex G.hom L) σ ha'
        (overVertex.collapseExtend_last _) _ fun q ↦ hσ.leg_eq a L q ha
    · refine heq_constSimplex_of_arrow G (base_obj_of_eq_last σ ha') (harrow ha')
        (base_obj_of_eq_last σ (overVertex.collapseExtend_last _)) hlast hspec ?_
      exact heq_value_of_eq (P := fun f ↦ f ≍ sId (point y) L) σ ha'
        (overVertex.collapseExtend_last _) _
        fun q ↦ (heq_of_eq (value_self σ.1 q)).trans (sId_heq (last_obj σ))

/-- A simplex given by the arrow at all vertices stays itself. -/
theorem contract_eq_self {σ : (overVertex y).obj m} (e : (Δ[1] : SSet.{max w v}).obj m)
    (hσ : ∀ e', IsArrowBefore G σ e') (h : FactorsBefore G σ e) :
    SSet.coneSlice.contract σ e h = σ := by
  let e₀ : (Δ[1] : SSet.{max w v}).obj m := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have he₀ : ∀ a, (stdSimplex.objEquiv e₀).toOrderHom a = 0 := fun a ↦ by simp [e₀]
  have hτ := (hσ e).contract G h e₀
  have hσ₀ := hσ e₀
  let τ := SSet.coneSlice.contract σ e h
  have hlast : τ.1.obj (pt (Fin.last _)) = σ.1.obj (pt (Fin.last _)) :=
    (last_obj τ).trans (last_obj σ).symm
  refine Subtype.ext (simplex_ext (fun a ↦ ?_) fun a b L p ↦ ?_)
  · induction a using Fin.lastCases with
    | last => exact hlast
    | cast a => exact (hτ.obj_eq a (he₀ a)).trans (hσ₀.obj_eq a (he₀ a)).symm
  · induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last =>
        exact (heq_of_eq (value_self τ.1 p)).trans
          ((sId_heq hlast).trans (heq_of_eq (value_self σ.1 p).symm))
      | cast a => exact (hτ.leg_eq a L p (he₀ a)).trans (hσ₀.leg_eq a L p (he₀ a)).symm
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd (le_of_chain p) (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        exact (hτ.value_eq a b L p (he₀ a) (he₀ b)).trans
          (hσ₀.value_eq a b L p (he₀ a) (he₀ b)).symm

theorem isArrowBefore_arrowVertex (e : (Δ[1] : SSet.{max w v}).obj m) :
    IsArrowBefore G
      ((overVertex y).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (arrowVertex G)) e := by
  let σ := (overVertex y).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (overVertex.idVertex y)
  rw [← contract_one G σ (oneTime.{max w v} m) (factorsBefore_oneTime G σ) fun i ↦ by
    simp [oneTime]]
  have h₁ : IsArrowBefore G σ (oneTime.{max w v} m) :=
    ⟨fun a h ↦ absurd h (by simp [oneTime]), fun a b L p h ↦ absurd h (by simp [oneTime]),
      fun a L p h ↦ absurd h (by simp [oneTime])⟩
  exact h₁.contract G _ e

include hQ in
/-- The part of the slice landing in the image of the arrow has the diagonal property. -/
theorem isDiagonalEquivalence_landing_factorPart
    [Quasicategory ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})]
    (p : (arrowPart G Q : SSet.{max w v}) ⟶
      ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})) :
    IsDiagonalEquivalence p := by
  let W := arrowPart G Q
  let k₀ : (W : SSet.{max w v}) _⦋0⦌ := ⟨arrowVertex G, contract_mem G hQ _ _ _
    fun a ha ↦ absurd ha (by simp [oneTime])⟩
  have hbefore : ∀ {m : SimplexCategoryᵒᵖ} (σ : (W : SSet.{max w v}).obj m)
      (e : (Δ[1] : SSet.{max w v}).obj m), FactorsBefore G σ.1 e :=
    fun σ e a L r _ ↦ σ.2.1 a L r
  let H : (W : SSet.{max w v}) ⊗ Δ[1] ⟶ W :=
    { app := fun m ↦ ↾fun z ↦ ⟨contract z.1.1 z.2 (hbefore z.1 z.2),
        contract_mem G hQ _ _ _ fun a _ ↦ z.1.2.2 a⟩
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        Subtype.ext (map_contract g z.1.1 z.2 (hbefore z.1 z.2)
          (hbefore ((W : SSet.{max w v}).map g z.1) _)).symm }
  let k : (Δ[0] : SSet.{max w v}) ⟶ (W : SSet.{max w v}) := yonedaEquiv.symm k₀
  have hk : ∀ {m : SimplexCategoryᵒᵖ} (z : (Δ[0] : SSet.{max w v}).obj m),
      (k.app m z).1 = (overVertex y).map (SimplexCategory.const m.unop ⦋0⦌ 0).op (arrowVertex G) :=
    fun z ↦ by
    rw [eq_of_stdSimplex_zero z (stdSimplex.objEquiv.symm (SimplexCategory.const _ ⦋0⦌ 0))]
    exact congrArg Subtype.val (yonedaEquiv_symm_app_objEquiv_symm k₀ _)
  have hr : rightAnodyne (Subcomplex.range k).ι := by
    refine rightAnodyne_of_deformation _ H ?_ ?_
    · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
      exact contract_zero z.1 _ (hbefore z _) fun a ↦ rfl
    · rintro m ⟨σ, e⟩ hz
      obtain ⟨-, he⟩ | ⟨⟨z, hz⟩, -⟩ := hz
      · refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), Subtype.ext ?_⟩
        refine (hk _).trans (contract_one G σ.1 e (hbefore σ e) fun i ↦ ?_).symm
        by_contra hne
        refine he (Set.eq_univ_of_forall fun j ↦ ?_)
        fin_cases j
        · exact Or.inl ⟨i, ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right hne).trans rfl⟩
        · exact Or.inr rfl
      · refine ⟨z, Subtype.ext ?_⟩
        subst hz
        refine (hk z).trans ?_
        have : contract (k.app m z).1 e (hbefore (k.app m z) e) = (overVertex y).map
            (SimplexCategory.const m.unop ⦋0⦌ 0).op (arrowVertex G) := by
          rw [contract_eq_self G e (fun e' ↦ (hk z).symm ▸ isArrowBefore_arrowVertex G e')
            (hbefore (k.app m z) e)]
          exact hk z
        exact this.symm
  have : Mono k := stdSimplex.isTerminalObj₀.mono_from _
  refine IsDiagonalEquivalence.of_rightAnodyne_point (k := k) ?_
  have : IsIso (Subcomplex.toRange k) := inferInstance
  exact (rightAnodyne.cancel_left_of_respectsIso (Subcomplex.toRange k) _).2 hr

end SSet.coneSlice

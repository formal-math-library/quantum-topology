import Canon.Bridge.Proofs.FactorizationHomology.Finality.LandingTerminal

/-!
# The part of a slice landing in an arrow is the slice over its source

An arrow `g : A ⟶ B` that cancels identifies the simplices of the slice over `B` whose maps to
the last vertex factor through it with the slice over `A`, compatibly with the projections.

## Main definitions

* `SSet.coneSlice.toSource`

## Main results

* `SSet.coneSlice.isIso_toSource`, `SSet.coneSlice.toSource_forget`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CoherentNerve
open CategoryTheory.SimplicialNerve.HornFilling (pt le_of_chain concat chain_self_eq)

universe w v

noncomputable section

namespace SSet.coneSlice

variable {C : Type w} [Category.{v} C] [SimplicialCategory C] {m m' L L' : SimplexCategoryᵒᵖ}
  {y x : (SimplicialNerve C) _⦋0⦌} (G : Arrow (point y))

open Classical in
/-- The arrow at the last vertex, identities elsewhere. -/
def lastCorner (σ : (overVertex y).obj m) (b : Fin (m.unop.len + 1 + 1)) :
    Arrow (σ.1.obj (pt b)) :=
  if h : b = Fin.last _ then G.ofEq ((last_obj σ).symm.trans (by rw [h])) else Arrow.refl _

theorem lastCorner_last (σ : (overVertex y).obj m) : lastCorner G σ (Fin.last _) ≍ G :=
  (heq_of_eq (dif_pos rfl)).trans (Arrow.ofEq_heq _ _)

theorem lastCorner_castSucc (σ : (overVertex y).obj m) (b : Fin (m.unop.len + 1)) :
    lastCorner G σ b.castSucc = Arrow.refl _ :=
  dif_neg (Fin.castSucc_lt_last b).ne

theorem lifts_lastCorner {σ : (overVertex y).obj m}
    (hσ : σ ∈ (landing (factorPart G)).obj m) :
    Lifts (m := op ⦋m.unop.len + 1⦌) σ.1 (lastCorner G σ) := by
  intro a b L p
  induction b using Fin.lastCases with
  | cast b =>
    rw [lastCorner_castSucc]
    exact ⟨sComp (constSimplex (lastCorner G σ a).hom L) (value σ.1 p),
      (congrArg (sComp _) (constSimplex_id _ L)).trans (sComp_id _)⟩
  | last =>
    induction a using Fin.lastCases with
    | last =>
      exact sId_mem_factorPart rfl HEq.rfl (heq_of_eq (value_self σ.1 p))
    | cast a =>
      rw [lastCorner_castSucc]
      refine Set.mem_of_eq_of_mem
        ((congrArg (sComp · _) (constSimplex_id _ L)).trans (sId_comp _)) ?_
      exact (mem_factorPart_of_heq (last_obj σ) (lastCorner_last G σ) (leg_heq σ p).symm).2
        (hσ a L p)

theorem lastCorner_obj_last (σ : (overVertex y).obj m) :
    (lastCorner G σ (Fin.last _)).obj = G.obj :=
  obj_eq_of_heq G (last_obj σ) (lastCorner_last G σ)

variable (hx : point x = G.obj)

/-- A simplex factoring through the arrow as one of the slice over its source. -/
def toSource : (landing (factorPart G) : SSet.{max w v}) ⟶ overVertex x where
  app m := ↾fun σ ↦ ⟨lift (m := op ⦋m.unop.len + 1⦌) σ.1.1 (lastCorner G σ.1)
    (lifts_lastCorner G σ.2), vertex_ext ((lastCorner_obj_last G σ.1).trans hx.symm)⟩
  naturality {m m'} g := by
    refine ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext ?_
    refine Eq.symm ((map_lift (overVertex.extendLast g.unop).op _).trans ?_)
    refine lift_congr rfl (fun b ↦ ?_) _ _
    show lastCorner G σ.1 ((overVertex.extendLast g.unop).toOrderHom b) ≍
      lastCorner G ((overVertex y).map g σ.1) b
    induction b using Fin.lastCases with
    | last =>
      refine HEq.trans ?_ (lastCorner_last G _).symm
      have : ∀ c, c = Fin.last _ → lastCorner G σ.1 c ≍ G := by
        rintro c rfl
        exact lastCorner_last G σ.1
      exact this _ (overVertex.extendLast_last g.unop)
    | cast b =>
      rw [lastCorner_castSucc]
      have : ∀ c, c = (g.unop.toOrderHom b).castSucc →
          lastCorner G σ.1 c ≍ Arrow.refl (σ.1.1.obj (pt c)) := by
        rintro c rfl
        rw [lastCorner_castSucc]
      exact this _ (overVertex.extendLast_castSucc g.unop b)

/-- Passing to the source of the arrow keeps the vertices before the last. -/
theorem toSource_forget :
    toSource G hx ≫ overVertex.forget x =
      (landing (factorPart G)).ι ≫ overVertex.forget y := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine (map_lift (overVertex.initialFace m.unop).op _).trans (lift_refl (fun b ↦ ?_) _)
  exact lastCorner_castSucc G σ.1 b

theorem heq_sComp_of_spec {A A₀ B : C} {D : Arrow A} (hD : D = Arrow.refl A) (eB : B = point y)
    {D' : Arrow B} (hD' : D' ≍ G) {f : (SimplicialCategory.sHom D.obj D'.obj).obj L}
    {u : (SimplicialCategory.sHom A B).obj L}
    (hf : sComp f (constSimplex D'.hom L) = sComp (constSimplex D.hom L) u) (hA : A₀ = A)
    {f₀ : (SimplicialCategory.sHom A₀ G.obj).obj L} (hf₀ : f ≍ f₀) :
    u ≍ sComp f₀ (constSimplex G.hom L) := by
  subst hD eB hA
  obtain rfl := eq_of_heq hD'
  obtain rfl := eq_of_heq hf₀
  exact heq_of_eq ((sId_comp u).symm.trans
    ((congrArg (sComp · u) (constSimplex_id _ L)).symm.trans hf.symm))

theorem heq_of_spec {A A₀ B : C} {D : Arrow A} (hD : D = Arrow.refl A) (eB : B = point y)
    {D' : Arrow B} (hD' : D' ≍ G) {f : (SimplicialCategory.sHom D.obj D'.obj).obj L}
    {u : (SimplicialCategory.sHom A B).obj L}
    (hf : sComp f (constSimplex D'.hom L) = sComp (constSimplex D.hom L) u) (hA : A₀ = A)
    {f₀ : (SimplicialCategory.sHom A₀ G.obj).obj L}
    (hu : u ≍ sComp f₀ (constSimplex G.hom L)) : f ≍ f₀ := by
  subst hD eB hA
  obtain rfl := eq_of_heq hD'
  obtain rfl := eq_of_heq hu
  exact heq_of_eq (D'.injective _ L
    (hf.trans ((congrArg (sComp · _) (constSimplex_id _ L)).trans (sId_comp _))))

variable {G}

theorem value_toSource_castSucc (σ : (landing (factorPart G) : SSet.{max w v}).obj m)
    {a b : Fin (m.unop.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc b.castSucc L) :
    value ((toSource G hx).app m σ).1 p ≍ value σ.1.1 p :=
  heq_of_refl_refl (lastCorner_castSucc G σ.1 a) (lastCorner_castSucc G σ.1 b)
    ((lifts_lastCorner G σ.2).app_spec p)

theorem toSource_obj_castSucc (σ : (landing (factorPart G) : SSet.{max w v}).obj m)
    (a : Fin (m.unop.len + 1)) :
    ((toSource G hx).app m σ).1.obj (pt a.castSucc) = σ.1.1.obj (pt a.castSucc) :=
  congrArg Arrow.obj (lastCorner_castSucc G σ.1 a)

theorem value_toSource_last (σ : (landing (factorPart G) : SSet.{max w v}).obj m)
    {a : Fin (m.unop.len + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc (Fin.last (m.unop.len + 1)) L) :
    value σ.1.1 p ≍ sComp (castHom rfl ((last_obj ((toSource G hx).app m σ)).trans hx)
      (value ((toSource G hx).app m σ).1 p)) (constSimplex G.hom L) :=
  heq_sComp_of_spec G (lastCorner_castSucc G σ.1 a) (last_obj σ.1) (lastCorner_last G σ.1)
    ((lifts_lastCorner G σ.2).app_spec p) (toSource_obj_castSucc hx σ a)
    (castHom_heq _ _ _).symm

theorem toSource_injective : Function.Injective ((toSource G hx).app m) := by
  intro σ σ' h
  refine Subtype.ext (Subtype.ext (simplex_ext (m := op ⦋m.unop.len + 1⦌) (fun a ↦ ?_)
    fun a b L p ↦ ?_))
  · induction a using Fin.lastCases with
    | last => exact (last_obj σ.1).trans (last_obj σ'.1).symm
    | cast a =>
      exact (toSource_obj_castSucc hx σ a).symm.trans ((congrArg (fun z : (overVertex x).obj m ↦
        z.1.obj (pt a.castSucc)) h).trans (toSource_obj_castSucc hx σ' a))
  · induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last =>
        exact (heq_of_eq (value_self σ.1.1 p)).trans
          ((sId_heq ((last_obj σ.1).trans (last_obj σ'.1).symm)).trans
            (heq_of_eq (value_self σ'.1.1 p).symm))
      | cast a =>
        refine (value_toSource_last hx σ p).trans (HEq.trans ?_ (value_toSource_last hx σ' p).symm)
        exact congr_arg_heq (fun z : (overVertex x).obj m ↦
          sComp (castHom rfl ((last_obj z).trans hx) (value z.1 p)) (constSimplex G.hom L)) h
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd (le_of_chain p) (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        refine (value_toSource_castSucc hx σ p).symm.trans
          (HEq.trans ?_ (value_toSource_castSucc hx σ' p))
        exact congr_arg_heq (fun z : (overVertex x).obj m ↦ value z.1 p) h

variable (τ : (overVertex x).obj m)

open Classical in
/-- The objects of a simplex of the slice over the source followed by the arrow. -/
def pushObj (b : Fin (m.unop.len + 1 + 1)) : C :=
  if b = Fin.last _ then point y else τ.1.obj (pt b)

include hx in
theorem obj_eq_source {b : Fin (m.unop.len + 1 + 1)} (h : b = Fin.last _) :
    τ.1.obj (pt b) = G.obj := by
  subst h
  exact (last_obj τ).trans hx

open Classical in
/-- The maps to the objects followed by the arrow. -/
def post (b : Fin (m.unop.len + 1 + 1)) (L : SimplexCategoryᵒᵖ) :
    (SimplicialCategory.sHom (τ.1.obj (pt b)) (pushObj (y := y) τ b)).obj L :=
  if h : b = Fin.last _ then
    castHom (obj_eq_source hx τ h).symm (if_pos h).symm (constSimplex G.hom L)
  else castHom rfl (if_neg h).symm (sId (τ.1.obj (pt b)) L)

theorem post_last : post hx τ (Fin.last _) L ≍ constSimplex G.hom L :=
  (heq_of_eq (dif_pos rfl)).trans (castHom_heq _ _ _)

theorem post_castSucc (b : Fin (m.unop.len + 1)) :
    post (G := G) hx τ b.castSucc L ≍ sId (τ.1.obj (pt b.castSucc)) L :=
  (heq_of_eq (dif_neg (Fin.castSucc_lt_last b).ne)).trans (castHom_heq _ _ _)

theorem pushObj_castSucc (b : Fin (m.unop.len + 1)) :
    pushObj (y := y) τ b.castSucc = τ.1.obj (pt b.castSucc) :=
  if_neg (Fin.castSucc_lt_last b).ne

theorem pushObj_last : pushObj (y := y) τ (Fin.last _) = point y :=
  if_pos rfl

theorem map_post (b : Fin (m.unop.len + 1 + 1)) (g : L ⟶ L') :
    (SimplicialCategory.sHom (τ.1.obj (pt b)) (pushObj (y := y) τ b)).map g
      (post (G := G) hx τ b L) = post hx τ b L' := by
  unfold post
  split_ifs with h
  · exact (map_castHom _ _ g _).trans (congrArg (castHom _ _) (map_constSimplex _ g))
  · exact (map_castHom _ _ g _).trans (congrArg (castHom _ _)
      (NatTrans.naturality_apply (eId SSet.{v} (τ.1.obj (pt b))) g PUnit.unit).symm)

open Classical in
/-- The value followed by the arrow. -/
def pushValue {a b : Fin (m.unop.len + 1 + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a b L) :
    (SimplicialCategory.sHom (pushObj (y := y) τ a) (pushObj (y := y) τ b)).obj L :=
  if ha : a = Fin.last _ then
    castHom rfl (by rw [le_antisymm (Fin.le_last b) (ha ▸ le_of_chain p), ha])
      (sId (pushObj (y := y) τ a) L)
  else castHom (if_neg ha).symm rfl (sComp (value τ.1 p) (post (G := G) hx τ b L))

theorem pushValue_castSucc {a : Fin (m.unop.len + 1)} {b : Fin (m.unop.len + 1 + 1)}
    (p : SimplicialNerve.HornFilling.Chain.{v} a.castSucc b L) :
    pushValue (G := G) hx τ p ≍ sComp (value τ.1 p) (post (G := G) hx τ b L) :=
  (heq_of_eq (dif_neg (Fin.castSucc_lt_last a).ne)).trans (castHom_heq _ _ _)

theorem pushValue_last (p : SimplicialNerve.HornFilling.Chain.{v}
    (Fin.last (m.unop.len + 1)) (Fin.last (m.unop.len + 1)) L) :
    pushValue (G := G) hx τ p = sId _ L :=
  (dif_pos rfl).trans (eq_of_heq (castHom_heq _ _ _))

theorem sComp_congr_heq {A A' B B' E E' : C} (eA : A = A') (eB : B = B') (eE : E = E')
    {f : (SimplicialCategory.sHom A B).obj L} {f' : (SimplicialCategory.sHom A' B').obj L}
    {g : (SimplicialCategory.sHom B E).obj L} {g' : (SimplicialCategory.sHom B' E').obj L}
    (hf : f ≍ f') (hg : g ≍ g') : sComp f g ≍ sComp f' g' := by
  subst eA eB eE
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

/-- The diagram of a simplex of the slice over the source followed by the arrow. -/
def pushDiagram : Diagram fun a : ULift.{v} (Fin (m.unop.len + 1 + 1)) ↦
    pushObj (y := y) τ a.down where
  app a b L p := pushValue (G := G) hx τ (a := a.down) (b := b.down) p
  app_map a b L L' g p := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    induction a using Fin.lastCases with
    | last =>
      obtain rfl : b = Fin.last _ := le_antisymm (Fin.le_last b) (le_of_chain p)
      rw [pushValue_last, pushValue_last]
      exact NatTrans.naturality_apply (eId SSet.{v} (pushObj (y := y) τ (Fin.last _))) g PUnit.unit
    | cast a =>
      refine eq_of_heq ((pushValue_castSucc hx τ _).trans ?_)
      rw [← map_post (G := G) hx τ b g]
      refine (heq_of_eq ((congrArg (fun f ↦ sComp f _)
        (NatTrans.naturality_apply (τ.1.map (pt a.castSucc) (pt b)) g p)).trans
          (sComp_map g _ _).symm)).trans ?_
      have : ∀ {A A' B : C} (eA : A' = A) (f : (SimplicialCategory.sHom A B).obj L)
          (f' : (SimplicialCategory.sHom A' B).obj L), f' ≍ f →
          (SimplicialCategory.sHom A B).map g f ≍ (SimplicialCategory.sHom A' B).map g f' := by
        intro A A' B eA f f' h
        subst eA
        rw [eq_of_heq h]
      exact this (pushObj_castSucc τ a) _ _ (pushValue_castSucc hx τ p)
  app_id a L := by
    obtain ⟨a⟩ := a
    induction a using Fin.lastCases with
    | last => exact pushValue_last hx τ _
    | cast a =>
      refine eq_of_heq ((pushValue_castSucc hx τ _).trans ?_)
      rw [value_self τ.1 _, sId_comp]
      exact (post_castSucc hx τ a).trans (sId_heq (pushObj_castSucc τ a).symm)
  app_comp a c b L p q := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨c⟩ := c
    induction a using Fin.lastCases with
    | last =>
      obtain rfl : c = Fin.last _ := le_antisymm (Fin.le_last c) (le_of_chain p)
      obtain rfl : b = Fin.last _ := le_antisymm (Fin.le_last b) (le_of_chain q)
      rw [pushValue_last, pushValue_last, pushValue_last, sId_comp]
    | cast a =>
      refine eq_of_heq ((pushValue_castSucc hx τ _).trans ?_)
      refine (heq_of_eq (congrArg (sComp · _) (value_concat τ.1 p q))).trans ?_
      induction c using Fin.lastCases with
      | last =>
        obtain rfl : b = Fin.last _ := le_antisymm (Fin.le_last b) (le_of_chain q)
        rw [pushValue_last, sComp_id, value_self τ.1 q, sComp_id]
        exact (pushValue_castSucc hx τ p).symm
      | cast c =>
        rw [sComp_assoc]
        refine (sComp_congr_heq (pushObj_castSucc τ a) (pushObj_castSucc τ c) rfl
          ((pushValue_castSucc hx τ p).trans ?_) (pushValue_castSucc hx τ q)).symm
        refine (sComp_congr_heq rfl rfl (pushObj_castSucc τ c) HEq.rfl
          (post_castSucc hx τ c)).trans ?_
        rw [sComp_id]

/-- A simplex of the slice over the source followed by the arrow. -/
def pushSimplex : (overVertex y).obj m :=
  ⟨(pushDiagram (G := G) hx τ).toFunctor, vertex_ext (pushObj_last τ)⟩

theorem pushSimplex_mem : pushSimplex (G := G) hx τ ∈ (landing (factorPart G)).obj m := by
  intro a L p
  refine ⟨castHom (pushObj_castSucc τ a).symm ((last_obj τ).trans hx) (value τ.1 p), ?_⟩
  refine eq_of_heq (HEq.trans ?_ (leg_heq _ p).symm)
  refine HEq.trans ?_ (pushValue_castSucc hx τ p).symm
  exact sComp_congr_heq (pushObj_castSucc τ a) ((last_obj τ).trans hx).symm
    (pushObj_last τ).symm (castHom_heq _ _ _) (post_last hx τ).symm

theorem toSource_pushSimplex :
    (toSource G hx).app m ⟨pushSimplex (G := G) hx τ, pushSimplex_mem hx τ⟩ = τ := by
  let σ : (landing (factorPart G) : SSet.{max w v}).obj m :=
    ⟨pushSimplex (G := G) hx τ, pushSimplex_mem hx τ⟩
  refine Subtype.ext (simplex_ext (m := op ⦋m.unop.len + 1⦌) (fun a ↦ ?_) fun a b L p ↦ ?_)
  · induction a using Fin.lastCases with
    | last => exact (last_obj _).trans (last_obj τ).symm
    | cast a => exact (toSource_obj_castSucc hx σ a).trans (pushObj_castSucc τ a)
  · induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last =>
        exact (heq_of_eq (value_self _ p)).trans
          ((sId_heq ((last_obj _).trans (last_obj τ).symm)).trans
            (heq_of_eq (value_self τ.1 p).symm))
      | cast a =>
        refine (heq_of_spec G (lastCorner_castSucc G σ.1 a) (last_obj σ.1)
          (lastCorner_last G σ.1) ((lifts_lastCorner G σ.2).app_spec p)
          (pushObj_castSucc τ a).symm (f₀ := castHom rfl ((last_obj τ).trans hx) (value τ.1 p))
          ?_).trans (castHom_heq _ _ _)
        refine (pushValue_castSucc hx τ p).trans ?_
        exact sComp_congr_heq rfl ((last_obj τ).trans hx) (pushObj_last τ)
          (castHom_heq _ _ _).symm (post_last hx τ)
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd (le_of_chain p) (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        refine (value_toSource_castSucc hx σ p).trans ((pushValue_castSucc hx τ p).trans ?_)
        refine (sComp_congr_heq rfl rfl (pushObj_castSucc τ b) HEq.rfl
          (post_castSucc hx τ b)).trans ?_
        rw [sComp_id]

/-- The part of the slice landing in an arrow is the slice over its source. -/
theorem isIso_toSource : IsIso (toSource G hx) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  exact (isIso_iff_bijective _).2
    ⟨toSource_injective hx, fun τ ↦ ⟨_, toSource_pushSimplex hx τ⟩⟩

end SSet.coneSlice

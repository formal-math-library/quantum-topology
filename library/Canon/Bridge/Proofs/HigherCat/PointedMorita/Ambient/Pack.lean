import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.InvertingSections
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Equivalence
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Sections of a diagram of sections

For a diagram `F` of diagrams, a section over `K` of the diagram of quasicategories of sections of
the values of `F` is the same as a section over the product of `K` with their base of `F` uncurried
which sends the given edges to equivalences at the vertices of `K`: every such section is unpacked
from one, and unpacking keeps equivalences.

## Main definitions

* `Canon.NerveSection.sectionDiagram`, `Canon.NerveSection.pairMap`
* `Canon.NerveSection.unpack`, `Canon.NerveSection.pack`

## Main results

* `Canon.NerveSection.unpack_pack`
* `Canon.NerveSection.isEquivalenceEdge_unpack`
* `Canon.NerveSection.IsEquivalentTo.unpack`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I J : Type} [SmallCategory I] [SmallCategory J] {X K : SSet.{0}} {p : X ⟶ nerve I}
  {q : K ⟶ nerve J} {E : Set (X _⦋1⦌)} {F : J ⥤ I ⥤ SSet.{u}}

variable (p E F) in
/-- The diagram of quasicategories of sections inverting `E` of the values of `F`. -/
def sectionDiagram : J ⥤ SSet.{u} where
  obj j := (invertingPart p (F.obj j) E : SSet.{u})
  map f := invertingMap E (F.map f)
  map_id j := by rw [F.map_id, invertingMap_id]
  map_comp f g := by rw [F.map_comp, invertingMap_comp]

/-- A product of simplicial sets over the nerves of two categories, over that of their product. -/
def pairMap (q : K ⟶ nerve J) (p : X ⟶ nerve I) : K ⊗ X ⟶ nerve (J × I) where
  app m := ↾fun z ↦ (Functor.prod' (chain q z.1) (chain p z.2) :)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    show (Functor.prod' (chain q (K.map g z.1)) (chain p (X.map g z.2)) :) = _
    rw [show chain q (K.map g z.1) = (nerve J).map g (chain q z.1) from
      NatTrans.naturality_apply q g z.1, show chain p (X.map g z.2) = (nerve I).map g (chain p z.2)
        from NatTrans.naturality_apply p g z.2]
    rfl

/-- The components of an identification of pairs. -/
theorem eqToHom_prod {x y : J × I} (e : x = y) :
    eqToHom e = Prod.mkHom (eqToHom (congrArg Prod.fst e)) (eqToHom (congrArg Prod.snd e)) := by
  subst e
  rfl

theorem uncurry_map_mkHom_id_left (j : J) {i i' : I} (f : i ⟶ i') :
    (Functor.uncurry.obj F).map (Prod.mkHom (𝟙 j) f) = (F.obj j).map f := by
  simp

theorem uncurry_map_mkHom_id_right {j j' : J} (f : j ⟶ j') (i : I) :
    (Functor.uncurry.obj F).map (Prod.mkHom f (𝟙 i)) = (F.map f).app i := by
  simp

theorem lastHom_pairMap {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (z : (K ⊗ X).obj m) :
    lastHom (pairMap q p) g z = Prod.mkHom (lastHom q g z.1) (lastHom p g z.2) := by
  refine Eq.trans (congrArg (· ≫ _) (eqToHom_prod (right_chain_map (pairMap q p) g z))) ?_
  rfl

/-- The values of a section of a diagram of sections at pairs of simplices. -/
def unpack (s : NerveSection q (sectionDiagram p E F)) :
    NerveSection (pairMap q p) (Functor.uncurry.obj F) where
  app {m} z := (s.app z.1).1.app
    ((z.2, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)) : (X ⊗ SSet.stdSimplex.obj m.unop).obj m)
  compat {m m'} g z := by
    let top (l : SimplexCategoryᵒᵖ) : (SSet.stdSimplex.obj l.unop : SSet.{0}).obj l :=
      SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)
    let t : NerveSection (fst X (SSet.stdSimplex.obj m.unop) ≫ p) (F.obj (chain q z.1).right) :=
      (s.app z.1).1
    have h₁ : ((s.app (K.map g z.1)).1.push (F.map (lastHom q g z.1))) =
        t.along (SSet.stdSimplex.map g.unop) := congrArg Subtype.val (s.compat g z.1)
    have h₂ : ((F.map (lastHom q g z.1)).app _).app m'
        ((s.app (K.map g z.1)).1.app ((X.map g z.2, top m') : (X ⊗ _).obj m')) =
          t.app ((X ⊗ SSet.stdSimplex.obj m.unop).map g (z.2, top m)) :=
      (congrArg (fun r : NerveSection (fst X (SSet.stdSimplex.obj m'.unop) ≫ p)
        (F.obj (chain q z.1).right) ↦ r.app ((X.map g z.2, top m') : (X ⊗ _).obj m')) h₁).trans
        (eq_of_heq (app_congr_heq t (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective
          ((Category.id_comp g.unop).trans (Category.comp_id g.unop).symm)))))
    rw [lastHom_pairMap]
    refine Eq.trans ?_ (t.compat g (z.2, top m))
    refine Eq.trans ?_ (congrArg (((F.obj _).map _).app m') h₂)
    exact congrArg (fun a ↦ ((F.obj (chain q z.1).right).map a).app m'
      (((F.map (lastHom q g z.1)).app _).app m' _))
      (show lastHom p g z.2 = _ from rfl)

/-- The arrow of `J` pushing a value at a restriction of a simplex of `K` forward. -/
abbrev pushFirst {m l : SimplexCategoryᵒᵖ} (θ : m ⟶ l) (a : K.obj m) (x : X.obj l) :
    (chain (pairMap q p) ((K.map θ a, x) : (K ⊗ X).obj l)).right ⟶
      ((chain q a).right, (chain p x).right) :=
  Prod.mkHom (lastHom q θ a) (𝟙 _)

/-- The section over a simplex of `K` given by a section over pairs of simplices. -/
def packAt (T : NerveSection (pairMap q p) (Functor.uncurry.obj F)) {m : SimplexCategoryᵒᵖ}
    (a : K.obj m) :
    NerveSection (fst X (SSet.stdSimplex.obj m.unop) ≫ p) (F.obj (chain q a).right) where
  app {l} x := ((Functor.uncurry.obj F).map
    (pushFirst (SSet.stdSimplex.objEquiv x.2).op a x.1)).app l
      (T.app ((K.map (SSet.stdSimplex.objEquiv x.2).op a, x.1) : (K ⊗ X).obj l))
  compat {l l'} g x := by
    let θ : m ⟶ l := (SSet.stdSimplex.objEquiv x.2).op
    let z : (K ⊗ X).obj l := (K.map θ a, x.1)
    have key : ∀ (y : (K ⊗ X).obj l') (hy : y = (K ⊗ X).map g z)
        (b : (chain (pairMap q p) y).right ⟶ ((chain q a).right, (chain p x.1).right)),
        b = eqToHom (congrArg (fun w : (K ⊗ X).obj l' ↦ (chain (pairMap q p) w).right) hy) ≫
          lastHom (pairMap q p) g z ≫ pushFirst θ a x.1 →
        ((Functor.uncurry.obj F).map b).app l' (T.app y) =
          ((F.obj _).obj _).map g
            (((Functor.uncurry.obj F).map (pushFirst θ a x.1)).app l (T.app z)) := by
      rintro y rfl b rfl
      rw [eqToHom_refl, Category.id_comp]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((Functor.uncurry.obj F).map_comp _ _) l') _).trans
          ((congrArg (((Functor.uncurry.obj F).map _).app l') (T.compat g z)).trans
            (NatTrans.naturality_apply ((Functor.uncurry.obj F).map _) g _))
    let θ' : m ⟶ l' := (SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.obj m.unop).map g x.2)).op
    let y : (K ⊗ X).obj l' := (K.map θ' a, X.map g x.1)
    have hy : y = (K ⊗ X).map g z := Prod.ext (K.map_comp_apply θ g a) rfl
    refine Eq.trans ?_ (key y hy (Prod.mkHom (lastHom q θ' a)
      (lastHom (fst X (SSet.stdSimplex.obj m.unop) ≫ p) g x)) ?_)
    · have h : (Prod.mkHom (lastHom q θ' a) (lastHom (fst X (SSet.stdSimplex.obj m.unop) ≫ p) g x) :
          (_, _) ⟶ (_, _)) = pushFirst (p := p) θ' a (X.map g x.1) ≫
            Prod.mkHom (𝟙 _) (lastHom (fst X (SSet.stdSimplex.obj m.unop) ≫ p) g x) :=
        Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
      have h' := (congrArg (Functor.uncurry.obj F).map h).trans
        (((Functor.uncurry.obj F).map_comp _ _).trans
          (congrArg (_ ≫ ·) (uncurry_map_mkHom_id_left _ _)))
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h' l') _).symm
    · rw [lastHom_pairMap, eqToHom_prod]
      refine Prod.ext ?_ ?_
      · refine Eq.trans ?_ (congrArg (fun f ↦ eqToHom (congrArg
          (fun w : (K ⊗ X).obj l' ↦ (chain q w.1).right) hy) ≫ f) (lastHom_comp q θ g a)).symm
        exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm
      · refine Eq.trans ?_ (congrArg (fun f ↦ eqToHom (congrArg
          (fun w : (K ⊗ X).obj l' ↦ (chain p w.2).right) hy) ≫ f) (Category.comp_id _)).symm
        exact (eqToHom_trans_assoc _ _ _).symm

/-- A section over pairs of simplices inverting `E` at the vertices of `K`. -/
def InvertsAtVertices (E : Set (X _⦋1⦌))
    (T : NerveSection (pairMap q p) (Functor.uncurry.obj F)) : Prop :=
  ∀ (v : K _⦋0⦌), ∀ e ∈ E, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (T.app (m := op ⦋1⦌)
    ((K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v, e) : (K ⊗ X) _⦋1⦌)))

theorem packAt_mem {T : NerveSection (pairMap q p) (Functor.uncurry.obj F)}
    (hT : InvertsAtVertices E T) {m : SimplexCategoryᵒᵖ} (a : K.obj m) :
    packAt T a ∈ (invertingPart p (F.obj (chain q a).right) E).obj m := by
  refine mem_sectionPart_iff.2 fun b e he ↦ ?_
  let v := K.map (SSet.stdSimplex.objEquiv b).op a
  let θ := (SSet.stdSimplex.objEquiv
    ((SSet.const b : X ⟶ SSet.stdSimplex.obj m.unop).app (op ⦋1⦌) e)).op
  have hθ : K.map θ a = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v :=
    K.map_comp_apply (SSet.stdSimplex.objEquiv b).op (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a
  have key : ∀ y : K _⦋1⦌, y = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (T.app (m := op ⦋1⦌) ((y, e) : (K ⊗ X) _⦋1⦌))) := by
    rintro y rfl
    exact hT v e he
  exact SSet.isEquivalenceEdge_mk'_app (key _ hθ) _

/-- The section of the diagram of sections given by a section over pairs of simplices. -/
def pack (T : NerveSection (pairMap q p) (Functor.uncurry.obj F)) (hT : InvertsAtVertices E T) :
    NerveSection q (sectionDiagram p E F) where
  app a := ⟨packAt T a, packAt_mem hT a⟩
  compat {m m'} g a := by
    refine Subtype.ext (NerveSection.ext (funext fun l ↦ funext fun x ↦ ?_))
    let θ : m' ⟶ l := (SSet.stdSimplex.objEquiv x.2).op
    have key : ∀ (y : K.obj l) (hy : y = K.map (g ≫ θ) a)
        (b : (chain q y).right ⟶ (chain q a).right),
        b = eqToHom (congrArg (fun w ↦ (chain q w).right) hy) ≫ lastHom q (g ≫ θ) a →
        ((F.map b).app (chain p x.1).right).app l (T.app ((y, x.1) : (K ⊗ X).obj l)) =
        ((F.map (lastHom q (g ≫ θ) a)).app (chain p x.1).right).app l
          (T.app ((K.map (g ≫ θ) a, x.1) : (K ⊗ X).obj l)) := by
      rintro y rfl b rfl
      rw [eqToHom_refl, Category.id_comp]
    have h₁ := key _ (K.map_comp_apply g θ a).symm _ (lastHom_comp q g θ a)
    refine Eq.trans ?_ (h₁.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (uncurry_map_mkHom_id_right (lastHom q (g ≫ θ) a) (chain p x.1).right).symm l) _))
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun η ↦ NatTrans.app η _)
      (F.map_comp (lastHom q θ (K.map g a)) (lastHom q g a))) l) _).trans
        (congrArg (((F.map (lastHom q g a)).app _).app l)
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (uncurry_map_mkHom_id_right (lastHom q θ (K.map g a)) (chain p x.1).right).symm l) _))).symm

/-- Every section over pairs inverting `E` at the vertices of `K` is unpacked from its packing. -/
theorem unpack_pack (T : NerveSection (pairMap q p) (Functor.uncurry.obj F))
    (hT : InvertsAtVertices E T) : (pack T hT).unpack = T := by
  refine NerveSection.ext (funext fun m ↦ funext fun z ↦ ?_)
  have key : ∀ (y : K.obj m) (hy : y = z.1)
      (b : (chain q y).right ⟶ (chain q z.1).right),
      b = eqToHom (congrArg (fun w ↦ (chain q w).right) hy) →
      ((F.map b).app (chain p z.2).right).app m (T.app ((y, z.2) : (K ⊗ X).obj m)) = T.app z := by
    rintro y rfl b rfl
    simp
    rfl
  refine Eq.trans ?_ (key (K.map (𝟙 m) z.1) (K.map_id_apply m z.1) (lastHom q (𝟙 m) z.1)
    ((congrArg (eqToHom _ ≫ ·) ((chain q z.1).map_id _)).trans (Category.comp_id _)))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (uncurry_map_mkHom_id_right (lastHom q (𝟙 m) z.1) (chain p z.2).right) m) _)
  rfl

/-- An equivalence of sections of the diagram of sections unpacks to one. -/
theorem isEquivalenceEdge_unpack (hF : ∀ j i, SSet.Quasicategory ((F.obj j).obj i))
    (s : NerveSection q (sectionDiagram p E F)) (e : K _⦋1⦌)
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app e))) (v : X _⦋0⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.unpack.app (m := op ⦋1⦌)
      ((e, X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) : (K ⊗ X) _⦋1⦌))) :=
  (isEquivalenceEdge_sectionPart_iff (hF _) _).1 he v

/-- An unpacked section inverts `E` at the vertices of `K`. -/
theorem InvertsAtVertices.unpack (s : NerveSection q (sectionDiagram p E F)) :
    InvertsAtVertices E s.unpack := by
  intro v e he
  let c := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  let w : (X ⊗ SSet.stdSimplex.obj ⦋0⦌) _⦋1⦌ := (e, (SSet.stdSimplex.obj ⦋0⦌).map c
    (SSet.stdSimplex.obj₀Equiv.symm 0))
  have h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((s.app v).1.app w)) :=
    mem_sectionPart_iff.1 (s.app v).2 (SSet.stdSimplex.obj₀Equiv.symm 0) e he
  let l := lastHom q c v
  have hr : (chain q (K.map c v)).right = (chain q v).right := (right_chain_map q c v).trans
    (congrArg (chain q v).obj (Subsingleton.elim (α := Fin 1) _ (Fin.last 0)))
  have hl : l = eqToHom hr := by
    have key : ∀ (i : Fin 1) (e : (chain q v).obj i = (chain q v).right),
        (chain q v).map (homOfLE (Fin.le_last i)) = eqToHom e := fun i e ↦ by
      obtain rfl := Subsingleton.elim i (Fin.last 0)
      exact (chain q v).map_id _
    exact (congrArg (eqToHom _ ≫ ·) (key _ (congrArg (chain q v).obj
      (Subsingleton.elim (α := Fin 1) _ (Fin.last 0))))).trans (eqToHom_trans _ _)
  have hc : ((F.map l).app _).app (op ⦋1⦌) (s.unpack.app (m := op ⦋1⦌)
      ((K.map c v, e) : (K ⊗ X) _⦋1⦌)) = (s.app v).1.app w := by
    refine (congrArg (fun r : NerveSection (fst X (SSet.stdSimplex.obj ⦋1⦌) ≫ p)
      (F.obj (chain q v).right) ↦ r.app ((e, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :
        (X ⊗ SSet.stdSimplex.obj ⦋1⦌) _⦋1⦌)) (congrArg Subtype.val (s.compat c v))).trans ?_
    exact eq_of_heq (app_congr_heq (s.app v).1 (Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
  have key : ∀ {i : I} (r : (F.obj _).obj i _⦋1⦌),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (((F.map l).app i).app (op ⦋1⦌) r)) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' r) := fun {i} r hr' ↦ by
    refine SSet.isEquivalenceEdge_of_map_eqToHom (F := F.flip.obj i) hr r ?_
    rw [hl] at hr'
    exact hr'
  exact key _ (SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) hc.symm h)

/-- An edge sent to an equivalence, against an inverted one, unpacks to an equivalence. -/
theorem isEquivalenceEdge_unpack_pair (hF : ∀ j i, SSet.Quasicategory ((F.obj j).obj i))
    (s : NerveSection q (sectionDiagram p E F)) {e : K _⦋1⦌}
    (he : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app e))) {f : X _⦋1⦌} (hf : f ∈ E) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.unpack.app (m := op ⦋1⦌)
      ((e, f) : (K ⊗ X) _⦋1⦌))) := by
  let P : K _⦋1⦌ → X _⦋1⦌ → Prop := fun a b ↦ SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
    (s.unpack.app (m := op ⦋1⦌) ((a, b) : (K ⊗ X) _⦋1⦌)))
  have congr : ∀ {a a' b b'}, a = a' → b = b' → P a b → P a' b' := by
    rintro a _ b _ rfl rfl h
    exact h
  have hσ : ∀ {Y : SSet.{0}} (y : Y _⦋0⦌),
      Y.σ 0 y = Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y := fun {Y} y ↦
    congrArg (fun g ↦ (ConcreteCategory.hom (Y.map (Quiver.Hom.op g))) y)
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
  let z : (K ⊗ X) _⦋2⦌ := (K.σ 0 e, X.σ 1 f)
  let d : J × I := (chain (pairMap q p) z).right
  have : SSet.Quasicategory ((Functor.uncurry.obj F).obj d) := hF _ _
  have h₀ := (isEquivalenceEdge_face_iff s.unpack z 0).2 (congr
    (K.δ_comp_σ_self_apply (i := 0) e).symm
    ((X.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl f).trans
      (hσ (X.δ 0 f))).symm (isEquivalenceEdge_unpack hF s e he _))
  exact congr (K.δ_comp_σ_succ_apply (i := 0) e) (X.δ_comp_σ_self_apply (i := 1) f)
    ((isEquivalenceEdge_face_iff s.unpack z 1).1 ((Canon.isEquivalenceEdge_triangle _ h₀).1
      (isEquivalenceEdge_face_two s.unpack z (congr
        ((K.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) e).trans (hσ (K.δ 1 e))).symm
        (X.δ_comp_σ_succ_apply (i := 1) f).symm (InvertsAtVertices.unpack s _ _ hf)))))

/-- Equivalent sections of the diagram of sections unpack to equivalent sections. -/
theorem IsEquivalentTo.unpack (hF : ∀ j i, SSet.Quasicategory ((F.obj j).obj i))
    {s s' : NerveSection q (sectionDiagram p E F)} (h : s.IsEquivalentTo s'.app) :
    s.unpack.IsEquivalentTo s'.unpack.app := by
  obtain ⟨H, h₀, h₁, he⟩ := h
  let T := H.unpack
  let φ : (K ⊗ X) ⊗ (Δ[1] : SSet.{0}) ⟶ (K ⊗ (Δ[1] : SSet.{0})) ⊗ X :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  let R : NerveSection (fst (K ⊗ X) (Δ[1] : SSet.{0}) ≫ pairMap q p) (Functor.uncurry.obj F) :=
    T.pullback φ
  refine ⟨R, fun {m} z ↦ ?_, fun {m} z ↦ ?_, fun z ↦ ?_⟩
  · exact congrArg (fun r : (sectionDiagram p E F).obj (chain q z.1).right |>.obj m ↦ (r.1).app
      ((z.2, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)) : (X ⊗ _).obj m)) (h₀ z.1)
  · exact congrArg (fun r : (sectionDiagram p E F).obj (chain q z.1).right |>.obj m ↦ (r.1).app
      ((z.2, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop)) : (X ⊗ _).obj m)) (h₁ z.1)
  · exact isEquivalenceEdge_unpack hF H _ (he z.1) z.2

end Canon.NerveSection

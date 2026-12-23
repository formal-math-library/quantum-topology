import Canon.CategoryTheory.Presentable.DGCategory.Rigid.Coalgebra
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.ComplementaryLemmas.Coalgebra.FibrePowers
import Canon.Lemmas.ComplementaryLemmas.Coalgebra.OrderedMonoid
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# Tests for coalgebras and comodules

In the monoidal category of an ordered monoid an element `a` is a coalgebra exactly when `a ≤ 1` and
`a ≤ a * a`, and for an action on a partial order an element `x` is a comodule over `a` exactly when
`x ≤ a • x`.  Every set is a coalgebra for the cartesian product, with the diagonal as
comultiplication.  In general the comultiplication followed by the counit of either factor is the
identity.
-/

namespace ComplementaryLemmas.CoalgebraTests

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat InfinityCat.MonoidBar InfinityCat.OrderedAction SimplexCategory

section Edges

variable {P : Type u} [Category.{0} P]

/-- The edge of twisted arrows from `f` to the composite of `u`, `f` and `v`. -/
def twistedEdge {a' a b b' : P} (u : a' ⟶ a) (f : a ⟶ b) (v : b ⟶ b') :
    (edgewiseSubdivision.obj (nerve P)) _⦋1⦌ :=
  (ComposableArrows.mk₃ u f v : (nerve P) _⦋3⦌)

/-- An edge of twisted arrows is given by its three parts. -/
theorem eq_twistedEdge {a' a b b' : P} {u : a' ⟶ a} {f : a ⟶ b} {v : b ⟶ b'}
    (F : ComposableArrows P 3) (h₀ : F.obj 0 = a') (h₁ : F.obj 1 = a) (h₂ : F.obj 2 = b)
    (h₃ : F.obj 3 = b') (hu : F.map' 0 1 = eqToHom h₀ ≫ u ≫ eqToHom h₁.symm)
    (hf : F.map' 1 2 = eqToHom h₁ ≫ f ≫ eqToHom h₂.symm)
    (hv : F.map' 2 3 = eqToHom h₂ ≫ v ≫ eqToHom h₃.symm) : F = twistedEdge u f v :=
  ComposableArrows.ext₃ h₀ h₁ h₂ h₃ hu hf hv

/-- The part of an edge between the sources. -/
theorem sourcePart_twistedEdge {a' a b b' : P} (u : a' ⟶ a) (f : a ⟶ b) (v : b ⟶ b') :
    sourcePart (twistedEdge u f v) = ComposableArrows.mk₁ u :=
  have h (F : ComposableArrows P 1) (h₀ : F.obj 0 = a') (h₁ : F.obj 1 = a)
    (h : F.map' 0 1 = eqToHom h₀ ≫ u ≫ eqToHom h₁.symm) : F = ComposableArrows.mk₁ u :=
      ComposableArrows.ext₁ h₀ h₁ h
  h _ rfl rfl ((Category.id_comp _).trans (Category.comp_id u)).symm

/-- If `u` is a section of `f : a ⟶ b`, the edges from the identity of `b` to `f` and from `f` to
`u ≫ f` compose to the identity. -/
theorem exists_composite_twistedEdge {C : SSet.{u}} (K : edgewiseSubdivision.obj (nerve P) ⟶ C)
    {a b : P} {u : b ⟶ a} {f : a ⟶ b} (h : u ≫ f = 𝟙 b) :
    ∃ σ : C _⦋2⦌, C.δ 2 σ = K.app _ (twistedEdge f (𝟙 b) (𝟙 b)) ∧
      C.δ 0 σ = K.app _ (twistedEdge u f (𝟙 b)) ∧
      C.δ 1 σ = K.app _ (twistedEdge (𝟙 b) (𝟙 b) (𝟙 b)) := by
  have e {x y : P} (g : x ⟶ y) : g = 𝟙 x ≫ g ≫ 𝟙 y := by simp
  refine ⟨K.app (op ⦋2⦌) (ComposableArrows.mk₅ u f (𝟙 b) (𝟙 b) (𝟙 b) : (nerve P) _⦋5⦌),
    (NatTrans.naturality_apply K (δ 2).op _).symm.trans (congrArg _ ?_),
    (NatTrans.naturality_apply K (δ 0).op _).symm.trans (congrArg _ ?_),
    (NatTrans.naturality_apply K (δ 1).op _).symm.trans (congrArg _ ?_)⟩
  · exact eq_twistedEdge _ rfl rfl rfl rfl (e f) (e (𝟙 b)) (e (𝟙 b))
  · exact eq_twistedEdge _ rfl rfl rfl rfl (e u)
      (show f ≫ 𝟙 b ≫ 𝟙 b = 𝟙 a ≫ f ≫ 𝟙 b by simp) (e (𝟙 b))
  · exact eq_twistedEdge _ rfl rfl rfl rfl (h.trans (e (𝟙 b))) (e (𝟙 b))
      (show 𝟙 b ≫ 𝟙 b = 𝟙 b ≫ 𝟙 b ≫ 𝟙 b by simp)

end Edges

/-- The morphism of `Δᵒᵖ` of a map of intervals. -/
def interval {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    op (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌) ⟶ op (DeltaN.of fun _ => ⦋m⦌) :=
  Quiver.Hom.op (X := DeltaN.of fun _ => ⦋m⦌) (Y := DeltaN.of fun _ => ⦋n⦌) fun _ => f

/-- **The counit law.**  The comultiplication `K ⟶ K ⊗ K` followed by the counit of the first factor
(`i = 0`) or of the last (`i = 1`) is the identity of `K`. -/
theorem exists_counit_law {C : SSet.{u}} (K : edgewiseSubdivision.obj (NDelta.{u} 1) ⟶ C)
    (i : Fin 2) : ∃ s : C _⦋2⦌,
      C.δ 2 s = K.app _ (twistedEdge (interval (δ (1 : Fin 3))) (𝟙 _) (𝟙 _)) ∧
      C.δ 0 s = K.app _ (twistedEdge (interval (σ i)) (interval (δ (1 : Fin 3))) (𝟙 _)) ∧
      C.δ 1 s = K.app _ (twistedEdge (𝟙 (op (DeltaN.of fun _ => ⦋1⦌))) (𝟙 _) (𝟙 _)) :=
  exists_composite_twistedEdge K (Quiver.Hom.unop_inj (funext fun _ => by
    fin_cases i
    · exact δ_comp_σ_succ (i := (0 : Fin 2))
    · exact δ_comp_σ_self (i := (1 : Fin 2))))

section Ordered

variable {G : Type u} [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]

/-- In the monoidal category of an ordered monoid an element `a` is a coalgebra exactly when `a ≤ 1`
and `a ≤ a * a`. -/
theorem exists_isCoalgebraObject_ordered_iff (a : G) :
    (∃ K, IsCoalgebraObject (orderedBarProj G) K ∧
      K.app (op ⦋0⦌) (ComposableArrows.mk₁ (𝟙 (level.{u} 1))) =
        ComposableArrows.mk₀ (⟨level 1, fun _ => a⟩ : OrderedElements (orderedBarFunctor G))) ↔
      a ≤ 1 ∧ a ≤ a * a := by
  rw [← OrderedCoalgebra.exists_coalgebra_iff]
  exact exists_congr fun K => ⟨fun h => ⟨h.1.comp_proj, h.1.isCoCartesianEdge, h.2⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

/-- For an action on a partial order an element `x` is a left comodule over the coalgebra `a`
exactly when `x ≤ a • x`. -/
theorem exists_isLeftComodule_ordered_iff {X : Type u} [PartialOrder X] [MulAction G X]
    [IsOrderedSMul G X] (a : G) (x : X) :
    (∃ N, IsLeftComodule (orderedBarProj G) (proj G X) N ∧
      N.app (op ⦋0⦌) (ComposableArrows.mk₁ (𝟙 (level.{u} 1))) =
        ComposableArrows.mk₀ (⟨level 1, (fun _ => a, x)⟩ : OrderedElements (actFunctor G X))) ↔
      a ≤ 1 ∧ a ≤ a * a ∧ x ≤ a • x := by
  rw [← OrderedCoalgebra.exists_comodule_iff]
  exact exists_congr fun N => ⟨fun h => ⟨h.1.isCoalgebra.comp_proj,
    h.1.isCoalgebra.isCoCartesianEdge, h.1.isCoCartesianEdge, h.2⟩,
    fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩⟩

end Ordered

section Sets

open DiagonalCoalgebra

variable (X : Type) {D : Type 1} [Category.{0} D] (c : D ⥤ FinPtd.{1})

/-- The arrow of a twisted arrow. -/
abbrev arrow (t : TwistedArrow D) : t.1.1.unop ⟶ t.1.2 := t.2

/-- The functor of the powers of `X`. -/
noncomputable def family : TwistedArrow D ⥤ TypeProd where
  obj t := ⟨(c.obj t.1.2).card, Powers X c (arrow t)⟩
  map {t t'} g := ⟨c.map g.1.2, pull (u := g.1.1.unop) (f := arrow t) (v := g.1.2)
    (g := arrow t') g.2⟩
  map_id t := TypeProd.hom_ext (c.map_id _) fun k φ => funext fun i =>
    pull_apply (u := 𝟙 _) (f := arrow t) (v := 𝟙 _) (g := arrow t)
      (by rw [Category.id_comp, Category.comp_id]) _ _ i.2 (congrFun (c.map_id _) _) i.2
      (congrFun (c.map_id _) _)
  map_comp {t t' t''} g h := TypeProd.hom_ext (c.map_comp _ _) fun k φ => funext fun i => by
    obtain ⟨i', j', hi', hj', hk⟩ := exists_mid c h.2 i.2
    obtain ⟨i₀, j₀, hi₀, hj₀, hk₀⟩ := exists_mid c g.2 hj'
    refine (pull_apply (u := (g ≫ h).1.1.unop) (f := arrow t) (v := (g ≫ h).1.2) (g := arrow t'')
      (g ≫ h).2 k φ i.2 (i := i₀) (j := j₀) ?_ hj₀ ?_).trans (Eq.symm ?_)
    · exact (congrFun (c.map_comp h.1.1.unop g.1.1.unop) i).trans (Option.bind_eq_some_iff.2
        ⟨i', hi', hi₀⟩)
    · exact (congrFun (c.map_comp g.1.2 h.1.2) j₀).trans (Option.bind_eq_some_iff.2
        ⟨j', hk₀, hk⟩)
    · refine (pull_apply (u := h.1.1.unop) (f := arrow t') (v := h.1.2) (g := arrow t'') h.2 k
        (fun j hj => pull (u := g.1.1.unop) (f := arrow t) (v := g.1.2) (g := arrow t') g.2 j
          fun a ha => φ a ((congrFun (c.map_comp g.1.2 h.1.2) a).trans
            (Option.bind_eq_some_iff.2 ⟨j, ha, hj⟩))) i.2 hi' hj' hk).trans ?_
      exact pull_apply (u := g.1.1.unop) (f := arrow t) (v := g.1.2) (g := arrow t') g.2 j' _
        hj' hi₀ hj₀ hk₀

/-- The map of the powers of `X`. -/
noncomputable def map : edgewiseSubdivision.obj (NDelta.{1} 1) ⟶
    pullback TypeProd.proj (NDelta.cut.{1} 1) :=
  pullback.lift (SatakeTheory.twistedChains _ ≫ nerveMap (family X (DeltaN.cut.{1} 1)))
    (twistedDiagonal _ ≫ snd _ _) rfl

/-- The edge of a morphism of twisted arrows. -/
theorem map_fst_app {x' x y y' : (DeltaN.{1} 1)ᵒᵖ} (u : x' ⟶ x) (f : x ⟶ y) (v : y ⟶ y') :
    (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋1⦌)
      ((map X).app (op ⦋1⦌) (ComposableArrows.mk₃ u f v)) =
      ComposableArrows.mk₁ (⟨(DeltaN.cut.{1} 1).map v, pull rfl⟩ :
        (⟨_, Powers X (DeltaN.cut.{1} 1) f⟩ : TypeProd) ⟶
          ⟨_, Powers X (DeltaN.cut.{1} 1) (u ≫ f ≫ v)⟩) := by
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₃ u f v))
    (pullback.lift_fst _ _ _ : map X ≫ _ = _)).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Every set is a coalgebra. -/
theorem isCoalgebraObject_map :
    IsCoalgebraObject (pullback.snd TypeProd.proj (NDelta.cut.{1} 1)) (map X) where
  comp_proj := pullback.lift_snd _ _ _
  isCoCartesianEdge e he := by
    refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
    obtain ⟨_, _, _, _, u, f, v, rfl⟩ := ComposableArrows.mk₃_surjective e
    rw [map_fst_app]
    refine TypeProd.isCoCartesianEdge_of_bijective _ fun k => bijective_pull rfl k fun i => ?_
    exact DeltaN.existsUnique_cut_map_eq_some_of_isInert (f := u.unop)
      ((congrArg NDelta.IsInertEdge (OrderedTwistedArrows.sourceEdge_mk₃ u f v)).mp he) i

/-- The morphism of the opposite of the simplex category that gives the comultiplication. -/
abbrev comulHom : op (DeltaN.of.{1} fun _ : Fin 1 => ⦋2⦌) ⟶ op (DeltaN.of fun _ => ⦋1⦌) :=
  Quiver.Hom.op (X := DeltaN.of fun _ => ⦋1⦌) (Y := DeltaN.of fun _ => ⦋2⦌)
    fun _ => SimplexCategory.δ (1 : Fin 3)

/-- The comultiplication of a set is the diagonal. -/
theorem exists_comul :
    ∃ (A B : TypeProd) (h : A ⟶ B) (i : Fin A.card) (j : Fin B.card) (a : A.mem i ≃ X)
      (b : B.mem j ≃ X × X), (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app (op ⦋1⦌)
        ((map X).app (op ⦋1⦌) (ComposableArrows.mk₃ comulHom (𝟙 _) (𝟙 _))) =
          ComposableArrows.mk₁ h ∧
      ∃ hi : h.index i = some j, ∀ y, b (h.map j y) = (a (y i hi), a (y i hi)) := by
  have hid : ∀ i : Fin 1, (DeltaN.cut.{1} 1).map (𝟙 (op (DeltaN.of.{1} fun _ : Fin 1 => ⦋1⦌))) i =
      some i := congrFun ((DeltaN.cut.{1} 1).map_id _)
  have hco : ∀ i : Fin 2, (DeltaN.cut.{1} 1).map comulHom i = some (0 : Fin 1) := fun i => by
    have h := DeltaN.cut_map_ne_none_of_isActive (f := comulHom.unop)
      (fun _ => ⟨rfl, rfl⟩) i
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 h
    exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) j 0))
  have hg : comulHom ≫ 𝟙 _ ≫ 𝟙 _ = comulHom := by rw [Category.comp_id, Category.comp_id]
  have hco' : ∀ i : Fin 2, (DeltaN.cut.{1} 1).map (comulHom ≫ 𝟙 _ ≫ 𝟙 _) i = some (0 : Fin 1) :=
    fun i => (congrFun (congrArg (DeltaN.cut.{1} 1).map hg) i).trans (hco i)
  let a : Powers X (DeltaN.cut.{1} 1) (𝟙 (op (DeltaN.of fun _ => ⦋1⦌))) (0 : Fin 1) ≃ X :=
    { toFun := fun x => x ⟨(0 : Fin 1), hid 0⟩
      invFun := fun x _ => x
      left_inv := fun x => funext fun i => congrArg x
        (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))
      right_inv := fun _ => rfl }
  let b : Powers X (DeltaN.cut.{1} 1) (comulHom ≫ 𝟙 _ ≫ 𝟙 _) (0 : Fin 1) ≃ X × X :=
    { toFun := fun x => (x ⟨(0 : Fin 2), hco' 0⟩, x ⟨(1 : Fin 2), hco' 1⟩)
      invFun := fun x i => if (i.1 : ℕ) = 0 then x.1 else x.2
      left_inv := fun x => funext fun i => by
        obtain ⟨i, hi⟩ := i
        have hlt : (i : ℕ) < 2 := i.isLt
        by_cases h : (i : ℕ) = 0
        · exact (if_pos h).trans (congrArg x (Subtype.ext (Fin.ext h.symm)))
        · exact (if_neg h).trans (congrArg x (Subtype.ext (Fin.ext
            (show (1 : ℕ) = i by omega))))
      right_inv := fun _ => rfl }
  refine ⟨_, _, _, (0 : Fin 1), (0 : Fin 1), a, b, map_fst_app X comulHom (𝟙 _) (𝟙 _), hid 0,
    fun y => Prod.ext ?_ ?_⟩
  · exact pull_apply (u := comulHom) (f := 𝟙 _) (v := 𝟙 _) rfl (0 : Fin 1) y (hco' 0) (hco 0)
      (hid 0) (hid 0)
  · exact pull_apply (u := comulHom) (f := 𝟙 _) (v := 𝟙 _) rfl (0 : Fin 1) y (hco' 1) (hco 1)
      (hid 0) (hid 0)

end Sets

end ComplementaryLemmas.CoalgebraTests

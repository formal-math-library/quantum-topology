import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.AlgebraicTopology.Quasicategory.JoinSlice
import Canon.Lemmas.HigherCat.TwoCocyclesKan
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Lemmas.Quasicategory.SliceUnderNerve
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.HomSpaceNerveCat
import Canon.Lemmas.SSet.HomSpaceNerveWeak
import Canon.Lemmas.SSet.HomSpaceTwoCocycles
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet.ColimitChecks

/-- A map to a terminal object is a trivial fibration (it is an isomorphism to `Δ⁰`). -/
theorem trivialFibrations_toUnit_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) :
    trivialFibrations (toUnit Y) := by
  have : IsIso (toUnit Y) := ⟨⟨hY.from _, hY.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
  exact MorphismProperty.rlp_of_isIso _ _

/-- The product of a terminal simplicial set with itself is terminal. -/
def isTerminal_tensor_self {Y : SSet.{u}} (hY : IsTerminal Y) : IsTerminal (Y ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun Z ↦ lift (hY.from Z) (hY.from Z))
    (fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _ (hY.hom_ext _ _) (hY.hom_ext _ _))

/-- A pullback of terminal simplicial sets is terminal. -/
noncomputable def isTerminal_pullback_of_isTerminal {A B D : SSet.{u}} {f : A ⟶ B} {g : D ⟶ B}
    (hA : IsTerminal A) (hB : IsTerminal B) (hD : IsTerminal D) : IsTerminal (pullback f g) :=
  IsTerminal.ofUniqueHom (fun Z ↦ pullback.lift (hA.from Z) (hD.from Z) (hB.hom_ext _ _))
    (fun _ _ ↦ pullback.hom_ext (hA.hom_ext _ _) (hD.hom_ext _ _))

/-- An exponential with terminal target is terminal. -/
def isTerminal_ihom_obj {K Y : SSet.{u}} (hY : IsTerminal Y) : IsTerminal ((ihom K).obj Y) :=
  IsTerminal.ofUniqueHom (fun _ ↦ curry (hY.from _)) (fun _ _ ↦ uncurry_injective (hY.hom_ext _ _))

/-- Two vertices of a terminal simplicial set are equal. -/
theorem vertex_eq_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) (x y : Y _⦋0⦌) : x = y :=
  yonedaEquiv.symm.injective (hY.hom_ext _ _)

/-- Mapping spaces of a terminal simplicial set are terminal. -/
noncomputable def isTerminal_homSpace_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y)
    (x y : Y _⦋0⦌) :
    IsTerminal (Y.homSpace x y) := by
  unfold homSpace
  exact isTerminal_pullback_of_isTerminal (isTerminal_ihom_obj hY) (isTerminal_tensor_self hY)
    stdSimplex.isTerminalObj₀

/-- A simplicial set whose map to `Δ⁰` is a trivial fibration has a vertex. -/
theorem nonempty_of_trivialFibrations_toUnit {Y : SSet.{u}} (h : trivialFibrations (toUnit Y)) :
    Nonempty ((Δ[0] : SSet.{u}) ⟶ Y) := by
  have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq ((Subcomplex.isInitialBot (X := Δ[0])).to Y)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit Y) (toUnit _) :=
    ⟨(Subcomplex.isInitialBot (X := Δ[0])).hom_ext _ _⟩
  exact ⟨sq.lift⟩

/-- A vertex of `Map(x, y)` gives an edge `x ⟶ y`. -/
theorem nonempty_edge_of_homSpace (X : SSet.{u}) (x y : X _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) ⟶ X.homSpace x y) : Nonempty (Edge x y) := by
  unfold homSpace at v
  have hv : v ≫ pullback.snd _ _ = 𝟙 _ := stdSimplex.ext₀
  have h' := v ≫= pullback.condition
  rw [← Category.assoc, ← Category.assoc, hv, Category.id_comp] at h'
  obtain ⟨w, hw_def⟩ : ∃ w, w = v ≫ pullback.fst _ _ := ⟨_, rfl⟩
  rw [← hw_def] at h'
  let f : (Δ[1] : SSet.{u}) ⟶ X :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ w) ≫ (ihom.ev Δ[1]).app X
  have key (i : Fin 2) : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f =
      w ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
    simp only [f, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Nat.reduceAdd, stdSimplex.obj₀Equiv_symm_apply, comp_lift, Category.comp_id,
        const_comp, NatTrans.comp_app, comp_apply, lift_fst, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id]
      have hΔ : ∀ g : (Δ[0] : SSet.{u}) ⟶ Δ[0], g = 𝟙 _ := fun _ ↦ stdSimplex.ext₀
      rw [← Category.assoc, hΔ (_ ≫ _), Category.id_comp]
  have h0 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      const x := by
    have := congrArg (· ≫ fst X X) h'
    simp only [Category.assoc] at this
    exact this
  have h1 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      const y := by
    have := congrArg (· ≫ snd X X) h'
    simp only [Category.assoc] at this
    exact this
  refine ⟨Edge.mk (yonedaEquiv f) ?_ ?_⟩
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_one_eq_const, key, yonedaEquiv_symm_zero]
    exact h0
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_zero_eq_const, key, yonedaEquiv_symm_zero]
    exact h1

/-- `N(0 < 1)` has no edge `1 ⟶ 0`. -/
theorem not_edge_nerve_fin_two {x y : (nerve (Fin 2)) _⦋0⦌} (hx : nerveEquiv x = 1)
    (hy : nerveEquiv y = 0) (e : Edge x y) : False := by
  have h := leOfHom (nerve.homEquiv e)
  rw [hx, hy] at h
  exact absurd h (by decide)

/-- The edge `0 ⟶ 1` of `N(0 < 1)`. -/
def edgeZeroOne : Edge (X := nerve (Fin 2)) (nerveEquiv.symm 0) (nerveEquiv.symm 1) :=
  nerve.edgeMk (homOfLE (by decide))

/-- The map `Δ¹ ⟶ X` of an edge `a ⟶ b` sends `0` to `a`. -/
theorem edge_app_zero {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) :
    (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
  obtain ⟨f, hf⟩ : ∃ f, e.edge = yonedaEquiv f := ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
  rw [hf, Equiv.symm_apply_apply, ← e.src_eq, hf, ← stdSimplex.yonedaEquiv_δ_comp,
    stdSimplex.δ_one_eq_const]
  rfl

/-- The map `Δ¹ ⟶ X` of an edge `a ⟶ b` sends `1` to `b`. -/
theorem edge_app_one {X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) :
    (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
  obtain ⟨f, hf⟩ : ∃ f, e.edge = yonedaEquiv f := ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
  rw [hf, Equiv.symm_apply_apply, ← e.tgt_eq, hf, ← stdSimplex.yonedaEquiv_δ_comp,
    stdSimplex.δ_zero_eq_const]
  rfl

/-- Currying commutes with precomposition in the exponent. -/
theorem curry_eHomWhiskerRight {A A' W B : SSet.{u}} (f : A' ⟶ A) (k : A ⊗ W ⟶ B) :
    curry k ≫ eHomWhiskerRight SSet f B = curry (f ▷ W ≫ k) := by
  ext n x
  apply Functor.functorHom_ext
  intro m g
  ext y
  rfl

/-- `X ⟶ X^{Δ⁰}` is the curried projection. -/
theorem toEHomStdSimplexZero_eq_curry (B : SSet.{u}) :
    B.toEHomStdSimplexZero = curry (snd _ _) := by
  ext n x
  rfl

/-- The curried constant map at `m` is `m` read in `M^{Δ⁰}`. -/
theorem curry_const_eq_const_comp {M : SSet.{u}} (m : M _⦋0⦌) :
    (curry (const m : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ M) : (Δ[0] : SSet.{u}) ⟶ sHom Δ[0] M) =
      const m ≫ M.toEHomStdSimplexZero := by
  rw [toEHomStdSimplexZero_eq_curry]
  erw [← curry_natural_left]
  rw [whiskerLeft_snd, comp_const]

/-- Evaluating the vertex `f ∈ M^{Δ¹}` at the vertex `i` of `Δ¹`. -/
theorem curry_comp_evVertex_eq {M : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ M) (i : Fin 2) :
    (curry (fst _ _ ≫ f) : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj M) ≫ M.evVertex i =
      curry (const (f.app _ (stdSimplex.obj₀Equiv.symm i))) := by
  erw [curry_eHomWhiskerRight]
  congr 1
  rw [← Category.assoc, whiskerRight_fst, Category.assoc]
  have : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f =
      const (f.app _ (stdSimplex.obj₀Equiv.symm i)) := const_comp _ _
  rw [this, comp_const]

/-- The constant `K`-family at the vertex `f ∈ X^{Δ¹}`, evaluated at `i`. -/
theorem curry_snd_curry_comp_evVertex {K X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2) :
    curry (snd K Δ[0] ≫ curry (fst _ _ ≫ f)) ≫ (ihom K).map (X.evVertex i) =
      curry (snd K Δ[0] ≫ const (f.app _ (stdSimplex.obj₀Equiv.symm i)) ≫
        X.toEHomStdSimplexZero) := by
  erw [← curry_natural_right]
  congr 1
  erw [Category.assoc, curry_comp_evVertex_eq f i]
  rw [curry_const_eq_const_comp]

/-- Degenerate case: every vertex of a terminal simplicial set (the point `Δ⁰`) is initial.
Catches a definition that asks more than contractible mapping spaces (a non-identity condition,
an extra vertex). Catalogue: ht-def-initial-object. -/
theorem isHomInitial_of_isTerminal {Y : SSet.{u}} (hY : IsTerminal Y) (x : Y _⦋0⦌) :
    IsHomInitial Y x :=
  fun y ↦ trivialFibrations_toUnit_of_isTerminal (isTerminal_homSpace_of_isTerminal hY x y)

/-- Non-instance: in the nerve of `0 < 1` the vertex `1` is not initial, as `Map(1, 0)` is empty.
Catches `Map(w, v)` in place of `Map(v, w)` (terminal in disguise) and a condition that does not
force `Map(v, w)` nonempty (at most one map, a Kan condition only).
Catalogue: ht-def-initial-object. -/
theorem not_isHomInitial_nerve_fin_two_one :
    ¬ IsHomInitial (nerve (Fin 2)) (nerveEquiv.symm 1) := by
  intro h
  obtain ⟨v⟩ := nonempty_of_trivialFibrations_toUnit (h (nerveEquiv.symm 0))
  obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ v
  exact not_edge_nerve_fin_two (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _) e

/-- Characterisation: an initial vertex has an edge to every vertex (`Map(v, w)` is nonempty).
Catches the reversed mapping space and a condition without nonemptiness.
Catalogue: ht-def-initial-object. -/
theorem IsHomInitial.exists_edge {C : SSet.{u}} {x : C _⦋0⦌} (h : IsHomInitial C x)
    (y : C _⦋0⦌) : Nonempty (Edge x y) := by
  obtain ⟨v⟩ := nonempty_of_trivialFibrations_toUnit (h y)
  exact nonempty_edge_of_homSpace _ _ _ v

/-- Initiality holds at the point of `Δ⁰` and fails at `1 ∈ N(0 < 1)`.
Catches a constant (always true or always false) definition and the reversed mapping space.
Catalogue: ht-def-initial-object. -/
theorem isHomInitial_test :
    IsHomInitial (Δ[0] : SSet.{0}) (stdSimplex.obj₀Equiv.symm 0) ∧
      ¬ IsHomInitial (nerve (Fin 2)) (nerveEquiv.symm 1) :=
  ⟨isHomInitial_of_isTerminal stdSimplex.isTerminalObj₀ _, not_isHomInitial_nerve_fin_two_one⟩

/-- Evaluating the diagram `p`, read as a vertex of `X^K`, at the vertex `k` gives `p k`.
Catches an evaluation or a diagram vertex that loses `p` or `k`.
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells,
qt-con-stabilization-derivative-of-a-left-exact-functor,
ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
theorem evalAt_diagramVertex {K X : SSet.{u}} (p : K ⟶ X) (k : K _⦋0⦌) :
    (evalAt X k).app _ (diagramVertex p) = p.app _ k := by
  have hl : lift (const k) (curry (fst K Δ[0] ≫ p)) =
      lift (const k) (𝟙 _) ≫ K ◁ curry (fst K Δ[0] ≫ p) := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [diagramVertex, ← yonedaEquiv_comp, evalAt, ← Category.assoc, comp_lift, comp_const,
    Category.comp_id, hl, Category.assoc, whiskerLeft_curry_ihom_ev_app, ← Category.assoc,
    lift_fst, const_comp, ← yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

/-- The identity of `Δ¹`, as a vertex of `(Δ¹)^{Δ¹}`, evaluated at the vertex `1` is `1`.
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells,
qt-con-stabilization-derivative-of-a-left-exact-functor,
ht-con-the-theory-t-m-associated-to-a-monad-on-spaces-and-the-compa. -/
theorem evalAt_diagramVertex_stdSimplex_one :
    (evalAt (Δ[1] : SSet.{0}) (stdSimplex.obj₀Equiv.symm 1)).app _
      (diagramVertex (𝟙 (Δ[1] : SSet.{0}))) = stdSimplex.obj₀Equiv.symm 1 :=
  evalAt_diagramVertex _ _

/-- Evaluation is natural in the target: evaluating after composing with `g : X ⟶ Y` is composing
the value with `g`, in every simplicial degree. -/
theorem evalAt_naturality {K X Y : SSet.{u}} (g : X ⟶ Y) (k : K _⦋0⦌) :
    (ihom K).map g ≫ evalAt Y k = evalAt X k ≫ g := by
  have h : (ihom K).map g ≫ lift (const k) (𝟙 _) =
      lift (const k) (𝟙 _) ≫ K ◁ (ihom K).map g := by
    rw [comp_lift, comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]
  unfold evalAt
  rw [← Category.assoc, h, Category.assoc, ihom.ev_naturality, Category.assoc]

/-- The constant family at an edge `f : a ⟶ b` meets the cocone conditions under the constant
diagram at `a` with apex `b`. Fails when the two ends of `coconeSpace` are exchanged.
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells,
ht-def-colimit. -/
theorem coconeOfEdge_w {K X : SSet.{u}} {a b : X _⦋0⦌} (f : (Δ[1] : SSet.{u}) ⟶ X)
    (h0 : f.app _ (stdSimplex.obj₀Equiv.symm 0) = a)
    (h1 : f.app _ (stdSimplex.obj₀Equiv.symm 1) = b) :
    curry (snd K Δ[0] ≫ curry (fst _ _ ≫ f)) ≫
        lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)) =
      const b ≫ lift (const (diagramVertex ((const a : K ⟶ X) ≫ X.toEHomStdSimplexZero)))
        (curry (snd K X ≫ X.toEHomStdSimplexZero)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, comp_const]
    rw [curry_snd_curry_comp_evVertex, h0]
    erw [← yonedaEquiv_symm_zero (diagramVertex _)]
    rw [diagramVertex, Equiv.symm_apply_apply, ← Category.assoc, ← Category.assoc, comp_const,
      comp_const]
  · simp only [Category.assoc, lift_snd]
    rw [curry_snd_curry_comp_evVertex, h1]
    erw [← curry_natural_left]
    rw [whiskerLeft_snd_assoc]

/-- The cocone under the constant diagram at `a` with apex `b`, every leg `e`. -/
noncomputable def coconeOfEdge {K X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) :
    (coconeSpace (const a : K ⟶ X)) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (snd K Δ[0] ≫ curry (fst _ _ ≫ yonedaEquiv.symm e.edge)))
    (const b) (coconeOfEdge_w _ (edge_app_zero e) (edge_app_one e)))

/-- The apex of `coconeOfEdge e` is the target of `e`.
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells,
ht-def-colimit. -/
theorem coconeApex_coconeOfEdge {K X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) :
    coconeApex (coconeOfEdge (K := K) e) = b := by
  rw [coconeApex, coconeOfEdge, ← yonedaEquiv_comp]
  erw [pullback.lift_snd]
  rw [← yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

/-- The legs of `coconeOfEdge e` are `e` at every vertex of the shape.
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells,
ht-def-colimit. -/
theorem coconeLegs_coconeOfEdge {K X : SSet.{u}} {a b : X _⦋0⦌} (e : Edge a b) :
    coconeLegs (coconeOfEdge (K := K) e) =
      yonedaEquiv (curry (snd K Δ[0] ≫ curry (fst _ _ ≫ yonedaEquiv.symm e.edge))) := by
  rw [coconeLegs, coconeOfEdge, ← yonedaEquiv_comp]
  erw [pullback.lift_fst]
  rfl

/-- A cocone under a diagram equal to the constant one at `a`, with apex `b`, from an edge. -/
theorem exists_coconeApex_eq {K X : SSet.{u}} (p : K ⟶ X) {a b : X _⦋0⦌} (hp : p = const a)
    (e : Edge a b) : ∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = b := by
  subst hp
  exact ⟨coconeOfEdge e, coconeApex_coconeOfEdge e⟩

/-- Test (cocones): under the constant diagram at `0` in `N(0 < 1)` (shape `Δ⁰`), the edge
`0 ⟶ 1` is a cocone with apex `1`, read off by the projection `pullback.snd`. Under the cone
convention there is no such vertex (no edge `1 ⟶ 0`).
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells,
ht-def-colimit. -/
theorem coconeApex_coconeOfEdge_nerve :
    coconeApex (coconeOfEdge (K := Δ[0]) edgeZeroOne) =
        (pullback.snd _ _ : coconeSpace _ ⟶ nerve (Fin 2)).app _
          (coconeOfEdge (K := Δ[0]) edgeZeroOne) ∧
      nerveEquiv (coconeApex (coconeOfEdge (K := Δ[0]) edgeZeroOne)) = 1 :=
  ⟨rfl, (congrArg nerveEquiv (coconeApex_coconeOfEdge _)).trans (Equiv.apply_symm_apply _ _)⟩

/-- Test (legs): the legs of that cocone, read off by the projection `pullback.fst`, are the
edge `0 ⟶ 1` at every vertex of the shape.
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells,
ht-def-colimit. -/
theorem coconeLegs_coconeOfEdge_nerve :
    coconeLegs (coconeOfEdge (K := Δ[0]) edgeZeroOne) =
        (pullback.fst _ _ : coconeSpace _ ⟶ _).app _ (coconeOfEdge (K := Δ[0]) edgeZeroOne) ∧
      coconeLegs (coconeOfEdge (K := Δ[0]) edgeZeroOne) =
        yonedaEquiv (curry (snd Δ[0] Δ[0] ≫ curry (fst _ _ ≫ yonedaEquiv.symm edgeZeroOne.edge))) :=
  ⟨rfl, coconeLegs_coconeOfEdge _⟩

/-- Every cocone space of a diagram in a terminal simplicial set is terminal. -/
noncomputable def isTerminal_coconeSpace {K X : SSet.{u}} (hX : IsTerminal X) (p : K ⟶ X) :
    IsTerminal (coconeSpace p) :=
  isTerminal_pullback_of_isTerminal (isTerminal_ihom_obj (isTerminal_ihom_obj hX))
    (isTerminal_tensor_self (isTerminal_ihom_obj (isTerminal_ihom_obj hX))) hX

/-- Non-instance: in `N(0 < 1)`, a cocone with apex `1` is not a colimit when a cocone with apex `0`
exists. Catches the terminal (reversed) reading of colimit.
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells,
ht-def-colimit. -/
theorem not_isColimitCocone_nerve_fin_two {K : SSet.{0}} {p : K ⟶ nerve (Fin 2)}
    (c c₀ : (coconeSpace p) _⦋0⦌) (hc : nerveEquiv (coconeApex c) = 1)
    (h₀ : nerveEquiv (coconeApex c₀) = 0) : ¬ IsColimitCocone c := by
  intro h
  obtain ⟨v⟩ := nonempty_of_trivialFibrations_toUnit (h c₀)
  obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ v
  exact not_edge_nerve_fin_two hc h₀ (e.map (pullback.snd _ _))

/-- Every cocone of a diagram in `Δ⁰` is a colimit; under the empty diagram in `N(0 < 1)`
the cocone at `1` (the identity edge) is not. Catches a constant definition and the terminal
reading.
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells,
ht-def-colimit. -/
theorem isColimitCocone_test :
    (∀ (K : SSet.{0}) (p : K ⟶ Δ[0]) (c : (coconeSpace p) _⦋0⦌), IsColimitCocone c) ∧
      ¬ IsColimitCocone (coconeOfEdge (K := ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}))
        (X := nerve (Fin 2)) (Edge.id (nerveEquiv.symm 1))) := by
  refine ⟨fun K p c ↦ isHomInitial_of_isTerminal
    (isTerminal_coconeSpace stdSimplex.isTerminalObj₀ p) c, ?_⟩
  obtain ⟨c₀, hc₀⟩ := exists_coconeApex_eq
    (const (nerveEquiv.symm (1 : Fin 2)) :
      ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ nerve (Fin 2))
    ((Subcomplex.isInitialBot (X := Δ[0])).hom_ext _ _)
    (Edge.id (nerveEquiv.symm (0 : Fin 2) : (nerve (Fin 2)) _⦋0⦌))
  exact not_isColimitCocone_nerve_fin_two _ c₀
    ((congrArg nerveEquiv (coconeApex_coconeOfEdge _)).trans (Equiv.apply_symm_apply _ _))
    (by rw [hc₀, Equiv.apply_symm_apply])

/-- Every map `Δ⁰ ⟶ Δ⁰` sends every cocone to a colimit; the vertex `1 : Δ⁰ ⟶ N(0 < 1)`
sends no cocone under the empty diagram to a colimit (the image has apex `1`, not initial).
Catches a definition testing the source cocone instead of the image.
Catalogue: qt-def-barwick-schommer-pries-axiom-p3-internal-homs-over-the-cells. -/
theorem mapsToColimit_test :
    (∀ (K : SSet.{0}) (p : K ⟶ Δ[0]) (G : (Δ[0] : SSet.{0}) ⟶ Δ[0])
      (c : (coconeSpace p) _⦋0⦌), MapsToColimit G c) ∧
    ∀ c : (coconeSpace ((Subcomplex.isInitialBot (X := (Δ[0] : SSet.{0}))).to Δ[0])) _⦋0⦌,
      ¬ MapsToColimit (const (nerveEquiv.symm 1) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) c := by
  refine ⟨fun K p G c ↦ ?_, fun c ↦ ?_⟩
  · have hT := isTerminal_coconeSpace stdSimplex.isTerminalObj₀ (p ≫ G)
    exact ⟨yonedaEquiv (hT.from _), vertex_eq_of_isTerminal stdSimplex.isTerminalObj₀ _ _,
      vertex_eq_of_isTerminal (isTerminal_ihom_obj (isTerminal_ihom_obj
        stdSimplex.isTerminalObj₀)) _ _, isHomInitial_of_isTerminal hT _⟩
  · rintro ⟨c', happ, -, hc'⟩
    obtain ⟨c₀, hc₀⟩ := exists_coconeApex_eq ((Subcomplex.isInitialBot (X := Δ[0])).to Δ[0] ≫
        (const (nerveEquiv.symm 1) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)))
      ((Subcomplex.isInitialBot (X := Δ[0])).hom_ext _ _)
      (Edge.id (nerveEquiv.symm (0 : Fin 2) : (nerve (Fin 2)) _⦋0⦌))
    exact not_isColimitCocone_nerve_fin_two c' c₀
      (by rw [happ]; rfl) (by rw [hc₀, Equiv.apply_symm_apply]) hc'

/-- A constant map sends every vertex to its value. -/
theorem const_app_vertex {Z Y : SSet.{u}} (y : Y _⦋0⦌) (z : Z _⦋0⦌) :
    (const y : Z ⟶ Y).app _ z = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (Opposite.op ⦋0⦌) from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  simp

/-- Two maps to the nerve of `0 < 1` that agree on vertices are equal. -/
theorem sep_nerve_fin_two {A : SSet.{0}} (F G : A ⟶ nerve (Fin 2))
    (h : ∀ a : A _⦋0⦌, F.app _ a = G.app _ a) : F = G := by
  ext n s j
  have hF := ConcreteCategory.congr_hom (F.naturality (SimplexCategory.const ⦋0⦌ n.unop j).op) s
  have hG := ConcreteCategory.congr_hom (G.naturality (SimplexCategory.const ⦋0⦌ n.unop j).op) s
  simp only [ConcreteCategory.comp_apply] at hF hG
  exact congrArg (fun x ↦ ((nerveEquiv x : Fin 2) : ℕ)) (hF.symm.trans ((h _).trans hG))

/-- Exponentials with an empty exponent are terminal. -/
noncomputable def isTerminal_ihom_bot (Y : SSet.{u}) :
    IsTerminal ((ihom ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).obj Y) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ curry ((Subcomplex.isInitialBot.ofIso (mulZero Subcomplex.isInitialBot).symm).to Y))
    (fun _ _ ↦ uncurry_injective
      ((Subcomplex.isInitialBot.ofIso (mulZero Subcomplex.isInitialBot).symm).hom_ext _ _))

/-- In a simplicial set whose maps are determined by their vertices, `Map(x, y)` is a point as
soon as some map `Δ¹ ⟶ Y` runs from `x` to `y`. -/
noncomputable def isTerminal_homSpace_of_sep {Y : SSet.{u}}
    (hsep : ∀ {A : SSet.{u}} (F G : A ⟶ Y), (∀ a : A _⦋0⦌, F.app _ a = G.app _ a) → F = G)
    {x y : Y _⦋0⦌} (E : (Δ[1] : SSet.{u}) ⟶ Y) (h0 : E.app _ (stdSimplex.obj₀Equiv.symm 0) = x)
    (h1 : E.app _ (stdSimplex.obj₀Equiv.symm 1) = y) : IsTerminal (homSpace Y x y) := by
  unfold homSpace
  let f0 : (ihom Δ[1]).obj Y ⟶ Y ⊗ Y :=
    lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Y)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Y)
  let g0 : (Δ[0] : SSet.{u}) ⟶ Y ⊗ Y := lift (const x) (const y)
  have key {Z : SSet.{u}} (k : Z ⟶ pullback f0 g0) (i : Fin 2) (z : Z _⦋0⦌) :
      (uncurry (k ≫ pullback.fst f0 g0)).app _ (stdSimplex.obj₀Equiv.symm i, z) =
        if i = 0 then x else y := by
    have cond := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := f0) (g := g0)) (Opposite.op ⦋0⦌)) (k.app _ z)
    fin_cases i
    · exact (congrArg Prod.fst cond).trans
        (const_app_vertex (Z := (Δ[0] : SSet.{u})) x ((pullback.snd f0 g0).app _ (k.app _ z)))
    · show _ = y
      exact (congrArg Prod.snd cond).trans
        (const_app_vertex (Z := (Δ[0] : SSet.{u})) y ((pullback.snd f0 g0).app _ (k.app _ z)))
  refine IsTerminal.ofUniqueHom (fun Z ↦ pullback.lift (curry (fst _ _ ≫ E))
    (stdSimplex.isTerminalObj₀.from Z) ?_)
    (fun _ _ ↦ pullback.hom_ext (uncurry_injective (hsep _ _ ?_))
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
  · apply CartesianMonoidalCategory.hom_ext <;> apply hsep <;> intro z
    · change E.app _ (stdSimplex.obj₀Equiv.symm 0) = (const x).app _ _
      rw [h0, const_app_vertex]
    · change E.app _ (stdSimplex.obj₀Equiv.symm 1) = (const y).app _ _
      rw [h1, const_app_vertex]
  · rintro ⟨t, z⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    exact (key _ i z).trans (key _ i z).symm

/-- In the nerve of `0 < 1` the vertex `0` is initial (`Map(0, w)` is a point).
Catches `Map(w, v)` in place of `Map(v, w)` (`Map(1, 0)` is empty) and a definition asking too
much (an empty or always-false condition). Catalogue: ht-def-initial-object. -/
theorem isHomInitial_nerve_fin_two_zero : IsHomInitial (nerve (Fin 2)) (nerveEquiv.symm 0) := by
  intro w
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective w
  exact trivialFibrations_toUnit_of_isTerminal (isTerminal_homSpace_of_sep sep_nerve_fin_two
    _ (edge_app_zero (nerve.edgeMk (homOfLE (Fin.zero_le b))))
    (edge_app_one (nerve.edgeMk (homOfLE (Fin.zero_le b)))))

/-- Cocones under the empty diagram in `N(0 < 1)` are determined by their apex. -/
theorem sep_coconeSpace_bot {A : SSet.{0}} (F G : A ⟶ coconeSpace
      ((Subcomplex.isInitialBot (X := (Δ[0] : SSet.{0}))).to (nerve (Fin 2))))
    (h : ∀ a : A _⦋0⦌, F.app _ a = G.app _ a) : F = G :=
  pullback.hom_ext ((isTerminal_ihom_bot _).hom_ext _ _) (sep_nerve_fin_two _ _ fun a ↦
    congrArg ((pullback.snd _ _ : coconeSpace _ ⟶ nerve (Fin 2)).app _) (h a))

/-- Under the empty diagram in `N(0 < 1)`, a cocone with apex `0` is a colimit.
Catches the terminal reading of colimit (`Map(w, c)` in place of `Map(c, w)`).
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells, ht-def-colimit. -/
theorem isColimitCocone_nerve_fin_two_of_apex_zero :
    ∀ c : (coconeSpace ((Subcomplex.isInitialBot (X := (Δ[0] : SSet.{0}))).to
      (nerve (Fin 2)))) _⦋0⦌, nerveEquiv (coconeApex c) = 0 → IsColimitCocone c := by
  intro c hc w
  obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective (coconeApex w)
  have hv (p q : (coconeSpace ((Subcomplex.isInitialBot (X := (Δ[0] : SSet.{0}))).to
      (nerve (Fin 2)))) _⦋0⦌) (h : coconeApex p = coconeApex q) : p = q :=
    yonedaEquiv.symm.injective (pullback.hom_ext ((isTerminal_ihom_bot _).hom_ext _ _) (by
      rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, const_comp, const_comp]
      exact congrArg const h))
  let E : (Δ[1] : SSet.{0}) ⟶
      coconeSpace ((Subcomplex.isInitialBot (X := (Δ[0] : SSet.{0}))).to (nerve (Fin 2))) :=
    pullback.lift ((isTerminal_ihom_bot _).from _)
      (yonedaEquiv.symm (nerve.edgeMk (homOfLE (Fin.zero_le b))).edge)
      ((isTerminal_tensor_self (isTerminal_ihom_bot _)).hom_ext _ _)
  refine trivialFibrations_toUnit_of_isTerminal
    (isTerminal_homSpace_of_sep sep_coconeSpace_bot E (hv _ _ ?_) (hv _ _ ?_))
  · change (E ≫ pullback.snd _ _).app _ _ = _
    rw [pullback.lift_snd]
    exact (edge_app_zero (nerve.edgeMk (homOfLE (Fin.zero_le b)))).trans
      (nerveEquiv.symm_apply_eq.mpr hc.symm)
  · change (E ≫ pullback.snd _ _).app _ _ = _
    rw [pullback.lift_snd]
    exact (edge_app_one (nerve.edgeMk (homOfLE (Fin.zero_le b)))).trans hb

/-- Under the constant diagram at `0` in `N(0 < 1)` (shape `Δ⁰`) some cocone has apex
`1`. Catches the cone convention in `coconeSpace` and legs evaluated at `0` at both ends.
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells, ht-def-colimit. -/
theorem exists_coconeApex_one_nerve :
    ∃ c : (coconeSpace (const (nerveEquiv.symm (0 : Fin 2)) :
      (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))) _⦋0⦌, nerveEquiv (coconeApex c) = 1 :=
  ⟨coconeOfEdge edgeZeroOne, coconeApex_coconeOfEdge_nerve.2⟩

/-- Under the constant diagram at `0` in `N(0 < 1)` (shape `Δ⁰`) some cocone has apex
`1`, and it is not a colimit cocone, the colimit of this diagram being `0`. Catches the cone
convention in `coconeSpace` and legs evaluated at `0` at both ends, under which no cocone of this
diagram has apex `1`. -/
theorem exists_coconeApex_one_nerve_not_isColimitCocone :
    ∃ c : (coconeSpace (const (nerveEquiv.symm (0 : Fin 2)) :
      (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))) _⦋0⦌,
        nerveEquiv (coconeApex c) = 1 ∧ ¬ IsColimitCocone c := by
  refine ⟨coconeOfEdge edgeZeroOne, coconeApex_coconeOfEdge_nerve.2, ?_⟩
  have e0 : Edge (X := nerve (Fin 2)) (nerveEquiv.symm 0) (nerveEquiv.symm 0) := Edge.id _
  exact not_isColimitCocone_nerve_fin_two _ (coconeOfEdge e0) coconeApex_coconeOfEdge_nerve.2
    ((congrArg nerveEquiv (coconeApex_coconeOfEdge _)).trans (Equiv.apply_symm_apply _ _))

/-- Maps into an exponential are determined by their vertices when maps into the base are. -/
theorem sep_ihom_obj {K Z : SSet.{u}}
    (hZ : ∀ {A : SSet.{u}} (F G : A ⟶ Z), (∀ a : A _⦋0⦌, F.app _ a = G.app _ a) → F = G)
    {A : SSet.{u}} (F G : A ⟶ (ihom K).obj Z) (h : ∀ a : A _⦋0⦌, F.app _ a = G.app _ a) :
    F = G := by
  apply uncurry_injective
  apply hZ
  rintro ⟨k, a⟩
  rw [uncurry_eq, uncurry_eq]
  change ((ihom.ev K).app Z).app _ (k, F.app _ a) = ((ihom.ev K).app Z).app _ (k, G.app _ a)
  rw [h a]

/-- Maps into a product are determined by their vertices when maps into the factors are. -/
theorem sep_tensor_of_sep {Z W : SSet.{u}}
    (hZ : ∀ {A : SSet.{u}} (F G : A ⟶ Z), (∀ a : A _⦋0⦌, F.app _ a = G.app _ a) → F = G)
    (hW : ∀ {A : SSet.{u}} (F G : A ⟶ W), (∀ a : A _⦋0⦌, F.app _ a = G.app _ a) → F = G)
    {A : SSet.{u}} (F G : A ⟶ Z ⊗ W) (h : ∀ a : A _⦋0⦌, F.app _ a = G.app _ a) : F = G :=
  CartesianMonoidalCategory.hom_ext _ _ (hZ _ _ fun a ↦ congrArg ((fst Z W).app _) (h a))
    (hW _ _ fun a ↦ congrArg ((snd Z W).app _) (h a))

/-- Maps into a cocone space in `N(0 < 1)` are determined by their vertices. -/
theorem sep_coconeSpace_nerve {K : SSet.{0}} (p : K ⟶ nerve (Fin 2)) {A : SSet.{0}}
    (F G : A ⟶ coconeSpace p) (h : ∀ a : A _⦋0⦌, F.app _ a = G.app _ a) : F = G :=
  pullback.hom_ext
    (sep_ihom_obj (sep_ihom_obj sep_nerve_fin_two) _ _ fun a ↦
      congrArg ((pullback.fst _ _ : coconeSpace p ⟶ _).app _) (h a))
    (sep_nerve_fin_two _ _ fun a ↦
      congrArg ((pullback.snd _ _ : coconeSpace p ⟶ nerve (Fin 2)).app _) (h a))

/-- Two maps out of `Δ¹` into a simplicial set whose maps are determined by vertices agree as
soon as they agree at both vertices of `Δ¹`. -/
theorem eq_of_const_comp_stdSimplex_one {Z : SSet.{u}}
    (hZ : ∀ {A : SSet.{u}} (F G : A ⟶ Z), (∀ a : A _⦋0⦌, F.app _ a = G.app _ a) → F = G)
    (F G : (Δ[1] : SSet.{u}) ⟶ Z)
    (h : ∀ i : Fin 2, (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ F =
      const (stdSimplex.obj₀Equiv.symm i) ≫ G) : F = G := by
  apply hZ
  intro a
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  have := congrArg yonedaEquiv (h i)
  rwa [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_const] at this

/-- `X ⟶ X^{Δ⁰}` is injective on vertices. -/
theorem toEHomStdSimplexZero_app_injective {X : SSet.{u}} {a a' : X _⦋0⦌}
    (h : X.toEHomStdSimplexZero.app _ a = X.toEHomStdSimplexZero.app _ a') : a = a' := by
  have e : uncurry X.toEHomStdSimplexZero = snd _ _ := by
    rw [toEHomStdSimplexZero_eq_curry, uncurry_curry]
  have e2 := congrArg (fun F ↦ F.app _ (stdSimplex.obj₀Equiv.symm 0, a)) e
  have e3 := congrArg (fun F ↦ F.app _ (stdSimplex.obj₀Equiv.symm 0, a')) e
  change ((ihom.ev (Δ[0] : SSet.{u})).app X).app _
    (stdSimplex.obj₀Equiv.symm 0, X.toEHomStdSimplexZero.app _ a) = a at e2
  change ((ihom.ev (Δ[0] : SSet.{u})).app X).app _
    (stdSimplex.obj₀Equiv.symm 0, X.toEHomStdSimplexZero.app _ a') = a' at e3
  rw [h] at e2
  exact e2.symm.trans e3

/-- A vertex `a` is recovered from the constant `K`-family at `a`, read in `X^{Δ⁰}`. -/
theorem eq_of_const_comp_curry_snd {K X : SSet.{u}} (k : K _⦋0⦌) {a a' : X _⦋0⦌}
    (h : (const a : (Δ[0] : SSet.{u}) ⟶ X) ≫ curry (snd K X ≫ X.toEHomStdSimplexZero) =
      const a' ≫ curry (snd K X ≫ X.toEHomStdSimplexZero)) : a = a' := by
  rw [← curry_natural_left, ← curry_natural_left] at h
  have h2 := congrArg uncurry h
  rw [uncurry_curry, uncurry_curry, whiskerLeft_snd_assoc, whiskerLeft_snd_assoc] at h2
  have h3 := congrArg (fun F ↦ F.app _ (k, stdSimplex.obj₀Equiv.symm 0)) h2
  change X.toEHomStdSimplexZero.app _ ((const a : (Δ[0] : SSet.{u}) ⟶ X).app _
      (stdSimplex.obj₀Equiv.symm 0)) = X.toEHomStdSimplexZero.app _
      ((const a' : (Δ[0] : SSet.{u}) ⟶ X).app _ (stdSimplex.obj₀Equiv.symm 0)) at h3
  rw [const_app_vertex, const_app_vertex] at h3
  exact toEHomStdSimplexZero_app_injective h3

/-- A vertex of the legs of a cocone of shape `Δ⁰` is the constant family at a map `Δ¹ ⟶ X`. -/
theorem exists_eq_curry_snd_curry_fst {X : SSet.{u}}
    (L : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[0]).obj ((ihom Δ[1]).obj X)) :
    ∃ f : (Δ[1] : SSet.{u}) ⟶ X, L = curry (snd Δ[0] Δ[0] ≫ curry (fst _ _ ≫ f)) := by
  refine ⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
    uncurry (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ uncurry L), ?_⟩
  have e1 : (fst (Δ[1] : SSet.{u}) Δ[0] ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)) =
      𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst, Category.comp_id,
      Category.id_comp]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have e2 : (snd (Δ[0] : SSet.{u}) Δ[0] ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) =
      𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
  rw [← Category.assoc (fst _ _), e1, Category.id_comp, curry_uncurry, ← Category.assoc, e2,
    Category.id_comp, curry_uncurry]

/-- The legs of a cocone of shape `Δ⁰` under the vertex `x₀` run from `x₀` to the apex. -/
theorem legs_endpoints {X : SSet.{u}} (x₀ : X _⦋0⦌)
    (w : (coconeSpace (const x₀ : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hf : yonedaEquiv.symm w ≫ pullback.fst _ _ = curry (snd Δ[0] Δ[0] ≫ curry (fst _ _ ≫ f))) :
    f.app _ (stdSimplex.obj₀Equiv.symm 0) = x₀ ∧ f.app _ (stdSimplex.obj₀Equiv.symm 1) =
      coconeApex w := by
  have cond := yonedaEquiv.symm w ≫= pullback.condition
  rw [← Category.assoc, hf] at cond
  erw [coconeOfEdge_w (K := Δ[0]) f rfl rfl] at cond
  rw [← Category.assoc, yonedaEquiv_symm_comp, yonedaEquiv_symm_zero] at cond
  constructor
  · have c1 := congrArg (· ≫ fst _ _) cond
    simp only [Category.assoc, lift_fst, comp_const] at c1
    have c2 := congrArg yonedaEquiv c1
    rw [yonedaEquiv_const, yonedaEquiv_const, diagramVertex, diagramVertex] at c2
    have c3 := congrArg uncurry (yonedaEquiv.injective c2)
    rw [uncurry_curry, uncurry_curry] at c3
    have c4 := congrArg
      (fun F ↦ F.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) c3
    change X.toEHomStdSimplexZero.app _ ((const (f.app _ (stdSimplex.obj₀Equiv.symm 0)) :
        (Δ[0] : SSet.{u}) ⟶ X).app _ (stdSimplex.obj₀Equiv.symm 0)) =
      X.toEHomStdSimplexZero.app _ ((const x₀ : (Δ[0] : SSet.{u}) ⟶ X).app _
        (stdSimplex.obj₀Equiv.symm 0)) at c4
    rw [const_app_vertex, const_app_vertex] at c4
    exact toEHomStdSimplexZero_app_injective c4
  · have c1 := congrArg (· ≫ snd _ _) cond
    simp only [Category.assoc, lift_snd] at c1
    exact eq_of_const_comp_curry_snd (stdSimplex.obj₀Equiv.symm 0) c1

/-- In `N(0 < 1)`, a cocone under a vertex, of shape `Δ⁰`, is determined by its apex. -/
theorem eq_of_coconeApex_eq_nerve (x₀ : (nerve (Fin 2)) _⦋0⦌)
    (w w' : (coconeSpace (const x₀ : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2))) _⦋0⦌)
    (h : coconeApex w = coconeApex w') : w = w' := by
  apply yonedaEquiv.symm.injective
  obtain ⟨f, hf⟩ := exists_eq_curry_snd_curry_fst (yonedaEquiv.symm w ≫ pullback.fst _ _)
  obtain ⟨f', hf'⟩ := exists_eq_curry_snd_curry_fst (yonedaEquiv.symm w' ≫ pullback.fst _ _)
  have e := legs_endpoints x₀ w f hf
  have e' := legs_endpoints x₀ w' f' hf'
  have hff' : f = f' := by
    apply sep_nerve_fin_two
    intro a
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact e.1.trans e'.1.symm
    · exact e.2.trans (h.trans e'.2.symm)
  refine pullback.hom_ext ?_ ?_
  · rw [hff'] at hf
    exact hf.trans hf'.symm
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg yonedaEquiv.symm h

/-- The pointwise minimum `Δ¹ × N(0 < 1) ⟶ N(0 < 1)`. -/
def minNerve : (Δ[1] : SSet.{0}) ⊗ nerve (Fin 2) ⟶ nerve (Fin 2) where
  app n := TypeCat.ofHom fun x ↦ Monotone.functor
    (f := fun k ↦ min (stdSimplex.asOrderHom x.1 k) (x.2.obj k))
    (fun _ _ h ↦ min_le_min ((stdSimplex.asOrderHom x.1).monotone h) (x.2.monotone h))
  naturality _ _ _ := by
    ext
    rfl

/-- The minimum at a pair of vertices. -/
theorem minNerve_app_vertex (i : Fin 2) (y : (nerve (Fin 2)) _⦋0⦌) :
    minNerve.app _ (stdSimplex.obj₀Equiv.symm i, y) = nerveEquiv.symm (min i (nerveEquiv y)) :=
  nerveEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)

/-- In `N(0 < 1)`, under the diagram of shape `Δ⁰` at `0`, the cocone with apex `0` and
identity leg is a colimit: a non-empty diagram whose colimit cocone is initial in the fat slice.
Catches the terminal reading of colimit (no edge from the apex `1` back to `0`).
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells, ht-def-colimit. -/
theorem isColimitCocone_coconeOfEdge_id_nerve :
    IsColimitCocone (coconeOfEdge (K := (Δ[0] : SSet.{0})) (X := nerve (Fin 2))
      (Edge.id (nerveEquiv.symm (0 : Fin 2)))) := by
  intro w
  obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective (coconeApex w)
  let B : (Δ[1] : SSet.{0}) ⟶ nerve (Fin 2) :=
    yonedaEquiv.symm (nerve.edgeMk (homOfLE (Fin.zero_le b))).edge
  let m : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ nerve (Fin 2) := Δ[1] ◁ B ≫ minNerve
  have hm (t : (Δ[1] : SSet.{0}) _⦋0⦌) (i : Fin 2) :
      (lift (𝟙 _) (const t) ≫ m).app _ (stdSimplex.obj₀Equiv.symm i) =
        nerveEquiv.symm (min i (nerveEquiv (B.app _ t))) := by
    change minNerve.app _ (stdSimplex.obj₀Equiv.symm i,
      B.app _ ((const t : (Δ[1] : SSet.{0}) ⟶ Δ[1]).app _ (stdSimplex.obj₀Equiv.symm i))) = _
    rw [const_app_vertex, minNerve_app_vertex]
  have hB0 : B.app _ (stdSimplex.obj₀Equiv.symm 0) = nerveEquiv.symm 0 := edge_app_zero _
  have hB1 : B.app _ (stdSimplex.obj₀Equiv.symm 1) = nerveEquiv.symm b := edge_app_one _
  have hslice (t : (Δ[1] : SSet.{0}) _⦋0⦌) :
      (const t : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫ curry (snd Δ[0] Δ[1] ≫ curry m) =
        curry (snd Δ[0] Δ[0] ≫ curry (fst _ _ ≫ (lift (𝟙 _) (const t) ≫ m))) := by
    rw [← curry_natural_left, whiskerLeft_snd_assoc, ← curry_natural_left]
    congr 3
  have cond : curry (snd Δ[0] Δ[1] ≫ curry m) ≫
      lift ((ihom Δ[0]).map ((nerve (Fin 2)).evVertex 0))
        ((ihom Δ[0]).map ((nerve (Fin 2)).evVertex 1)) =
      B ≫ lift (const (diagramVertex ((const (nerveEquiv.symm (0 : Fin 2)) :
          (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) ≫ (nerve (Fin 2)).toEHomStdSimplexZero)))
        (curry (snd Δ[0] (nerve (Fin 2)) ≫ (nerve (Fin 2)).toEHomStdSimplexZero)) := by
    apply eq_of_const_comp_stdSimplex_one
      (sep_tensor_of_sep (sep_ihom_obj (sep_ihom_obj sep_nerve_fin_two))
        (sep_ihom_obj (sep_ihom_obj sep_nerve_fin_two)))
    intro j
    have h0 : (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm j)) ≫ m).app _
        (stdSimplex.obj₀Equiv.symm 0) = nerveEquiv.symm (0 : Fin 2) := by
      rw [hm, min_eq_left (Fin.zero_le _)]
    have h1 : (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm j)) ≫ m).app _
        (stdSimplex.obj₀Equiv.symm 1) = B.app _ (stdSimplex.obj₀Equiv.symm j) := by
      have hle : nerveEquiv (B.app _ (stdSimplex.obj₀Equiv.symm j)) ≤ (1 : Fin 2) :=
        Fin.le_last _
      rw [hm, min_eq_right hle]
      exact Equiv.symm_apply_apply _ _
    erw [← Category.assoc, hslice]
    erw [coconeOfEdge_w (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm j)) ≫ m) h0 h1]
    erw [← Category.assoc, const_comp]
  let E : (Δ[1] : SSet.{0}) ⟶ coconeSpace (const (nerveEquiv.symm (0 : Fin 2)) :
      (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) :=
    pullback.lift (curry (snd Δ[0] Δ[1] ≫ curry m)) B cond
  have hE : E ≫ pullback.snd _ _ = B := pullback.lift_snd _ _ _
  refine trivialFibrations_toUnit_of_isTerminal
    (isTerminal_homSpace_of_sep (sep_coconeSpace_nerve _) E
      (eq_of_coconeApex_eq_nerve _ _ _ ?_) (eq_of_coconeApex_eq_nerve _ _ _ ?_))
  · change (E ≫ pullback.snd _ _).app _ _ = _
    erw [hE, hB0, coconeApex_coconeOfEdge]
  · change (E ≫ pullback.snd _ _).app _ _ = _
    erw [hE, hB1, hb]

/-- The diagram vertex of `p`, read back as a map `Δ⁰ ⟶ X^K` and uncurried, is `p` on `K × Δ⁰`.
Catches a diagram vertex that loses `p` or reads it through another map.
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells. -/
theorem uncurry_yonedaEquiv_symm_diagramVertex {K X : SSet.{u}} (p : K ⟶ X) :
    uncurry (yonedaEquiv.symm (diagramVertex p)) = fst K Δ[0] ≫ p := by
  rw [diagramVertex, Equiv.symm_apply_apply, uncurry_curry]

/-- Diagrams `K ⟶ X` and vertices of `X^K` correspond one to one through `diagramVertex`.
Catches a diagram vertex that is not injective (a constant) or misses vertices of `X^K`.
Catalogue: qt-def-barwick-schommer-pries-axiom-p1-generation-by-cells. -/
theorem diagramVertex_bijective (K X : SSet.{u}) :
    Function.Bijective (diagramVertex : (K ⟶ X) → ((ihom K).obj X) _⦋0⦌) := by
  have e : fst K (Δ[0] : SSet.{u}) ≫ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
  · have h := congrArg uncurry (congrArg yonedaEquiv.symm hpq)
    rw [uncurry_yonedaEquiv_symm_diagramVertex, uncurry_yonedaEquiv_symm_diagramVertex] at h
    have h' := congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·) h
    simpa only [← Category.assoc, lift_fst, Category.id_comp] using h'
  · refine ⟨lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry (yonedaEquiv.symm x), ?_⟩
    rw [diagramVertex, ← Category.assoc, e, Category.id_comp, curry_uncurry,
      Equiv.apply_symm_apply]

/-- Every mapping space out of an initial vertex is a Kan complex: its map to the point lifts
against every monomorphism, so against the horn inclusions.
Catalogue: ht-def-initial-object. -/
theorem IsHomInitial.kanComplex_homSpace {Q : SSet.{u}} {v : Q _⦋0⦌} (h : IsHomInitial Q v)
    (w : Q _⦋0⦌) : KanComplex (homSpace Q v w) := by
  rw [KanComplex.iff]
  intro n i f hf
  have := h w Λ[n + 1, i].ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq hf.desc Λ[n + 1, i].ι (toUnit _) (toUnit _) :=
    ⟨isTerminalTensorUnit.hom_ext _ _⟩
  refine ⟨sq.lift, fun j hj ↦ ?_⟩
  rw [← horn.ι_ι i j hj, Category.assoc, sq.fac_left, horn.IsCompatible.ι_desc]

end SSet.ColimitChecks

namespace SSet

/-- Initial vertices of the nerve of a preorder: the vertex `a` is initial exactly when `a` lies
below every element of `P`, because `Map(a, b)` is a point when `a ≤ b` and is empty
otherwise. -/
theorem isHomInitial_nerve_iff {P : Type u} [Preorder P] (a : P) :
    IsHomInitial (nerve P) (nerveEquiv.symm a) ↔ ∀ b : P, a ≤ b := by
  constructor
  · intro h b
    exact (trivialFibrations_toUnit_homSpace_nerve_iff a b).1 (h _)
  · intro h w
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff a b).2 (h b)

/-- The nerve of a preorder is a quasi-category, so the examples of this section are initial
objects of ∞-categories in the sense of the source. -/
theorem quasicategory_nerve_of_preorder (P : Type u) [Preorder P] : (nerve P).Quasicategory :=
  inferInstance

/-- The least element of a preorder is an initial vertex of its nerve. -/
theorem isHomInitial_nerve_bot (P : Type u) [Preorder P] [OrderBot P] :
    IsHomInitial (nerve P) (nerveEquiv.symm ⊥) :=
  (isHomInitial_nerve_iff ⊥).2 fun _ => bot_le

/-- The nerve of `0 < 1` has two distinct vertices, and exactly one of them, `0`, is initial. -/
theorem isHomInitial_nerve_fin_two_iff :
    (nerveEquiv.symm 0 : (nerve (Fin 2)) _⦋0⦌) ≠ nerveEquiv.symm 1 ∧
      ∀ v : (nerve (Fin 2)) _⦋0⦌, IsHomInitial (nerve (Fin 2)) v ↔ v = nerveEquiv.symm 0 := by
  refine ⟨fun h => absurd (nerveEquiv.symm.injective h) (by decide), fun v => ?_⟩
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
  rw [isHomInitial_nerve_iff]
  constructor
  · intro h
    exact congrArg nerveEquiv.symm (le_antisymm (h 0) (Fin.zero_le a))
  · intro h b
    have ha : a = 0 := nerveEquiv.symm.injective h
    rw [ha]
    exact Fin.zero_le b

/-- A vertex with edges in and out: in the nerve of `0 < 1 < 2` the vertex `0` is initial, while
`1`, which receives an edge from `0` and sends one to `2`, is not. -/
theorem isHomInitial_nerve_fin_three :
    IsHomInitial (nerve (Fin 3)) (nerveEquiv.symm 0) ∧
      ¬ IsHomInitial (nerve (Fin 3)) (nerveEquiv.symm 1) :=
  ⟨(isHomInitial_nerve_iff 0).2 fun b => Fin.zero_le b,
    fun h => absurd ((isHomInitial_nerve_iff 1).1 h 0) (by decide)⟩

/-- A quasi-category without an initial object: no vertex of the nerve of `ℤ` is initial. -/
theorem not_isHomInitial_nerve_int (n : ℤ) : ¬ IsHomInitial (nerve ℤ) (nerveEquiv.symm n) :=
  fun h => absurd ((isHomInitial_nerve_iff n).1 h (n - 1)) (by omega)

/-- The natural numbers have an initial object and it is `0`. -/
theorem isHomInitial_nerve_nat_iff (n : ℕ) :
    IsHomInitial (nerve ℕ) (nerveEquiv.symm n) ↔ n = 0 := by
  rw [isHomInitial_nerve_iff]
  exact ⟨fun h => Nat.le_zero.1 (h 0), fun h b => h ▸ Nat.zero_le b⟩

/-- Weak contractibility in its combinatorial form: a vertex `v` is initial exactly when, for
every vertex `w`, every sphere `∂Δ[n] ⟶ Map(v, w)` extends over the simplex `Δ[n]`. For `n = 0`
this says that `Map(v, w)` has a vertex, for `n = 1` that any two of its vertices are joined by
an edge. -/
theorem isHomInitial_iff_forall_boundary {Q : SSet.{u}} (v : Q _⦋0⦌) :
    IsHomInitial Q v ↔ ∀ (w : Q _⦋0⦌) (n : ℕ) (s : (∂Δ[n] : SSet.{u}) ⟶ homSpace Q v w),
      ∃ d : Δ[n] ⟶ homSpace Q v w, ∂Δ[n].ι ≫ d = s :=
  forall_congr' fun _ => trivialFibrations_toUnit_iff_boundary _

/-- Two initial vertices are joined by edges in both directions. -/
theorem IsHomInitial.nonempty_edge_and_nonempty_edge {Q : SSet.{u}} {v v' : Q _⦋0⦌}
    (h : IsHomInitial Q v) (h' : IsHomInitial Q v') :
    Nonempty (Edge v v') ∧ Nonempty (Edge v' v) := by
  obtain ⟨x⟩ := nonempty_hom_of_trivialFibrations_toUnit (h v')
  obtain ⟨y⟩ := nonempty_hom_of_trivialFibrations_toUnit (h' v)
  exact ⟨nonempty_edge_of_homSpace Q v v' x, nonempty_edge_of_homSpace Q v' v y⟩

end SSet

namespace SSet

/-! ### Colimits in the nerve of a preorder -/

/-- Nerve compatibility. In the nerve of a preorder `P`, a cocone of a diagram `p : K ⟶ N(P)`, of
any shape `K`, is a colimit cocone exactly when its apex is a least upper bound of the elements
`p k`, `k` a vertex of `K`: the colimits of the source, in the preorders among the
∞-categories, are the suprema. -/
theorem isColimitCocone_nerve_iff_isLUB_range {P : Type u} [Preorder P] {K : SSet.{u}}
    (p : K ⟶ nerve P) (c : (coconeSpace p) _⦋0⦌) :
    IsColimitCocone c ↔
      IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) (nerveEquiv (coconeApex c)) :=
  isColimitCocone_nerve_iff_isLUB p c

/-- Existence. A diagram in the nerve of a preorder has a colimit cocone with apex `b` exactly
when `b` is a least upper bound of the diagram. -/
theorem exists_isColimitCocone_nerve_iff {P : Type u} [Preorder P] {K : SSet.{u}}
    (p : K ⟶ nerve P) (b : P) :
    (∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c ∧ nerveEquiv (coconeApex c) = b) ↔
      IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) b := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (isColimitCocone_nerve_iff_isLUB p c).1 hc
  · intro hb
    obtain ⟨c, rfl⟩ := exists_coconeApex_eq_of_upperBound p b fun k => hb.1 ⟨k, rfl⟩
    exact ⟨c, (isColimitCocone_nerve_iff_isLUB p c).2 hb, rfl⟩

/-- The two notions of a colimit agree in the nerve of a preorder: a vertex is the apex of a
colimit cocone in the cocone space exactly when some map `K ⊗ Δ[1] ⟶ nerve P` that starts from
the diagram is a colimit cocone with that vertex in the sense of `InfinityCat.IsColimitCocone`,
where the cocones are the vertices of the alternative slice. -/
theorem exists_isColimitCocone_nerve_iff_infinityCat {P : Type u} [Preorder P] {K : SSet.{u}}
    (p : K ⟶ nerve P) (b : P) :
    (∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c ∧ nerveEquiv (coconeApex c) = b) ↔
      ∃ h : K ⊗ Δ[1] ⟶ nerve P,
        ι₀ ≫ h = p ∧ InfinityCat.IsColimitCocone h (nerveEquiv.symm b) := by
  rw [exists_isColimitCocone_nerve_iff]
  constructor
  · exact InfinityCat.exists_isColimitCocone_nerve p b
  · rintro ⟨h, rfl, hh⟩
    exact ((InfinityCat.isColimitCocone_nerve_iff h b).1 hh).2

/-- Uniqueness. In the nerve of a partial order a diagram has at most one colimit cocone. -/
theorem isColimitCocone_nerve_unique {P : Type u} [PartialOrder P] {K : SSet.{u}}
    (p : K ⟶ nerve P) {c c' : (coconeSpace p) _⦋0⦌} (h : IsColimitCocone c)
    (h' : IsColimitCocone c') : c = c' :=
  coconeApex_injective_nerve p (nerveEquiv.injective
    (((isColimitCocone_nerve_iff_isLUB p c).1 h).unique
      ((isColimitCocone_nerve_iff_isLUB p c').1 h')))

/-- The universal property, in any simplicial set: the apex of a colimit cocone has an edge to
the apex of every cocone of the diagram, and the mapping space from a colimit cocone to any
cocone is a Kan complex. -/
theorem IsColimitCocone.nonempty_edge_coconeApex {K X : SSet.{u}} {p : K ⟶ X}
    {c : (coconeSpace p) _⦋0⦌} (h : IsColimitCocone c) (c' : (coconeSpace p) _⦋0⦌) :
    Nonempty (Edge (coconeApex c) (coconeApex c')) ∧
      KanComplex (homSpace (coconeSpace p) c c') := by
  obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (h c')
  obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ v
  exact ⟨⟨e.map (pullback.snd _ _)⟩, kanComplex_of_trivialFibrations_toUnit (h c')⟩

/-- Uniqueness up to equivalence, in any simplicial set: the apices of two colimit cocones of
one diagram are joined by edges in both directions. -/
theorem IsColimitCocone.nonempty_edge_and_nonempty_edge {K X : SSet.{u}} {p : K ⟶ X}
    {c c' : (coconeSpace p) _⦋0⦌} (h : IsColimitCocone c) (h' : IsColimitCocone c') :
    Nonempty (Edge (coconeApex c) (coconeApex c')) ∧
      Nonempty (Edge (coconeApex c') (coconeApex c)) :=
  ⟨(h.nonempty_edge_coconeApex c').1, (h'.nonempty_edge_coconeApex c).1⟩

/-- The empty diagram, in any simplicial set `X`: under a diagram of initial (empty) shape the
cocones are the vertices of `X`, and a cocone is a colimit cocone exactly when its apex is an
initial vertex.  The colimit of the empty diagram is the initial object. -/
theorem isColimitCocone_empty_iff {K X : SSet.{u}} (hK : IsInitial K) (p : K ⟶ X) :
    Function.Bijective (coconeApex : (coconeSpace p) _⦋0⦌ → X _⦋0⦌) ∧
      ∀ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c ↔ IsHomInitial X (coconeApex c) :=
  ⟨coconeApex_bijective_of_isInitial hK p, isColimitCocone_iff_isHomInitial_of_isInitial hK p⟩

/-- The span `a ← c → b` in the nerve of a preorder, as a diagram of shape `Λ[2, 0]`: the edge
of the horn from `0` to `1` goes to `c ≤ a` and the edge from `0` to `2` goes to `c ≤ b`. -/
noncomputable def spanDiagram {P : Type u} [Preorder P] {a b c : P} (hca : c ≤ a) (hcb : c ≤ b) :
    (Λ[2, 0] : SSet.{u}) ⟶ nerve P :=
  horn₂₀.isPushout.desc (yonedaEquiv.symm (nerve.edgeMk (homOfLE hca)).edge)
    (yonedaEquiv.symm (nerve.edgeMk (homOfLE hcb)).edge) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg yonedaEquiv.symm ((Edge.src_eq (nerve.edgeMk (homOfLE hca))).trans
        (Edge.src_eq (nerve.edgeMk (homOfLE hcb))).symm))

/-- The vertices of the span `a ← c → b` are `c`, `a` and `b`. -/
theorem range_spanDiagram {P : Type u} [Preorder P] {a b c : P} (hca : c ≤ a) (hcb : c ≤ b) :
    (Set.range fun k : (Λ[2, 0] : SSet.{u}) _⦋0⦌ => nerveEquiv ((spanDiagram hca hcb).app _ k)) =
      {c, a, b} := by
  have h01 (i : Fin 2) : (spanDiagram hca hcb).app _
      (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm i)) =
      (yonedaEquiv.symm (nerve.edgeMk (homOfLE hca)).edge).app _ (stdSimplex.obj₀Equiv.symm i) :=
    congrArg (fun F : (Δ[1] : SSet.{u}) ⟶ nerve P => F.app _ (stdSimplex.obj₀Equiv.symm i))
      (horn₂₀.isPushout.inl_desc _ _ _)
  have h02 (i : Fin 2) : (spanDiagram hca hcb).app _
      (horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm i)) =
      (yonedaEquiv.symm (nerve.edgeMk (homOfLE hcb)).edge).app _ (stdSimplex.obj₀Equiv.symm i) :=
    congrArg (fun F : (Δ[1] : SSet.{u}) ⟶ nerve P => F.app _ (stdSimplex.obj₀Equiv.symm i))
      (horn₂₀.isPushout.inr_desc _ _ _)
  have e0 : nerveEquiv ((spanDiagram hca hcb).app _
      (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 0))) = c :=
    (congrArg nerveEquiv ((h01 0).trans (Edge.yonedaEquiv_symm_app_zero _))).trans
      (Equiv.apply_symm_apply _ _)
  have e1 : nerveEquiv ((spanDiagram hca hcb).app _
      (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1))) = a :=
    (congrArg nerveEquiv ((h01 1).trans (Edge.yonedaEquiv_symm_app_one _))).trans
      (Equiv.apply_symm_apply _ _)
  have e2 : nerveEquiv ((spanDiagram hca hcb).app _
      (horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1))) = b :=
    (congrArg nerveEquiv ((h02 1).trans (Edge.yonedaEquiv_symm_app_one _))).trans
      (Equiv.apply_symm_apply _ _)
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases j
    · exact Or.inl ((congrArg (fun k => nerveEquiv ((spanDiagram hca hcb).app _ k))
        (Subtype.ext (stdSimplex.obj₀Equiv.injective (by rfl)))).trans e0)
    · exact Or.inr (Or.inl ((congrArg (fun k => nerveEquiv ((spanDiagram hca hcb).app _ k))
        (Subtype.ext (stdSimplex.obj₀Equiv.injective (by rfl)))).trans e1))
    · exact Or.inr (Or.inr ((congrArg (fun k => nerveEquiv ((spanDiagram hca hcb).app _ k))
        (Subtype.ext (stdSimplex.obj₀Equiv.injective (by rfl)))).trans e2))
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, e0⟩
    · exact ⟨_, e1⟩
    · exact ⟨_, e2⟩

/-- Pushouts. In the nerve of a preorder, a cocone of the span `a ← c → b` is a colimit cocone,
that is a pushout, exactly when its apex is a least upper bound of `a` and `b`. -/
theorem isColimitCocone_spanDiagram_iff {P : Type u} [Preorder P] {a b c : P} (hca : c ≤ a)
    (hcb : c ≤ b) (x : (coconeSpace (spanDiagram hca hcb)) _⦋0⦌) :
    IsColimitCocone x ↔ IsLUB {a, b} (nerveEquiv (coconeApex x)) := by
  rw [isColimitCocone_nerve_iff_isLUB, range_spanDiagram]
  have h : upperBounds ({c, a, b} : Set P) = upperBounds {a, b} := by
    ext t
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun h => h.2, fun h => ⟨hca.trans h.1, h⟩⟩
  rw [IsLUB, IsLUB, h]

/-- Pushouts in a lattice: the span `a ← c → b` has a pushout, and the apex of a cocone that is
a pushout is `a ⊔ b`. -/
theorem isColimitCocone_spanDiagram_sup {P : Type u} [SemilatticeSup P] {a b c : P}
    (hca : c ≤ a) (hcb : c ≤ b) :
    (∃ x : (coconeSpace (spanDiagram hca hcb)) _⦋0⦌, IsColimitCocone x) ∧
      ∀ x : (coconeSpace (spanDiagram hca hcb)) _⦋0⦌,
        IsColimitCocone x ↔ nerveEquiv (coconeApex x) = a ⊔ b := by
  have key : ∀ x : (coconeSpace (spanDiagram hca hcb)) _⦋0⦌,
      IsColimitCocone x ↔ nerveEquiv (coconeApex x) = a ⊔ b := fun x => by
    rw [isColimitCocone_spanDiagram_iff]
    exact ⟨fun h => h.unique isLUB_pair, fun h => h ▸ isLUB_pair⟩
  refine ⟨?_, key⟩
  obtain ⟨x, hx⟩ := exists_coconeApex_eq_of_upperBound (spanDiagram hca hcb) (a ⊔ b) (by
    intro k
    have hk : nerveEquiv ((spanDiagram hca hcb).app _ k) ∈ ({c, a, b} : Set P) := by
      rw [← range_spanDiagram hca hcb]
      exact ⟨k, rfl⟩
    rcases hk with h | h | h
    · exact h.trans_le (hca.trans le_sup_left)
    · exact h.trans_le le_sup_left
    · exact h.trans_le le_sup_right)
  exact ⟨x, (key x).2 hx⟩

/-- A pushout computed: in the power set of `Bool`, the pushout of `{true} ← ∅ → {false}` is the
whole set, and it is not `{true}`. -/
theorem isColimitCocone_spanDiagram_bool
    (x : (coconeSpace (spanDiagram (Set.empty_subset ({true} : Set Bool))
      (Set.empty_subset ({false} : Set Bool)))) _⦋0⦌) :
    (IsColimitCocone x ↔ nerveEquiv (coconeApex x) = Set.univ) ∧
      (nerveEquiv (coconeApex x) = {true} → ¬ IsColimitCocone x) := by
  have h := (isColimitCocone_spanDiagram_sup (Set.empty_subset ({true} : Set Bool))
    (Set.empty_subset ({false} : Set Bool))).2 x
  have hu : ({true} : Set Bool) ⊔ {false} = Set.univ := by
    ext b
    cases b <;> simp
  rw [hu] at h
  refine ⟨h, fun ht hx => ?_⟩
  have h2 : ({true} : Set Bool) = Set.univ := ht.symm.trans (h.1 hx)
  have h3 : false ∈ ({true} : Set Bool) := h2 ▸ Set.mem_univ false
  simp at h3

/-- A diagram without colimit: the empty diagram in the nerve of `ℤ` has cocones, one at every
integer, and none of them is a colimit cocone, as `ℤ` has no least element. -/
theorem not_isColimitCocone_empty_nerve_int
    (c : (coconeSpace ((Subcomplex.isInitialBot (X := (Δ[0] : SSet.{0}))).to (nerve ℤ))) _⦋0⦌) :
    ¬ IsColimitCocone c := by
  intro h
  have h1 := ((isColimitCocone_nerve_iff_isLUB _ c).1 h).2
    (show nerveEquiv (coconeApex c) - 1 ∈ upperBounds _ from by
      rintro _ ⟨k, rfl⟩
      exact absurd k.2 (by simp))
  omega

end SSet

namespace SSet.ColimitChecks

/-- A cocone under a functor from the category with one object to a monoid `M`, seen as a
category with one object, is a colimit cocone exactly when its leg is an invertible element of
`M`. -/
theorem nonempty_isColimit_point_singleObj_iff {M : Type} [Monoid M]
    (F : Discrete PUnit.{1} ⥤ SingleObj M) (s : Cocone F) :
    Nonempty (IsColimit s) ↔ IsUnit (show M from s.ι.app ⟨PUnit.unit⟩) := by
  constructor
  · rintro ⟨hs⟩
    let t : Cocone F :=
      { pt := SingleObj.star M
        ι := Discrete.natTrans fun _ => (1 : M) }
    have h1 : (show M from hs.desc t) * (show M from s.ι.app ⟨PUnit.unit⟩) = 1 :=
      hs.fac t ⟨PUnit.unit⟩
    have h2 : (show M from s.ι.app ⟨PUnit.unit⟩) * (show M from hs.desc t) = 1 := by
      have e : (show s.pt ⟶ s.pt from
          (show M from s.ι.app ⟨PUnit.unit⟩) * (show M from hs.desc t)) = 𝟙 s.pt := by
        refine hs.hom_ext fun j => ?_
        obtain ⟨⟨⟩⟩ := j
        change (show M from s.ι.app ⟨PUnit.unit⟩) * (show M from hs.desc t) *
          (show M from s.ι.app ⟨PUnit.unit⟩) = 1 * (show M from s.ι.app ⟨PUnit.unit⟩)
        rw [mul_assoc, h1, mul_one, one_mul]
      exact e
    exact ⟨⟨_, _, h2, h1⟩, rfl⟩
  · rintro ⟨g, hg⟩
    refine ⟨{ desc := fun t => (show M from t.ι.app ⟨PUnit.unit⟩) * (↑g⁻¹ : M)
              fac := fun t j => ?_
              uniq := fun t m hm => ?_ }⟩
    · obtain ⟨⟨⟩⟩ := j
      change (show M from t.ι.app ⟨PUnit.unit⟩) * (↑g⁻¹ : M) *
        (show M from s.ι.app ⟨PUnit.unit⟩) = _
      rw [← hg, mul_assoc, Units.inv_mul, mul_one]
    · have e : (show M from m) * (show M from s.ι.app ⟨PUnit.unit⟩) =
          (show M from t.ι.app ⟨PUnit.unit⟩) := hm ⟨PUnit.unit⟩
      change (show M from m) = (show M from t.ι.app ⟨PUnit.unit⟩) * (↑g⁻¹ : M)
      rw [← e, ← hg, mul_assoc, Units.mul_inv, mul_one]

end SSet.ColimitChecks

namespace SSet

universe v

/-! ### Nerves of categories that are not preorders

The tests of this section take place in nerves of categories with more than one morphism between
two objects, where a mapping space that has a vertex need not be contractible. -/

section NerveCategory

variable {D : Type u} [Category.{v} D]

/-- Value (the classical notion given back): in the nerve of any category `D`, the vertex of an
object `x` is initial exactly when `x` is an initial object of `D`, an object with exactly one
morphism to every object.  Here `Map(x, y)` is the discrete set of the morphisms from `x` to
`y`, which is contractible only when it is a point. -/
theorem isHomInitial_nerve_iff_nonempty_isInitial (x : D) :
    IsHomInitial (nerve D) (nerveEquiv.symm x) ↔ Nonempty (IsInitial x) := by
  constructor
  · intro h
    have hu : ∀ y : D, Nonempty (Unique (x ⟶ y)) := fun y =>
      (trivialFibrations_toUnit_homSpace_nerve_iff_unique x y).1 (h (nerveEquiv.symm y))
    exact ⟨IsInitial.ofUniqueHom (fun y => (hu y).some.default)
      (fun y f => (hu y).some.uniq f)⟩
  · rintro ⟨hx⟩ w
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective w
    exact (trivialFibrations_toUnit_homSpace_nerve_iff_unique x y).2
      ⟨⟨⟨hx.to y⟩, fun _ => hx.hom_ext _ _⟩⟩

/-- Uniqueness, classical case: two initial vertices of the nerve of a category are isomorphic
objects, by exactly one isomorphism. -/
theorem isHomInitial_nerve_unique_iso {x y : D}
    (hx : IsHomInitial (nerve D) (nerveEquiv.symm x))
    (hy : IsHomInitial (nerve D) (nerveEquiv.symm y)) : Nonempty (Unique (x ≅ y)) := by
  obtain ⟨h⟩ := (isHomInitial_nerve_iff_nonempty_isInitial x).1 hx
  obtain ⟨h'⟩ := (isHomInitial_nerve_iff_nonempty_isInitial y).1 hy
  exact ⟨⟨⟨h.uniqueUpToIso h'⟩, fun e => Iso.ext (h.hom_ext _ _)⟩⟩

end NerveCategory

/-- Contractible, not merely inhabited.  The nerve of a monoid `M` with two distinct elements,
seen as a category with one object whose endomorphisms are the elements of `M`, is a
quasi-category in which every mapping space has a vertex, and its vertex is not initial:
`Map(∗, ∗)` is the discrete set `M`, which is not contractible.  A definition that asked only for
a vertex of every mapping space would make this vertex initial. -/
theorem not_isHomInitial_nerve_singleObj (M : Type u) [Monoid M] [Nontrivial M]
    (x : (nerve (SingleObj M)) _⦋0⦌) :
    (nerve (SingleObj M)).Quasicategory ∧
      (∀ w : (nerve (SingleObj M)) _⦋0⦌,
        Nonempty ((homSpace (nerve (SingleObj M)) x w) _⦋0⦌)) ∧
        ¬ IsHomInitial (nerve (SingleObj M)) x := by
  refine ⟨inferInstance, fun w => ?_, fun h => ?_⟩
  · obtain rfl : x = w := nerveEquiv.injective (Subsingleton.elim _ _)
    exact nonempty_homSpace_of_edge (Edge.id x)
  · obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨hI⟩ := (isHomInitial_nerve_iff_nonempty_isInitial y).1 h
    obtain ⟨a, b, hab⟩ := exists_pair_ne M
    exact hab (hI.hom_ext (show y ⟶ y from a) b)

/-- A nerve with a non-identity automorphism: the vertex of the classifying space of the group
with two elements, the nerve of the group `{0, 1}` of integers modulo `2`, is not initial. -/
theorem not_isHomInitial_nerve_singleObj_zmod_two
    (x : (nerve (SingleObj (Multiplicative (ZMod 2)))) _⦋0⦌) :
    ¬ IsHomInitial (nerve (SingleObj (Multiplicative (ZMod 2)))) x :=
  haveI : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  (not_isHomInitial_nerve_singleObj (Multiplicative (ZMod 2)) x).2.2

/-- A category that is not a preorder: in the nerve of the category of types the empty type is an
initial vertex, and the type with one element, which has two maps to the type with two elements,
is not. -/
theorem isHomInitial_nerve_type :
    IsHomInitial (nerve (Type u)) (nerveEquiv.symm PEmpty.{u + 1}) ∧
      ¬ IsHomInitial (nerve (Type u)) (nerveEquiv.symm PUnit.{u + 1}) := by
  refine ⟨(isHomInitial_nerve_iff_nonempty_isInitial _).2 ⟨Types.isInitialPEmpty⟩, fun h => ?_⟩
  obtain ⟨hI⟩ := (isHomInitial_nerve_iff_nonempty_isInitial _).1 h
  have e := hI.hom_ext (Y := ULift.{u} Bool) (TypeCat.ofHom fun _ => ULift.up true)
    (TypeCat.ofHom fun _ => ULift.up false)
  have e' := congrArg (fun f => (f PUnit.unit).down) e
  simp at e'

section NerveDiagram

variable {J D : Type (max u v)} [Category.{v} J] [Category.{v} D] {F : J ⥤ D}

/-- Value (the classical notion given back): in the nerve of a category `D`, the colimit cocones
of the nerve of a functor `F : J ⥤ D` are the colimit cocones of `F` in the sense of category
theory.  A cocone `s` under `F` gives a cocone under the nerve of `F`, with apex the point of
`s` and legs the nerve of the legs of `s`, and every cocone with these legs and this apex is a
colimit cocone exactly when `s` is one. -/
theorem isColimitCocone_nerveMap_iff_nonempty_isColimit (s : Cocone F) :
    (∃ c : (coconeSpace (nerveMap F)) _⦋0⦌,
        coconeCylinder c = InfinityCat.nerveCocone s ∧ coconeApex c = nerveEquiv.symm s.pt) ∧
      ∀ c : (coconeSpace (nerveMap F)) _⦋0⦌, coconeCylinder c = InfinityCat.nerveCocone s →
        coconeApex c = nerveEquiv.symm s.pt → (IsColimitCocone c ↔ Nonempty (IsColimit s)) := by
  refine ⟨exists_coconeCylinder_eq _ _ (InfinityCat.ι₀_nerveCocone s)
    (InfinityCat.ι₁_nerveCocone s), fun c hc hx => ?_⟩
  rw [isColimitCocone_nerve_iff_infinityCat, hc, hx]
  exact InfinityCat.isColimitCocone_nerveCocone_iff s

/-- Every cocone under the nerve of a functor comes from a cocone under the functor, so a
colimit cocone of the nerve of `F` is a colimit of `F`: its apex is the point of a colimit
cocone of `F`. -/
theorem IsColimitCocone.exists_isColimit_nerveMap {c : (coconeSpace (nerveMap F)) _⦋0⦌}
    (hc : IsColimitCocone c) :
    ∃ s : Cocone F, nerveEquiv.symm s.pt = coconeApex c ∧ Nonempty (IsColimit s) := by
  obtain ⟨s, hs, hx⟩ := InfinityCat.exists_nerveCocone_eq (F := F) (coconeCylinder c)
    (coconeApex c) (ι₀_coconeCylinder c) (ι₁_coconeCylinder c)
  exact ⟨s, hx, ((isColimitCocone_nerveMap_iff_nonempty_isColimit s).2 c hs.symm hx.symm).1 hc⟩

/-- Uniqueness, classical case: the apexes of two colimit cocones of the nerve of a functor are
isomorphic objects. -/
theorem IsColimitCocone.nonempty_iso_coconeApex_nerveMap
    {c c' : (coconeSpace (nerveMap F)) _⦋0⦌} (hc : IsColimitCocone c) (hc' : IsColimitCocone c') :
    Nonempty (nerveEquiv (coconeApex c) ≅ nerveEquiv (coconeApex c')) := by
  obtain ⟨s, hx, ⟨hs⟩⟩ := hc.exists_isColimit_nerveMap
  obtain ⟨s', hx', ⟨hs'⟩⟩ := hc'.exists_isColimit_nerveMap
  rw [← hx, ← hx', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨hs.coconePointUniqueUpToIso hs'⟩

/-- Existence: the nerve of a functor `F` has a colimit cocone exactly when `F` has a colimit. -/
theorem exists_isColimitCocone_nerveMap_iff_hasColimit (F : J ⥤ D) :
    (∃ c : (coconeSpace (nerveMap F)) _⦋0⦌, IsColimitCocone c) ↔ HasColimit F := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨s, -, ⟨hs⟩⟩ := hc.exists_isColimit_nerveMap
    exact ⟨⟨⟨s, hs⟩⟩⟩
  · intro h
    obtain ⟨⟨c, hc, hx⟩, H⟩ := isColimitCocone_nerveMap_iff_nonempty_isColimit (colimit.cocone F)
    exact ⟨c, (H c hc hx).2 ⟨colimit.isColimit F⟩⟩

/-- The apexes of the colimit cocones of the nerve of a functor `F` are the points of the colimit
cocones of `F`. -/
theorem exists_isColimitCocone_nerveMap_apex_iff (F : J ⥤ D) (x : D) :
    (∃ c : (coconeSpace (nerveMap F)) _⦋0⦌, coconeApex c = nerveEquiv.symm x ∧
        IsColimitCocone c) ↔ ∃ s : Cocone F, s.pt = x ∧ Nonempty (IsColimit s) := by
  constructor
  · rintro ⟨c, hx, hc⟩
    obtain ⟨s, hs, h⟩ := hc.exists_isColimit_nerveMap
    exact ⟨s, nerveEquiv.symm.injective (hs.trans hx), h⟩
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨⟨c, hc, hx⟩, H⟩ := isColimitCocone_nerveMap_iff_nonempty_isColimit s
    exact ⟨c, hx, (H c hc hx).2 hs⟩

/-- Invariance under equivalence, classical case: an equivalence of categories `G` takes the
apexes of the colimit cocones of the nerve of `F` to the apexes of the colimit cocones of the
nerve of `F ⋙ G`, and an object is such an apex when its image is. -/
theorem exists_isColimitCocone_nerveMap_comp_iff_of_isEquivalence {D' : Type (max u v)}
    [Category.{v} D'] (F : J ⥤ D) (G : D ⥤ D') [G.IsEquivalence] (x : D) :
    (∃ c : (coconeSpace (nerveMap F)) _⦋0⦌, coconeApex c = nerveEquiv.symm x ∧
        IsColimitCocone c) ↔
      ∃ c' : (coconeSpace (nerveMap (F ⋙ G))) _⦋0⦌,
        coconeApex c' = nerveEquiv.symm (G.obj x) ∧ IsColimitCocone c' := by
  rw [exists_isColimitCocone_nerveMap_apex_iff, exists_isColimitCocone_nerveMap_apex_iff]
  constructor
  · rintro ⟨s, rfl, ⟨hs⟩⟩
    exact ⟨G.mapCocone s, rfl, ⟨isColimitOfPreserves G hs⟩⟩
  · rintro ⟨⟨pt, ι⟩, hpt, ⟨hs⟩⟩
    subst hpt
    have hn : ∀ (j j' : J) (f : j ⟶ j'),
        F.map f ≫ G.preimage (ι.app j') = G.preimage (ι.app j) := fun j j' f => by
      apply G.map_injective
      rw [G.map_comp, G.map_preimage, G.map_preimage]
      exact (ι.naturality f).trans (Category.comp_id _)
    let s : Cocone F :=
      { pt := x
        ι := { app := fun j => G.preimage (ι.app j)
               naturality := fun j j' f => (hn j j' f).trans (Category.comp_id _).symm } }
    have e : G.mapCocone s = ⟨G.obj x, ι⟩ := by
      refine congrArg (Cocone.mk (G.obj x)) (NatTrans.ext (funext fun j => ?_))
      exact G.map_preimage (ι.app j)
    exact ⟨s, rfl, ⟨isColimitOfReflects G (e ▸ hs)⟩⟩

/-- Agreement of the two notions of a colimit in the nerve of a category, for every diagram that
is the nerve of a functor `F`: the apexes of the colimit cocones of `SSet.IsColimitCocone`, taken
in the cocone space, are the apexes of the colimit vertices of `SSet.IsColimitVertex`, taken in
the slice `sliceUnder` defined with joins. -/
theorem exists_isColimitCocone_nerveMap_iff_exists_isColimitVertex (F : J ⥤ D) (x : D) :
    (∃ c : (coconeSpace (nerveMap F)) _⦋0⦌, coconeApex c = nerveEquiv.symm x ∧
        IsColimitCocone c) ↔
      ∃ c' : (sliceUnder (nerveMap F)) _⦋0⦌, sliceUnder.apex c' = nerveEquiv.symm x ∧
        IsColimitVertex c' :=
  (exists_isColimitCocone_nerveMap_apex_iff F x).trans
    (sliceUnder.exists_isColimitVertex_nerveMap_iff F x).symm

/-- Agreement of the two notions of a colimit, cocone by cocone.  Every vertex `c'` of the slice
`sliceUnder` under the nerve of `F` has the apex and the legs of a cocone `s` under `F`, and the
cocones of the cocone space with the apex and the cylinder of `s` are colimit cocones exactly
when `c'` is a colimit vertex. -/
theorem exists_cocone_isColimitCocone_iff_isColimitVertex (F : J ⥤ D)
    (c' : (sliceUnder (nerveMap F)) _⦋0⦌) :
    ∃ s : Cocone F, sliceUnder.apex c' = nerveEquiv.symm s.pt ∧
      (∀ j : J, (c'.1.app (Opposite.op (WithInitial.of ⦋0⦌)) (nerveEquiv.symm j) :
        (nerve D) _⦋1⦌) = ComposableArrows.mk₁ (s.ι.app j)) ∧
      ∀ c : (coconeSpace (nerveMap F)) _⦋0⦌, coconeCylinder c = InfinityCat.nerveCocone s →
        coconeApex c = nerveEquiv.symm s.pt → (IsColimitCocone c ↔ IsColimitVertex c') := by
  obtain ⟨s, hx, hl, hs⟩ := sliceUnder.exists_cocone_nerveMap F c'
  exact ⟨s, hx, hl, fun c hc hcx =>
    ((isColimitCocone_nerveMap_iff_nonempty_isColimit s).2 c hc hcx).trans hs.symm⟩

/-- Agreement of the two notions of a colimit, starting from a cocone of category theory.  Every
cocone `s` under `F` is the cylinder of a cocone `c` of the cocone space and gives the apex and
the legs of a vertex `c'` of the slice `sliceUnder`, and `c` is a colimit cocone exactly when
`c'` is a colimit vertex, exactly when `s` is a colimit cocone of `F`. -/
theorem exists_isColimitCocone_iff_isColimitVertex_of_cocone (F : J ⥤ D) (s : Cocone F) :
    ∃ (c : (coconeSpace (nerveMap F)) _⦋0⦌) (c' : (sliceUnder (nerveMap F)) _⦋0⦌),
      coconeCylinder c = InfinityCat.nerveCocone s ∧ coconeApex c = nerveEquiv.symm s.pt ∧
        sliceUnder.apex c' = nerveEquiv.symm s.pt ∧
        (∀ j : J, (c'.1.app (Opposite.op (WithInitial.of ⦋0⦌)) (nerveEquiv.symm j) :
          (nerve D) _⦋1⦌) = ComposableArrows.mk₁ (s.ι.app j)) ∧
        (IsColimitCocone c ↔ IsColimitVertex c') ∧
        (IsColimitVertex c' ↔ Nonempty (IsColimit s)) := by
  obtain ⟨⟨c, hc, hx⟩, H⟩ := isColimitCocone_nerveMap_iff_nonempty_isColimit s
  obtain ⟨c', hx', hl, hs⟩ := sliceUnder.exists_vertex_nerveMap F s
  exact ⟨c, c', hc, hx, hx', hl, (H c hc hx).trans hs.symm, hs⟩

end NerveDiagram

/-- Pushouts.  In the nerve of a small category `D`, a commutative square on a span `f`, `g` is
a cocone under the nerve of the span, a diagram with two edges out of one vertex, and this
cocone is a colimit cocone exactly when the square is a pushout square of `D`. -/
theorem isColimitCocone_nerveMap_span_iff_isPushout {D : Type} [SmallCategory D] {a b c d : D}
    (f : a ⟶ b) (g : a ⟶ c) (h : b ⟶ d) (k : c ⟶ d) (w : f ≫ h = g ≫ k) :
    ∃ x : (coconeSpace (nerveMap (span f g))) _⦋0⦌,
      coconeCylinder x = InfinityCat.nerveCocone (PushoutCocone.mk h k w) ∧
        coconeApex x = nerveEquiv.symm d ∧ (IsColimitCocone x ↔ IsPushout f g h k) := by
  obtain ⟨⟨x, hx, hd⟩, H⟩ :=
    isColimitCocone_nerveMap_iff_nonempty_isColimit (PushoutCocone.mk h k w)
  exact ⟨x, hx, hd, (H x hx hd).trans
    ⟨fun ⟨hs⟩ => IsPushout.of_isColimit hs, fun hP => ⟨hP.isColimit⟩⟩⟩

/-- The commutative square with sides `1`, `1`, `m`, `m` in a monoid `M`, seen as a category
with one object: a cocone under the span `1`, `1`. -/
def ColimitChecks.squareCocone {M : Type} [Monoid M] (m : M) :
    PushoutCocone (𝟙 (SingleObj.star M)) (𝟙 (SingleObj.star M)) :=
  PushoutCocone.mk (show SingleObj.star M ⟶ SingleObj.star M from m)
    (show SingleObj.star M ⟶ SingleObj.star M from m) rfl

/-- A square that commutes need not be a colimit cocone.  In the nerve of a monoid `M`, the
square with sides `1`, `1`, `m`, `m` is a colimit cocone of the span `1`, `1` exactly when `m`
is invertible. -/
theorem isColimitCocone_nerveMap_span_singleObj_iff {M : Type} [Monoid M] (m : M) :
    ∃ x : (coconeSpace (nerveMap (span (𝟙 (SingleObj.star M)) (𝟙 (SingleObj.star M))))) _⦋0⦌,
      coconeCylinder x = InfinityCat.nerveCocone (ColimitChecks.squareCocone m) ∧
        (IsColimitCocone x ↔ IsUnit m) := by
  obtain ⟨x, hx, -, h⟩ := isColimitCocone_nerveMap_span_iff_isPushout
    (𝟙 (SingleObj.star M)) (𝟙 (SingleObj.star M))
    (show SingleObj.star M ⟶ SingleObj.star M from m)
    (show SingleObj.star M ⟶ SingleObj.star M from m) rfl
  refine ⟨x, hx, h.trans ⟨fun hP => ?_, fun hm => ?_⟩⟩
  · have e := hP.inl_desc (𝟙 (SingleObj.star M)) (𝟙 (SingleObj.star M)) rfl
    have e' : hP.desc (𝟙 (SingleObj.star M)) (𝟙 (SingleObj.star M)) rfl ≫
        (show SingleObj.star M ⟶ SingleObj.star M from m) = 𝟙 _ := by
      refine hP.hom_ext ?_ ?_ <;> rw [← Category.assoc, e, Category.id_comp, Category.comp_id]
    exact ⟨⟨m, hP.desc (𝟙 (SingleObj.star M)) (𝟙 (SingleObj.star M)) rfl, e', e⟩, rfl⟩
  · obtain ⟨g, rfl⟩ := hm
    have : IsIso (show SingleObj.star M ⟶ SingleObj.star M from (g : M)) :=
      ⟨⟨(↑g⁻¹ : M), g.inv_mul, g.mul_inv⟩⟩
    exact IsPushout.of_horiz_isIso ⟨rfl⟩

/-- In the multiplicative monoid `{0, 1}` of the integers modulo `2`, the square with sides
`1`, `1`, `0`, `0` commutes and is not a colimit cocone of the span `1`, `1`. -/
theorem not_isColimitCocone_nerveMap_span_singleObj_zmod_two :
    ∃ x : (coconeSpace (nerveMap (span (𝟙 (SingleObj.star (ZMod 2)))
        (𝟙 (SingleObj.star (ZMod 2)))))) _⦋0⦌,
      coconeCylinder x = InfinityCat.nerveCocone (ColimitChecks.squareCocone (0 : ZMod 2)) ∧
        ¬ IsColimitCocone x := by
  obtain ⟨x, hx, h⟩ := isColimitCocone_nerveMap_span_singleObj_iff (0 : ZMod 2)
  refine ⟨x, hx, fun hc => ?_⟩
  obtain ⟨g, hg⟩ := h.1 hc
  have e := g.mul_inv
  rw [hg, zero_mul] at e
  exact absurd e (by decide)

/-- Agreement with the slice of the source, empty diagram, in any simplicial set `X`: the apexes
of the colimit cocones, which are initial vertices of the cocone space, are the apexes of the
initial vertices of the slice `sliceUnder p`, the slice `X_{p/}` defined with joins. -/
theorem exists_isColimitCocone_empty_iff_exists_isHomInitial_sliceUnder {K X : SSet.{u}}
    (hK : IsInitial K) (p : K ⟶ X) (x : X _⦋0⦌) :
    (∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = x ∧ IsColimitCocone c) ↔
      ∃ c' : (sliceUnder p) _⦋0⦌, sliceUnder.apex c' = x ∧ IsHomInitial (sliceUnder p) c' := by
  constructor
  · rintro ⟨c, rfl, h⟩
    obtain ⟨c', hc'⟩ := sliceUnder.exists_apex_eq hK p (coconeApex c)
    exact ⟨c', hc', (sliceUnder.isHomInitial_iff_apex hK p c').2
      (hc' ▸ ((isColimitCocone_empty_iff hK p).2 c).1 h)⟩
  · rintro ⟨c', rfl, h⟩
    obtain ⟨c, hc⟩ := (isColimitCocone_empty_iff hK p).1.2 (sliceUnder.apex c')
    exact ⟨c, hc, ((isColimitCocone_empty_iff hK p).2 c).2
      (hc ▸ (sliceUnder.isHomInitial_iff_apex hK p c').1 h)⟩

/-- Agreement of the two notions of a colimit, empty diagram, in the nerve of a category: the
apexes of the colimit cocones of `SSet.IsColimitCocone` are the apexes of the colimit vertices of
`SSet.IsColimitVertex`, the cocones of the slice `sliceUnder p` with weakly contractible mapping
spaces to all cocones; both are the initial objects of the category. -/
theorem exists_isColimitCocone_empty_nerve_iff_exists_isColimitVertex {D : Type u}
    [Category.{v} D] {K : SSet.{max u v}} (hK : IsInitial K) (p : K ⟶ nerve D) (x : D) :
    ((∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = nerveEquiv.symm x ∧ IsColimitCocone c) ↔
        ∃ c' : (sliceUnder p) _⦋0⦌, sliceUnder.apex c' = nerveEquiv.symm x ∧ IsColimitVertex c') ∧
      ((∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = nerveEquiv.symm x ∧ IsColimitCocone c) ↔
        Nonempty (IsInitial x)) := by
  have hv : ∀ c' : (sliceUnder p) _⦋0⦌, sliceUnder.apex c' = nerveEquiv.symm x →
      (IsColimitVertex c' ↔ Nonempty (IsInitial x)) := fun c' hc' => by
    have := sliceUnder.isIso_apexMap hK p
    exact (isWeakEquivalence_toUnit_homSpace_iff_of_iso (asIso (sliceUnder.apexMap p)) c').symm.trans
      ((iff_of_eq (congrArg (fun z ↦ ∀ w, IsWeakEquivalence (toUnit (homSpace (nerve D) z w)))
        hc')).trans (isWeakEquivalence_toUnit_homSpace_nerve_iff_isInitial x))
  have hl : (∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = nerveEquiv.symm x ∧ IsColimitCocone c) ↔
      Nonempty (IsInitial x) := by
    rw [← isHomInitial_nerve_iff_nonempty_isInitial]
    constructor
    · rintro ⟨c, hc, h⟩
      exact hc ▸ ((isColimitCocone_empty_iff hK p).2 c).1 h
    · intro h
      obtain ⟨c, hc⟩ := (isColimitCocone_empty_iff hK p).1.2 (nerveEquiv.symm x)
      exact ⟨c, hc, ((isColimitCocone_empty_iff hK p).2 c).2 (hc ▸ h)⟩
  refine ⟨hl.trans ⟨fun h => ?_, ?_⟩, hl⟩
  · obtain ⟨c', hc'⟩ := sliceUnder.exists_apex_eq hK p (nerveEquiv.symm x)
    exact ⟨c', hc', (hv c' hc').2 h⟩
  · rintro ⟨c', hc', h⟩
    exact (hv c' hc').1 h

/-- A diagram with cocones and no colimit cocone, in a nerve that is not the nerve of a preorder.
The multiplicative monoid `{0, 1}` of the integers modulo `2` is a category with one object and
the two endomorphisms `1` and `0`, where `0 ∘ 0 = 0`.  The identity diagram of its nerve has a
cocone, with leg `0`, and it has no colimit cocone: a colimit of the identity diagram would
split the idempotent `0`. -/
theorem not_isColimitCocone_id_nerve_singleObj_zmod_two :
    Nonempty ((coconeSpace (nerveMap (𝟭 (SingleObj (ZMod 2))))) _⦋0⦌) ∧
      ∀ c : (coconeSpace (nerveMap (𝟭 (SingleObj (ZMod 2))))) _⦋0⦌, ¬ IsColimitCocone c := by
  refine ⟨?_, fun c => not_isColimitCocone_nerveMap_id_singleObj (0 : ZMod 2) (by decide) c⟩
  let s : Cocone (𝟭 (SingleObj (ZMod 2))) :=
    { pt := SingleObj.star (ZMod 2)
      ι := { app := fun _ => (0 : ZMod 2)
             naturality := fun _ _ m => by
               change (0 : ZMod 2) * m = 1 * 0
               rw [zero_mul, mul_zero] } }
  obtain ⟨⟨c, -, -⟩, -⟩ := isColimitCocone_nerveMap_iff_nonempty_isColimit s
  exact ⟨c⟩

/-- The empty diagram in a category that is not a preorder: in the nerve of the category of
types, a cocone of a diagram of initial (empty) shape with apex the empty type is a colimit
cocone, and one with apex the type with one element is not. -/
theorem isColimitCocone_empty_nerve_type {K : SSet.{u + 1}} (hK : IsInitial K)
    (p : K ⟶ nerve (Type u)) (c : (coconeSpace p) _⦋0⦌) :
    (coconeApex c = nerveEquiv.symm PEmpty.{u + 1} → IsColimitCocone c) ∧
      (coconeApex c = nerveEquiv.symm PUnit.{u + 1} → ¬ IsColimitCocone c) :=
  ⟨fun h => ((isColimitCocone_empty_iff hK p).2 c).2 (h ▸ isHomInitial_nerve_type.1),
    fun h hc => isHomInitial_nerve_type.2 (h ▸ ((isColimitCocone_empty_iff hK p).2 c).1 hc)⟩

/-- A diagram of one object in the nerve of a monoid `M`, a category whose mapping spaces can
have more than one point.  A cocone under the diagram is a leg, an element of `M`, and the
cocone in the nerve with this leg is a colimit cocone exactly when the leg is invertible. -/
theorem isColimitCocone_point_nerve_singleObj_iff {M : Type} [Monoid M]
    (F : Discrete PUnit.{1} ⥤ SingleObj M) (s : Cocone F) :
    ∃ c : (coconeSpace (nerveMap F)) _⦋0⦌, coconeCylinder c = InfinityCat.nerveCocone s ∧
      (IsColimitCocone c ↔ IsUnit (show M from s.ι.app ⟨PUnit.unit⟩)) := by
  obtain ⟨⟨c, hc, hx⟩, H⟩ := isColimitCocone_nerveMap_iff_nonempty_isColimit s
  exact ⟨c, hc, (H c hc hx).trans (ColimitChecks.nonempty_isColimit_point_singleObj_iff F s)⟩

/-! ### Mapping spaces that are not discrete

The mapping spaces of the nerve of a category are discrete.  The tests of this section are about
two quasi-categories whose mapping spaces have one vertex and more than one edge: the simplicial
set `HigherCat.twoCocycles` of normalised `2`-cocycles with values in `Bool`, the standard model
of the Eilenberg–MacLane space `K(ℤ/2, 2)`, and the simplicial set `HigherCat.twoCochains` of all
normalised `2`-cochains. -/

/-- Contractible, not merely connected.  The simplicial set of normalised `2`-cocycles with
values in `Bool` is a quasi-category in which the mapping space from a vertex `v` to any vertex
has exactly one vertex, so that it is inhabited and connected, and `v` is not initial: the
mapping space `Map(v, v)` is not contractible.  A definition that asked for inhabited and
connected mapping spaces would make `v` initial. -/
theorem not_isHomInitial_twoCocycles (v : (HigherCat.twoCocycles : SSet.{0}) _⦋0⦌) :
    (HigherCat.twoCocycles : SSet.{0}).Quasicategory ∧
      (∀ w : (HigherCat.twoCocycles : SSet.{0}) _⦋0⦌,
        Nonempty (Unique ((homSpace (HigherCat.twoCocycles : SSet.{0}) v w) _⦋0⦌))) ∧
        ¬ IsHomInitial (HigherCat.twoCocycles : SSet.{0}) v :=
  ⟨HigherCat.quasicategory_twoCocycles,
    fun w => HigherCat.nonempty_unique_homSpace_twoCocycles_vertex v w,
    fun h => HigherCat.not_trivialFibrations_toUnit_homSpace_twoCocycles v v (h v)⟩

/-- An initial vertex whose mapping spaces are not discrete.  The simplicial set of all
normalised `2`-cochains with values in `Bool` is a quasi-category in which every vertex `v` is
initial, and the mapping space `Map(v, v)` has exactly one vertex and more than one edge. -/
theorem isHomInitial_twoCochains (v : HigherCat.twoCochains _⦋0⦌) :
    HigherCat.twoCochains.Quasicategory ∧ IsHomInitial HigherCat.twoCochains v ∧
      Nonempty (Unique ((homSpace HigherCat.twoCochains v v) _⦋0⦌)) ∧
        ∃ e e' : (homSpace HigherCat.twoCochains v v) _⦋1⦌, e ≠ e' :=
  ⟨HigherCat.quasicategory_twoCochains,
    fun w => HigherCat.trivialFibrations_toUnit_homSpace_twoCochains v w,
    HigherCat.exists_ne_edge_homSpace_twoCochains v v⟩

/-- Link: in a quasicategory the initial vertices are the strongly initial ones, from which every
boundary of a simplex can be filled. -/
theorem isHomInitial_iff_isStronglyInitial {X : SSet.{u}} [Quasicategory X] (x : X _⦋0⦌) :
    IsHomInitial X x ↔ InfinityCat.IsStronglyInitial x :=
  ⟨InfinityCat.isStronglyInitial_of_isHomInitial, InfinityCat.IsStronglyInitial.isHomInitial⟩

/-- Link: in a quasicategory the colimit cocones are those of `InfinityCat.IsColimitCocone`, the
cocones that are strongly initial among the cocones under their diagram. -/
theorem isColimitCocone_iff_infinityCat {K X : SSet.{u}} [Quasicategory X] {p : K ⟶ X}
    (c : (coconeSpace p) _⦋0⦌) :
    IsColimitCocone c ↔ InfinityCat.IsColimitCocone (coconeCylinder c) (coconeApex c) :=
  ⟨InfinityCat.isColimitCocone_of_sset, InfinityCat.IsColimitCocone.sset⟩

end SSet

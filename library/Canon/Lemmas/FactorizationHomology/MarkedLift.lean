/-
Lifts of simplices of surfaces to surfaces with marked points.
-/
import Canon.FactorizationHomology.MarkedPointModule
import Canon.Lemmas.InfinityCat.OperadicNerveMapCells

/-!
# Lifting to marked surfaces

Choose a point in every member of a family of surfaces and mark the one chosen in the member of
number `0`.

* `Mkd2Op.FixesFirst`: a morphism of families sends the first marked point to the first marked
  point; it then lifts to the marked families (`Mkd2Op.markHom`) and covers the marks.
* `Mkd2Op.IsFirstMarkedLift.mem_disk2MkdOp`, `Mkd2Op.IsFirstMarkedLiftUpTo.mem_disk2MkdOp`: such
  lifts are simplices of marked discs.
* `Mkd2Op.exists_isFirstMarkedLift_triangle`, `exists_isFirstMarkedLift_homotopy`: a triangle of
  families of planes whose morphisms and path fix the first origin has a lift with that origin
  marked.
-/

universe u

open CategoryTheory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

namespace Mkd2Op

open MarkedPointSurface

/-- A simplex whose vertices are families of planes and marked planes is a simplex of marked
discs. -/
theorem mem_disk2MkdOp_of_planes {Δ : SimplexCategoryᵒᵖ} (x : (Mkd2Op.{u}).1.obj Δ)
    (h : ∀ (v : ⦋0⦌ ⟶ Δ.unop) (i : Fin (family ((OperadicNerve _ _).map v.op x.1)).1),
      (family ((OperadicNerve _ _).map v.op x.1)).2 i = plane ∨
        (family ((OperadicNerve _ _).map v.op x.1)).2 i = markedPlane) :
    x ∈ (Disk2MkdOp.{u}).obj Δ := fun v i =>
  ⟨1, fun _ => _, fun _ => 𝟙 _, fun _ => h v i,
    fun a b hab => absurd (Subsingleton.elim a b) hab,
    Set.iUnion_eq_univ_iff.2 fun p => ⟨0, p, MarkedPointSurface.forget.map_id_apply _ p⟩⟩

/-- A lift with the first plane marked is a simplex of marked discs. -/
theorem IsFirstMarkedLift.mem_disk2MkdOp {x : (Mkd2Op.{u}).1 _⦋2⦌}
    {y : (Mfld2Op.{u} false).1 _⦋2⦌} (h : IsFirstMarkedLift x y) :
    x ∈ (Disk2MkdOp.{u}).obj (op ⦋2⦌) :=
  mem_disk2MkdOp_of_planes x fun v i => (ite_eq_or_eq _ _ _).symm.imp
    (fun e => (h.2.1 v i).trans e) fun e => (h.2.1 v i).trans e

/-- A lift with the first plane marked at the first vertices is a simplex of marked discs. -/
theorem IsFirstMarkedLiftUpTo.mem_disk2MkdOp {n : ℕ} {x : (Mkd2Op.{u}).1 _⦋2⦌}
    {y : (Mfld2Op.{u} false).1 _⦋2⦌} (h : IsFirstMarkedLiftUpTo n x y) :
    x ∈ (Disk2MkdOp.{u}).obj (op ⦋2⦌) :=
  mem_disk2MkdOp_of_planes x fun v i => (ite_eq_or_eq _ _ _).symm.imp
    (fun e => (h.2.1 v i).trans e) fun e => (h.2.1 v i).trans e

/-- The families of oriented surfaces. -/
abbrev SurfaceFamilies : Type (u + 1) :=
  Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false)

/-- A choice of an interior point in each member of a family. -/
structure Points (X : SurfaceFamilies.{u}) : Type u where
  /-- The points. -/
  point : ∀ i, X.2 i
  /-- They are interior points. -/
  not_isBoundaryPoint : ∀ i, ¬ (X.2 i).corners.IsBoundaryPoint (point i)

variable {X Y Z : SurfaceFamilies.{u}} (p : Points X) (q : Points Y) (r : Points Z)

/-- The family with the chosen point of its first member marked. -/
def markFam : Families.{u} :=
  ⟨X.1, fun i => ⟨X.2 i, if i.val = 0 then {p.point i} else ∅, fun x hx => by
    split at hx
    · obtain rfl := Finset.mem_singleton.1 hx
      exact p.not_isBoundaryPoint i
    · exact absurd hx (Finset.notMem_empty _)⟩⟩

/-- The morphism sends the first marked point to the first marked point. -/
def FixesFirst (F : X ⟶ Y) : Prop :=
  ∀ i : Fin X.1, i.val = 0 → ∃ (j : Fin Y.1) (f : X.2 i ⟶ Y.2 j), F.1 i = Sum.inr ⟨j, f⟩ ∧
    j.val = 0 ∧ (Surface.forget false).map f (p.point i) = q.point j

variable {p q r}

theorem FixesFirst.preserves {F : X ⟶ Y} (h : FixesFirst p q F) (hX : 0 < X.1) {i : Fin X.1}
    {j : Fin Y.1} {f : X.2 i ⟶ Y.2 j} (hF : F.1 i = Sum.inr ⟨j, f⟩) (x : X.2 i) :
    (Surface.forget false).map f x ∈ ((markFam q).2 j).marks ↔ x ∈ ((markFam p).2 i).marks := by
  change (Surface.forget false).map f x ∈ (if j.val = 0 then ({q.point j} : Finset _) else ∅) ↔
    x ∈ (if i.val = 0 then ({p.point i} : Finset _) else ∅)
  by_cases hi : i.val = 0
  · obtain ⟨j', f', hF', hj', hf'⟩ := h i hi
    obtain ⟨rfl, he⟩ := Sigma.mk.inj (Sum.inr.inj (hF.symm.trans hF'))
    obtain rfl := eq_of_heq he
    rw [if_pos hi, if_pos hj', ← hf']
    refine Finset.mem_singleton.trans (Iff.trans ?_ Finset.mem_singleton.symm)
    exact (Surface.injective_forget_false_map f).eq_iff
  · by_cases hj : j.val = 0
    · rw [if_pos hj, if_neg hi]
      refine iff_of_false (fun e => ?_) (Finset.notMem_empty _)
      replace e := Finset.mem_singleton.1 e
      obtain ⟨j', f', hF', hj', hf'⟩ := h ⟨0, hX⟩ rfl
      obtain rfl : j' = j := Fin.ext (hj'.trans hj.symm)
      exact Set.disjoint_left.1
        (F.2.2 i ⟨0, hX⟩ j' f f' (fun e => hi (congrArg Fin.val e)) hF hF') ⟨x, e⟩
        ⟨p.point ⟨0, hX⟩, hf'⟩
    · rw [if_neg hj, if_neg hi]
      exact iff_of_false (Finset.notMem_empty _) (Finset.notMem_empty _)

/-- The lift of a component. -/
def markComponent {i : Fin X.1} (c : Fam.Component X Y i)
    (h : ∀ j f, c = Sum.inr ⟨j, f⟩ → ∀ x, (Surface.forget false).map f x ∈ ((markFam q).2 j).marks ↔
      x ∈ ((markFam p).2 i).marks) : Fam.Component (markFam p) (markFam q) i :=
  match c, h with
  | Sum.inl a, _ => Sum.inl a
  | Sum.inr ⟨j, f⟩, h => Sum.inr ⟨j, ⟨f, h j f rfl⟩⟩

theorem markComponent_eq_inr {i : Fin X.1} {c : Fam.Component X Y i} {hc} {j : Fin Y.1}
    {g : (markFam p).2 i ⟶ (markFam q).2 j}
    (h : markComponent (p := p) (q := q) c hc = Sum.inr ⟨j, g⟩) : c = Sum.inr ⟨j, g.1⟩ := by
  rcases c with c | ⟨j', f⟩
  · exact absurd h (by simp [markComponent])
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    obtain rfl := eq_of_heq hg
    rfl

/-- The lift of a morphism that fixes the first marked point. -/
def markHom {F : X ⟶ Y} (h : FixesFirst p q F) (hX : 0 < X.1) : markFam p ⟶ markFam q :=
  ⟨fun i => markComponent (F.1 i) fun _ _ hF => h.preserves hX hF,
    fun i j g hg => F.2.1 i j g.1 (markComponent_eq_inr hg),
    fun i i' j g g' hii' hg hg' =>
      F.2.2 i i' j g.1 g'.1 hii' (markComponent_eq_inr hg) (markComponent_eq_inr hg')⟩

theorem mapComponent_markComponent {i : Fin X.1} (c : Fam.Component X Y i) (hc) :
    mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
      (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false)
      forgetMarksFunctor (markComponent (p := p) (q := q) c hc) = c := by
  rcases c with c | ⟨j, f⟩ <;> rfl

theorem markComponent_of_eq {i : Fin X.1} {c : Fam.Component X Y i} {hc} {j : Fin Y.1}
    {f : X.2 i ⟶ Y.2 j} (h : c = Sum.inr ⟨j, f⟩) :
    markComponent (p := p) (q := q) c hc = Sum.inr ⟨j, ⟨f, hc j f h⟩⟩ := by
  subst h
  rfl

theorem markComponent_of_eq_inl {i : Fin X.1} {c : Fam.Component X Y i} {hc} {a : PUnit.{u + 1}}
    (h : c = Sum.inl a) : markComponent (p := p) (q := q) c hc = Sum.inl a := by
  subst h
  rfl

/-- The functor that forgets the marks sends the lift to the morphism. -/
theorem famFunctor_map_markHom {F : X ⟶ Y} (h : FixesFirst p q F) (hX : 0 < X.1) :
    (famFunctor (hC' := Surface.continuous_comp.{u} false) forgetMarksFunctor).map
      (markHom h hX) = F :=
  Subtype.ext (funext fun _ => mapComponent_markComponent _ _)

theorem coversMarks_markHom {F : X ⟶ Y} (h : FixesFirst p q F) (hX : 0 < X.1) :
    CoversMarks (markHom h hX) := fun j y hy => by
  change y ∈ (if j.val = 0 then ({q.point j} : Finset _) else ∅) at hy
  by_cases hj : j.val = 0
  · rw [if_pos hj] at hy
    replace hy := Finset.mem_singleton.1 hy
    obtain ⟨j', f, hF, hj', hf⟩ := h ⟨0, hX⟩ rfl
    obtain rfl : j' = j := Fin.ext (hj'.trans hj.symm)
    exact ⟨⟨0, hX⟩, ⟨f, h.preserves hX hF⟩, markComponent_of_eq hF,
      p.point ⟨0, hX⟩, hf.trans hy.symm⟩
  · rw [if_neg hj] at hy
    exact absurd hy (Finset.notMem_empty _)

/-- Forgetting the marks of families is an inducing map on morphisms. -/
theorem isInducing_famFunctor_map (A B : Families.{u}) :
    Topology.IsInducing fun F : A ⟶ B =>
      (famFunctor (hC' := Surface.continuous_comp.{u} false) forgetMarksFunctor).map F := by
  refine Topology.IsInducing.of_comp (g := Subtype.val)
    (continuous_famFunctor_map forgetMarksFunctor continuous_val A B) continuous_subtype_val ?_
  refine Topology.IsInducing.comp (f := Subtype.val)
    (g := Pi.map fun i => mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
      (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false)
      forgetMarksFunctor (X := A) (Y := B) (i := i))
    (Topology.IsInducing.piMap fun i => ?_) Topology.IsInducing.subtypeVal
  have hsigma : Topology.IsEmbedding fun x : Σ j : Fin B.1, (A.2 i ⟶ B.2 j) =>
      (⟨x.1, x.2.1⟩ : Σ j : Fin B.1, ((A.2 i).surface ⟶ (B.2 j).surface)) :=
    (Topology.isEmbedding_sigmaMap (σ := fun j : Fin B.1 => (A.2 i ⟶ B.2 j))
      (τ := fun j : Fin B.1 => ((A.2 i).surface ⟶ (B.2 j).surface)) (f₁ := id)
      (f₂ := fun j (f : A.2 i ⟶ B.2 j) => f.1)
      Function.injective_id).2 fun j => Topology.IsEmbedding.subtypeVal
  exact (Topology.IsInducing.sumElim_of_separatedNhds (f := fun _ : PUnit.{u + 1} =>
      (Sum.inl PUnit.unit : PUnit.{u + 1} ⊕ Σ j : Fin B.1, ((A.2 i).surface ⟶ (B.2 j).surface)))
    Topology.IsEmbedding.inl.isInducing (Topology.IsEmbedding.inr.comp hsigma).isInducing
    ⟨Set.range Sum.inl, Set.range Sum.inr, isOpen_range_inl, isOpen_range_inr,
      Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩, Set.range_comp_subset_range _ _,
      Set.disjoint_left.2 (by rintro _ ⟨_, rfl⟩ ⟨_, h⟩; exact absurd h (by simp))⟩)

/-- A continuous family of morphisms that fix the first marked point lifts continuously. -/
theorem continuous_markHom {T : Type*} [TopologicalSpace T] (F : T → (X ⟶ Y)) (hF : Continuous F)
    (h : ∀ t, FixesFirst p q (F t)) (hX : 0 < X.1) :
    Continuous fun t => markHom (h t) hX :=
  (isInducing_famFunctor_map _ _).continuous_iff.2
    (hF.congr fun t => (famFunctor_map_markHom (h t) hX).symm)

theorem FixesFirst.comp {F : X ⟶ Y} {G : Y ⟶ Z} (hF : FixesFirst p q F)
    (hG : FixesFirst q r G) : FixesFirst p r (F ≫ G) := fun i hi => by
  obtain ⟨j, f, hf, hj, hfp⟩ := hF i hi
  obtain ⟨k, g, hg, hk, hgp⟩ := hG j hj
  refine ⟨k, f ≫ g, (Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨j, f, g, hf, hg, rfl⟩, hk, ?_⟩
  exact ((Surface.forget false).map_comp_apply f g _).trans
    ((congrArg _ hfp).trans hgp)

theorem markComponent_comp {i : Fin X.1} {c : Fam.Component X Y i}
    {G : ∀ j : Fin Y.1, Fam.Component Y Z j} (hcG) (hc)
    (hG : ∀ (j : Fin Y.1) (k : Fin Z.1) (g : Y.2 j ⟶ Z.2 k),
      G j = Sum.inr ⟨k, g⟩ → ∀ x, (Surface.forget false).map g x ∈ ((markFam r).2 k).marks ↔
        x ∈ ((markFam q).2 j).marks) :
    markComponent (p := p) (q := r) (Fam.compComponent c G) hcG =
      Fam.compComponent (markComponent (p := p) (q := q) c hc)
        fun j => markComponent (p := q) (q := r) (G j) (hG j) := by
  rcases c with c | ⟨j, f⟩
  · rfl
  · rcases hd : G j with d | ⟨m, g⟩
    · have h1 : Fam.compComponent (Sum.inr ⟨j, f⟩) G = Sum.inl d := by
        simp [Fam.compComponent, hd]
      refine (markComponent_of_eq_inl h1).trans (Eq.symm ?_)
      exact (congrArg (Sum.map id _) (markComponent_of_eq_inl hd)).trans rfl
    · refine (markComponent_of_eq
        ((Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨j, f, g, rfl, hd, rfl⟩)).trans (Eq.symm ?_)
      change Sum.map id _ (markComponent (p := q) (q := r) (G j) (hG j)) = _
      rw [markComponent_of_eq (hc := hG j) hd]
      rfl

theorem markHom_comp {F : X ⟶ Y} {G : Y ⟶ Z} (hF : FixesFirst p q F) (hG : FixesFirst q r G)
    (hX : 0 < X.1) (hY : 0 < Y.1) :
    markHom (hF.comp hG) hX = markHom hF hX ≫ markHom hG hY :=
  Subtype.ext (funext fun i => by
    show markComponent (p := p) (q := r) (Fam.compComponent (F.1 i) G.1) _ = _
    exact markComponent_comp (c := F.1 i) (G := G.1) _ (fun _ _ hF' => hF.preserves hX hF')
      (fun _ _ _ hG' => hG.preserves hY hG'))

/-- The members of a marked family are the marked plane and plain planes. -/
def IsFirstMarked (A : Families.{u}) : Prop :=
  ∀ i, A.2 i = if i.val = 0 then markedPlane else plane

theorem IsFirstMarked.eq {A B : Families.{u}} (hA : IsFirstMarked A) (hB : IsFirstMarked B)
    (h : A.1 = B.1) : A = B := by
  obtain ⟨k, A⟩ := A
  obtain ⟨k', B⟩ := B
  obtain rfl : k = k' := h
  obtain rfl : A = B := funext fun a => (hA a).trans (hB a).symm
  rfl

theorem triangle_mem {A B C : Families.{u}} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    (γ : Path h (f ≫ g)) (hf : CoversMarks f) (hg : CoversMarks g) (hh : CoversMarks h) :
    OperadicNerve.triangle f g γ ∈ coveringSubcomplex.{u}.obj (op ⦋2⦌) := fun e => by
  rcases (show (∃ v : ⦋0⦌ ⟶ ⦋2⦌, e = SimplexCategory.σ (0 : Fin 1) ≫ v) ∨
      e = SimplexCategory.δ (n := 1) 0 ∨ e = SimplexCategory.δ (n := 1) 1 ∨
        e = SimplexCategory.δ (n := 1) 2 from by
    have key : ∀ a b : Fin 3, a ≤ b → a = b ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) ∨
        (a = 0 ∧ b = 1) := by decide
    rcases key _ _ (e.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))) with h | ⟨h0, h1⟩ |
        ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine Or.inl ⟨SimplexCategory.const ⦋0⦌ ⦋2⦌ (e.toOrderHom 0), ?_⟩
      ext i
      fin_cases i
      · rfl
      · exact congrArg Fin.val h.symm
    · refine Or.inr (Or.inl ?_)
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    · refine Or.inr (Or.inr (Or.inl ?_))
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
    · refine Or.inr (Or.inr (Or.inr ?_))
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1) with ⟨v, rfl⟩ | rfl | rfl | rfl
  · rw [op_comp, Functor.map_comp_apply]
    exact edgeCovers_degenerate _ _
  · change EdgeCovers ((OperadicNerve _ _).δ 0 _)
    rw [δ_zero_triangle]
    exact (edgeCovers_edge_iff _).2 hg
  · change EdgeCovers ((OperadicNerve _ _).δ 1 _)
    rw [δ_one_triangle]
    exact (edgeCovers_edge_iff _).2 hh
  · change EdgeCovers ((OperadicNerve _ _).δ 2 _)
    rw [δ_two_triangle]
    exact (edgeCovers_edge_iff _).2 hf

/-- A triangle whose morphisms and path fix the first marked point has a lift. -/
theorem exists_isFirstMarkedLift_triangle (hX : 0 < X.1) (hY : 0 < Y.1)
    (hp : IsFirstMarked (markFam p)) (hq : IsFirstMarked (markFam q))
    (hr : IsFirstMarked (markFam r)) {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (γ : Path h (f ≫ g)) (hf : FixesFirst p q f) (hg : FixesFirst q r g)
    (hγ : ∀ t, FixesFirst p r (γ t)) :
    ∃ x, IsFirstMarkedLift x (OperadicNerve.triangle f g γ) := by
  have hh : FixesFirst p r h := γ.source ▸ hγ 0
  let γ' : Path (markHom hh hX) (markHom hf hX ≫ markHom hg hY) :=
    { toFun := fun t => markHom (hγ t) hX
      continuous_toFun := continuous_markHom _ γ.continuous hγ hX
      source' := by simp only [γ.source]
      target' := by
        rw [← markHom_comp hf hg hX hY]
        simp only [γ.target] }
  refine ⟨⟨OperadicNerve.triangle (markHom hf hX) (markHom hg hY) γ',
    triangle_mem _ (coversMarks_markHom hf hX) (coversMarks_markHom hg hY)
      (coversMarks_markHom hh hX)⟩, ?_, fun v i => ?_, fun v => ?_⟩
  · refine (nerveMap_triangle continuous_val _ _ _).trans ?_
    exact OperadicNerve.triangle_congr (famFunctor_map_markHom hf hX)
      (famFunctor_map_markHom hg hY) fun t => famFunctor_map_markHom (hγ t) hX
  · revert i
    rcases family_map_triangle (markHom hf hX) (markHom hg hY) γ' v with e | e | e
    all_goals rw [e]
    exacts [hp, hq, hr]
  · rcases family_map_triangle (markHom hf hX) (markHom hg hY) γ' v with e | e | e
    all_goals rw [e]
    exacts [hX, hY, (hg ⟨0, hY⟩ rfl).elim fun j _ => j.pos]

theorem fixesFirst_id : FixesFirst q q (𝟙 Y) := fun i hi =>
  ⟨i, 𝟙 _, rfl, hi, (Surface.forget false).map_id_apply _ _⟩

/-- A homotopy whose path fixes the first marked point has a lift. -/
theorem exists_isFirstMarkedLift_homotopy (hX : 0 < X.1) (hY : 0 < Y.1)
    (hp : IsFirstMarked (markFam p)) (hq : IsFirstMarked (markFam q)) {e h : X ⟶ Y}
    (γ : Path e h) (hγ : ∀ t, FixesFirst p q (γ t)) :
    ∃ x, IsFirstMarkedLift x (OperadicNerve.homotopy γ) :=
  exists_isFirstMarkedLift_triangle hX hY hp hq hq _ (γ.target ▸ hγ 1) fixesFirst_id hγ

/-- Forgetting the marks is injective on morphisms of families. -/
theorem injective_famFunctor_map (A B : Families.{u}) :
    Function.Injective fun F : A ⟶ B =>
      (famFunctor (hC' := Surface.continuous_comp.{u} false) forgetMarksFunctor).map F := by
  refine fun F G h => Subtype.ext (funext fun i => ?_)
  have hi := congrFun (congrArg Subtype.val h) i
  change mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
    (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false)
    forgetMarksFunctor (X := A) (Y := B) (F.1 i) =
      mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
        (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false)
        forgetMarksFunctor (X := A) (Y := B) (G.1 i) at hi
  revert hi
  rcases F.1 i with a | ⟨a, f⟩ <;> rcases G.1 i with b | ⟨b, g⟩ <;> intro hi
  · rfl
  · exact absurd hi (by simp [mapComponent])
  · exact absurd hi (by simp [mapComponent])
  · obtain ⟨rfl, he⟩ := Sigma.mk.inj (Sum.inr.inj hi)
    rw [show f = g from Subtype.ext (eq_of_heq he)]

theorem mono_toSSet_map_famFunctor
    (A B : Fam (forgetMarksFunctor ⋙ Surface.forget.{u} false)
      MarkedPointSurface.continuous_comp.{u}) :
    Mono (TopCat.toSSet.map (TopCat.ofHom
      ⟨_, continuous_famFunctor_map (hC' := Surface.continuous_comp.{u} false)
        forgetMarksFunctor continuous_val A B⟩)) := by
  have : Mono (TopCat.ofHom ⟨_, continuous_famFunctor_map
      (hC' := Surface.continuous_comp.{u} false) forgetMarksFunctor continuous_val A B⟩) :=
    (TopCat.mono_iff_injective _).2 (injective_famFunctor_map A B)
  exact TopCat.toSSet.map_mono _

/-- A simplex of surfaces has at most one first-marked lift. -/
theorem IsFirstMarkedLift.unique {x x' : (Mkd2Op.{u}).1 _⦋2⦌}
    {y : (Mfld2Op.{u} false).1 _⦋2⦌} (h : IsFirstMarkedLift x y)
    (h' : IsFirstMarkedLift x' y) : x = x' := by
  refine Subtype.ext ?_
  obtain ⟨x, hx⟩ := x
  obtain ⟨x', hx'⟩ := x'
  obtain ⟨h, hm, -⟩ := h
  obtain ⟨h', hm', -⟩ := h'
  refine @CoherentNerve.eq_of_comp_eq _ _ _ _ _ _ _ _ _ _
    (fun A B => mono_toSSet_map_famFunctor A B) _ _ (funext fun i => ?_) (h.trans h'.symm)
  obtain ⟨⟨i⟩⟩ := i
  have e := congrArg (fun z : (OperadicNerve (Surface.forget.{u} false)
    (Surface.continuous_comp.{u} false)) _⦋2⦌ => z.obj ⟨⟨i⟩⟩) (h.trans h'.symm)
  have m := hm (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
  have m' := hm' (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
  change ∀ a : Fin (x.obj ⟨⟨i⟩⟩).1, (x.obj ⟨⟨i⟩⟩).2 a = _ at m
  change ∀ a : Fin (x'.obj ⟨⟨i⟩⟩).1, (x'.obj ⟨⟨i⟩⟩).2 a = _ at m'
  change (⟨(x.obj ⟨⟨i⟩⟩).1, fun a => forgetMarksFunctor.obj ((x.obj ⟨⟨i⟩⟩).2 a)⟩ :
    SurfaceFamilies.{u}) = ⟨(x'.obj ⟨⟨i⟩⟩).1, _⟩ at e
  change (x.obj ⟨⟨i⟩⟩ : Families.{u}) = x'.obj ⟨⟨i⟩⟩
  exact IsFirstMarked.eq m m' (congrArg (fun z : SurfaceFamilies.{u} => z.1) e)

end Mkd2Op

end FactorizationHomology

end

import Canon.InfinityCat.DifferentialGradedNerve
import Canon.CategoryTheory.Enriched.DifferentialGraded.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Tests for the two maps next to the differential graded nerve

The nerve of the category of cycles of degree `0` is the part of the differential graded nerve
without homotopies, all of it in dimension at most one and less in dimension two.  The homotopy
category of the differential graded nerve is the one of `C`: its morphisms are classes of cycles
modulo boundaries.
-/

namespace InfinityCat

namespace DifferentialGradedNerveSanity

open CategoryTheory Simplicial Opposite EnrichedDGCategory

universe w v u

open DGNerve

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {n : ℕ}

variable (k C) in
/-- The image of the nerve of the category of cycles is the simplicial subset of the simplices
without homotopies. -/
theorem range_nerveToDGNerve :
    SSet.Subcomplex.range (nerveToDGNerve k C) = strictSimplices k C := by
  ext Δ x
  refine ⟨?_, fun hx => ⟨(nerveIsoStrictSimplices k C).inv.app Δ ⟨x, hx⟩, ?_⟩⟩
  · rintro ⟨F, rfl⟩
    exact ((nerveIsoStrictSimplices k C).hom.app Δ F).2
  · exact Simplex.ofComposableArrows_toComposableArrows x hx

/-- A simplex comes from a string of composable cycles exactly when `f I = 0` for every `I` with
more than two elements. -/
theorem mem_range_nerveToDGNerve_iff (x : (dgNerve k C) _⦋n⦌) :
    x ∈ Set.range ((nerveToDGNerve k C).app (op ⦋n⦌)) ↔
      ∀ (m : ℕ) (i j : Fin (n + 1)) (c : Fin (m + 1) → Fin (n + 1)) (h : IsStrictChain i j c),
        DGNerve.Simplex.f x (m + 1) i j c h.isChain = 0 := by
  constructor
  · rintro ⟨F, rfl⟩ m i j c h
    rfl
  · refine fun hx => ⟨Simplex.toComposableArrows x fun m i j c h => ?_,
      Simplex.ofComposableArrows_toComposableArrows x _⟩
    by_cases hs : IsStrictChain i j c
    · exact hx m i j c hs
    · exact x.f_eq_zero m i j c h hs

/-- Different strings of cycles give different simplices. -/
theorem nerveToDGNerve_injective :
    Function.Injective ((nerveToDGNerve k C).app (op ⦋n⦌)) := fun _ _ h =>
  ((nerveIsoStrictSimplices k C).app (op ⦋n⦌)).toEquiv.injective (Subtype.ext h)

/-- In the simplicial subset the cycles on the edges compose: there triangles commute. -/
theorem edgeCycle_comp_of_mem {x : (dgNerve k C) _⦋n⦌}
    (hx : x ∈ (strictSimplices k C).obj (op ⦋n⦌)) {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) :
    DGNerve.Simplex.edgeCycle x i l (h.trans h') =
      DGNerve.Simplex.edgeCycle x i j h ≫ DGNerve.Simplex.edgeCycle x j l h' :=
  Simplex.edgeCycle_comp x hx i j l h h'

/-- A simplex of the simplicial subset is determined by its edges. -/
theorem eq_of_mem {x y : (dgNerve k C) _⦋n⦌} (hx : x ∈ (strictSimplices k C).obj (op ⦋n⦌))
    (hy : y ∈ (strictSimplices k C).obj (op ⦋n⦌))
    (h : ∀ θ : ⦋1⦌ ⟶ ⦋n⦌, (dgNerve k C).map θ.op x = (dgNerve k C).map θ.op y) : x = y := by
  obtain ⟨X, f, f1, f2, f3, f4⟩ := x
  obtain ⟨Y, g, g1, g2, g3, g4⟩ := y
  have e (i j : Fin (n + 1)) (hij : i ≤ j) := h (SimplexCategory.mkOfLe i j hij)
  obtain rfl : X = Y := funext fun i => congrFun (congrArg DGNerve.Simplex.obj (e i i le_rfl)) 0
  refine Simplex.ext_of_f rfl (heq_of_eq ?_)
  funext m i j c hc
  cases m with
  | zero =>
    have hij := hc.le
    obtain rfl : c = SimplexCategory.mkOfLe i j hij ∘ Fin.elim0 := funext fun a => a.elim0
    exact congrFun (congrFun (congrFun (congrFun (congrFun (eq_of_heq
      (DGNerve.Simplex.mk.inj (e i j hij)).2) 0) 0) 1) Fin.elim0)
        ⟨Fin.zero_le 1, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ m => exact (hx m i j c hc).trans (hy m i j c hc).symm

/-- In dimension at most one every simplex comes from exactly one string of cycles: an object, or
a cycle of degree `0`. -/
theorem nerveToDGNerve_bijective (hn : n ≤ 1) :
    Function.Bijective ((nerveToDGNerve k C).app (op ⦋n⦌)) := by
  refine ⟨nerveToDGNerve_injective, fun x => (mem_range_nerveToDGNerve_iff x).2 fun m i j c h => ?_⟩
  have := Fin.lt_def.1 (h.left_lt 0)
  have := Fin.lt_def.1 (h.lt_right 0)
  omega

/-- A composable pair of cycles goes to the triangle with their composite as long edge and zero
in degree `1`. -/
theorem nerveToDGNerve_two (F : ComposableArrows (ZeroCycles k C) 2) :
    DGNerve.Simplex.edgeCycle ((nerveToDGNerve k C).app (op ⦋2⦌) F) 0 2 (Fin.zero_le 2) =
        F.map' 0 1 ≫ F.map' 1 2 ∧
      ∀ c h, DGNerve.Simplex.f ((nerveToDGNerve k C).app (op ⦋2⦌) F) 1 0 2 c h = 0 :=
  ⟨F.map'_comp 0 1 2, fun _ _ => rfl⟩

section Example

open scoped DifferentialGradedSanity

/-- An integer as a cycle of degree `0` in the Laurent polynomials over `ℤ`. -/
def laurentCycle (a : ℤ) : DifferentialGradedSanity.pt ⟶ DifferentialGradedSanity.pt :=
  ⟨a, LinearMap.mem_ker.2 rfl⟩

/-- For the Laurent polynomials over `ℤ` the cycles `2` and `3` go to the triangle with long edge
`6`. -/
theorem nerveToDGNerve_laurent :
    DGNerve.Simplex.edgeCycle ((nerveToDGNerve ℤ Unit).app (op ⦋2⦌)
      (ComposableArrows.mk₂ (laurentCycle 2) (laurentCycle 3))) 0 2 (Fin.zero_le 2) =
        laurentCycle 6 :=
  rfl

/-- There the triangle with edges `2`, `3` and `5` comes from no composable pair of cycles. -/
theorem not_surjective_nerveToDGNerve_two :
    ¬ Function.Surjective ((nerveToDGNerve ℤ Unit).app (op ⦋2⦌)) := fun h => by
  let F := (nerveToDGNerve ℤ Unit).app (op ⦋2⦌) (ComposableArrows.mk₂ (laurentCycle 2)
    (laurentCycle 3))
  have := (mem_range_nerveToDGNerve_iff (DGNerve.Simplex.addHomotopy F (1 : ℤ))).1 (h _) 0 0 2
    (fun _ => 1) ⟨by decide, fun s t hst => absurd hst (Fin.subsingleton_one.elim s t).not_lt,
      fun _ => by decide, fun _ => by decide⟩
  exact (one_ne_zero : (1 : ℤ) ≠ 0) ((zero_add 1).symm.trans this)

end Example

/-- An edge goes to the homotopy class of its cycle. -/
theorem toHomotopyCategory_edge (x : (dgNerve k C) _⦋1⦌) :
    ComposableArrows.hom ((dgNerveToHomotopyCategory k C).app _ x : ComposableArrows _ 1) =
      (Quotient.functor (homotopyRel k C)).map
        (DGNerve.Simplex.edgeCycle x 0 1 (Fin.zero_le 1)) :=
  rfl

variable (k C) in
/-- On the nerve of the category of cycles the map is the passage to homotopy classes. -/
theorem nerveToDGNerve_comp :
    nerveToDGNerve k C ≫ dgNerveToHomotopyCategory k C =
      nerveMap (Quotient.functor (homotopyRel k C)) := by
  ext Δ F
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j e => ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Two cycles give the same edge of the nerve of the homotopy category exactly when they are
homologous. -/
theorem app_edge_eq_iff {X Y : ZeroCycles k C} (f g : X ⟶ Y) :
    (dgNerveToHomotopyCategory k C).app (op ⦋1⦌)
          ((nerveToDGNerve k C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        (dgNerveToHomotopyCategory k C).app (op ⦋1⦌)
          ((nerveToDGNerve k C).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) ↔
      ∃ z : (hom (k := k) X.as Y.as).X 1,
        ((hom (k := k) X.as Y.as).d 1 0).hom z = Subtype.val f - Subtype.val g := by
  refine Iff.trans ⟨fun h => ?_, fun h => ComposableArrows.ext₁ rfl rfl ?_⟩
    (DifferentialGradedSanity.homotopyCategory_map_eq_iff f g)
  · exact (CategoryTheory.Functor.congr_hom h (homOfLE (Fin.zero_le 1))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  · exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- For the algebra `ℤ` in degree `0` the edges `1` and `0` have different classes. -/
theorem app_edge_ne :
    (dgNerveToHomotopyCategory ℤ (DifferentialGradedSanity.AlgObj ℤ ℤ)).app (op ⦋1⦌)
        ((nerveToDGNerve _ _).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (𝟙 (DifferentialGradedSanity.algPt ℤ ℤ)))) ≠
      (dgNerveToHomotopyCategory ℤ (DifferentialGradedSanity.AlgObj ℤ ℤ)).app (op ⦋1⦌)
        ((nerveToDGNerve _ _).app (op ⦋1⦌) (ComposableArrows.mk₁
          (⟨0, Submodule.zero_mem _⟩ : DifferentialGradedSanity.algPt ℤ ℤ ⟶ .mk .star))) := fun h =>
  DifferentialGradedSanity.homotopyRel_decide.1 ((app_edge_eq_iff _ _).1 h)

/-- Every morphism of the homotopy category is the class of an edge. -/
theorem exists_edge (f : ComposableArrows (HomotopyCategory k C) 1) :
    ∃ x : (dgNerve k C) _⦋1⦌, (dgNerveToHomotopyCategory k C).app _ x = f := by
  obtain ⟨c, hc⟩ := (Quotient.functor (homotopyRel k C)).map_surjective
    (X := f.left.as) (Y := f.right.as) f.hom
  exact ⟨(nerveToDGNerve k C).app (op ⦋1⦌) (ComposableArrows.mk₁ c), ComposableArrows.ext₁ rfl rfl
    (hc.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩

variable (k C) in
/-- Every edge of the differential graded nerve between two objects comes from a cycle. -/
theorem exists_edgeMk {X Y : ZeroCycles k C}
    (e : SSet.Edge ((nerveToDGNerve k C).app _ (nerveEquiv.symm X))
      ((nerveToDGNerve k C).app _ (nerveEquiv.symm Y))) :
    ∃ f : X ⟶ Y, (nerve.edgeMk f).map (nerveToDGNerve k C) = e := by
  obtain ⟨F, hF⟩ := (nerveToDGNerve_bijective le_rfl).2 e.edge
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (SSet.Edge.mk F
    (nerveToDGNerve_injective ((SSet.δ_naturality_apply _ _ _).trans
      ((congrArg (SimplicialObject.δ (dgNerve k C) 1) hF).trans e.src_eq)))
    (nerveToDGNerve_injective ((SSet.δ_naturality_apply _ _ _).trans
      ((congrArg (SimplicialObject.δ (dgNerve k C) 0) hF).trans e.tgt_eq))))
  exact ⟨f, SSet.Edge.ext ((congrArg (fun a => (nerveToDGNerve k C).app _ (SSet.Edge.edge a))
    hf).trans hF)⟩

/-- Two parallel edges have the same class exactly when they bound a triangle with an identity. -/
theorem app_eq_iff_nonempty_compStruct {x y : (dgNerve k C) _⦋0⦌} (e e' : SSet.Edge x y) :
    (dgNerveToHomotopyCategory k C).app _ e.edge = (dgNerveToHomotopyCategory k C).app _ e'.edge ↔
      Nonempty (SSet.Edge.CompStruct e (SSet.Edge.id y) e') := by
  constructor
  · obtain ⟨X, rfl⟩ := (nerveToDGNerve_bijective (k := k) (C := C) (Nat.zero_le 1)).2 x
    obtain ⟨Y, rfl⟩ := (nerveToDGNerve_bijective (k := k) (C := C) (Nat.zero_le 1)).2 y
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective X
    obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective Y
    obtain ⟨f, rfl⟩ := exists_edgeMk k C e
    obtain ⟨g, rfl⟩ := exists_edgeMk k C e'
    exact fun h => (congrArg (fun a => Nonempty (SSet.Edge.CompStruct _ a _))
      ((congrArg (fun a => SSet.Edge.map a (nerveToDGNerve k C)) (nerve.edgeMk_id Y)).trans
        (SSet.Edge.map_id _ _))).mp (nonempty_compStruct ((app_edge_eq_iff f g).1 h))
  · rintro ⟨s⟩
    let F := dgNerveToHomotopyCategory k C
    have h : nerve.homEquiv ((SSet.Edge.id y).map F) = 𝟙 _ :=
      (congrArg nerve.homEquiv (SSet.Edge.map_id y F)).trans (nerve.homEquiv_id _)
    exact congrArg SSet.Edge.edge (nerve.homEquiv.injective ((Category.comp_id _).symm.trans
      ((congrArg _ h.symm).trans (nerve.homEquiv_comp (s.map F)))))

/-- The homotopy category of the differential graded nerve is isomorphic to that of `C`: the
functor that corresponds to the map to the nerve is an isomorphism of categories. -/
theorem isIso_homotopyCategory {C : Type u} [EnrichedDGCategory.{u} k C] :
    IsIso ((nerveAdjunction.homEquiv (dgNerve k C) (Cat.of (HomotopyCategory k C))).symm
      (dgNerveToHomotopyCategory k C : dgNerve k C ⟶ nerveFunctor.obj (Cat.of _))) := by
  have h₁ : IsIso (SSet.hoFunctor.map (dgNerveToHomotopyCategory k C)) := (hoDGNerve k C).2
  have h₂ := NatIso.isIso_app_of_isIso nerveAdjunction.counit (Cat.of (HomotopyCategory k C))
  exact (nerveAdjunction.homEquiv_counit (X := dgNerve k C) (Y := Cat.of (HomotopyCategory k C))
    (g := dgNerveToHomotopyCategory k C)) ▸ IsIso.comp_isIso' h₁ h₂

end DifferentialGradedNerveSanity

end InfinityCat

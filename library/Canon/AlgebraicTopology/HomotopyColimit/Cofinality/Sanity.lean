import Canon.AlgebraicTopology.HomotopyColimit.Cofinality
import Canon.AlgebraicTopology.HomotopyColimit.Basic.Sanity
import Canon.AlgebraicTopology.HomotopyColimit.Cofinality.Widening.FurtherChecks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace CofinalitySanity

noncomputable def homotopyOfEq {X Y : SSet.{u}} {a b : X ⟶ Y} (e : a = b) : SSet.Homotopy a b :=
  SSet.RelativeMorphism.Homotopy.ofEq (congrArg SSet.RelativeMorphism.botEquiv.symm e)

noncomputable def homotopyPrecomp {W X K : SSet.{u}} (s : W ⟶ X) {a b : X ⟶ K}
    (H : SSet.Homotopy a b) : SSet.Homotopy (s ≫ a) (s ≫ b) :=
  SSet.RelativeMorphism.Homotopy.precomp H (SSet.RelativeMorphism.botEquiv.symm s)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)

noncomputable def homotopyPostcomp {X Y K : SSet.{u}} {a b : X ⟶ Y} (H : SSet.Homotopy a b)
    (g : Y ⟶ K) : SSet.Homotopy (a ≫ g) (b ≫ g) :=
  SSet.RelativeMorphism.Homotopy.postcomp H (SSet.RelativeMorphism.botEquiv.symm g)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)

theorem eqvGen_precomp {W X K : SSet.{u}} (s : W ⟶ X) {a b : X ⟶ K}
    (h : Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : W ⟶ K ↦ Nonempty (SSet.Homotopy a b)) (s ≫ a) (s ≫ b) := by
  induction h with
  | rel a b hab => exact .rel _ _ (hab.map (homotopyPrecomp s))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem isContractible_of_homotopy {X : SSet.{u}} (s : Δ[0] ⟶ X)
    (H : SSet.Homotopy (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X ≫ s)) : X.IsContractible := by
  intro K _
  have hst : s ≫ SSet.stdSimplex.isTerminalObj₀.from X = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨fun g ↦ ⟨s ≫ g, ?_⟩, fun h h' hh ↦ ?_⟩
  · have H' := homotopyPostcomp H g
    rw [Category.id_comp, Category.assoc] at H'
    exact .symm _ _ (.rel _ _ ⟨H'⟩)
  · have := eqvGen_precomp s hh
    simpa only [← Category.assoc, hst, Category.id_comp] using this

theorem isContractible_of_homotopy' {X : SSet.{u}} (s : Δ[0] ⟶ X)
    (H : SSet.Homotopy (SSet.stdSimplex.isTerminalObj₀.from X ≫ s) (𝟙 X)) :
    X.IsContractible := by
  intro K _
  have hst : s ≫ SSet.stdSimplex.isTerminalObj₀.from X = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨fun g ↦ ⟨s ≫ g, ?_⟩, fun h h' hh ↦ ?_⟩
  · have H' := homotopyPostcomp H g
    rw [Category.id_comp, Category.assoc] at H'
    exact .rel _ _ ⟨H'⟩
  · have := eqvGen_precomp s hh
    simpa only [← Category.assoc, hst, Category.id_comp] using this

section Initial

variable (C : Type u) [Category.{u} C] [Quiver.IsThin C] (c : C) (hc : IsInitial c)

def contractionObj {k : ℕ} (x : ComposableArrows C k) (b : Fin (k + 1) →o Fin 2)
    (i : Fin (k + 1)) : C :=
  if b i = 1 then x.obj i else c

include hc in
noncomputable def contractionMapSucc {k : ℕ} (x : ComposableArrows C k)
    (b : Fin (k + 1) →o Fin 2) (i : Fin k) :
    contractionObj C c x b i.castSucc ⟶ contractionObj C c x b i.succ := by
  unfold contractionObj
  by_cases h : b i.castSucc = 1
  · have h' : b i.succ = 1 :=
      le_antisymm (Fin.le_last _) (h.symm.trans_le (b.monotone (Fin.castSucc_le_succ i)))
    rw [if_pos h, if_pos h']
    exact x.map (homOfLE (Fin.castSucc_le_succ i))
  · rw [if_neg h]
    exact hc.to _

noncomputable def nerveContraction : nerve C ⊗ Δ[1] ⟶ nerve C where
  app k := ↾fun z ↦ ComposableArrows.mkOfObjOfMapSucc
    (contractionObj C c z.1 (SSet.stdSimplex.objEquiv z.2).toOrderHom)
    (contractionMapSucc C c hc z.1 (SSet.stdSimplex.objEquiv z.2).toOrderHom)
  naturality k l θ := by
    ext z : 3
    refine ComposableArrows.ext (fun i ↦ ?_) fun _ _ ↦ Subsingleton.elim _ _
    rfl

noncomputable def nerveHomotopy :
    SSet.Homotopy (SSet.stdSimplex.isTerminalObj₀.from (nerve C) ≫
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀ c)) (𝟙 (nerve C)) :=
  SSet.RelativeMorphism.Homotopy.mk (nerveContraction C c hc)
    (by
      ext k x : 4
      refine ComposableArrows.ext (fun i ↦ ?_) fun _ _ ↦ Subsingleton.elim _ _
      rfl)
    (by
      ext k x : 4
      refine ComposableArrows.ext (fun i ↦ ?_) fun _ _ ↦ Subsingleton.elim _ _
      rfl)
    (by
      ext k ⟨⟨x, hx⟩, _⟩
      exact absurd hx (by simp))

include hc in
theorem isContractible_nerve_of_isInitial : (nerve C).IsContractible :=
  isContractible_of_homotopy' _ (nerveHomotopy C c hc)

end Initial

section InitialGeneral

variable (C : Type u) [Category.{u} C] (c : C) (hc : IsInitial c)

abbrev initialContractionObj {k : ℕ} (x : ComposableArrows C k) (b : Fin (k + 1) →o Fin 2)
    (i : Fin (k + 1)) : C :=
  if b i = 1 then x.obj i else c

include hc in
theorem initialContraction_hom_ext {k : ℕ} (x : ComposableArrows C k) (b : Fin (k + 1) →o Fin 2)
    {i : Fin (k + 1)} (h : ¬ b i = 1) {Y : C} (f g : initialContractionObj C c x b i ⟶ Y) :
    f = g := by
  have key : ∀ {X : C}, X = c → ∀ f g : X ⟶ Y, f = g := by
    rintro _ rfl f g
    exact hc.hom_ext f g
  exact key (if_neg h) f g

include hc in
noncomputable def initialContractionMap {k : ℕ} (x : ComposableArrows C k)
    (b : Fin (k + 1) →o Fin 2) {i j : Fin (k + 1)} (hij : i ≤ j) :
    initialContractionObj C c x b i ⟶ initialContractionObj C c x b j :=
  if h : b i = 1 then
    eqToHom (if_pos h) ≫ x.map (homOfLE hij) ≫
      eqToHom (if_pos (le_antisymm (Fin.le_last _) (h.symm.trans_le (b.monotone hij)))).symm
  else eqToHom (if_neg h) ≫ hc.to _

noncomputable def initialContractionSimplex {k : ℕ} (x : ComposableArrows C k)
    (b : Fin (k + 1) →o Fin 2) : ComposableArrows C k where
  obj := initialContractionObj C c x b
  map f := initialContractionMap C c hc x b (leOfHom f)
  map_id i := by
    by_cases h : b i = 1
    · simp only [initialContractionMap, dif_pos h, homOfLE_refl]
      erw [x.map_id]
      simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
    · exact initialContraction_hom_ext C c hc x b h _ _
  map_comp {i j l} f g := by
    by_cases h : b i = 1
    · have hj : b j = 1 := le_antisymm (Fin.le_last _) (h.symm.trans_le (b.monotone (leOfHom f)))
      simp only [initialContractionMap, dif_pos h, dif_pos hj, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      erw [← x.map_comp_assoc]
      rfl
    · exact initialContraction_hom_ext C c hc x b h _ _

theorem initialContractionSimplex_of_forall_eq_one {k : ℕ} (x : ComposableArrows C k)
    (b : Fin (k + 1) →o Fin 2) (hb : ∀ i, b i = 1) :
    initialContractionSimplex C c hc x b = x :=
  ComposableArrows.ext (fun i ↦ if_pos (hb i)) fun _ _ ↦ dif_pos (hb _)

noncomputable def initialNerveContraction : nerve C ⊗ Δ[1] ⟶ nerve C where
  app _ := ↾fun z ↦ initialContractionSimplex C c hc z.1
    (SSet.stdSimplex.objEquiv z.2).toOrderHom
  naturality _ _ _ := rfl

noncomputable def initialNerveHomotopy :
    SSet.Homotopy (SSet.stdSimplex.isTerminalObj₀.from (nerve C) ≫
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀ c)) (𝟙 (nerve C)) :=
  SSet.RelativeMorphism.Homotopy.mk (initialNerveContraction C c hc)
    (by
      ext k x : 4
      refine ComposableArrows.ext (fun i ↦ rfl) fun i hi ↦ ?_
      exact initialContraction_hom_ext C c hc _ _ (by decide : ¬ (0 : Fin 2) = 1) _ _)
    (by
      ext k x : 4
      exact initialContractionSimplex_of_forall_eq_one C c hc _ _ fun _ ↦ rfl)
    (by
      ext k ⟨⟨x, hx⟩, _⟩
      exact absurd hx (Set.notMem_empty x))

include hc in
theorem isContractible_nerve_of_isInitial_general : (nerve C).IsContractible :=
  isContractible_of_homotopy' _ (initialNerveHomotopy C c hc)

end InitialGeneral

theorem isContractible_nerve_simplexCategory_op :
    (nerve SimplexCategoryᵒᵖ).IsContractible :=
  isContractible_nerve_of_isInitial_general _ _ SimplexCategory.isTerminalZero.op

theorem isContractible_nerve_of_subsingleton (C : Type u) [Category.{u} C] [Subsingleton C]
    [Quiver.IsThin C] (c : C) : (nerve C).IsContractible :=
  isContractible_of_homotopy (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ c))
    (homotopyOfEq (by
      ext n x
      all_goals exact Subsingleton.elim _ _))

def emptySSet : SSet.{u} := (Functor.const _).obj PEmpty

instance : SSet.KanComplex emptySSet.{u} :=
  SSet.KanComplex.iff.2 fun n i f _ ↦
    ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app (op ⦋n⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 _))).elim

theorem isContractible_stdSimplex_zero : (Δ[0] : SSet.{u}).IsContractible :=
  isContractible_of_homotopy (𝟙 _) (homotopyOfEq (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

theorem not_isContractible_empty : ¬ emptySSet.{u}.IsContractible := fun h ↦ by
  obtain ⟨g, -⟩ := (h emptySSet).1 (𝟙 _)
  exact (g.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))).elim

def stdSimplexContraction (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) where
  app k := ↾fun z : (Δ[n] ⊗ Δ[1] : SSet.{u}).obj k ↦ SSet.stdSimplex.objMk
    ⟨fun i ↦ if (SSet.stdSimplex.objEquiv z.2).toOrderHom i = 1 then Fin.last n
      else (SSet.stdSimplex.objEquiv z.1).toOrderHom i, fun i j hij ↦ by
        have hb := (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        have ha := (SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact absurd (le_antisymm (Fin.le_last _) (hi.symm.trans_le hb)) hj
        · exact Fin.le_last _
        · exact ha⟩
  naturality _ _ _ := rfl

noncomputable def stdSimplexHomotopy (n : ℕ) :
    SSet.Homotopy (𝟙 (Δ[n] : SSet.{u})) (SSet.stdSimplex.isTerminalObj₀.from _ ≫
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))) :=
  SSet.RelativeMorphism.Homotopy.mk (stdSimplexContraction n)
    (by
      ext k x
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      rfl)
    (by
      ext k x
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      rfl)
    (by
      ext k ⟨⟨x, hx⟩, _⟩
      exact absurd hx (by simp))

theorem isContractible_stdSimplex (n : ℕ) : (Δ[n] : SSet.{u}).IsContractible :=
  isContractible_of_homotopy _ (stdSimplexHomotopy n)

instance (C : Type) [Category C] [Quiver.IsThin C] (c : C) (F : Discrete PUnit.{1} ⥤ C) :
    Subsingleton (StructuredArrow c F) :=
  ⟨fun a b ↦ by
    obtain ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, f⟩ := a
    obtain ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, g⟩ := b
    congr
    exact Subsingleton.elim _ _⟩

instance (C : Type) [Category C] (c : C) (F : Discrete PUnit.{1} ⥤ C) :
    Quiver.IsThin (StructuredArrow c F) :=
  fun _ _ ↦ ⟨fun f g ↦ StructuredArrow.hom_ext f g (Subsingleton.elim _ _)⟩

instance (C : Type) [Category C] [Quiver.IsThin C] (c : C) (F : Discrete PUnit.{1} ⥤ C) :
    Subsingleton (CostructuredArrow F c) :=
  ⟨fun a b ↦ by
    obtain ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, f⟩ := a
    obtain ⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, g⟩ := b
    congr
    exact Subsingleton.elim _ _⟩

instance (C : Type) [Category C] (c : C) (F : Discrete PUnit.{1} ⥤ C) :
    Quiver.IsThin (CostructuredArrow F c) :=
  fun _ _ ↦ ⟨fun f g ↦ CostructuredArrow.hom_ext f g (Subsingleton.elim _ _)⟩

theorem homotopyFinal_fromPUnit_last (n : ℕ) :
    (Functor.fromPUnit.{0} (Fin.last n)).HomotopyFinal where
  nonempty j := ⟨StructuredArrow.mk (Y := ⟨PUnit.unit⟩) (homOfLE (Fin.le_last j))⟩
  isContractible j := isContractible_nerve_of_subsingleton _
    (StructuredArrow.mk (Y := ⟨PUnit.unit⟩) (homOfLE (Fin.le_last j)))

theorem not_homotopyFinal_fromPUnit_zero :
    ¬ (Functor.fromPUnit.{0} (0 : Fin 2)).HomotopyFinal := fun h ↦ by
  obtain ⟨a⟩ := h.nonempty 1
  exact absurd (leOfHom a.hom : (1 : Fin 2) ≤ 0) (by decide)

instance (f : ℕ →o ℕ) (n : ℕ) : Quiver.IsThin (StructuredArrow n f.monotone.functor) :=
  fun _ _ ↦ ⟨fun a b ↦ StructuredArrow.hom_ext a b (Subsingleton.elim _ _)⟩

theorem homotopyFinal_of_cofinal (f : ℕ →o ℕ) (hf : ∀ n, ∃ m, n ≤ f m) :
    f.monotone.functor.HomotopyFinal where
  nonempty n := ⟨StructuredArrow.mk (Y := Nat.find (hf n)) (homOfLE (Nat.find_spec (hf n)))⟩
  isContractible n := isContractible_nerve_of_isInitial _
    (StructuredArrow.mk (Y := Nat.find (hf n)) (homOfLE (Nat.find_spec (hf n))))
    (IsInitial.ofUniqueHom
      (fun a ↦ StructuredArrow.homMk (homOfLE (Nat.find_min' (hf n) (leOfHom a.hom)))
        (Subsingleton.elim _ _))
      fun _ _ ↦ Subsingleton.elim _ _)

theorem homotopyInitial_fromPUnit_zero (n : ℕ) :
    (Functor.fromPUnit.{0} (0 : Fin (n + 1))).HomotopyInitial where
  nonempty j := ⟨CostructuredArrow.mk (Y := ⟨PUnit.unit⟩) (homOfLE (Fin.zero_le j))⟩
  isContractible j := isContractible_nerve_of_subsingleton _
    (CostructuredArrow.mk (Y := ⟨PUnit.unit⟩) (homOfLE (Fin.zero_le j)))

theorem not_homotopyInitial_fromPUnit_last :
    ¬ (Functor.fromPUnit.{0} (1 : Fin 2)).HomotopyInitial := fun h ↦ by
  obtain ⟨a⟩ := h.nonempty 0
  exact absurd (leOfHom a.hom : (1 : Fin 2) ≤ 0) (by decide)

theorem isIso_pullbackDiagramCocone_of_id {I : Type u} [Category.{u} I] {E B : TopCat.{u}}
    (p : E ⟶ B) (α : I ⥤ Over B) (i : I) (h : α.obj i = Over.mk (𝟙 B)) :
    IsIso ((TopCat.pullbackDiagramCocone p α).ι.app i) := by
  rw [TopCat.pullbackDiagramCocone_ι_app]
  have : IsIso (α.obj i).hom := by rw [h]; exact inferInstanceAs (IsIso (𝟙 B))
  exact pullback_snd_iso_of_left_iso _ _

theorem isEmpty_pullbackDiagram_obj {I : Type u} [Category.{u} I] {E B : TopCat.{u}}
    [IsEmpty E] (p : E ⟶ B) (α : I ⥤ Over B) (i : I) :
    IsEmpty ((TopCat.pullbackDiagram p α).obj i) :=
  ⟨fun x ↦ isEmptyElim (α := E) ((TopCat.pullbackDiagramCocone p α).ι.app i x)⟩

end CofinalitySanity

namespace CofinalitySanity

section Contractible

open HomotopyColimitSanity

variable {X Y : SSet.{u}}

/-- The boundary `∂Δ[1]` of the standard `1`-simplex, two points, is not contractible. -/
theorem not_isContractible_boundary_one : ¬ (∂Δ[1] : SSet.{u}).IsContractible :=
  CofinalityFurtherChecks.not_isContractible_boundary_one

/-- Contractibility passes along weak equivalences, in both directions. -/
theorem isContractible_iff_of_isWeakEquivalence {f : X ⟶ Y} (hf : SSet.IsWeakEquivalence f) :
    X.IsContractible ↔ Y.IsContractible := by
  have e : SSet.stdSimplex.isTerminalObj₀.from X = f ≫ SSet.stdSimplex.isTerminalObj₀.from Y :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold SSet.IsContractible
  rw [e]
  exact ⟨isWeakEquivalence_of_comp_left hf, isWeakEquivalence_comp hf⟩

/-- A simplicial set is contractible exactly when it has a vertex whose inclusion is a weak
equivalence. -/
theorem isContractible_iff_exists_isWeakEquivalence_vertex :
    X.IsContractible ↔ ∃ x : Δ[0] ⟶ X, SSet.IsWeakEquivalence x := by
  have hx : ∀ x : Δ[0] ⟶ X, x ≫ SSet.stdSimplex.isTerminalObj₀.from X = 𝟙 _ := fun x ↦
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  constructor
  · intro h
    obtain ⟨c, -⟩ := (bijective_mapπ₀_of_isWeakEquivalence h).2
      (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
    obtain ⟨x, -⟩ := SSet.π₀.mk_surjective c
    refine ⟨SSet.yonedaEquiv.symm x, isWeakEquivalence_of_comp_right h ?_⟩
    rw [hx]
    exact isWeakEquivalence_id _
  · rintro ⟨x, h⟩
    refine isWeakEquivalence_of_comp_left h ?_
    rw [hx]
    exact isWeakEquivalence_id _

/-- The horns `Λ[n + 1, i]` are contractible. -/
theorem isContractible_horn (n : ℕ) (i : Fin (n + 2)) :
    ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}).IsContractible :=
  (isContractible_iff_of_isWeakEquivalence (isWeakEquivalence_horn_ι n i)).2
    (isContractible_stdSimplex (n + 1))

/-- The nerve of a non-trivial group is not contractible, although it has a single vertex and
so is connected. -/
theorem not_isContractible_nerve_singleObj (G : Type u) [Group G] [Nontrivial G] :
    ¬ (nerve (SingleObj G) : SSet.{u}).IsContractible := fun h ↦ by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (eq_one_of_isWeakEquivalence_nerve_singleObj h g)

/-- A contractible simplicial set has exactly one connected component. -/
theorem nonempty_unique_π₀_of_isContractible (h : X.IsContractible) :
    Nonempty (Unique (SSet.π₀ X)) := by
  have hb := bijective_mapπ₀_of_isWeakEquivalence h
  have hs : Subsingleton (SSet.π₀ (Δ[0] : SSet.{u})) := ⟨fun a b ↦ by
    induction a with | _ a => ?_
    induction b with | _ b => ?_
    exact congrArg _ (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))⟩
  obtain ⟨c, -⟩ := hb.2 (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  exact ⟨{ default := c, uniq := fun a ↦ hb.1 (Subsingleton.elim _ _) }⟩

/-- A contractible Kan complex deforms to a point: the identity is, up to homotopy, a
constant map. -/
theorem exists_const_homotopic_id_of_isContractible [SSet.KanComplex X] (h : X.IsContractible) :
    ∃ x : Δ[0] ⟶ X, Relation.EqvGen (fun a b : X ⟶ X ↦ Nonempty (SSet.Homotopy a b))
      (SSet.stdSimplex.isTerminalObj₀.from X ≫ x) (𝟙 X) :=
  (h X).1 (𝟙 X)

/-- The discrete simplicial set on a set `S` is contractible exactly when `S` has exactly one
element. -/
theorem isContractible_const_iff (S : Type u) :
    SSet.IsContractible ((SimplicialObject.const (Type u)).obj S) ↔ Nonempty (Unique S) := by
  let T : SSet.{u} := (SimplicialObject.const (Type u)).obj PUnit.{u + 1}
  have hT : IsTerminal T := IsTerminal.ofUniqueHom
    (fun X ↦ { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }) (fun X m ↦ by ext; rfl)
  have e : SSet.stdSimplex.isTerminalObj₀.from ((SimplicialObject.const (Type u)).obj S) =
      (SimplicialObject.const (Type u)).map (↾fun _ : S ↦ PUnit.unit.{u + 1}) ≫
        (hT.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).hom :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₁ : SSet.IsContractible ((SimplicialObject.const (Type u)).obj S) ↔
      SSet.IsWeakEquivalence
        ((SimplicialObject.const (Type u)).map (↾fun _ : S ↦ PUnit.unit.{u + 1})) := by
    unfold SSet.IsContractible
    rw [e]
    exact ⟨isWeakEquivalence_of_comp_right (isWeakEquivalence_of_isIso _),
      fun h ↦ isWeakEquivalence_comp h (isWeakEquivalence_of_isIso _)⟩
  rw [h₁, isWeakEquivalence_const_map_iff]
  constructor
  · rintro ⟨hi, hs⟩
    obtain ⟨s, -⟩ := hs PUnit.unit
    exact ⟨{ default := s, uniq := fun a ↦ hi rfl }⟩
  · rintro ⟨hS⟩
    exact ⟨fun a b _ ↦ (hS.uniq a).trans (hS.uniq b).symm, fun _ ↦ ⟨hS.default, rfl⟩⟩

end Contractible

end CofinalitySanity

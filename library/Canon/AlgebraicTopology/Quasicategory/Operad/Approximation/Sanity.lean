import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan.Sanity
import Canon.Models.MarkedThreeSwap

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet SimplicialCategory

noncomputable section

namespace ApproximationSanity

/-- The simplicial set with one simplex in each degree. -/
abbrev unitSSet : SSet.{u} := (Functor.const _).obj PUnit.{u + 1}

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{u} := (Functor.const _).obj PEmpty.{u + 1}

/-- The map from the empty simplicial set. -/
def emptyMap (O : SSet.{u}) : emptySSet.{u} ⟶ O where
  app _ := ↾fun x => PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- The map from the empty simplicial set is a categorical fibration. -/
theorem emptyMap_isIsofibration (O : SSet.{u}) : IsIsofibration (emptyMap O) := by
  refine ⟨?_, fun x => PEmpty.elim x⟩
  intro A B i hi
  cases hi
  exact ⟨fun {f} {_} _ => PEmpty.elim (f.app (op ⦋0⦌) (horn.const _ _ 0 (op ⦋0⦌)))⟩

/-- Every edge is coCartesian for an isomorphism `q` (lift through `q⁻¹`). -/
theorem isCocartesianEdge_of_isIso {C X : SSet.{u}} (q : C ⟶ X) [IsIso q] (e : C _⦋1⦌) :
    IsCocartesianEdge q e := fun _ _ τ _ sq =>
  ⟨⟨{ l := τ ≫ inv q
      fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
      fac_right := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }⟩⟩

/-- Every edge is locally coCartesian for an identity. -/
theorem isLocallyCocartesianEdge_id (X : SSet.{u}) (e : X _⦋1⦌) :
    IsLocallyCocartesianEdge (𝟙 X) e :=
  isCocartesianEdge_of_isIso _ _

/-- The empty simplicial set is a quasi-category (no horn has a map to it). -/
theorem emptySSet_quasicategory : (emptySSet.{u}).Quasicategory :=
  ⟨fun _ _ σ₀ _ _ => PEmpty.elim (σ₀.app _ (horn.const _ _ 0 (op ⦋0⦌)))⟩

/-- The `n`-simplices of `largestWith X n R` satisfy `R`. -/
theorem of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {s : X _⦋n⦌}
    (h : s ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R s := by
  rw [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at h
  obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := h
  exact hA s hs

/-- The diagram `K ⟶ X` named by a map `Δ⁰ ⟶ Fun(K, X)`. -/
def diagramOf {K X : SSet.{u}} (W : Δ[0] ⟶ (ihom K).obj X) : K ⟶ X :=
  lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ uncurry W

theorem diagramOf_pre {K K' X : SSet.{u}} (g : K ⟶ K') (W : Δ[0] ⟶ (ihom K').obj X) :
    diagramOf (W ≫ (pre g).app X) = g ≫ diagramOf W := by
  rw [diagramOf, diagramOf, uncurry_pre_app, ← Category.assoc, ← Category.assoc]
  congr 1

theorem diagramOf_map {K X Y : SSet.{u}} (W : Δ[0] ⟶ (ihom K).obj X) (f : X ⟶ Y) :
    diagramOf (W ≫ (ihom K).map f) = diagramOf W ≫ f := by
  rw [diagramOf, diagramOf, uncurry_natural_right, Category.assoc]

theorem diagramOf_diagramVertex {K X : SSet.{u}} (p : K ⟶ X) :
    diagramOf (yonedaEquiv.symm (diagramVertex p)) = p := by
  rw [diagramOf, diagramVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

/-- The empty category, in universe `u`. -/
abbrev emptyCategory : Category.{u} PEmpty.{u + 1} where
  Hom a := a.elim
  id a := a.elim
  comp {a} := a.elim
  id_comp {a} := a.elim
  comp_id {a} := a.elim
  assoc {a} := a.elim

attribute [local instance] emptyCategory

/-- The empty simplicial category, in universe `u`. -/
abbrev emptySimplicialCategory : SimplicialCategory PEmpty.{u + 1} where
  toEnrichedCategory := DwyerKanSanity.emptyEnriched SSet.{u}
  homEquiv {a} := a.elim
  homEquiv_id a := a.elim
  homEquiv_comp {a} := a.elim

attribute [local instance] emptySimplicialCategory

/-- The rigidification `C[∅]` of the empty simplicial set: the empty simplicial category. -/
def emptyRigidification : Rigidification emptySSet.{u} where
  carrier := PEmpty.{u + 1}
  unit := { app _ := ↾fun x => PEmpty.elim x, naturality _ _ _ := by ext x; exact PEmpty.elim x }
  desc _ := ⟨fun a => a.elim, fun a => a.elim, fun a => a.elim, fun a => a.elim⟩
  fac _ _ σ := PEmpty.elim σ
  uniq _ _ _ := EnrichedFunctor.ext _ (fun a => a.elim) (fun a => a.elim)

/-- A simplicial set with no vertex has empty geometric realisation (maps out of it are maps
`X ⟶ Sing ∅`). -/
theorem isEmpty_toTop_of_isEmpty {X : SSet.{u}} (h : IsEmpty (X _⦋0⦌)) :
    IsEmpty (toTop.obj X) := by
  refine ⟨fun x => ?_⟩
  let φ : X ⟶ TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1}) :=
    { app := fun n => ↾fun e => (h.false (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op e)).elim
      naturality := fun _ _ _ => by
        ext e
        exact (h.false (X.map (SimplexCategory.const ⦋0⦌ _ 0).op e)).elim }
  exact PEmpty.elim (((sSetTopAdj.homEquiv _ _).symm φ).hom x)

/-- No morphism `(⟨2⟩, 1) → (⟨1⟩, 0)` of `Γ∗` lies over `ρ¹ : ⟨2⟩ → ⟨1⟩`, which sends `2` to `∗`. -/
theorem marked_hom_ne_proj (f : (⟨2, 1⟩ : FinPointed.Marked) ⟶ ⟨1, 0⟩) :
    f.1 ≠ FinPointed.proj 2 0 := by
  intro h
  have hf := f.2
  rw [h] at hf
  exact absurd hf (by decide)

/-- Every `C` (even empty) has a vertex of `C^⊔` over `⟨0⟩`: `(C^⊔)_⟨0⟩ = C⁰ = ∗`. -/
theorem coproductOperad_vertex_over_zero (C : SSet.{u}) :
    ∃ σ : (coproductOperad C) _⦋0⦌, RelativeSections.Simplex.base σ = finStarVertex 0 :=
  ⟨({ base := finStarVertex 0
      sec := fun _ _ _ => none
      isSome_sec_iff := fun m a x => by
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro h
        have h0 : ((show ComposableArrows FinPointed.Marked m.len from x.down).obj 0).card = 0 :=
          congrArg (fun F : finPointedNerve.{u} _⦋m.len⦌ => (F.down.obj 0 : ℕ)) h
        have := ((show ComposableArrows FinPointed.Marked m.len from x.down).obj 0).pt.isLt
        omega
      p_sec := fun _ _ _ _ h => by cases h
      sec_map := fun _ _ _ _ _ _ h => by cases h } :
      RelativeSections.Simplex markedNerveProj (toUnit _) (toUnit C) ⦋0⦌), rfl⟩

/-- If `C` has no vertices, `C^⊔` has no vertex over `⟨1⟩`: `(C^⊔)_⟨1⟩ = C`. -/
theorem coproductOperad_no_vertex_over_one (C : SSet.{u}) [IsEmpty (C _⦋0⦌)]
    (σ : (coproductOperad C) _⦋0⦌) :
    RelativeSections.Simplex.base σ ≠ finStarVertex 1 := by
  intro h
  have key := (RelativeSections.Simplex.isSome_sec_iff σ ⦋0⦌ (𝟙 _)
    (ULift.up (ComposableArrows.mk₀ (⟨1, 0⟩ : FinPointed.Marked)))).2 (by
      change ULift.up ((nerveMap FinPointed.markedProj).app _ _) = _
      rw [nerveMap_app_mk₀, h]
      rfl)
  obtain ⟨c, -⟩ := Option.isSome_iff_exists.1 key
  exact IsEmpty.false c

/-- The edge `⟨2⟩ → ⟨1⟩` of `N(Fin∗)` folding both elements to `1`. -/
abbrev foldEdge : (nerve FinPointed) _⦋1⦌ := ComposableArrows.mk₁ (FinPointed.fold 2)

open Classical in
/-- The fold edge `⟨2⟩ → ⟨1⟩` (both elements to `1`) as a simplex of `Δ[1]^⊔`: the map
`Δ¹ ×_{N(Fin∗)} N(Γ∗) → Δ¹` is the projection to the first factor, a thread over `a : [m] → [1]`
going to `a` itself. -/
def foldEdgeSimplex :
    RelativeSections.Simplex markedNerveProj.{u} (toUnit _) (toUnit Δ[1]) ⦋1⦌ where
  base := ULift.up foldEdge
  sec m a x := if markedNerveProj.app (op m) x = finPointedNerve.map a.op (ULift.up foldEdge)
    then some (stdSimplex.objEquiv.symm a) else none
  isSome_sec_iff m a x := by
    split_ifs with h <;> simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, h]
  p_sec _ _ _ _ _ := rfl
  sec_map m m' b a x c h := by
    split_ifs at h with hc
    cases h
    rw [if_pos (by rw [NatTrans.naturality_apply, hc]; rfl)]
    rfl

/-- On the thread `(⟨2⟩, 2) → (⟨1⟩, 1)` over the identity of `Δ¹`, the fold-edge simplex of
`Δ[1]^⊔` takes the value `𝟙 ⦋1⦌ ∈ Δ[1]_1`, the nondegenerate edge. -/
theorem foldEdgeSimplex_sec_id :
    foldEdgeSimplex.{u}.sec ⦋1⦌ (𝟙 _) (ULift.up (ComposableArrows.mk₁
      (⟨FinPointed.fold 2, rfl⟩ : (⟨2, 1⟩ : FinPointed.Marked) ⟶ ⟨1, 0⟩))) =
      some (stdSimplex.objEquiv.symm (𝟙 _)) := by
  refine if_pos (ULift.ext _ _ ?_)
  change (nerveMap FinPointed.markedProj).app (op ⦋1⦌) (ComposableArrows.mk₁
      (⟨FinPointed.fold 2, rfl⟩ : (⟨2, 1⟩ : FinPointed.Marked) ⟶ ⟨1, 0⟩)) =
    (nerve FinPointed).map (𝟙 ⦋1⦌).op foldEdge
  rw [nerveMap_app_mk₁, op_id, Functor.map_id_apply]
  rfl

/-- In `J^⊔` there is a morphism `(X) → ()`: the one-element sequence maps to the empty one by
sending its element to `∗`. -/
theorem amalg_hom_to_nil {J : Type u} [Category.{u} J] (X : J) :
    Nonempty ((⟨1, fun _ => X⟩ : Amalg J) ⟶ ⟨0, Fin.elim0⟩) :=
  ⟨fun _ => none⟩

/-- `Φ(⟨2⟩, ⟨3⟩) = ⟨5⟩`. -/
theorem sumFunctor_obj :
    FinPointed.sumFunctor.obj ⟨2, ![FinPointed.of 2, FinPointed.of 3]⟩ = FinPointed.of 5 := by
  change (∑ i : Fin 2, ((![FinPointed.of 2, FinPointed.of 3] : Fin 2 → FinPointed) i : ℕ) : ℕ) = 5
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rfl

/-- The morphism `(⟨1⟩, ⟨1⟩) → (⟨1⟩)` of `Fin∗^⊔` sending both entries to `(1, id)`. -/
def foldAmalg :
    (⟨2, fun _ => FinPointed.of 1⟩ : Amalg FinPointed) ⟶ ⟨1, fun _ => FinPointed.of 1⟩ :=
  fun _ => some ⟨0, 𝟙 _⟩

/-- `Φ` of `(⟨1⟩, ⟨1⟩) → (⟨1⟩)` (both entries to `(1, id)`) is the fold `⟨2⟩ → ⟨1⟩`: it is
active, no non-base point goes to `∗`. -/
theorem sumFunctor_map_foldAmalg_isActive :
    FinPointed.IsActive (FinPointed.sumFunctor.map foldAmalg) := by
  rintro (_ | x) h
  · rfl
  · exact absurd h (Option.some_ne_none _)

/-- `Φ` of the morphism `(⟨1⟩) → ()` is `⟨1⟩ → ⟨0⟩`, which is not active. -/
theorem not_isActive_sumFunctor_map_to_nil :
    ¬ FinPointed.IsActive (FinPointed.sumFunctor.map
      (fun _ => none : (⟨1, fun _ => FinPointed.of 1⟩ : Amalg FinPointed) ⟶ ⟨0, Fin.elim0⟩)) :=
  fun h => Option.some_ne_none _ (h (some ⟨0, by decide⟩) rfl)

/-- The projection `J^⊔ → Fin∗` sends the morphism `(X) → ()` to `⟨1⟩ → ⟨0⟩`, which is not
active (the element of `⟨1⟩°` goes to `∗`). -/
theorem not_isActive_amalgProj_map_to_nil {J : Type u} [Category.{u} J] (X : J) :
    ¬ FinPointed.IsActive ((Amalg.proj J).map
      (fun _ => none : (⟨1, fun _ => X⟩ : Amalg J) ⟶ ⟨0, Fin.elim0⟩)) :=
  fun h => Option.some_ne_none _ (h (some ⟨0, Nat.one_pos⟩) rfl)

/-- For `ρ¹ : ⟨2⟩ → ⟨1⟩`, the element `2 ∈ ⟨2⟩°` (sent to `∗`) is a root. -/
theorem isRoot_proj_two :
    FinPointed.IsRoot (ComposableArrows.mk₁ (FinPointed.proj 2 0)) 0 (show Fin 2 from 1) :=
  Or.inr (by decide)

/-- For `ρ¹ : ⟨2⟩ → ⟨1⟩`, the element `1 ∈ ⟨2⟩°` (sent to `1`) is not a root. -/
theorem not_isRoot_proj_one :
    ¬ FinPointed.IsRoot (ComposableArrows.mk₁ (FinPointed.proj 2 0)) 0 (show Fin 2 from 0) := by
  rintro (h | h)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Every element of `⟨k₀⟩°` is a leaf. -/
theorem isLeaf_zero (j : Fin 2) :
    FinPointed.IsLeaf (ComposableArrows.mk₁ (FinPointed.proj 2 0)) 0 j :=
  Or.inl rfl

/-- For `ρ¹ : ⟨2⟩ → ⟨1⟩`, `1 ∈ ⟨1⟩°` is hit, so it is not a leaf. -/
theorem not_isLeaf_one :
    ¬ FinPointed.IsLeaf (ComposableArrows.mk₁ (FinPointed.proj 2 0)) 1 (show Fin 1 from 0) := by
  rintro (h | h)
  · exact absurd h (by decide)
  · exact h (some ⟨0, by decide⟩) (by decide)

/-- The interval `{0, 1} ⊆ [1]` (Mathlib's `SimplexCategory.subinterval`) is all of `[1]`. -/
theorem subinterval_zero_one : SimplexCategory.subinterval (n := 1) 0 1 le_rfl = 𝟙 ⦋1⦌ := by
  ext t
  rfl

/-- The fold-edge simplex of `Δ[1]^⊔` is not quasidegenerate at its edge `0`: on the thread
`(⟨2⟩, 2) → (⟨1⟩, 1)` it takes the value `𝟙 ⦋1⦌`, the nondegenerate edge of `Δ[1]`, which is
not `s₀` of a vertex. -/
theorem not_isQuasidegenerateAt_foldEdgeSimplex :
    ¬ IsQuasidegenerateAt (C := Δ[1]) (foldEdgeSimplex.{u} : (coproductOperad Δ[1]) _⦋1⦌) 0 := by
  intro h
  have hc := foldEdgeSimplex_sec_id.{u}
  rw [← subinterval_zero_one] at hc
  obtain ⟨c', hc'⟩ := h 0 0 le_rfl (by decide) le_rfl _ _ hc
  have h₀ := congrArg (fun s : Δ[1] _⦋1⦌ => (stdSimplex.objEquiv s).toOrderHom 0) hc'
  have h₁ := congrArg (fun s : Δ[1] _⦋1⦌ => (stdSimplex.objEquiv s).toOrderHom 1) hc'
  change (0 : Fin 2) = (stdSimplex.objEquiv c').toOrderHom 0 at h₀
  change (1 : Fin 2) = (stdSimplex.objEquiv c').toOrderHom 0 at h₁
  exact absurd (h₀.trans h₁.symm) (by decide)

/-- A simplex of `C^⊔` over the constant chain `⟨0⟩ → ⟨0⟩` has no threads, so it is
quasidegenerate (vacuously). -/
theorem isQuasidegenerateAt_of_const_zero (C : SSet.{u}) (σ : (coproductOperad C) _⦋1⦌)
    (hσ : RelativeSections.Simplex.base σ = ULift.up ((Functor.const _).obj (FinPointed.of 0))) :
    IsQuasidegenerateAt σ 0 := by
  intro lo d _ _ h₃ x c hc
  have h := (RelativeSections.Simplex.isSome_sec_iff σ _
    (SimplexCategory.subinterval lo (d + 1) h₃) x).1
    (by rw [hc]; rfl)
  rw [hσ] at h
  have h0 : ((show ComposableArrows FinPointed.Marked (d + 1) from x.down).obj 0).card = 0 :=
    congrArg (fun F : finPointedNerve.{u} _⦋d + 1⦌ => (F.down.obj 0 : ℕ)) h
  have := ((show ComposableArrows FinPointed.Marked (d + 1) from x.down).obj 0).pt.isLt
  omega

/-- The system of degenerate-looking edges of `Δ[1]` (source = target). -/
def loopSystem : System (Δ[1] : SSet.{u}) where
  W := {e | Δ[1].δ 1 e = Δ[1].δ 0 e}
  homotopic_mem {x y e e'} _ he := by
    change Δ[1].δ 1 e'.edge = Δ[1].δ 0 e'.edge
    change Δ[1].δ 1 e.edge = Δ[1].δ 0 e.edge at he
    rw [e'.src_eq, e'.tgt_eq]
    rwa [e.src_eq, e.tgt_eq] at he
  comp_mem {x y z e e' e''} _ he he' := by
    change Δ[1].δ 1 e''.edge = Δ[1].δ 0 e''.edge
    change Δ[1].δ 1 e.edge = Δ[1].δ 0 e.edge at he
    change Δ[1].δ 1 e'.edge = Δ[1].δ 0 e'.edge at he'
    rw [e''.src_eq, e''.tgt_eq]
    rw [e.src_eq, e.tgt_eq] at he
    rw [e'.src_eq, e'.tgt_eq] at he'
    exact he.trans he'
  invertible_mem e := by
    rintro ⟨I⟩
    have le (s : (Δ[1] : SSet.{u}) _⦋1⦌) :
        stdSimplex.obj₀Equiv (Δ[1].δ 1 s) ≤ stdSimplex.obj₀Equiv (Δ[1].δ 0 s) :=
      (stdSimplex.objEquiv s).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
    have h₁ := le I.inv.edge
    rw [I.inv.src_eq, I.inv.tgt_eq] at h₁
    exact stdSimplex.obj₀Equiv.injective (le_antisymm (le e) h₁)

/-- The nondegenerate edge `0 → 1` of `Δ[1]` is not in the least system `G(Δ[1])`: it lies outside
the system of edges with equal endpoints. -/
theorem not_mem_equivalences_stdSimplex_one :
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{u}) _⦋1⦌) ∉ (System.equivalences Δ[1]).W :=
  fun h => absurd (congrArg stdSimplex.obj₀Equiv (h loopSystem)) (by decide)

/-- The system of all edges of `C`. -/
def allEdges (C : SSet.{u}) : System C where
  W := Set.univ
  homotopic_mem _ _ := trivial
  comp_mem _ _ _ := trivial
  invertible_mem _ _ := trivial

/-- The set of all edges of any `C` is a system. -/
theorem exists_system_univ (C : SSet.{u}) : ∃ W : System C, W.W = Set.univ :=
  ⟨allEdges C, rfl⟩

/-- The nondegenerate edge `0 → 1` of `Δ[1]` is not in `loopSystem` (its endpoints differ), so a
system need not contain every edge. -/
theorem not_mem_loopSystem :
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{u}) _⦋1⦌) ∉ loopSystem.{u}.W :=
  fun h => absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)

/-- `Δ[1]` is a quasi-category: it is isomorphic to the nerve of `Fin 2`. -/
theorem stdSimplex_one_quasicategory : (Δ[1] : SSet.{u}).Quasicategory :=
  ⟨fun _ _ σ₀ h0 hn => by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (stdSimplex.isoNerve.{u} 1).hom) h0 hn
    exact ⟨σ ≫ (stdSimplex.isoNerve 1).inv, by
      rw [← Category.assoc, ← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩⟩

/-- `Δ[1]` as an object of `QCat`. -/
def stdSimplexOneQCat : QCat.{u} := ⟨Δ[1], stdSimplex_one_quasicategory⟩

/-- Morphisms of `WCat_∞` must carry `W` into `W'`: no morphism `(Δ[1], all edges) → G(Δ[1])` has
underlying map `𝟙`, since `𝟙` sends the edge `0 → 1` (in every system of all edges) outside
`G(Δ[1])`. -/
theorem not_exists_wcatHom_allEdges_id :
    ¬ ∃ f : (⟨stdSimplexOneQCat.{u}, allEdges _⟩ : WCat.{u}) ⟶
      WCat.ofEquivalences.obj stdSimplexOneQCat.{u}, WCat.forget.map f = 𝟙 stdSimplexOneQCat := by
  rintro ⟨f, hf⟩
  have h := f.2 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) trivial
  change (WCat.forget.map f).hom.app _ _ ∈ _ at h
  rw [hf] at h
  exact not_mem_equivalences_stdSimplex_one h

/-- `G` is a section of `WCat_∞ → Cat_∞`: `G ⋙ forget = 𝟭`. -/
theorem ofEquivalences_comp_forget : WCat.ofEquivalences.{u} ⋙ WCat.forget = 𝟭 QCat.{u} :=
  rfl

/-- `G` is functorial: for `f : C → D`, `G(f)` is `f` on underlying simplicial sets. -/
theorem ofEquivalences_map_hom {C D : QCat.{u}} (f : C ⟶ D) :
    (WCat.ofEquivalences.map f).1 = f :=
  rfl

/-- `G` is a section of `q : WCat_∞ → Cat_∞` on simplicial nerves: `G ≫ q = 𝟙`. -/
theorem quasicategoryOfWCat_ofEquivalences_comp_forget :
    quasicategoryOfWCat.ofEquivalences.{u} ≫ quasicategoryOfWCat.forget = 𝟙 _ :=
  rfl

/-- The mapping spaces of `WCat_∞` carry `W` into `W'`: `q` sends no vertex of
`Map_{WCat_∞}((Δ¹, all edges), G(Δ¹))` to the identity of `Δ¹` in `Map_{Cat_∞}(Δ¹, Δ¹)`, since `𝟙`
sends the edge `0 → 1` outside `G(Δ¹)`. -/
theorem forgetKanCore_map_ne_eId
    (v : (EnrichedCategory.Hom (V := SSet.{u}) (C := WCat.KanCore.{u})
      (WCat.mk stdSimplexOneQCat (allEdges _)) (WCat.ofEquivalencesKanCore.obj stdSimplexOneQCat))
        _⦋0⦌) :
    (WCat.forgetKanCore.map _ _).app _ v ≠
      (eId SSet (C := QCat.KanCore.{u}) stdSimplexOneQCat).app _ PUnit.unit := by
  intro h
  have hv := v.2 (𝟙 _) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) trivial
  rw [op_id, Functor.map_id_apply] at hv
  change (vertexMap ((WCat.forgetKanCore.map _ _).app _ v).1).app _ _ ∈ _ at hv
  rw [h] at hv
  exact not_mem_equivalences_stdSimplex_one hv

/-- The empty simplicial set is an approximation to every `O^⊗` (conditions (1), (2) vacuous). -/
theorem isFibrantApproximation_empty {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) :
    IsFibrantApproximation p (emptyMap O) :=
  ⟨emptyMap_isIsofibration O, fun c => PEmpty.elim c, fun c => PEmpty.elim c⟩

/-- The empty simplicial set is a weak approximation to every `O^⊗`. -/
theorem isFibrantWeakApproximation_empty {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u}) :
    IsFibrantWeakApproximation p (emptyMap O) :=
  ⟨emptyMap_isIsofibration O, fun c => PEmpty.elim c, fun c => PEmpty.elim c⟩

/-- A fibrant approximation is an approximation (factor through the identity). -/
theorem isApproximation_of_isFibrantApproximation {C O : SSet.{u}}
    (p : O ⟶ finPointedNerve.{u}) (f : C ⟶ O) (hf : IsFibrantApproximation p f) :
    IsApproximation p f :=
  ⟨C, 𝟙 C, f, Category.id_comp f, DwyerKanSanity.isWeakCategoricalEquivalence_id C, hf⟩

/-- The fold `⟨n⟩ → ⟨1⟩` is active. -/
theorem fold_isActive (n : ℕ) : FinPointed.IsActive (FinPointed.fold n) := by
  rintro (_ | i) h
  · rfl
  · exact absurd h (Option.some_ne_none _)

/-- `Δ⁰ → N(Fin∗)` at `⟨1⟩` is not a fibrant approximation to `N(Fin∗)`: the active fold edge
`⟨2⟩ → ⟨1⟩` ends at `⟨1⟩` but has no lift to `Δ⁰`, whose edges all lie over `id ⟨1⟩`. -/
theorem not_isFibrantApproximation_vertex_one :
    ¬ IsFibrantApproximation (𝟙 finPointedNerve.{u}) (const (X := Δ[0]) (finStarVertex 1)) := by
  rintro ⟨-, -, h⟩
  obtain ⟨e, -, he, -⟩ := h (stdSimplex.obj₀Equiv.symm 0) (finStarEdge (FinPointed.fold 2))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl)) (fold_isActive 2)
  have := congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => (x.down.obj 0 : ℕ)) he
  change (1 : ℕ) = 2 at this
  omega

/-- `Δ⁰ → N(Fin∗)` at `⟨2⟩` fails condition (1): no edge of `Δ⁰` lies over `ρ¹ : ⟨2⟩ → ⟨1⟩`. -/
theorem not_hasInertLocalLifts_vertex_two :
    ¬ HasInertLocalLifts (𝟙 finPointedNerve.{u}) (const (X := Δ[0]) (finStarVertex 2)) := by
  intro h
  obtain ⟨e, -, he, -⟩ :=
    h (stdSimplex.obj₀Equiv.symm 0) 2 (ULift.ext _ _ (ComposableArrows.ext₀ rfl)) 0
  have := congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => (x.down.obj 1 : ℕ)) he
  change (2 : ℕ) = 1 at this
  omega

/-- `∅ → Δ⁰` is not a categorical equivalence: in the rigidifications `C[∅] = ∅` and `C[Δ⁰]`
(one object), `π₀ C[f]` is not essentially surjective. -/
theorem not_isWeakCategoricalEquivalence_emptyMap :
    ¬ IsWeakCategoricalEquivalence (emptyMap (Δ[0] : SSet.{u})) := by
  intro h
  have := ((DwyerKanSanity.isWeakCategoricalEquivalence_iff_forall _).1 h emptyRigidification
    (stdSimplexRigidification 0)).essSurj
  obtain ⟨a, -⟩ := Functor.EssSurj.mem_essImage (Rigidification.map (emptyMap Δ[0])
    emptyRigidification (stdSimplexRigidification 0)).homotopyCategoryMap
    (DwyerKanSanity.ho (SimplicialThickening.mk (ULift.up 0) :
      (stdSimplexRigidification.{u} 0).carrier))
  exact PEmpty.elim a

/-- For an identity `q`, an edge over `id ⟨n⟩` is `α`-good: every edge is locally coCartesian
(for instance a degenerate edge at a vertex over `⟨n⟩`). -/
theorem isAlphaGood_id {S : SSet.{u}} {n n' : ℕ} (α : FinPointed.of n ⟶ FinPointed.of n')
    (f : (S ⊗ finPointedNerve.{u}) _⦋1⦌)
    (hf : (snd S finPointedNerve.{u}).app _ f = finStarEdge (𝟙 (FinPointed.of n))) :
    IsAlphaGood (𝟙 _) α f :=
  ⟨isLocallyCocartesianEdge_id _ f, by rw [Category.id_comp, hf],
    fun _ _ f' _ _ _ _ _ _ _ _ _ => isLocallyCocartesianEdge_id _ f'⟩

/-- For `q = 𝟙 (S × N(Fin∗))`, an edge over `ρ¹ : ⟨2⟩ → ⟨1⟩` is not `α`-good: it does not lie in a
fibre `C^⊗_⟨n⟩` (over an identity). -/
theorem not_isAlphaGood_over_proj {S : SSet.{u}} {n n' : ℕ} (α : FinPointed.of n ⟶ FinPointed.of n')
    (f : (S ⊗ finPointedNerve.{u}) _⦋1⦌)
    (hf : (snd S finPointedNerve.{u}).app _ f = finStarEdge (FinPointed.proj 2 0)) :
    ¬ IsAlphaGood (𝟙 _) α f := fun h => by
  have h₂ := h.2.1
  rw [Category.id_comp, hf] at h₂
  have h₀ := congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => (x.down.obj 0 : ℕ)) h₂
  have h₁ := congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => (x.down.obj 1 : ℕ)) h₂
  change 2 = n at h₀
  change 1 = n at h₁
  omega

/-- The edge `⟨0⟩ → ⟨1⟩` of `N(Fin∗)`. -/
abbrev zeroOneEdge : finPointedNerve.{u} _⦋1⦌ :=
  finStarEdge (FinPointed.ofPartial Fin.elim0 : FinPointed.of 0 ⟶ FinPointed.of 1)

/-- For `f = ⟨1⟩ : Δ⁰ → N(Fin∗)`, `p = 𝟙` and `α : ⟨0⟩ → ⟨1⟩`, `E` has no vertex: a vertex is a
factorisation `⟨0⟩ →γ ⟨1⟩ → ⟨1⟩` of `α` through `f(c) = ⟨1⟩`, and `γ : ⟨0⟩ → ⟨1⟩` is not inert. -/
theorem isEmpty_approximationFactorizations_vertex_one :
    IsEmpty ((approximationFactorizations (𝟙 finPointedNerve.{u})
      (const (X := Δ[0]) (finStarVertex 1)) (stdSimplex.obj₀Equiv.symm 0) zeroOneEdge) _⦋0⦌) := by
  refine ⟨fun ⟨z, hz⟩ => ?_⟩
  have hR := of_mem_largestWith hz
  obtain ⟨Z, rfl⟩ := SSet.yonedaEquiv.surjective z
  let O := finPointedNerve.{u}
  let t := (pre (SSet.stdSimplex.δ (n := 1) 1)).app O
  let cv : Δ[0] ⟶ (ihom Δ[1]).obj O :=
    const (diagramVertex (SSet.yonedaEquiv.symm zeroOneEdge.{u}))
  let g₁ := lift ((ihom Δ[1]).map (const (X := Δ[0]) (finStarVertex.{u} 1)))
    (evalAt Δ[0] (stdSimplex.obj₀Equiv.symm 1))
  let g₂ : pullback t cv ⟶ _ := lift (pullback.fst t cv ≫ (pre (SSet.stdSimplex.δ 0)).app O)
    (const (X := pullback t cv) ((stdSimplex.obj₀Equiv (n := 0)).symm 0))
  let σm := Z ≫ pullback.snd g₁ g₂ ≫ pullback.fst t cv
  let βm := Z ≫ pullback.fst g₁ g₂
  let s : O _⦋2⦌ := SSet.yonedaEquiv (diagramOf σm)
  have hs : diagramOf σm = SSet.yonedaEquiv.symm s := (Equiv.symm_apply_apply _ _).symm
  have h1 : σm ≫ t = cv := by
    simp only [σm, Category.assoc, pullback.condition, comp_const, cv]
  have hcv : cv = SSet.yonedaEquiv.symm (diagramVertex (SSet.yonedaEquiv.symm zeroOneEdge.{u})) :=
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const])
  have hα : O.δ 1 s = zeroOneEdge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hs, ← diagramOf_pre, h1, hcv,
      diagramOf_diagramVertex]
  have h2 : βm ≫ (ihom Δ[1]).map (const (finStarVertex 1)) =
      σm ≫ (pre (SSet.stdSimplex.δ 0)).app O := by
    have := congrArg (fun k => Z ≫ k ≫ fst _ _) (pullback.condition (f := g₁) (g := g₂))
    simpa only [βm, σm, g₁, g₂, Category.assoc, lift_fst] using this
  have hδ0 : O.δ 0 s = SSet.yonedaEquiv (const (X := Δ[1]) (finStarVertex 1)) := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hs, ← diagramOf_pre, ← h2, diagramOf_map,
      comp_const, Equiv.symm_apply_apply]
  have hγ : edgeOfArrowVertex (SSet.yonedaEquiv (σm ≫ (pre (SSet.stdSimplex.δ 2)).app O)) =
      O.δ 2 s := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← hs, ← diagramOf_pre]
    simp only [edgeOfArrowVertex, Equiv.symm_apply_apply, diagramOf]
  change IsInertOver (𝟙 O) (edgeOfArrowVertex
    (SSet.yonedaEquiv (σm ≫ (pre (SSet.stdSimplex.δ 2)).app O))) at hR
  rw [hγ] at hR
  obtain ⟨hin, -⟩ := hR
  change FinPointed.inert (finPointedNerve.{u}.δ 2 s).down.hom at hin
  have e0 : (finPointedNerve.{u}.δ 2 s).down.left = FinPointed.of 0 :=
    congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => x.down.left) hα
  have e1 : (finPointedNerve.{u}.δ 2 s).down.right = FinPointed.of 1 :=
    congrArg (fun x : finPointedNerve.{u} _⦋1⦌ => x.down.left) hδ0
  obtain ⟨i, hi, -⟩ := hin (Fin.cast e1.symm 0)
  rcases i with _ | i
  · exact absurd ((finPointedNerve.{u}.δ 2 s).down.hom.hom.map_point.symm.trans hi)
      (Option.some_ne_none _).symm
  · exact Fin.elim0 (Fin.cast e0 i)

/-- Hence `Δ⁰ → N(Fin∗)` at `⟨1⟩` is not a fibrant weak approximation: `|E|` is empty, so not
contractible. -/
theorem not_isFibrantWeakApproximation_vertex_one :
    ¬ IsFibrantWeakApproximation (𝟙 finPointedNerve.{u}) (const (X := Δ[0]) (finStarVertex 1)) := by
  rintro ⟨-, -, h⟩
  have := h (stdSimplex.obj₀Equiv.symm 0) zeroOneEdge (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
  obtain ⟨x⟩ := (inferInstance : Nonempty (toTop.obj (approximationFactorizations
    (𝟙 finPointedNerve.{u}) (const (X := Δ[0]) (finStarVertex 1)) (stdSimplex.obj₀Equiv.symm 0)
    zeroOneEdge)))
  exact (isEmpty_toTop_of_isEmpty isEmpty_approximationFactorizations_vertex_one).false x

/-- With no fibrewise coCartesian lift of `α` from the source, a locally coCartesian `f` over
`⟨n⟩` is `α`-good (the definition quantifies over all choices of lifts). -/
theorem isAlphaGood_of_no_lifts {C S : SSet.{u}} (q : C ⟶ S ⊗ finPointedNerve.{u}) {n n' : ℕ}
    (α : FinPointed.of n ⟶ FinPointed.of n') (f : C _⦋1⦌) (hf : IsLocallyCocartesianEdge q f)
    (hn : (q ≫ snd _ _).app _ f = finStarEdge (𝟙 (FinPointed.of n)))
    (h : ∀ e, ¬ IsFiberwiseCocartesianLift q (C.δ 1 f) α e) : IsAlphaGood q α f :=
  ⟨hf, hn, fun ax _ _ _ _ hax => absurd hax (h ax)⟩

/-- The object `(⟨2⟩, ⟨3⟩)` of `Fin∗^⊔`: Lurie's `(⟨k₁⟩, …, ⟨kₙ⟩)` with `n = 2`, `k₁ = 2`,
`k₂ = 3` (Construction 2.4.4.1). -/
def amalgTwoThree : Amalg FinPointed := ⟨2, ![FinPointed.of 2, FinPointed.of 3]⟩

/-- `(⟨2⟩, ⟨3⟩)` is a sequence of length `2`; it lies over `⟨2⟩`. -/
theorem amalgTwoThree_len : amalgTwoThree.len = 2 := rfl

/-- The two entries `⟨2⟩`, `⟨3⟩` of `(⟨2⟩, ⟨3⟩)` are distinct objects of `Fin∗`. -/
theorem amalgTwoThree_obj_ne : amalgTwoThree.obj (0 : Fin 2) ≠ amalgTwoThree.obj (1 : Fin 2) := by
  intro h
  have := congrArg (fun x : FinPointed => (x : ℕ)) h
  change (2 : ℕ) = 3 at this
  omega

/-- `Φ(⟨2⟩, ⟨3⟩) = ⟨2 + 3⟩ = ⟨5⟩`, the formula of Construction 2.4.4.1. -/
theorem sumFunctor_obj_amalgTwoThree :
    FinPointed.sumFunctor.obj amalgTwoThree = FinPointed.of 5 :=
  sumFunctor_obj

/-- The projection `Fin∗^⊔ → Fin∗` sends `(⟨2⟩, ⟨3⟩)` to `⟨2⟩`. -/
theorem amalgProj_obj_amalgTwoThree : (Amalg.proj FinPointed).obj amalgTwoThree = FinPointed.of 2 :=
  rfl

/-- The system of all edges of `Δ[1]`, the maximal system on the named carrier `Δ[1] ≅ N(Fin 2)`
(the general `allEdges C` carries the binder `C`). -/
def allEdgesOne : System (Δ[1] : SSet.{u}) := allEdges Δ[1]

/-- The nondegenerate edge `0 → 1` of `Δ[1]` lies in the system of all edges. -/
theorem mem_allEdgesOne :
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{u}) _⦋1⦌) ∈ allEdgesOne.{u}.W :=
  trivial

/-- `loopSystem` and `allEdgesOne` are two distinct systems on `Δ[1]`: they differ on the edge
`0 → 1`, which is in the second and not in the first. -/
theorem loopSystem_ne_allEdgesOne : loopSystem.{u} ≠ allEdgesOne.{u} := by
  intro h
  apply not_mem_loopSystem.{u}
  rw [h]
  exact mem_allEdgesOne.{u}

/-- `(Δ[1], loopSystem)`: the quasi-category `Δ[1] ≅ N(Fin 2)` with its system of equivalences
(the edges with equal endpoints), an object of the underlying category of `WCat_∞`. -/
def wcatOne : WCat.{u} := ⟨stdSimplexOneQCat.{u}, loopSystem.{u}⟩

/-- `(Δ[1], all edges)`: the same quasi-category with its maximal system. -/
def wcatOneAll : WCat.{u} := ⟨stdSimplexOneQCat.{u}, allEdgesOne.{u}⟩

/-- `Δ[1]` has two distinct vertices, `0` and `1`. -/
theorem stdSimplex_one_two_vertices : ∃ x y : (Δ[1] : SSet.{u}) _⦋0⦌, x ≠ y :=
  ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1,
    fun h => absurd (congrArg stdSimplex.obj₀Equiv h) (by decide)⟩

/-- The carrier of `(Δ[1], loopSystem)` is `Δ[1]`. -/
theorem wcatOne_carrier : wcatOne.{u}.carrier = stdSimplexOneQCat.{u} := rfl

/-- The carrier of `(Δ[1], loopSystem)` has two distinct vertices. -/
theorem wcatOne_two_vertices : ∃ x y : wcatOne.{u}.carrier.obj _⦋0⦌, x ≠ y :=
  stdSimplex_one_two_vertices.{u}

/-- The two objects of `WCat_∞` on `Δ[1]` are distinct: their systems differ on `0 → 1`. -/
theorem wcatOne_ne_wcatOneAll : wcatOne.{u} ≠ wcatOneAll.{u} := by
  intro h
  change WCat.mk stdSimplexOneQCat.{u} loopSystem.{u} =
    WCat.mk stdSimplexOneQCat.{u} allEdgesOne.{u} at h
  exact loopSystem_ne_allEdgesOne.{u} (eq_of_heq (WCat.mk.inj h).2)

/-- The identity of `Δ[1]` is a morphism `(Δ[1], loopSystem) → (Δ[1], all edges)` of `WCat_∞`
(every system is contained in the system of all edges); by
`not_exists_wcatHom_allEdges_id` there is no such morphism with underlying map `𝟙` back into
`G(Δ[1])`. -/
def wcatOneToAll : wcatOne.{u} ⟶ wcatOneAll.{u} := ⟨𝟙 _, fun _ _ => trivial⟩

/-- The morphism `(Δ[1], loopSystem) → (Δ[1], all edges)` lies over the identity of `Δ[1]`. -/
theorem forget_map_wcatOneToAll : WCat.forget.map wcatOneToAll.{u} = 𝟙 stdSimplexOneQCat.{u} :=
  rfl

/-- `WCat.forget` is the underlying ordinary functor of the simplicial functor
`WCat.forgetKanCore`: the two agree on objects, and the vertex of `Map_{Cat_∞}(C, C')` named by
`WCat.forget.map f` is the vertex of `WCat.homCore` named by `f`, included by
`WCat.forgetKanCore`. -/
theorem forget_underlying_forgetKanCore :
    (∀ X : WCat.{u}, WCat.forget.obj X = WCat.forgetKanCore.obj X) ∧
      ∀ (X Y : WCat.KanCore.{u}) (f : X ⟶ Y),
        eHomEquiv SSet (C := QCat.KanCore.{u}) (WCat.forget.map f) =
          eHomEquiv SSet f ≫ WCat.forgetKanCore.map X Y :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- On objects, the simplicial functor `WCat.forgetKanCore` is the ordinary functor `WCat.forget`:
both send `(C, W)` to `C`.
Catalogue: qt-con-the-cartesian-fibration-wcat-of-categories-equipped-with-a-s. -/
theorem _root_.SSet.WCat.forgetKanCore_obj (X : WCat.{u}) :
    WCat.forgetKanCore.obj (show WCat.KanCore.{u} from X) = WCat.forget.obj X :=
  rfl

/-- On morphisms, `WCat.forget` is the vertex level of `WCat.forgetKanCore`: the vertex of
`Map_{Cat_∞}(C, C')` named by `WCat.forget.map f` is the vertex of `WCat.homCore X Y` named by
`f`, followed by the inclusion of `WCat.homCore X Y`.
Catalogue: qt-con-the-cartesian-fibration-wcat-of-categories-equipped-with-a-s. -/
theorem _root_.SSet.WCat.eHomEquiv_forget_map {X Y : WCat.KanCore.{u}} (f : X ⟶ Y) :
    eHomEquiv SSet (C := QCat.KanCore.{u}) (WCat.forget.map f) =
      eHomEquiv SSet f ≫ Subcomplex.ι (WCat.homCore X Y) :=
  rfl

/-- `q = quasicategoryOfWCat.forget` agrees with `WCat.forget` on vertices and edges: on a vertex
it is `(C, W) ↦ C`; the morphism of `Cat_∞` that a vertex `v` of the thickened hom `0 → 1` picks
out of `q(e)` is `WCat.forget` of the morphism of `WCat` that `v` picks out of the edge `e`. -/
theorem quasicategoryOfWCat_forget_vertex_edge :
    (∀ x : quasicategoryOfWCat.{u} _⦋0⦌,
      (quasicategoryOfWCat.forget.app _ x).obj ⟨⟨0⟩⟩ = WCat.forget.obj (x.obj ⟨⟨0⟩⟩)) ∧
    ∀ (e : quasicategoryOfWCat.{u} _⦋1⦌)
      (v : 𝟙_ SSet.{u} ⟶ EnrichedCategory.Hom (V := SSet.{u})
        (C := SimplicialThickening (ULift.{u} (Fin 2))) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩),
      (eHomEquiv SSet (C := QCat.KanCore.{u})).symm
          (v ≫ (quasicategoryOfWCat.forget.app _ e).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) =
        WCat.forget.map ((eHomEquiv SSet (C := WCat.KanCore.{u})).symm
          (v ≫ e.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)) := by
  refine ⟨fun _ => rfl, fun e v => ?_⟩
  calc _ = (eHomEquiv SSet (C := QCat.KanCore.{u})).symm
        (eHomEquiv SSet (C := WCat.KanCore.{u}) ((eHomEquiv SSet (C := WCat.KanCore.{u})).symm
          (v ≫ e.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)) ≫ WCat.forgetKanCore.map _ _) := by
        rw [Equiv.apply_symm_apply, Category.assoc]
        rfl
    _ = _ := by
        rw [← forget_underlying_forgetKanCore.{u}.2]
        exact (eHomEquiv SSet (C := QCat.KanCore.{u})).symm_apply_apply _

/-- The morphisms `X ⟶ Y` of the strict `WCat` are the vertices of the hom-Kan complex
`WCat.homCore X Y` of `WCat_∞`: the `homEquiv` of the enrichment of `WCat.KanCore`, read on
vertices, is a bijection. -/
theorem homEquiv_vertex_bijective (X Y : WCat.KanCore.{u}) :
    Function.Bijective fun f : X ⟶ Y =>
      SSet.unitHomEquiv _ (eHomEquiv SSet (C := WCat.KanCore.{u}) f) :=
  ((eHomEquiv SSet (C := WCat.KanCore.{u})).trans (SSet.unitHomEquiv _)).bijective

/-- The vertex of `WCat.homCore ((Δ[1], loopSystem), (Δ[1], all edges))` named by
`wcatOneToAll` is, in `Map_{Cat_∞}(Δ¹, Δ¹)`, the identity vertex of `Δ¹`. -/
theorem forgetKanCore_homEquiv_wcatOneToAll :
    eHomEquiv SSet (C := WCat.KanCore.{u}) (X := wcatOne.{u}) (Y := wcatOneAll.{u})
        wcatOneToAll.{u} ≫ WCat.forgetKanCore.map _ _ =
      eId SSet (C := QCat.KanCore.{u}) stdSimplexOneQCat.{u} :=
  (forget_underlying_forgetKanCore.{u}.2 _ _ _).symm.trans
    (eHomEquiv_id SSet (C := QCat.KanCore.{u}) stdSimplexOneQCat.{u})

/-- The relation on the vertices `0 < 1 < 2` of `Δ[2]` that keeps the identities and the arrow
`0 → 1`: `a = b`, or `a = 0` and `b = 1`. -/
def zeroOneRel (a b : Fin 3) : Prop := a = b ∨ (a = 0 ∧ b = 1)

/-- The relation `zeroOneRel` is transitive: the only composable pairs are those in which one
of the two arrows is an identity. -/
theorem zeroOneRel_trans {a b c : Fin 3} (hab : zeroOneRel a b) (hbc : zeroOneRel b c) :
    zeroOneRel a c := by
  rcases hab with rfl | ⟨rfl, rfl⟩
  · exact hbc
  · rcases hbc with rfl | ⟨h, _⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd h (by decide)

/-- The source of an edge of `Δ[2]` is at most its target. -/
theorem stdSimplexTwo_src_le (s : (Δ[2] : SSet.{u}) _⦋1⦌) :
    stdSimplex.obj₀Equiv (Δ[2].δ 1 s) ≤ stdSimplex.obj₀Equiv (Δ[2].δ 0 s) :=
  (stdSimplex.objEquiv s).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)

/-- The system on `Δ[2] ≅ N(0 < 1 < 2)` of the degenerate edges together with the edge `0 → 1`:
the edges whose endpoints `a, b` satisfy `a = b`, or `a = 0` and `b = 1`. It omits `1 → 2` and
`0 → 2`. -/
def zeroOneSystem : System (Δ[2] : SSet.{u}) where
  W := {e | zeroOneRel (stdSimplex.obj₀Equiv (Δ[2].δ 1 e)) (stdSimplex.obj₀Equiv (Δ[2].δ 0 e))}
  homotopic_mem {x y e e'} _ he := by
    change zeroOneRel (stdSimplex.obj₀Equiv (Δ[2].δ 1 e'.edge))
      (stdSimplex.obj₀Equiv (Δ[2].δ 0 e'.edge))
    change zeroOneRel (stdSimplex.obj₀Equiv (Δ[2].δ 1 e.edge))
      (stdSimplex.obj₀Equiv (Δ[2].δ 0 e.edge)) at he
    rw [e'.src_eq, e'.tgt_eq]
    rwa [e.src_eq, e.tgt_eq] at he
  comp_mem {x y z e e' e''} _ he he' := by
    change zeroOneRel (stdSimplex.obj₀Equiv (Δ[2].δ 1 e''.edge))
      (stdSimplex.obj₀Equiv (Δ[2].δ 0 e''.edge))
    change zeroOneRel (stdSimplex.obj₀Equiv (Δ[2].δ 1 e.edge))
      (stdSimplex.obj₀Equiv (Δ[2].δ 0 e.edge)) at he
    change zeroOneRel (stdSimplex.obj₀Equiv (Δ[2].δ 1 e'.edge))
      (stdSimplex.obj₀Equiv (Δ[2].δ 0 e'.edge)) at he'
    rw [e''.src_eq, e''.tgt_eq]
    rw [e.src_eq, e.tgt_eq] at he
    rw [e'.src_eq, e'.tgt_eq] at he'
    exact zeroOneRel_trans he he'
  invertible_mem e := by
    rintro ⟨I⟩
    have h₁ := stdSimplexTwo_src_le I.inv.edge
    rw [I.inv.src_eq, I.inv.tgt_eq] at h₁
    exact Or.inl (le_antisymm (stdSimplexTwo_src_le e) h₁)

/-- The edge `a → b` of `Δ[2]` lies in `zeroOneSystem` exactly when `a = b` or `(a, b) = (0, 1)`. -/
theorem edge_mem_zeroOneSystem_iff (a b : Fin 3) (hab : a ≤ b) :
    stdSimplex.edge 2 a b hab ∈ zeroOneSystem.{u}.W ↔ zeroOneRel a b :=
  Iff.rfl

/-- The edge `0 → 1` of `Δ[2]` lies in `zeroOneSystem`. -/
theorem edge_zero_one_mem_zeroOneSystem :
    stdSimplex.edge 2 0 1 (by decide) ∈ zeroOneSystem.{u}.W :=
  Or.inr ⟨rfl, rfl⟩

/-- The edge `1 → 2` of `Δ[2]` does not lie in `zeroOneSystem`. -/
theorem edge_one_two_not_mem_zeroOneSystem :
    stdSimplex.edge 2 1 2 (by decide) ∉ zeroOneSystem.{u}.W := by
  rintro (h | ⟨h, _⟩) <;> exact absurd h (by decide)

/-- The edge `0 → 2` of `Δ[2]` does not lie in `zeroOneSystem`. -/
theorem edge_zero_two_not_mem_zeroOneSystem :
    stdSimplex.edge 2 0 2 (by decide) ∉ zeroOneSystem.{u}.W := by
  rintro (h | ⟨_, h⟩) <;> exact absurd h (by decide)

/-- The degenerate edge at every vertex of a simplicial set is invertible. -/
theorem isInvertibleEdge_σ_zero (X : SSet.{u}) (x : X _⦋0⦌) : X.IsInvertibleEdge (X.σ 0 x) :=
  ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩

/-- The `2`-simplex `0 → 1 → 2` of `Δ[2]` witnesses the composite of `0 → 1` and `1 → 2` as
`0 → 2`. -/
def compStructZeroOneTwo :
    Edge.CompStruct (Edge.mk' (stdSimplex.edge.{u} 2 0 1 (by decide)))
      (Edge.mk (stdSimplex.edge.{u} 2 1 2 (by decide)) (by decide) rfl)
      (Edge.mk (stdSimplex.edge.{u} 2 0 2 (by decide)) (by decide) (by decide)) :=
  Edge.CompStruct.mk (stdSimplex.triangle 0 1 2 (by decide) (by decide)) (by decide) (by decide)
    (by decide)

/-- The set `{0 → 1}` of edges of `Δ[2]`, without the identities, is not a system: the degenerate
edge at `0` is invertible but is not `0 → 1`. -/
theorem not_exists_system_zeroOne_only :
    ¬ ∃ S : System (Δ[2] : SSet.{u}), S.W =
      {e | stdSimplex.obj₀Equiv (Δ[2].δ 1 e) = 0 ∧ stdSimplex.obj₀Equiv (Δ[2].δ 0 e) = 1} := by
  rintro ⟨S, hS⟩
  have h := S.invertible_mem _ (isInvertibleEdge_σ_zero _ (stdSimplex.obj₀Equiv.symm 0))
  rw [hS] at h
  exact absurd h.2 (by decide)

/-- The relation on `0 < 1 < 2` keeping the identities, `0 → 1` and `1 → 2`, but not `0 → 2`. -/
def twoArrowRel (a b : Fin 3) : Prop := a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

/-- The degenerate edges of `Δ[2]` with `0 → 1` and `1 → 2`, but without `0 → 2`, do not form a
system: the composite `0 → 2` of `0 → 1` and `1 → 2` is missing. -/
theorem not_exists_system_twoArrow :
    ¬ ∃ S : System (Δ[2] : SSet.{u}), S.W =
      {e | twoArrowRel (stdSimplex.obj₀Equiv (Δ[2].δ 1 e))
        (stdSimplex.obj₀Equiv (Δ[2].δ 0 e))} := by
  rintro ⟨S, hS⟩
  have h01 : (stdSimplex.edge.{u} 2 0 1 (by decide)) ∈ S.W := by
    rw [hS]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : (stdSimplex.edge.{u} 2 1 2 (by decide)) ∈ S.W := by
    rw [hS]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have h := S.comp_mem ⟨compStructZeroOneTwo⟩ h01 h12
  rw [hS] at h
  rcases h with h | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- The system of edges of `Δ[2]` with equal endpoints (the equivalences of `Δ[2]`). -/
def equalEndsSystemTwo : System (Δ[2] : SSet.{u}) where
  W := {e | stdSimplex.obj₀Equiv (Δ[2].δ 1 e) = stdSimplex.obj₀Equiv (Δ[2].δ 0 e)}
  homotopic_mem {x y e e'} _ he := by
    change stdSimplex.obj₀Equiv (Δ[2].δ 1 e'.edge) = stdSimplex.obj₀Equiv (Δ[2].δ 0 e'.edge)
    change stdSimplex.obj₀Equiv (Δ[2].δ 1 e.edge) = stdSimplex.obj₀Equiv (Δ[2].δ 0 e.edge) at he
    rw [e'.src_eq, e'.tgt_eq]
    rwa [e.src_eq, e.tgt_eq] at he
  comp_mem {x y z e e' e''} _ he he' := by
    change stdSimplex.obj₀Equiv (Δ[2].δ 1 e''.edge) = stdSimplex.obj₀Equiv (Δ[2].δ 0 e''.edge)
    change stdSimplex.obj₀Equiv (Δ[2].δ 1 e.edge) = stdSimplex.obj₀Equiv (Δ[2].δ 0 e.edge) at he
    change stdSimplex.obj₀Equiv (Δ[2].δ 1 e'.edge) = stdSimplex.obj₀Equiv (Δ[2].δ 0 e'.edge) at he'
    rw [e''.src_eq, e''.tgt_eq]
    rw [e.src_eq, e.tgt_eq] at he
    rw [e'.src_eq, e'.tgt_eq] at he'
    exact he.trans he'
  invertible_mem e := by
    rintro ⟨I⟩
    have h₁ := stdSimplexTwo_src_le I.inv.edge
    rw [I.inv.src_eq, I.inv.tgt_eq] at h₁
    exact le_antisymm (stdSimplexTwo_src_le e) h₁

/-- The edge `0 → 1` of `Δ[2]` does not have equal endpoints. -/
theorem edge_zero_one_not_mem_equalEndsSystemTwo :
    stdSimplex.edge 2 0 1 (by decide) ∉ equalEndsSystemTwo.{u}.W := by
  intro h
  change (0 : Fin 3) = 1 at h
  exact absurd h (by decide)

/-- Separation from the least system `G(Δ[2])`: the edge `0 → 1` lies in `zeroOneSystem` and not
in the least system, which is contained in `zeroOneSystem`. -/
theorem zeroOneSystem_separation_least :
    (System.equivalences (Δ[2] : SSet.{u})).W ⊆ zeroOneSystem.{u}.W ∧
      stdSimplex.edge 2 0 1 (by decide) ∈ zeroOneSystem.{u}.W ∧
      stdSimplex.edge 2 0 1 (by decide) ∉ (System.equivalences (Δ[2] : SSet.{u})).W :=
  ⟨fun _ he => he zeroOneSystem, edge_zero_one_mem_zeroOneSystem.{u},
    fun h => edge_zero_one_not_mem_equalEndsSystemTwo.{u} (h equalEndsSystemTwo)⟩

/-- Separation from the greatest system: `zeroOneSystem` is not the system of all edges of
`Δ[2]`, since it omits `1 → 2` and `0 → 2`. -/
theorem zeroOneSystem_separation_greatest :
    zeroOneSystem.{u} ≠ allEdges (Δ[2] : SSet.{u}) ∧
      stdSimplex.edge 2 1 2 (by decide) ∉ zeroOneSystem.{u}.W ∧
      stdSimplex.edge 2 0 2 (by decide) ∉ zeroOneSystem.{u}.W :=
  ⟨fun h => edge_one_two_not_mem_zeroOneSystem.{u} (by rw [h]; trivial),
    edge_one_two_not_mem_zeroOneSystem.{u}, edge_zero_two_not_mem_zeroOneSystem.{u}⟩

/-- The source's first assertion at `zeroOneSystem`: it is a subcategory of `hΔ[2] = [2]` with
all objects, namely the identities of `0, 1, 2` and the arrow `0 → 1`. Every degenerate edge
lies in it, and an edge `a → b` lies in it exactly when `a = b` or `(a, b) = (0, 1)`.
See more: Lurie, Higher Algebra, Construction 4.1.7.1, page 485, where the source asserts that
the marked edges form a subcategory containing all objects. -/
theorem zeroOneSystem_subcategory :
    (∀ x : (Δ[2] : SSet.{u}) _⦋0⦌, Δ[2].σ 0 x ∈ zeroOneSystem.{u}.W) ∧
      ∀ (a b : Fin 3) (hab : a ≤ b),
        stdSimplex.edge 2 a b hab ∈ zeroOneSystem.{u}.W ↔ a = b ∨ (a = 0 ∧ b = 1) :=
  ⟨fun x => zeroOneSystem.invertible_mem _ (isInvertibleEdge_σ_zero _ x),
    fun a b hab => edge_mem_zeroOneSystem_iff.{u} a b hab⟩

/-- `Δ[2]` is a quasi-category: it is isomorphic to the nerve of `Fin 3`. -/
theorem stdSimplex_two_quasicategory : (Δ[2] : SSet.{u}).Quasicategory :=
  ⟨fun _ _ σ₀ h0 hn => by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (stdSimplex.isoNerve.{u} 2).hom) h0 hn
    exact ⟨σ ≫ (stdSimplex.isoNerve 2).inv, by
      rw [← Category.assoc, ← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩⟩

/-- `Δ[2]` as an object of `QCat`. -/
def stdSimplexTwoQCat : QCat.{u} := ⟨Δ[2], stdSimplex_two_quasicategory⟩

/-- `(Δ[2], zeroOneSystem)`: the quasi-category `Δ[2] ≅ N(0 < 1 < 2)` with the system of its
identities and the arrow `0 → 1`, an object of the underlying category of `WCat_∞`. -/
def wcatZeroOne : WCat.{u} := ⟨stdSimplexTwoQCat.{u}, zeroOneSystem.{u}⟩

/-- `(Δ[2], all edges)`: the same quasi-category with its greatest system. -/
def wcatTwoAll : WCat.{u} := ⟨stdSimplexTwoQCat.{u}, allEdges _⟩

/-- The identity of `Δ[2]` is a morphism `G(Δ[2]) → (Δ[2], zeroOneSystem)` of `WCat_∞`. -/
def wcatZeroOneOfEquivalences : WCat.ofEquivalences.obj stdSimplexTwoQCat.{u} ⟶ wcatZeroOne.{u} :=
  ⟨𝟙 _, fun _ he => he zeroOneSystem⟩

/-- The identity of `Δ[2]` is a morphism `(Δ[2], zeroOneSystem) → (Δ[2], all edges)`. -/
def wcatZeroOneToAll : wcatZeroOne.{u} ⟶ wcatTwoAll.{u} := ⟨𝟙 _, fun _ _ => trivial⟩

/-- The source's assertion on mapping spaces at `(Δ[2], zeroOneSystem)`: a morphism must carry
`W` into `W'`, so the identity of `Δ[2]` underlies no morphism `(Δ[2], zeroOneSystem) → G(Δ[2])`
(it would send `0 → 1` into `G(Δ[2])`) and no morphism `(Δ[2], all edges) → (Δ[2], zeroOneSystem)`
(it would send `1 → 2` into `zeroOneSystem`).
See more: Lurie, Higher Algebra, Construction 4.1.7.1, page 485, the description of the mapping
space, whose points are maps carrying marked edges to marked edges. -/
theorem wcatZeroOne_hom_separation :
    (¬ ∃ f : wcatZeroOne.{u} ⟶ WCat.ofEquivalences.obj stdSimplexTwoQCat.{u},
        WCat.forget.map f = 𝟙 stdSimplexTwoQCat) ∧
      ¬ ∃ f : wcatTwoAll.{u} ⟶ wcatZeroOne.{u}, WCat.forget.map f = 𝟙 stdSimplexTwoQCat := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h := f.2 _ edge_zero_one_mem_zeroOneSystem
    change (WCat.forget.map f).hom.app _ _ ∈ _ at h
    rw [hf] at h
    exact zeroOneSystem_separation_least.{u}.2.2 h
  · rintro ⟨f, hf⟩
    have h := f.2 (stdSimplex.edge 2 1 2 (by decide)) trivial
    change (WCat.forget.map f).hom.app _ _ ∈ _ at h
    rw [hf] at h
    exact edge_one_two_not_mem_zeroOneSystem.{u} h

/-- Separation of `(Δ[2], zeroOneSystem)` from the objects `G(Δ[2])` and `(Δ[2], all edges)` on
the same carrier: the three systems differ on `0 → 1` and on `1 → 2`. -/
theorem wcatZeroOne_separation :
    wcatZeroOne.{u} ≠ WCat.ofEquivalences.obj stdSimplexTwoQCat.{u} ∧
      wcatZeroOne.{u} ≠ wcatTwoAll.{u} := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · change WCat.mk stdSimplexTwoQCat.{u} zeroOneSystem.{u} =
      WCat.mk stdSimplexTwoQCat.{u} (System.equivalences _) at h
    have h' := eq_of_heq (WCat.mk.inj h).2
    exact zeroOneSystem_separation_least.{u}.2.2 (h' ▸ edge_zero_one_mem_zeroOneSystem.{u})
  · change WCat.mk stdSimplexTwoQCat.{u} zeroOneSystem.{u} =
      WCat.mk stdSimplexTwoQCat.{u} (allEdges _) at h
    exact zeroOneSystem_separation_greatest.{u}.1 (eq_of_heq (WCat.mk.inj h).2)

/-- An edge of `Δ[n]` with equal endpoints is the degenerate edge at its source. -/
theorem stdSimplex_edge_eq_σ_of_ends {n : ℕ} (e : (Δ[n] : SSet.{u}) _⦋1⦌)
    (h : stdSimplex.obj₀Equiv (Δ[n].δ 1 e) = stdSimplex.obj₀Equiv (Δ[n].δ 0 e)) :
    e = Δ[n].σ 0 (Δ[n].δ 1 e) := by
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  · rfl
  · exact h.symm

/-- Every system on `Δ[n]` contains the edges with equal endpoints: they are degenerate, hence
invertible. -/
theorem stdSimplex_mem_of_ends_eq {n : ℕ} (S : System (Δ[n] : SSet.{u})) (e : Δ[n] _⦋1⦌)
    (h : stdSimplex.obj₀Equiv (Δ[n].δ 1 e) = stdSimplex.obj₀Equiv (Δ[n].δ 0 e)) : e ∈ S.W := by
  rw [stdSimplex_edge_eq_σ_of_ends e h]
  exact S.invertible_mem _ (isInvertibleEdge_σ_zero _ _)

/-- `loopSystem` is the least system `G(Δ[1])`: its edges are those of every system on `Δ[1]`. -/
theorem loopSystem_W_eq_equivalences :
    loopSystem.{u}.W = (System.equivalences (Δ[1] : SSet.{u})).W :=
  Set.Subset.antisymm
    (fun e he S => stdSimplex_mem_of_ends_eq S e (congrArg stdSimplex.obj₀Equiv he))
    (fun _ he => he loopSystem)

/-- `equalEndsSystemTwo` is the least system `G(Δ[2])`. -/
theorem equalEndsSystemTwo_W_eq_equivalences :
    equalEndsSystemTwo.{u}.W = (System.equivalences (Δ[2] : SSet.{u})).W :=
  Set.Subset.antisymm (fun e he S => stdSimplex_mem_of_ends_eq S e he)
    (fun _ he => he equalEndsSystemTwo)

/-- The object `(⟨3⟩, 2)` of `Γ∗`: the pointed set `⟨3⟩ = {∗, 1, 2, 3}` with the middle element
`2 ∈ ⟨3⟩°` marked (the field `pt = 1` indexes from `0`). It is the source's generic object
`(⟨n⟩, i)` at `n = 3`, `i = 2`, the smallest one whose marked element is neither first nor last.
See more: Lurie, Higher Algebra, §2.4.3, Construction 2.4.3.1, page 297, which describes the
objects `(⟨n⟩, i)` of `Γ∗` and its morphisms `(⟨n⟩, i) → (⟨m⟩, j)`, maps `α` with `α(i) = j`. -/
def markedThree : FinPointed.Marked := ⟨3, 1⟩

/-- `(⟨3⟩, 2)` lies over `⟨3⟩`: it has three non-base points. -/
theorem markedThree_card : markedThree.card = 3 := rfl

/-- The marked element of `(⟨3⟩, 2)` is the middle one (index `1`), not the first. -/
theorem markedThree_pt_val : markedThree.pt.val = 1 := rfl

/-- The projection `Γ∗ → Fin∗` sends `(⟨3⟩, 2)` to `⟨3⟩`. -/
theorem markedProj_obj_markedThree : FinPointed.markedProj.obj markedThree = FinPointed.of 3 :=
  rfl

/-- The degenerate object `(⟨1⟩, 1)` of `Γ∗`: one non-base point, necessarily marked. -/
def markedOne : FinPointed.Marked := ⟨1, 0⟩

/-- The fibre of `Γ∗` over `⟨3⟩` is discrete: a morphism out of `(⟨3⟩, 2)` over the identity of
`⟨3⟩` ends at `(⟨3⟩, 2)` itself. This is the fact about `Γ∗` behind the source's first assertion
after Construction 2.4.3.1, Remark 2.4.3.2 (page 297), about the fibre of `C^⊔` over `⟨n⟩`. -/
theorem markedThree_fibre_discrete (j : Fin 3) (f : markedThree ⟶ (⟨3, j⟩ : FinPointed.Marked))
    (hf : f.1 = 𝟙 (FinPointed.of 3)) : j = 1 :=
  MarkedThreeSwap.id_apply_mid_eq f.1 hf f.2

/-- The map `ρ² : ⟨3⟩ → ⟨1⟩` lifts to a morphism `(⟨3⟩, 2) → (⟨1⟩, 1)` of `Γ∗`: it sends `2`
to `1`. This is the second coordinate of the identification of Remark 2.4.3.2. -/
def markedThreeRhoTwo : markedThree ⟶ markedOne :=
  ⟨FinPointed.proj 3 1, MarkedThreeSwap.proj_mid_apply_mid⟩

/-- The map `ρ¹ : ⟨3⟩ → ⟨1⟩` does not lift to a morphism `(⟨3⟩, 2) → (⟨1⟩, 1)`: it sends `2`
to `∗`. -/
theorem markedThree_not_over_rhoOne (f : markedThree ⟶ markedOne) :
    f.1 ≠ FinPointed.proj 3 0 := fun h => by
  have hf := f.2
  rw [h] at hf
  exact absurd (MarkedThreeSwap.proj_first_apply_mid.symm.trans hf) (Option.some_ne_none _).symm

/-- The automorphism of `(⟨3⟩, 2)` exchanging `1` and `3`, which fixes the marked `2`. -/
def markedThreeSwap : markedThree ⟶ markedThree :=
  ⟨MarkedThreeSwap.swap, MarkedThreeSwap.swap_apply_mid⟩

/-- The exchange of `1` and `3` is an involution of `(⟨3⟩, 2)`. -/
theorem markedThreeSwap_comp_self : markedThreeSwap ≫ markedThreeSwap = 𝟙 markedThree :=
  Subtype.ext MarkedThreeSwap.swap_comp_swap

/-- The exchange of `1` and `3` is not the identity of `(⟨3⟩, 2)`. -/
theorem markedThreeSwap_ne_id : markedThreeSwap ≠ 𝟙 markedThree := fun h =>
  MarkedThreeSwap.swap_ne_id (congrArg Subtype.val h)

/-- Every endomorphism of the degenerate object `(⟨1⟩, 1)` is the identity. -/
theorem markedOne_endo_eq_id (f : markedOne ⟶ markedOne) : f = 𝟙 markedOne :=
  Subtype.ext (MarkedThreeSwap.eq_id_of_fix_one f.1 f.2)

/-- Separation from the degenerate object: `(⟨3⟩, 2)` has an automorphism other than the
identity (an involution), while every endomorphism of `(⟨1⟩, 1)` is the identity. -/
theorem markedThree_separation :
    (∃ f : markedThree ⟶ markedThree, f ≫ f = 𝟙 markedThree ∧ f ≠ 𝟙 markedThree) ∧
      ∀ f : markedOne ⟶ markedOne, f = 𝟙 markedOne :=
  ⟨⟨markedThreeSwap, markedThreeSwap_comp_self, markedThreeSwap_ne_id⟩, markedOne_endo_eq_id⟩

end ApproximationSanity

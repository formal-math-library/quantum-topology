import Canon.InfinityCat.FilteredColimits
import Canon.InfinityCat.FilteredExtension.Sanity
import Canon.InfinityCat.IndCompletionPredicate
import Canon.InfinityFoundations.SmallColimits

/-!
# Tests for small filtered colimits in infinity-categories

In the nerve of a preorder a small filtered diagram has a colimit exactly when the set of its
values has a least upper bound.  So the two-element antichain has small filtered colimits but not
all small ones, the natural numbers have none for the identity diagram, and neither has
`ℕ ⊕ₗ ℤ` with a greatest element adjoined, although every diagram is bounded there.  The natural numbers
generate `ℕ ∪ {∞}` under filtered colimits; the greatest element of `{0, 1}` does not generate
it, although it does under all small colimits.
-/

namespace InfinityCat

namespace FilteredColimitsSanity

universe w u

open CategoryTheory Simplicial Cardinal SSet Opposite
open FilteredExtensionSanity

/-- Every simplicial set with all small colimits has the filtered ones. -/
theorem hasFilteredColimits_of_hasSmallColimits {C : SSet.{u}} (h : HasSmallColimits.{w} C) :
    HasFilteredColimits.{w} C :=
  fun K hK _ p => h K hK p

/-- The ends of a map out of `Δ[1]` into the nerve of a preorder are in order. -/
theorem app_zero_le_app_one {P : Type u} [Preorder P] (ψ : (Δ[1] : SSet.{u}) ⟶ nerve P) :
    nerveEquiv (ψ.app _ (stdSimplex.obj₀Equiv.symm 0)) ≤
      nerveEquiv (ψ.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
  let e : Edge (ψ.app _ (stdSimplex.obj₀Equiv.symm 0)) (ψ.app _ (stdSimplex.obj₀Equiv.symm 1)) :=
    (Edge.mk' (X := nerve P) (yonedaEquiv ψ)).ofEq (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]; rfl) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]; rfl)
  exact leOfHom (nerve.homEquiv e)

/-- The values of a filtered diagram in a preorder are directed. -/
theorem exists_common_upperBound {P : Type u} [Preorder P] {K : SSet.{u}} (p : K ⟶ nerve P)
    (hK : SSet.IsCardinalFiltered.{w} ℵ₀ K) (k : Bool → K _⦋0⦌) :
    ∃ l : K _⦋0⦌, ∀ b, nerveEquiv (p.app _ (k b)) ≤ nerveEquiv (p.app _ l) := by
  let S : Type u := ULift.{u} Bool
  obtain ⟨f, hf⟩ := DiscreteDiagram.exists_surjective_N S
  have hg : Function.Surjective fun t : (DiscreteDiagram.sset S).N =>
      (⟨t.dim, t.simplex, t.nonDegenerate⟩ : Σ n : ℕ, (DiscreteDiagram.sset S).nonDegenerate n) :=
    fun x => ⟨SSet.N.mk x.2.1 x.2.2, rfl⟩
  obtain ⟨c⟩ := hK.2 (DiscreteDiagram.sset S)
    (DiscreteDiagram.hom (C := K) fun s : S => k s.down)
    (((hasCardinalLT_aleph0_iff S).2 inferInstance).of_surjective _ (hg.comp hf))
  refine ⟨coconeApex c, fun b => ?_⟩
  obtain ⟨φ, h0, h1⟩ := SSet.IndCompletionSanity.exists_leg c (ULift.up b : S)
  have h := app_zero_le_app_one (φ ≫ p)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, h0, h1] at h
  exact (congrArg (fun z => nerveEquiv (p.app (op ⦋0⦌) z))
    (DiscreteDiagram.hom_app_zero (C := K) (fun s : S => k s.down) ⟨b⟩)).symm.trans_le h

/-- In the nerve of a preorder small filtered colimits exist as soon as every small directed
non-empty set of elements has a least upper bound. -/
theorem hasFilteredColimits_nerve {P : Type u} [Preorder P]
    (h : ∀ S : Set P, Small.{w} S → S.Nonempty → DirectedOn (· ≤ ·) S → ∃ b, IsLUB S b) :
    HasFilteredColimits.{w} (nerve P) := by
  intro K hK hf p
  refine (NerveColimit.exists_isColimitCocone_iff p).2 (h _ ?_ ?_ ?_)
  · have : Small.{w} (K _⦋0⦌) := hK _
    exact small_range _
  · obtain ⟨v⟩ := nonempty_vertex hf
    exact ⟨_, ⟨v, rfl⟩⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨l, hl⟩ := exists_common_upperBound p hf fun i => if i then a else b
    exact ⟨_, ⟨l, rfl⟩, by simpa using hl true, by simpa using hl false⟩

/-- The two-element antichain has small filtered colimits but not all small colimits. -/
theorem hasFilteredColimits_antichain :
    HasFilteredColimits.{0} (nerve (Unit ⊕ Unit)) ∧
      ¬ HasSmallColimits.{0} (nerve (Unit ⊕ Unit)) := by
  refine ⟨hasFilteredColimits_nerve fun S _ hne hd => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := hne
    refine ⟨a, fun x hx => ?_, fun b hb => hb ha⟩
    obtain ⟨c, -, hxc, hac⟩ := hd x hx a ha
    rcases x with x | x <;> rcases a with a | a <;> rcases c with c | c <;>
      simp_all
  · obtain ⟨b, hb⟩ := (SSet.FoundationsSanity.isCocomplete_nerve_iff (Unit ⊕ Unit)).1 h ∅
      inferInstance
    have hbot := isLUB_empty_iff.1 hb
    rcases b with b | b
    · exact Sum.not_inl_le_inr (hbot (Sum.inr ()))
    · exact Sum.not_inr_le_inl (hbot (Sum.inl ()))

/-- A chain without a least upper bound, as a filtered diagram without a colimit. -/
theorem not_hasFilteredColimits_of_chain {P : Type} [Preorder P] (f : ℕ →o P)
    (h : ∀ b, ¬ IsLUB (Set.range f) b) : ¬ HasFilteredColimits.{0} (nerve P) := by
  intro hP
  obtain ⟨b, hb⟩ := (NerveColimit.exists_isColimitCocone_iff (nerveMap f.monotone.functor)).1
    (hP (nerve ℕ) (fun _ => inferInstance)
      SSet.FoundationsSanity.isCardinalFiltered_aleph0_nerve_nat (nerveMap f.monotone.functor))
  refine h b ?_
  convert hb using 2
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨nerveEquiv.symm n, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨nerveEquiv k, rfl⟩

/-- The nerve of the natural numbers does not have small filtered colimits. -/
theorem not_hasFilteredColimits_nat : ¬ HasFilteredColimits.{0} (nerve ℕ) :=
  not_hasFilteredColimits_of_chain OrderHom.id fun b hb =>
    Nat.not_succ_le_self b (hb.1 ⟨b + 1, rfl⟩)

/-- Cocones are not enough: with a greatest element adjoined every diagram in `ℕ ⊕ₗ ℤ` has a
cocone, and the natural numbers have no least upper bound there. -/
theorem not_hasFilteredColimits_lexSum :
    ¬ HasFilteredColimits.{0} (nerve (WithTop (ℕ ⊕ₗ ℤ))) := by
  refine not_hasFilteredColimits_of_chain
    ⟨fun n => ((Sum.inlₗ n : ℕ ⊕ₗ ℤ) : WithTop (ℕ ⊕ₗ ℤ)),
      fun a b h => WithTop.coe_le_coe.2 (Sum.Lex.inl_le_inl_iff.2 h)⟩ fun b hb => ?_
  induction b with
  | top =>
    have h := hb.2 (show ((Sum.inrₗ 0 : ℕ ⊕ₗ ℤ) : WithTop (ℕ ⊕ₗ ℤ)) ∈ _ from by
      rintro _ ⟨n, rfl⟩
      exact WithTop.coe_le_coe.2 (Sum.Lex.inl_le_inr _ _))
    exact WithTop.coe_ne_top (top_le_iff.1 h)
  | coe b =>
    rcases b with n | z
    · exact Nat.not_succ_le_self n
        (Sum.Lex.inl_le_inl_iff.1 (WithTop.coe_le_coe.1 (hb.1 ⟨n + 1, rfl⟩)))
    · have := hb.2 (show ((Sum.inrₗ (z - 1) : ℕ ⊕ₗ ℤ) : WithTop (ℕ ⊕ₗ ℤ)) ∈ _ from by
        rintro _ ⟨n, rfl⟩
        exact WithTop.coe_le_coe.2 (Sum.Lex.inl_le_inr _ _))
      have := Sum.Lex.inr_le_inr_iff.1 (WithTop.coe_le_coe.1 this)
      omega

/-- The word small: the ordinals of the first universe have the suprema of their small sets, so
their nerve has small filtered colimits, large filtered diagrams without colimits notwithstanding. -/
theorem hasFilteredColimits_ordinal : HasFilteredColimits.{0} (nerve Ordinal.{0}) :=
  hasFilteredColimits_nerve fun S hS _ _ =>
    haveI := hS
    ⟨sSup S, isLUB_csSup' Ordinal.bddAbove_of_small⟩

/-- The vertices of the category of functors that preserve small filtered colimits. -/
theorem mem_filteredColimitFunctors_iff {A D : SSet.{u}} (F : A ⟶ D) :
    SSet.diagramVertex F ∈ (filteredColimitFunctors.{w} A D).obj (op ⦋0⦌) ↔
      PreservesFilteredColimits.{w} F := by
  refine ⟨fun h => ?_, fun h f => ?_⟩
  · simpa [SSet.homOfVertex_diagramVertex_eq] using h (𝟙 _)
  · rw [Subsingleton.elim f (𝟙 _)]
    simpa [SSet.homOfVertex_diagramVertex_eq] using h

/-- A natural transformation between functors that preserve filtered colimits is an edge of
that category: it is full. -/
theorem mem_of_vertices {A D : SSet.{u}} {n : SimplexCategoryᵒᵖ} (σ : ((ihom A).obj D).obj n)
    (h : ∀ f : ⦋0⦌ ⟶ n.unop,
      PreservesFilteredColimits.{w} (SSet.homOfVertex (((ihom A).obj D).map f.op σ))) :
    σ ∈ (filteredColimitFunctors.{w} A D).obj n :=
  h

/-- The category of functors that preserve filtered colimits contains the inclusion of the
greatest vertex of `Δ[1]`, which loses an empty colimit. -/
theorem vertex_one_mem_filteredColimitFunctors :
    SSet.diagramVertex (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ∈
      (filteredColimitFunctors.{0} Δ[0] Δ[1]).obj (op ⦋0⦌) :=
  (mem_filteredColimitFunctors_iff _).2 (preservesFilteredColimits_stdSimplex _)

/-- The category of functors from `ℕ ∪ {∞}` to itself that preserve filtered colimits contains
the identity, a non-constant map that keeps the supremum of the natural numbers. -/
theorem id_mem_filteredColimitFunctors :
    SSet.diagramVertex (𝟙 (nerve (WithTop ℕ))) ∈
      (filteredColimitFunctors.{0} (nerve (WithTop ℕ)) (nerve (WithTop ℕ))).obj (op ⦋0⦌) :=
  (mem_filteredColimitFunctors_iff _).2 (preservesFilteredColimits_id _)

/-- The category of functors that preserve filtered colimits omits the map `ℕ ∪ {∞} → {0, 1}`
that is `1` only at `∞`. -/
theorem atInfinity_not_mem_filteredColimitFunctors :
    SSet.diagramVertex (nerveMap atInfinity.monotone.functor) ∉
      (filteredColimitFunctors.{0} (nerve (WithTop ℕ)) (nerve (Fin 2))).obj (op ⦋0⦌) :=
  fun h => not_preservesFilteredColimits_atInfinity ((mem_filteredColimitFunctors_iff _).1 h)

/-- All objects generate, and a larger set generates when a smaller one does. -/
theorem generates_univ_and_mono {D : SSet.{u}} :
    GeneratesUnderFilteredColimits.{w} (Set.univ : Set (D _⦋0⦌)) ∧
      ∀ S T : Set (D _⦋0⦌), S ⊆ T → GeneratesUnderFilteredColimits.{w} S →
        GeneratesUnderFilteredColimits.{w} T :=
  ⟨fun _ hP _ x => hP x trivial, fun _ _ hST hS P hP hcl => hS P (fun x hx => hP x (hST hx)) hcl⟩

/-- The natural numbers generate `ℕ ∪ {∞}` under small filtered colimits. -/
theorem generates_nat_withTop :
    GeneratesUnderFilteredColimits.{0} (D := nerve (WithTop ℕ))
      (Set.range fun n : ℕ => nerveEquiv.symm (n : WithTop ℕ)) := by
  intro P hS hcl x
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  induction x with
  | coe n => exact hS _ ⟨n, rfl⟩
  | top =>
    obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound chain (⊤ : WithTop ℕ) fun _ => le_top
    have := hcl (nerve ℕ) (fun _ => inferInstance) chain c
      SSet.FoundationsSanity.isCardinalFiltered_aleph0_nerve_nat
      ((isColimitCocone_nerve_iff_isLUB chain c).2 (by rw [hc]; exact isLUB_top))
      fun k => by
        obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective k
        exact hS _ ⟨n, rfl⟩
    rwa [show coconeApex c = nerveEquiv.symm (⊤ : WithTop ℕ) from
      nerveEquiv.eq_symm_apply.2 hc] at this

/-- The greatest element alone does not generate `{0, 1}` under filtered colimits, although the
least one is the colimit of the empty diagram. -/
theorem not_generates_one :
    ¬ GeneratesUnderFilteredColimits.{0}
      ({nerveEquiv.symm (1 : Fin 2)} : Set ((nerve (Fin 2)) _⦋0⦌)) := by
  intro h
  have key := h (fun x => nerveEquiv x = (1 : Fin 2))
    (fun x hx => by rw [Set.mem_singleton_iff.1 hx, Equiv.apply_symm_apply]) (fun K _ p c hK hc hp => by
      obtain ⟨k⟩ := nonempty_vertex hK
      refine le_antisymm (Fin.le_last _) ?_
      have := nerve_app_le_coconeApex p c k
      rwa [hp k] at this)
    (nerveEquiv.symm 0)
  simp at key

/-- The empty set generates only the empty infinity-category. -/
theorem not_generates_empty {D : SSet.{u}} (x : D _⦋0⦌) :
    ¬ GeneratesUnderFilteredColimits.{w} (∅ : Set (D _⦋0⦌)) := fun h =>
  h (fun _ => False) (fun _ hy => hy) (fun K _ p c hK _ hp => by
    obtain ⟨k⟩ := nonempty_vertex hK
    exact hp k) x

/-- The objects need not be closed under equivalence: of two objects comparable both ways one
generates, the other being a colimit of the diagram on a point at the first. -/
theorem generates_of_le_le {P : Type u} [Preorder P] (a : P) (h : ∀ x : P, x ≤ a ∧ a ≤ x) :
    GeneratesUnderFilteredColimits.{w} (D := nerve P) {nerveEquiv.symm a} := by
  intro Q ha hcl x
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  let p : (Δ[0] : SSet.{u}) ⟶ nerve P := SSet.const (nerveEquiv.symm a)
  have hp : ∀ k, p.app (op ⦋0⦌) k = nerveEquiv.symm a := fun k => SSet.const_app_vertex _ _
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p x fun k => by
    rw [hp k, Equiv.apply_symm_apply]; exact (h x).2
  have hlub : IsLUB (Set.range fun k => nerveEquiv (p.app (op ⦋0⦌) k)) x := by
    refine ⟨?_, fun b hb => ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact ((congrArg nerveEquiv (hp k)).trans (Equiv.apply_symm_apply _ _)).trans_le (h x).2
    · have := hb ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩
      simp only [hp, Equiv.apply_symm_apply] at this
      exact (h x).1.trans this
  have hK : SSet.IsCardinalFiltered.{w} ℵ₀ (Δ[0] : SSet.{u}) :=
    SSet.FoundationsSanity.isCardinalFiltered_stdSimplex_zero ℵ₀
  have key := hcl _ (fun _ => inferInstance) p c hK
    ((isColimitCocone_nerve_iff_isLUB p c).2 (by rw [hc]; exact hlub))
    fun k => by rw [hp k]; exact ha _ rfl
  rwa [show coconeApex c = nerveEquiv.symm x from nerveEquiv.eq_symm_apply.2 hc] at key

/-- The predicate `IsIndCompletion` in the words of this file: filtered colimits in the target,
full faithfulness, compact values, and generation by the values. -/
theorem isIndCompletion_iff {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (f : C ⟶ D) :
    IsIndCompletion.{w} f ↔ HasFilteredColimits.{w} D ∧ SSet.Quasicategory.IsFullyFaithful f ∧
      (∀ a : C _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀ (f.app _ a)) ∧
      GeneratesUnderFilteredColimits.{w} (Set.range fun a => f.app (op ⦋0⦌) a) := by
  constructor
  · rintro ⟨_, _, h₁, h₂, h₃, h₄⟩
    exact ⟨fun K hK hf p => h₁ K hK p hf, h₂, h₃,
      fun P hP hcl => h₄ P (fun a => hP _ ⟨a, rfl⟩) hcl⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨inferInstance, inferInstance, fun K hK p hf => h₁ K hK hf p, h₂, h₃,
      fun P hP hcl => h₄ P ?_ hcl⟩
    rintro _ ⟨a, rfl⟩
    exact hP a

end FilteredColimitsSanity

end InfinityCat

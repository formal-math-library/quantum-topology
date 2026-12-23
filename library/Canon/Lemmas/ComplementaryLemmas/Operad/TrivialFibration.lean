/-
Trivial fibrations over an infinity-operad.
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Faces

/-!
# Trivial fibrations over an infinity-operad

A trivial fibration `C ⟶ O` of simplicial sets has the right lifting property for all
monomorphisms. If `O` is an infinity-operad, then `C` is an infinity-operad too, and `C ⟶ O`
exhibits it as an `O`-monoidal infinity-category.

## Main results

* `ComplementaryLemmas.isCocartesianEdge_of_trivialFibrations`: every edge of `C` is coCartesian.
* `ComplementaryLemmas.isCocartesianEdge_comp_iff`: an edge of `C` is coCartesian over a base of `O`
  exactly when its image in `O` is.
* `ComplementaryLemmas.isInfinityOperad_of_trivialFibrations`: `C` is an infinity-operad.
* `ComplementaryLemmas.isOMonoidal_of_trivialFibrations`: the `O`-monoidal structure.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace ComplementaryLemmas

variable {C O S : SSet.{u}} {p : C ⟶ O}

/-- A map to the base of a trivial fibration lifts, with a given lift on a simplicial subset. -/
theorem exists_lift_of_trivialFibrations (hp : trivialFibrations p) {A B : SSet.{u}} (i : A ⟶ B)
    [Mono i] (f : A ⟶ C) (g : B ⟶ O) (h : f ≫ p = i ≫ g) : ∃ l : B ⟶ C, i ≫ l = f ∧ l ≫ p = g := by
  have := hp i ‹Mono i›
  have sq : CommSq f i p g := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- A trivial fibration is surjective on vertices. -/
theorem exists_vertex_of_trivialFibrations (hp : trivialFibrations p) (y : O _⦋0⦌) :
    ∃ x : C _⦋0⦌, p.app _ x = y := by
  obtain ⟨l, -, hl⟩ := exists_lift_of_trivialFibrations hp (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (Subcomplex.isInitialBot.to C) (SSet.yonedaEquiv.symm y) (Subcomplex.isInitialBot.hom_ext _ _)
  exact ⟨SSet.yonedaEquiv l, by rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]⟩

/-- An edge of the base of a trivial fibration lifts, with given lifts of its two ends. -/
theorem exists_edge_of_trivialFibrations (hp : trivialFibrations p) {g : O _⦋1⦌} {x y : C _⦋0⦌}
    (hx : O.δ 1 g = p.app _ x) (hy : O.δ 0 g = p.app _ y) :
    ∃ e : C _⦋1⦌, C.δ 1 e = x ∧ C.δ 0 e = y ∧ p.app _ e = g := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc₁ ![SSet.yonedaEquiv.symm y, SSet.yonedaEquiv.symm x]
  obtain ⟨l, h₁, h₂⟩ := exists_lift_of_trivialFibrations hp ∂Δ[1].ι σ (SSet.yonedaEquiv.symm g) <|
    ((InfinityCat.boundary_ι_comp_eq_iff _ _).2 fun i => by
      rw [Equiv.apply_symm_apply, ← Category.assoc, hσ, SSet.yonedaEquiv_comp]
      fin_cases i
      exacts [hy.trans (congrArg _ (Equiv.apply_symm_apply _ _).symm),
        hx.trans (congrArg _ (Equiv.apply_symm_apply _ _).symm)]).symm
  have h₃ := (InfinityCat.boundary_ι_comp_eq_iff _ _).1 h₁
  simp only [hσ] at h₃
  exact ⟨SSet.yonedaEquiv l, (h₃ 1).trans (Equiv.apply_symm_apply _ _),
    (h₃ 0).trans (Equiv.apply_symm_apply _ _), by
      rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]⟩

/-- Every edge is coCartesian for a trivial fibration. -/
theorem isCocartesianEdge_of_trivialFibrations (hp : trivialFibrations p) (e : C _⦋1⦌) :
    IsCocartesianEdge p e := fun n σ τ _ sq => by
  obtain ⟨l, h₁, h₂⟩ := exists_lift_of_trivialFibrations hp _ σ τ sq.w
  exact ⟨⟨l, h₁, h₂⟩⟩

/-- The map out of `Δ[1]` given by an edge with two different ends is a monomorphism. -/
theorem mono_of_ends_ne {X : SSet.{u}} (e : X _⦋1⦌) (h : X.δ 1 e ≠ X.δ 0 e) :
    Mono (SSet.yonedaEquiv.symm e) := by
  suffices hinj : ∀ m, Function.Injective ((SSet.yonedaEquiv.symm e).app m) by
    have : ∀ m, Mono ((SSet.yonedaEquiv.symm e).app m) := fun m => (mono_iff_injective _).2 (hinj m)
    exact NatTrans.mono_of_mono_app _
  rintro ⟨m⟩ x y hxy
  induction m using SimplexCategory.rec with | _ d
  have key : ∀ (z : (Δ[1] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)),
      X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op ((SSet.yonedaEquiv.symm e).app _ z) =
        X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (z i)).op e := fun z i =>
    (Functor.map_comp_apply X (stdSimplex.objEquiv z).op
      (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op e).symm
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have h1 := (key x i).symm.trans ((congrArg _ hxy).trans (key y i))
  have h0 : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = X.δ 1 e := by
    rw [← SimplexCategory.δ_one_eq_const]
    rfl
  have h0' : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = X.δ 0 e := by
    rw [← SimplexCategory.δ_zero_eq_const]
    rfl
  generalize x i = a at h1 ⊢
  generalize y i = b at h1 ⊢
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd (h0.symm.trans (h1.trans h0')) h
  · exact absurd (h0.symm.trans (h1.symm.trans h0')) h
  · rfl

/-- An edge of a trivial fibration over `O` is coCartesian over a base of `O` exactly when its image
in `O` is. -/
theorem isCocartesianEdge_comp_iff (hp : trivialFibrations p) (q : O ⟶ S) (e : C _⦋1⦌) :
    IsCocartesianEdge (p ≫ q) e ↔ IsCocartesianEdge q (p.app _ e) := by
  constructor
  · intro he n σ τ hσ sq
    set ε := horn.edge.{u} (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega)) with hε
    have := mono_of_ends_ne ε fun h => by
      have h1 := congrArg (fun z : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ => stdSimplex.obj₀Equiv z.1) h
      exact Fin.zero_ne_one h1
    obtain ⟨σ', h₁, h₂⟩ := exists_lift_of_trivialFibrations hp (SSet.yonedaEquiv.symm ε)
      (SSet.yonedaEquiv.symm e) σ (by
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
        exact congrArg _ hσ.symm)
    have sq' : CommSq σ' Λ[n + 2, 0].ι (p ≫ q) τ := ⟨by rw [← Category.assoc, h₂, sq.w]⟩
    obtain ⟨⟨l, h₃, h₄⟩⟩ := he n σ' τ (by
      rw [SSet.yonedaEquiv_symm_comp] at h₁
      exact SSet.yonedaEquiv.symm.injective h₁) sq'
    exact ⟨⟨l ≫ p, by rw [← Category.assoc, h₃, h₂], by rw [Category.assoc, h₄]⟩⟩
  · intro he n σ τ hσ sq
    have sq' : CommSq (σ ≫ p) Λ[n + 2, 0].ι q τ := ⟨by rw [Category.assoc, sq.w]⟩
    obtain ⟨⟨l, h₁, h₂⟩⟩ := he n (σ ≫ p) τ (congrArg (p.app _) hσ) sq'
    obtain ⟨l', h₃, h₄⟩ := exists_lift_of_trivialFibrations hp Λ[n + 2, 0].ι σ l h₁.symm
    exact ⟨⟨l', h₃, by rw [← Category.assoc, h₄, h₂]⟩⟩

/-- A trivial fibration is an inner fibration. -/
theorem innerFibrations_of_trivialFibrations (hp : trivialFibrations p) : innerFibrations p :=
  fun _ _ i hi => hp i (innerHornInclusions_le_monomorphisms _ hi)

/-- An edge of the base of a trivial fibration lifts, with a given lift of its source. -/
theorem exists_edge_source_of_trivialFibrations (hp : trivialFibrations p) {g : O _⦋1⦌}
    {x : C _⦋0⦌} (hx : O.δ 1 g = p.app _ x) : ∃ e : C _⦋1⦌, C.δ 1 e = x ∧ p.app _ e = g := by
  obtain ⟨y, hy⟩ := exists_vertex_of_trivialFibrations hp (O.δ 0 g)
  obtain ⟨e, h₁, -, h₂⟩ := exists_edge_of_trivialFibrations hp hx hy.symm
  exact ⟨e, h₁, h₂⟩

open ComparisonTheorems.TCPresentation in
/-- The total space of a trivial fibration over an infinity-operad is an infinity-operad. -/
theorem isInfinityOperad_of_trivialFibrations {pO : O ⟶ finPointedNerve.{u}}
    (hO : IsInfinityOperad pO) (hp : trivialFibrations p) : IsInfinityOperad (p ≫ pO) := by
  obtain ⟨hin, hlift, hlim, hobj⟩ := hO
  refine ⟨innerFibrations.comp_mem p pO (innerFibrations_of_trivialFibrations hp) hin,
    fun x g hg hx => ?_, fun n x e hx he => ?_, fun n c hc => ?_⟩
  · obtain ⟨e', h₁, h₂, h₃⟩ := hlift (p.app _ x) g hg hx
    obtain ⟨e, h₄, rfl⟩ := exists_edge_source_of_trivialFibrations hp h₁
    exact ⟨e, h₄, h₂, (isCocartesianEdge_comp_iff hp pO e).2 h₃⟩
  · intro k ω₀ σ τ₀ τ hω hσ hglue hω₀ hτ hδ
    obtain ⟨ω', h₁, h₂, h₃⟩ := hlim n (p.app _ x) (fun i => p.app _ (e i)) hx
      (fun i => ⟨(δ_naturality_apply p 1 (e i)).symm.trans (congrArg _ (he i).1), (he i).2.1,
        (isCocartesianEdge_comp_iff hp pO (e i)).1 (he i).2.2⟩) k (ω₀ ≫ p) (fun i => σ i ≫ p) τ₀ τ
      (fun v hv => congrArg _ (hω v hv)) (fun i => congrArg _ (hσ i))
      (fun i m s t hst => congrArg _ (hglue i m s t hst)) (by rw [Category.assoc, hω₀])
      (fun i => by rw [Category.assoc, hτ i]) hδ
    obtain ⟨ω, h₄, h₅⟩ := exists_lift_of_trivialFibrations hp ∂Δ[k + 1].ι ω₀ ω' h₁.symm
    refine ⟨ω, h₄, by rw [← Category.assoc, h₅, h₂], fun i => ?_⟩
    obtain ⟨σ', h₆, h₇, h₈⟩ := h₃ i
    obtain ⟨φ, hφ, hφ'⟩ := exists_boundary_of_horn (ω := ω₀) (σ := σ i) (hglue i)
      (SSet.yonedaEquiv ω) ((InfinityCat.boundary_ι_comp_eq_iff _ _).1 h₄)
    obtain ⟨l, h₉, h₁₀⟩ := exists_lift_of_trivialFibrations hp ∂Δ[k + 2].ι φ σ' <|
      ((InfinityCat.boundary_ι_comp_eq_iff _ _).2 fun j => by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        by_cases hj : j = Fin.last (k + 2)
        · subst hj
          rw [← InfinityCat.yonedaEquiv_δ_comp, h₈, ← h₅, SSet.yonedaEquiv_comp]
          exact congrArg _ hφ'.symm
        · rw [δ_eq_hornFace h₆ j hj, hornFace, ← Category.assoc, SSet.yonedaEquiv_comp]
          exact congrArg _ (hφ j hj).symm).symm
    have h₁₁ := (InfinityCat.boundary_ι_comp_eq_iff _ _).1 h₉
    refine ⟨l, ?_, by rw [← Category.assoc, h₁₀, h₇], SSet.yonedaEquiv.injective ?_⟩
    · rw [← SSet.yonedaEquiv.symm_apply_apply l]
      exact horn_ι_comp_eq fun j hj => (h₁₁ j).trans (hφ j hj)
    · rw [InfinityCat.yonedaEquiv_δ_comp]
      exact (h₁₁ _).trans hφ'
  · obtain ⟨x', e', hx', he'⟩ := hobj n (fun i => p.app _ (c i)) hc
    obtain ⟨x, rfl⟩ := exists_vertex_of_trivialFibrations hp x'
    choose e h₁ h₂ h₃ using fun i =>
      exists_edge_of_trivialFibrations hp (x := x) (y := c i) (he' i).1 (he' i).2.1
    refine ⟨x, e, hx', fun i => ⟨h₁ i, h₂ i, ?_, ?_⟩⟩
    · exact (congrArg _ (h₃ i)).trans (he' i).2.2.1
    · exact (isCocartesianEdge_comp_iff hp pO (e i)).2 ((h₃ i).symm ▸ (he' i).2.2.2)

/-- **A trivial fibration over an infinity-operad is monoidal.** -/
theorem isOMonoidal_of_trivialFibrations {pO : O ⟶ finPointedNerve.{u}} (hO : IsInfinityOperad pO)
    (hp : trivialFibrations p) : IsOMonoidal pO p where
  operad := hO
  cocartesian := ⟨innerFibrations_of_trivialFibrations hp, fun x g hg => by
    obtain ⟨e, h₁, h₂⟩ := exists_edge_source_of_trivialFibrations hp hg
    exact ⟨e, h₁, h₂, isCocartesianEdge_of_trivialFibrations hp e⟩⟩
  totalOperad := isInfinityOperad_of_trivialFibrations hO hp
  inert e he := ⟨he.1, (isCocartesianEdge_comp_iff hp pO e).1 he.2⟩

end ComplementaryLemmas

import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.GridFamily

/-!
# Rules for little discs over a category

A rule over a category `J` with a functor `G` to finite pointed sets says, for every map `f` of
`J`, which configurations of discs over `G.map f` are allowed. The allowed configurations hold
the identities, are closed under composition and convex, and there is one over every map. So
over one map they form a contractible Kan complex; products of configurations of intervals over
maps of multi-simplices are the basic example.

## Main definitions

* `Canon.LittleDiscs.DiscRule`
* `Canon.LittleDiscs.DiscRule.maps`
* `Canon.LittleDiscs.DiscRule.grid`

## Main results

* `Canon.LittleDiscs.DiscRule.rlp_maps`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open scoped unitInterval
open SSet.modelCategoryQuillen

namespace Canon.LittleDiscs

/-- A rule for configurations of discs over the maps of a category over finite pointed sets:
it allows identities and composites, is convex and allows some configuration over every map. -/
structure DiscRule (n : ℕ) {J : Type} [SmallCategory J] (G : J ⥤ SegalGamma) where
  /-- The configurations allowed over a map. -/
  Allowed : ∀ {A B : J}, (A ⟶ B) → RectilinearFamily n (G.obj A) (G.obj B) 0 → Prop
  map_eq : ∀ {A B : J} {f : A ⟶ B} {φ : RectilinearFamily n (G.obj A) (G.obj B) 0},
    Allowed f φ → φ.map = G.map f
  id_mem : ∀ A : J, Allowed (𝟙 A) (RectilinearFamily.id n (G.obj A) 0)
  comp_mem : ∀ {A B C : J} {f : A ⟶ B} {g : B ⟶ C}
    {φ : RectilinearFamily n (G.obj A) (G.obj B) 0} {ψ : RectilinearFamily n (G.obj B) (G.obj C) 0},
    Allowed f φ → Allowed g ψ → Allowed (f ≫ g) (φ.comp ψ)
  mix_mem : ∀ {A B : J} {f : A ⟶ B} {φ φ' : RectilinearFamily n (G.obj A) (G.obj B) 0},
    Allowed f φ → Allowed f φ' → ∀ t : I, ∃ χ, Allowed f χ ∧ ∀ i s,
      χ.centre i s = (1 - (t : ℝ)) • φ.centre i s + (t : ℝ) • φ'.centre i s ∧
        χ.radius i s = (1 - (t : ℝ)) * φ.radius i s + (t : ℝ) * φ'.radius i s
  exists_mem : ∀ {A B : J} (f : A ⟶ B), ∃ φ, Allowed f φ

namespace DiscRule

variable {n l l' : ℕ} {J : Type} [SmallCategory J] {G : J ⥤ SegalGamma} (R : DiscRule n G)
  {A B C : J} {f : A ⟶ B} {g : B ⟶ C}

/-- A family is allowed when all its members are. -/
def IsFamily (f : A ⟶ B) (φ : RectilinearFamily n (G.obj A) (G.obj B) l) : Prop :=
  ∀ s, R.Allowed f (φ.member s)

variable {R} {φ : RectilinearFamily n (G.obj A) (G.obj B) l}

theorem IsFamily.map_eq (h : R.IsFamily f φ) : φ.map = G.map f :=
  R.map_eq (h (stdSimplex.vertex 0))

theorem IsFamily.comap (h : R.IsFamily f φ)
    (u : C(TopologicalSimplex l', TopologicalSimplex l)) : R.IsFamily f (φ.comap u) :=
  fun s ↦ h (u s)

theorem isFamily_id (A : J) (l : ℕ) :
    R.IsFamily (𝟙 A) (RectilinearFamily.id n (G.obj A) l) :=
  fun _ ↦ R.id_mem A

theorem IsFamily.comp (h : R.IsFamily f φ) {ψ : RectilinearFamily n (G.obj B) (G.obj C) l}
    (h' : R.IsFamily g ψ) : R.IsFamily (f ≫ g) (φ.comp ψ) := fun s ↦ by
  have e : (φ.comp ψ).member s = (φ.member s).comp (ψ.member s) :=
    RectilinearFamily.comap_comp φ ψ _
  rw [e]
  exact R.comp_mem (h s) (h' s)

/-- A configuration allowed over a map gives a constant allowed family. -/
theorem exists_isFamily (R : DiscRule n G) (f : A ⟶ B) (l : ℕ) :
    ∃ φ : RectilinearFamily n (G.obj A) (G.obj B) l, R.IsFamily f φ := by
  obtain ⟨φ, hφ⟩ := R.exists_mem f
  have : Subsingleton (TopologicalSimplex 0) := ⟨fun a b ↦ Subtype.ext (funext fun k ↦ by
    obtain rfl := Subsingleton.elim (α := Fin 1) k 0
    exact (Fin.sum_univ_one a.1).symm.trans (a.2.2.trans (b.2.2.symm.trans (Fin.sum_univ_one b.1))))⟩
  refine ⟨φ.comap (ContinuousMap.const _ (stdSimplex.vertex 0)), fun s ↦ ?_⟩
  have e : (φ.comap (ContinuousMap.const _ (stdSimplex.vertex 0))).member s = φ :=
    RectilinearFamily.ext rfl
      (funext fun i ↦ ContinuousMap.ext fun u ↦
        congrArg (φ.centre i) (Subsingleton.elim (stdSimplex.vertex 0) u))
      (funext fun i ↦ ContinuousMap.ext fun u ↦
        congrArg (φ.radius i) (Subsingleton.elim (stdSimplex.vertex 0) u))
  rwa [e]

variable {φ' : RectilinearFamily n (G.obj A) (G.obj B) l}

theorem exists_mix_member (h : R.IsFamily f φ) (h' : R.IsFamily f φ')
    (t : C(TopologicalSimplex l, I)) (s : TopologicalSimplex l) :
    ∃ χ : RectilinearFamily n (G.obj A) (G.obj B) 0, R.Allowed f χ ∧ ∀ i u,
      χ.centre i u = (1 - (t s : ℝ)) • φ.centre i s + (t s : ℝ) • φ'.centre i s ∧
        χ.radius i u = (1 - (t s : ℝ)) * φ.radius i s + (t s : ℝ) * φ'.radius i s :=
  R.mix_mem (h s) (h' s) (t s)

/-- Allowed families over one map, mixed linearly at the given times. -/
noncomputable def mix (h : R.IsFamily f φ) (h' : R.IsFamily f φ')
    (t : C(TopologicalSimplex l, I)) : RectilinearFamily n (G.obj A) (G.obj B) l where
  map := φ.map
  centre i := ⟨fun s ↦ (1 - (t s : ℝ)) • φ.centre i s + (t s : ℝ) • φ'.centre i s, by fun_prop⟩
  radius i := ⟨fun s ↦ (1 - (t s : ℝ)) * φ.radius i s + (t s : ℝ) * φ'.radius i s, by fun_prop⟩
  radius_pos i s := by
    obtain ⟨χ, -, hχ⟩ := exists_mix_member h h' t s
    exact lt_of_lt_of_eq (χ.radius_pos i (stdSimplex.vertex 0)) (hχ i _).2
  inside i s hi := by
    obtain ⟨χ, hmem, hχ⟩ := exists_mix_member h h' t s
    have := χ.inside i (stdSimplex.vertex 0) (by rw [R.map_eq hmem, ← h.map_eq]; exact hi)
    rwa [(hχ i _).1, (hχ i _).2] at this
  separated i j s hne hi e := by
    obtain ⟨χ, hmem, hχ⟩ := exists_mix_member h h' t s
    have := χ.separated i j (stdSimplex.vertex 0) hne
      (by rw [R.map_eq hmem, ← h.map_eq]; exact hi) (by rw [R.map_eq hmem, ← h.map_eq]; exact e)
    rwa [(hχ i _).1, (hχ i _).2, (hχ j _).1, (hχ j _).2] at this
  centre_of_none i hi := ContinuousMap.ext fun s ↦ by
    simp [φ.centre_of_none i hi, φ'.centre_of_none i (by rw [h'.map_eq, ← h.map_eq]; exact hi)]
  radius_of_none i hi := ContinuousMap.ext fun s ↦ by
    simp [φ.radius_of_none i hi, φ'.radius_of_none i (by rw [h'.map_eq, ← h.map_eq]; exact hi)]
  radius_of_dim_zero hn i := ContinuousMap.ext fun s ↦ by
    simp [φ.radius_of_dim_zero hn i, φ'.radius_of_dim_zero hn i]

variable (h : R.IsFamily f φ) (h' : R.IsFamily f φ')

theorem isFamily_mix (t : C(TopologicalSimplex l, I)) : R.IsFamily f (mix h h' t) := fun s ↦ by
  obtain ⟨χ, hmem, hχ⟩ := exists_mix_member h h' t s
  have e : (mix h h' t).member s = χ :=
    RectilinearFamily.ext (h.map_eq.trans (R.map_eq hmem).symm)
      (funext fun i ↦ ContinuousMap.ext fun u ↦ (hχ i u).1.symm)
      (funext fun i ↦ ContinuousMap.ext fun u ↦ (hχ i u).2.symm)
  rwa [e]

theorem mix_zero : mix h h' (ContinuousMap.const _ 0) = φ :=
  RectilinearFamily.ext rfl (funext fun i ↦ ContinuousMap.ext fun s ↦ by simp [mix])
    (funext fun i ↦ ContinuousMap.ext fun s ↦ by simp [mix])

theorem mix_one : mix h h' (ContinuousMap.const _ 1) = φ' :=
  RectilinearFamily.ext (h.map_eq.trans h'.map_eq.symm)
    (funext fun i ↦ ContinuousMap.ext fun s ↦ by simp [mix])
    (funext fun i ↦ ContinuousMap.ext fun s ↦ by simp [mix])

variable (R) {X Y Z : SegalGamma}

/-- The allowed families over a map among the maps of two finite pointed sets, which are those
of its source and target. -/
def maps (f : A ⟶ B) (X Y : SegalGamma) (hX : X = G.obj A) (hY : Y = G.obj B) :
    (homSpace n X Y).Subcomplex where
  obj L := {φ | R.IsFamily f (hX ▸ hY ▸ φ : RectilinearFamily n (G.obj A) (G.obj B) L.unop.len)}
  map u φ hφ := by
    subst hX hY
    exact IsFamily.comap hφ _

theorem kanComplex_maps (f : A ⟶ B) : SSet.KanComplex (R.maps f _ _ rfl rfl : SSet.{0}) := by
  refine SSet.KanComplex.iff.2 fun l i ρ hρ ↦ ?_
  have hρ' : SSet.horn.IsCompatible fun j hj ↦ ρ j hj ≫ (R.maps f _ _ rfl rfl).ι := by
    cases l with
    | zero => trivial
    | succ l =>
      intro j k hj hk hjk
      simp only [← Category.assoc, hρ j k hj hk hjk]
  obtain ⟨τ, j₀, hτ, -, hmem⟩ := exists_hornFiller_map n _ _ hρ'
  have hP : τ ∈ (R.maps f _ _ rfl rfl).obj (op ⦋l + 1⦌) := fun s ↦ by
    obtain ⟨k, x, hx⟩ := hmem s
    rw [hx]
    exact (SSet.yonedaEquiv (ρ k.1 k.2)).2 x
  refine ⟨SSet.yonedaEquiv.symm ⟨τ, hP⟩, fun j hj ↦ (cancel_mono (R.maps f _ _ rfl rfl).ι).1 ?_⟩
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (hτ j hj))
  exact congrArg (SSet.stdSimplex.δ j ≫ ·) (SSet.yonedaEquiv.injective rfl)

/-- **The allowed configurations over one map are contractible.** -/
theorem isContractibleSSet_maps (f : A ⟶ B) :
    IsContractibleSSet (R.maps f _ _ rfl rfl : SSet.{0}) := by
  obtain ⟨φ₀, h₀⟩ := R.exists_isFamily f 0
  let std (l : ℕ) := φ₀.comap (ContinuousMap.const (TopologicalSimplex l) (stdSimplex.vertex 0))
  have hstd : ∀ l, R.IsFamily f (std l) := fun l ↦ h₀.comap _
  let time {L : SimplexCategoryᵒᵖ} (e : (Δ[1] : SSet.{0}).obj L) :
      C(TopologicalSimplex L.unop.len, I) :=
    ⟨fun z ↦ ⟨(TopologicalSimplex.map (SSet.stdSimplex.objEquiv e) z).1 0,
      (TopologicalSimplex.map (SSet.stdSimplex.objEquiv e) z).2.1 0, stdSimplex.le_one _ 0⟩,
      ((continuous_apply 0).comp (continuous_subtype_val.comp
        (TopologicalSimplex.map (SSet.stdSimplex.objEquiv e)).continuous)).subtype_mk _⟩
  let p : (Δ[0] : SSet.{0}) ⟶ (R.maps f _ _ rfl rfl : SSet.{0}) :=
    { app := fun L ↦ ↾fun _ ↦ ⟨std L.unop.len, hstd _⟩
      naturality := fun _ _ _ ↦ rfl }
  refine .of_homotopy_inverse _ p
    { h :=
        { app := fun L ↦ ↾fun q ↦ ⟨mix (show R.IsFamily f q.1.1 from q.1.2) (hstd _) (time q.2),
            isFamily_mix _ _ _⟩
          naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext ?_ }
      h₀ := ?_
      h₁ := ?_
      rel := SSet.hom_ext fun _ ↦ by ext ⟨⟨x, hx⟩, _⟩; simp at hx }
    { h := SSet.stdSimplex.isTerminalObj₀.from _
      h₀ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      h₁ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rel := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  · have ht : time ((Δ[1] : SSet.{0}).map u q.2) =
        (time q.2).comp (TopologicalSimplex.map u.unop) := ContinuousMap.ext fun z ↦ Subtype.ext (by
      show (TopologicalSimplex.map (SSet.stdSimplex.objEquiv
            ((Δ[1] : SSet.{0}).map u q.2)) z).1 0 = _
      rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply, TopologicalSimplex.map_comp]
      rfl)
    show mix (IsFamily.comap (show R.IsFamily f q.1.1 from q.1.2) (TopologicalSimplex.map u.unop))
      (hstd _) (time ((Δ[1] : SSet.{0}).map u q.2)) = _
    rw [ht]
    rfl
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext ?_
    have ht : time (L := L) (SSet.stdSimplex.const 1 0 L) = ContinuousMap.const _ 1 :=
      ContinuousMap.ext fun z ↦ Subtype.ext
        ((congrArg (fun p : TopologicalSimplex 1 ↦ p.1 0)
          (TopologicalSimplex.map_const_apply 0 z)).trans (Pi.single_eq_same (M := fun _ ↦ ℝ) 0 1))
    show mix (show R.IsFamily f q.1 from q.2) (hstd _) (time (SSet.stdSimplex.const 1 0 L)) = std _
    exact (congrArg (mix _ _) ht).trans (mix_one _ _)
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext ?_
    have ht : time (L := L) (SSet.stdSimplex.const 1 1 L) = ContinuousMap.const _ 0 :=
      ContinuousMap.ext fun z ↦ Subtype.ext
        ((congrArg (fun p : TopologicalSimplex 1 ↦ p.1 0)
          (TopologicalSimplex.map_const_apply 1 z)).trans
          (Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (show (0 : Fin 2) ≠ 1 by decide) 1))
    show mix (show R.IsFamily f q.1 from q.2) (hstd _) (time (SSet.stdSimplex.const 1 1 L)) = q.1
    exact (congrArg (mix _ _) ht).trans (mix_zero _ _)

/-- The allowed configurations over one map extend from every subcomplex. -/
theorem rlp_maps (f : A ⟶ B) (hX : X = G.obj A) (hY : Y = G.obj B) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (Limits.terminal.from (R.maps f X Y hX hY : SSet.{0})) := by
  subst hX hY
  have := R.kanComplex_maps f
  have : SSet.KanComplex (⊤_ SSet.{0}) :=
    SSet.KanComplex.iff.2 fun _ _ _ _ ↦
      ⟨Limits.terminal.from _, fun _ _ ↦ Limits.terminal.hom_ext _ _⟩
  have hpt : IsWeakEquivalence (Limits.terminal.from (Δ[0] : SSet.{0})) :=
    have := Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ Limits.terminalIsTerminal
      (Limits.terminal.from (Δ[0] : SSet.{0}))
    IsWeakEquivalence.of_isIso _
  have hc := (R.isContractibleSSet_maps f).comp hpt
  rw [Limits.terminal.comp_from] at hc
  exact IsWeakEquivalence.rlp_of_fibration hc

/-- **Products of configurations of intervals** are a rule over multi-simplices. -/
noncomputable def grid (n : ℕ) : DiscRule n (SegalGamma.ofSimplices n) where
  Allowed f φ := φ.IsGrid f
  map_eq h := h.map_eq
  id_mem A := RectilinearFamily.isGrid_id A 0
  comp_mem h h' := h.comp h'
  mix_mem h h' t := ⟨RectilinearFamily.mix h h' (ContinuousMap.const _ t),
    RectilinearFamily.isGrid_mix h h' _, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  exists_mem f := RectilinearFamily.exists_isGrid f 0

/-- The allowed families of the grid rule are the grids. -/
theorem isFamily_grid_iff {A B : (MultiSimplex n)ᵒᵖ} {f : A ⟶ B}
    {φ : RectilinearFamily n ((SegalGamma.ofSimplices n).obj A)
      ((SegalGamma.ofSimplices n).obj B) l} : (grid n).IsFamily f φ ↔ φ.IsGrid f :=
  ⟨fun h ↦
    { map_eq := h.map_eq
      radius_eq := fun β β' s ↦ (h s).radius_eq β β' (stdSimplex.vertex 0)
      centre_eq := fun β β' i s ↦ (h s).centre_eq β β' i (stdSimplex.vertex 0)
      spaced := fun β β' γ γ' i s ↦ (h s).spaced β β' γ γ' i (stdSimplex.vertex 0) },
    fun h _ ↦ h.comap _⟩

end DiscRule

end Canon.LittleDiscs

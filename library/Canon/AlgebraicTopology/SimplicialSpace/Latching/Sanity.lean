import Canon.AlgebraicTopology.SimplicialSpace.Latching

universe u

open CategoryTheory Limits Opposite Simplicial

namespace SimplexCategory.Sanity

/-- Any two maps into a simplex of length `0` are equal. -/
lemma hom_eq_of_len_eq_zero {a b : SimplexCategory} (hb : b.len = 0) (f g : a ⟶ b) : f = g := by
  obtain ⟨k⟩ := b
  obtain rfl : k = 0 := hb
  exact Subsingleton.elim f g

/-- Every surjection out of `[0]` has target `[0]`. -/
theorem surjectionsFrom_zero_right (σ : SurjectionsFrom 0) : σ.obj.right = ⦋0⦌ := by
  have : Epi σ.obj.hom := σ.property
  ext
  exact Nat.le_zero.mp (len_le_of_epi σ.obj.hom)

/-- `Δ(n)` is thin: a morphism `σ ⟶ τ` of surjections out of `[n]`, when it exists, is unique. -/
theorem surjectionsFrom_hom_subsingleton {n : ℕ} (σ τ : SurjectionsFrom n) :
    Subsingleton (σ ⟶ τ) := by
  refine ⟨fun f g ↦ ?_⟩
  have : Epi σ.obj.hom := σ.property
  apply ObjectProperty.hom_ext
  apply Under.UnderMorphism.ext
  rw [← cancel_epi σ.obj.hom, Under.w f.hom, Under.w g.hom]

/-- The coface `δ⁰ : [0] → [1]` is not an object of `Δ(0)`, while the map `[n] → [0]` is an object
of `Δ(n)`. -/
theorem coface_not_mem_surjectionsFrom_and_const_mem (n : ℕ) :
    ¬ surjectionsFrom 0 (Under.mk (δ 0 : ⦋0⦌ ⟶ ⦋1⦌)) ∧
      surjectionsFrom n (Under.mk (const ⦋n⦌ ⦋0⦌ 0)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have : Epi (δ 0 : ⦋0⦌ ⟶ ⦋1⦌) := h
    exact absurd (len_le_of_epi (δ 0 : ⦋0⦌ ⟶ ⦋1⦌)) (by decide)
  · change Epi (const ⦋n⦌ ⦋0⦌ 0)
    rw [epi_iff_surjective]
    exact fun y ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩

/-- `Δ(0)°` is empty: the only surjection out of `[0]` is its identity. -/
theorem isEmpty_nonIdentitySurjectionsFrom_zero : IsEmpty (NonIdentitySurjectionsFrom 0) := by
  refine ⟨fun σ ↦ (σ.property : ¬ IsIso σ.obj.obj.hom) ?_⟩
  have : Epi σ.obj.obj.hom := σ.obj.property
  rw [isIso_iff_of_epi]
  exact (Nat.le_zero.mp (len_le_of_epi σ.obj.obj.hom)).symm

/-- A surjection lies in `Δ(n)°` iff it is not the identity object `id : [n] → [n]` of `Δ(n)`. -/
theorem isNonIdentity_iff_ne_id {n : ℕ} (σ : SurjectionsFrom n) :
    isNonIdentity n σ ↔ σ.obj ≠ Under.mk (𝟙 ⦋n⦌) := by
  obtain ⟨⟨⟨⟨⟩⟩, ⟨k⟩, f⟩, hσ⟩ := σ
  change ¬ IsIso f ↔ _
  constructor
  · rintro h heq
    have hid : IsIso (Under.mk (𝟙 ⦋n⦌)).hom := inferInstanceAs (IsIso (𝟙 ⦋n⦌))
    rw [← heq] at hid
    exact h hid
  · intro hne hiso
    obtain rfl : n = k := len_eq_of_isIso f
    obtain rfl : f = 𝟙 _ := eq_id_of_isIso f
    exact hne rfl

/-- A surjection `σ : [n] → [k]` lies in `Δ(n)°` iff `k < n`. -/
theorem isNonIdentity_iff_len_lt {n : ℕ} (σ : SurjectionsFrom n) :
    isNonIdentity n σ ↔ σ.obj.right.len < n := by
  have : Epi σ.obj.hom := σ.property
  have hle := len_le_of_epi σ.obj.hom
  change ¬ IsIso σ.obj.hom ↔ _
  rw [isIso_iff_of_epi]
  change _ ≤ n at hle
  change ¬ n = _ ↔ _
  omega

/-- The degeneracy `[1] → [0]`, the unique object of `Δ(1)°`. -/
def degeneracyOne : NonIdentitySurjectionsFrom 1 :=
  ⟨⟨Under.mk (σ 0 : ⦋1⦌ ⟶ ⦋0⦌), by
      change Epi (σ 0 : ⦋1⦌ ⟶ ⦋0⦌)
      rw [epi_iff_surjective]
      exact fun y ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩,
    (isNonIdentity_iff_len_lt _).2 Nat.zero_lt_one⟩

/-- `degeneracyOne` is terminal in `Δ(1)°ᵒᵖ`. -/
def degeneracyOneIsTerminal : IsTerminal (op degeneracyOne) :=
  IsTerminal.ofUniqueHom
    (fun Y ↦ (ObjectProperty.homMk (ObjectProperty.homMk (Under.homMk
      (const ⦋0⦌ Y.unop.obj.obj.right 0)
      (hom_eq_of_len_eq_zero (by
        have := (isNonIdentity_iff_len_lt Y.unop.obj).1 Y.unop.property
        omega) _ _)))).op)
    (fun Y m ↦ Quiver.Hom.unop_inj (by
      ext1
      exact (surjectionsFrom_hom_subsingleton _ _).elim _ _))

end SimplexCategory.Sanity

namespace CategoryTheory.SimplicialObject.Sanity

open SimplexCategory SimplexCategory.Sanity

/-- The `0`th latching space of any simplicial space is empty. -/
theorem isEmpty_latchingSpace_zero (X : SimplicialObject TopCat.{u}) :
    IsEmpty (X.latchingSpace 0) := by
  have := isEmpty_nonIdentitySurjectionsFrom_zero
  refine ⟨fun p ↦ ?_⟩
  let c : Cocone ((NonIdentitySurjectionsFrom.target 0).op ⋙ X) :=
    { pt := TopCat.of PEmpty.{u + 1}
      ι := { app := fun σ ↦ isEmptyElim σ.unop, naturality := fun σ ↦ isEmptyElim σ.unop } }
  exact PEmpty.elim ((colimit.desc _ c).hom p)

/-- `L_1 X ≅ X_0`, and under this identification the latching map `l_1 : L_1 X → X_1` is the
degeneracy `s_0 : X_0 → X_1`. -/
theorem exists_iso_latchingSpace_one (X : SimplicialObject TopCat.{u}) :
    ∃ e : X _⦋0⦌ ≅ X.latchingSpace 1, e.hom ≫ X.latchingSpaceMap 1 = X.σ 0 := by
  have : IsIso (colimit.ι ((NonIdentitySurjectionsFrom.target 1).op ⋙ X) (op degeneracyOne)) :=
    (colimit.isColimit _).isIso_ι_app_of_isTerminal _ degeneracyOneIsTerminal
  refine ⟨@asIso _ _ _ _ _ this, ?_⟩
  exact colimit.ι_desc _ _

/-- The constant simplicial space on any space is good: its degeneracies are identities. -/
theorem isGood_const (T : TopCat.{u}) :
    SimplicialObject.IsGood ((Functor.const SimplexCategoryᵒᵖ).obj T) := by
  refine fun n i ↦ ⟨fun Y _ φ H hH ↦ ⟨H, hH, fun a t ↦ rfl⟩, ?_⟩
  convert isClosed_univ
  exact Set.range_eq_univ.mpr fun x ↦ ⟨x, rfl⟩

/-- In a good simplicial space every degeneracy `s_i : X_n → X_{n+1}` is a closed embedding. -/
theorem IsGood.isClosedEmbedding_σ {X : SimplicialObject TopCat.{u}} (hX : X.IsGood) {n : ℕ}
    (i : Fin (n + 1)) : Topology.IsClosedEmbedding (X.σ i).hom :=
  ⟨Function.LeftInverse.isEmbedding (f := (X.δ i.castSucc).hom)
      (fun x ↦ congrArg (fun f ↦ f.hom x) X.δ_comp_σ_self)
      (X.δ _).hom.continuous (X.σ i).hom.continuous,
    (hX n i).2⟩

end CategoryTheory.SimplicialObject.Sanity

namespace ContinuousMap.Sanity

variable {X : Type u} [TopologicalSpace X]

/-- `(X, X)` is a DR-pair, represented by `u ≡ 0` and the constant homotopy at the identity. -/
theorem nonempty_drPair_univ : Nonempty (DRPair (Set.univ : Set X)) :=
  ⟨{ u := .const _ 0
     h := .snd
     preimage_u_zero := by
       ext
       simp only [const_zero, coe_zero, Set.mem_preimage, Pi.zero_apply, Set.mem_singleton_iff,
         Set.mem_univ]
     h_zero := fun _ ↦ rfl
     h_of_mem := fun _ _ _ ↦ rfl
     h_one_mem := fun _ _ ↦ trivial
     u_lt_one := fun _ ↦ unitInterval.coe_lt_one.mp
       (by simp only [const_zero, zero_apply, Set.Icc.coe_zero, zero_lt_one]) }⟩

/-- For nonempty `X`, `(X, ∅)` is an NDR-pair (`u ≡ 1`, `h` the projection) but not a DR-pair. -/
theorem nonempty_ndrPair_empty_and_isEmpty_drPair_empty [Nonempty X] :
    Nonempty (NDRPair (∅ : Set X)) ∧ IsEmpty (DRPair (∅ : Set X)) := by
  refine ⟨⟨?_⟩, ⟨fun R ↦ ?_⟩⟩
  · exact
      { u := .const _ 1
        h := .snd
        preimage_u_zero := by
          ext
          simp only [const_one, coe_one, Set.mem_preimage, Pi.one_apply, Set.mem_singleton_iff,
            one_ne_zero, Set.mem_empty_iff_false]
        h_zero := fun _ ↦ rfl
        h_of_mem := fun _ _ h ↦ h.elim
        h_one_mem := fun _ h ↦ absurd h (lt_irrefl _) }
  · obtain ⟨x⟩ := ‹Nonempty X›
    exact R.h_one_mem x (R.u_lt_one x)

/-- In a DR-pair `(h, u)` for `(X, A)`, the end `h(1, -)` of the deformation carries all of `X`
into `A` and fixes `A`: it is a retraction of `X` onto `A`. -/
theorem DRPair.h_one_retraction {A : Set X} (R : DRPair A) :
    Set.MapsTo (fun x ↦ R.h (1, x)) Set.univ A ∧ ∀ a ∈ A, R.h (1, a) = a :=
  ⟨fun x _ ↦ R.h_one_mem x (R.u_lt_one x), fun a ha ↦ R.h_of_mem 1 a ha⟩

/-- `x / 2 ∈ [0, 1]` for `x ∈ [0, 1]`. -/
lemma half_mem_unitInterval (x : unitInterval) : (x : ℝ) / 2 ∈ unitInterval :=
  ⟨by linarith [x.2.1], by linarith [x.2.2]⟩

/-- The control function `u(x) = x / 2` of the unit interval, with zero set `{0}`. -/
noncomputable def halfInterval : C(unitInterval, unitInterval) :=
  ⟨fun x ↦ ⟨(x : ℝ) / 2, half_mem_unitInterval x⟩,
    (by fun_prop : Continuous fun x : unitInterval ↦ (x : ℝ) / 2).subtype_mk _⟩

/-- The value of `halfInterval`. -/
lemma coe_halfInterval (x : unitInterval) : (halfInterval x : ℝ) = (x : ℝ) / 2 := rfl

/-- The unit interval deformation retracts onto its endpoint: `(I, {0})` is a DR-pair,
represented by `u(x) = x / 2` and the straight-line contraction `h(t, x) = (1 - t) x`.

See more: May, A concise course in algebraic topology, Definition, §4, unnumbered (p. 45). -/
noncomputable def drPairIntervalZero : DRPair ({0} : Set unitInterval) where
  u := halfInterval
  h := ⟨fun p ↦ unitInterval.symm p.1 * p.2, by fun_prop⟩
  preimage_u_zero := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, ← Subtype.coe_inj,
      ← Subtype.coe_inj, coe_halfInterval]
    change _ = (0 : ℝ) ↔ _ = (0 : ℝ)
    constructor <;> intro h <;> linarith
  h_zero := fun x ↦ by simp only [coe_mk, unitInterval.symm_zero, one_mul]
  h_of_mem := fun t a ha ↦ by simp_all only [Set.mem_singleton_iff, coe_mk, mul_zero]
  h_one_mem := fun x _ ↦ by
    simp only [coe_mk, unitInterval.symm_one, zero_mul, Set.mem_singleton_iff]
  u_lt_one := fun x ↦ by
    rw [← Subtype.coe_lt_coe, coe_halfInterval]
    change _ < (1 : ℝ)
    linarith [x.2.2]

end ContinuousMap.Sanity


import Canon.CategoryTheory.Sites.Quasicompact
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.Set.Finite.Lattice

namespace SitesQuasicompactSanity

open CategoryTheory Limits

universe u

/-- Agreement: in the category of sets, a family of maps into `X` is jointly epimorphic exactly
when it is jointly surjective (its covering families are those of the topos of sets). -/
theorem isJointlyEpimorphic_types_iff {X : Type u} (R : Presieve X) :
    R.IsJointlyEpimorphic ↔ ∀ x : X, ∃ (Y : Type u) (f : Y ⟶ X), R f ∧ ∃ y, f y = x := by
  constructor
  · intro hR x
    let c : X → Prop := fun x => ∃ (Y : Type u) (f : Y ⟶ X), R f ∧ ∃ y, f y = x
    have hgh := hR (TypeCat.ofHom fun x => ULift.up.{u} (c x))
      (TypeCat.ofHom fun _ => ULift.up.{u} True) fun Y f hf =>
        ConcreteCategory.hom_ext _ _ fun y => by
          show ULift.up.{u} (c (f y)) = ULift.up.{u} True
          exact congrArg ULift.up (eq_true ⟨Y, f, hf, y, rfl⟩)
    have h2 : ULift.up.{u} (c x) = ULift.up.{u} True := types_congr_hom hgh x
    exact of_eq_true (ULift.up.inj h2)
  · intro h Z g₁ g₂ hg
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨Y, f, hf, y, rfl⟩ := h x
    exact types_congr_hom (hg f hf) y

/-- In the category of sets an object is quasicompact exactly when it is a finite set. -/
theorem isQuasicompact_types_iff_finite (X : Type u) : IsQuasicompact X ↔ Finite X := by
  constructor
  · intro hX
    let R : Presieve X :=
      Presieve.ofArrows (fun _ : X => PUnit.{u + 1}) fun x => TypeCat.ofHom fun _ => x
    have hR : R.IsJointlyEpimorphic := (isJointlyEpimorphic_types_iff R).2 fun x =>
      ⟨_, _, Presieve.ofArrows.mk x, PUnit.unit, rfl⟩
    obtain ⟨R', hle, hfin, hR'⟩ := hX R hR
    have hcov := (isJointlyEpimorphic_types_iff R').1 hR'
    have hU : (Set.univ : Set X) ⊆
        ⋃ s ∈ R'.uncurry, Set.range (s.2 : s.1 → X) := by
      intro x _
      obtain ⟨Y, f, hf, y, rfl⟩ := hcov x
      exact Set.mem_biUnion (x := ⟨Y, f⟩) hf ⟨y, rfl⟩
    have hfin' : (⋃ s ∈ R'.uncurry, Set.range (s.2 : s.1 → X)).Finite := by
      refine hfin.biUnion ?_
      rintro ⟨Y, f⟩ hs
      have hf : R f := hle _ _ hs
      rcases hf with ⟨x⟩
      exact Set.finite_range _
    exact Set.finite_univ_iff.1 (hfin'.subset hU)
  · intro _ R hR
    have hcov := (isJointlyEpimorphic_types_iff R).1 hR
    choose Y f hf y hy using hcov
    refine ⟨Presieve.ofArrows Y f, ?_, ?_, ?_⟩
    · rintro _ _ ⟨x⟩
      exact hf x
    · rw [Presieve.uncurry_ofArrows]
      exact Set.finite_range _
    · exact (isJointlyEpimorphic_types_iff _).2 fun x => ⟨_, _, Presieve.ofArrows.mk x, y x, hy x⟩

/-- Degenerate case: an initial object of any category (the empty sheaf in a topos) is
quasicompact, with the empty covering subfamily. -/
theorem isQuasicompact_of_isInitial {C : Type*} [Category* C] {X : C} (hX : IsInitial X) :
    IsQuasicompact X := fun _ _ =>
  ⟨⊥, bot_le, Set.finite_empty.subset fun _ hs => False.elim hs, fun _ g h _ => hX.hom_ext g h⟩

/-- Every set is quasiseparated: fibre products of finite sets are finite. -/
theorem isQuasiseparated_types (Z : Type u) : IsQuasiseparated Z := by
  intro X Y P f g fst snd hX hY hP
  rw [isQuasicompact_types_iff_finite] at hX hY ⊢
  refine Finite.of_injective (fun p => (fst p, snd p)) fun p q hpq => ?_
  simp only [Prod.mk.injEq] at hpq
  have := hP.hom_ext (k := TypeCat.ofHom fun _ : PUnit.{u + 1} => p)
    (l := TypeCat.ofHom fun _ : PUnit.{u + 1} => q)
    (ConcreteCategory.hom_ext _ _ fun _ => hpq.1) (ConcreteCategory.hom_ext _ _ fun _ => hpq.2)
  exact types_congr_hom this PUnit.unit

/-- The set `ℕ` is quasiseparated but not quasicompact: the two notions differ. -/
theorem isQuasiseparated_nat_and_not_isQuasicompact :
    IsQuasiseparated ℕ ∧ ¬ IsQuasicompact ℕ :=
  ⟨isQuasiseparated_types ℕ, fun h => by
    have := (isQuasicompact_types_iff_finite ℕ).1 h
    exact not_finite ℕ⟩

/-- In the category of sets, the qcqs objects are the finite sets. -/
theorem isQcqs_types_iff_finite (X : Type u) : IsQcqs X ↔ Finite X :=
  ⟨fun h => (isQuasicompact_types_iff_finite X).1 h.isQuasicompact,
    fun h => ⟨(isQuasicompact_types_iff_finite X).2 h, isQuasiseparated_types X⟩⟩

section GSets

variable {G : Type u} [Group G]

/-- A morphism of `G`-sets is equivariant, pointwise. -/
private theorem hom_apply_ρ {M N : Action (Type u) G} (f : M ⟶ N) (σ : G) (y : M.V) :
    f.hom (M.ρ σ y) = N.ρ σ (f.hom y) :=
  types_congr_hom (f.comm σ) y

/-- The action is multiplicative, pointwise. -/
private theorem ρ_mul_apply (M : Action (Type u) G) (σ τ : G) (y : M.V) :
    M.ρ (σ * τ) y = M.ρ σ (M.ρ τ y) := by
  rw [map_mul, End.mul_def, types_comp_apply]

/-- The unit acts trivially, pointwise. -/
private theorem ρ_one_apply (M : Action (Type u) G) (y : M.V) : M.ρ 1 y = y := by
  rw [map_one, End.one_def, types_id_apply]

/-- A jointly epimorphic family of `G`-sets is jointly surjective (test object: the trivial
`G`-set of propositions). -/
private theorem covered_of_isJointlyEpimorphic {X : Action (Type u) G} {R : Presieve X}
    (hR : R.IsJointlyEpimorphic) (x : X.V) :
    ∃ (Y : Action (Type u) G) (f : Y ⟶ X), R f ∧ ∃ y, f.hom y = x := by
  let c : X.V → Prop := fun x => ∃ (Y : Action (Type u) G) (f : Y ⟶ X), R f ∧ ∃ y, f.hom y = x
  have one : ∀ (σ : G) (x : X.V), c x → c (X.ρ σ x) := by
    rintro σ _ ⟨Y, f, hf, y, rfl⟩
    exact ⟨Y, f, hf, Y.ρ σ y, hom_apply_ρ f σ y⟩
  have hc : ∀ (σ : G) (x : X.V), c (X.ρ σ x) = c x := fun σ x => propext
    ⟨fun h => by simpa only [← ρ_mul_apply, inv_mul_cancel, ρ_one_apply] using one σ⁻¹ _ h,
      one σ x⟩
  let T : Action (Type u) G := Action.trivial G (ULift.{u} Prop)
  let g₁ : X ⟶ T :=
    { hom := TypeCat.ofHom fun x => ULift.up (c x)
      comm := fun σ => ConcreteCategory.hom_ext _ _ fun x => by
        show ULift.up (c (X.ρ σ x)) = ULift.up (c x)
        rw [hc] }
  let g₂ : X ⟶ T :=
    { hom := TypeCat.ofHom fun _ => ULift.up True
      comm := fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  have hgh : g₁ = g₂ := hR g₁ g₂ fun Y f hf =>
    Action.hom_ext _ _ (ConcreteCategory.hom_ext _ _ fun y => by
      show ULift.up (c (f.hom y)) = ULift.up True
      exact congrArg ULift.up (eq_true ⟨Y, f, hf, y, rfl⟩))
  have h2 : ULift.up.{u} (c x) = ULift.up.{u} True :=
    types_congr_hom (congrArg Action.Hom.hom hgh) x
  exact of_eq_true (ULift.up.inj h2)

/-- A jointly surjective family of `G`-sets is jointly epimorphic. -/
private theorem isJointlyEpimorphic_of_covered {X : Action (Type u) G} {R : Presieve X}
    (h : ∀ x : X.V, ∃ (Y : Action (Type u) G) (f : Y ⟶ X), R f ∧ ∃ y, f.hom y = x) :
    R.IsJointlyEpimorphic := by
  intro Z g₁ g₂ hg
  apply Action.hom_ext
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨Y, f, hf, y, rfl⟩ := h x
  exact types_congr_hom (congrArg Action.Hom.hom (hg f hf)) y

/-- A `G`-set with a single orbit is quasicompact. -/
private theorem isQuasicompact_of_transitive {X : Action (Type u) G} (x₀ : X.V)
    (hx₀ : ∀ x : X.V, ∃ σ : G, X.ρ σ x₀ = x) : IsQuasicompact X := by
  intro R hR
  obtain ⟨Y, f, hf, y, hy⟩ := covered_of_isJointlyEpimorphic hR x₀
  refine ⟨Presieve.singleton f, ?_, ?_, ?_⟩
  · rintro _ _ ⟨⟩
    exact hf
  · rw [Presieve.uncurry_singleton]
    exact Set.finite_singleton _
  · refine isJointlyEpimorphic_of_covered fun x => ?_
    obtain ⟨σ, rfl⟩ := hx₀ x
    exact ⟨Y, f, Presieve.singleton.mk, Y.ρ σ y, by rw [hom_apply_ρ, hy]⟩

variable (G) in
/-- The free orbit: `G` acting on itself by left multiplication (Mathlib's
`Action.ofMulAction G G`, restated so that its carrier is reducibly `G`). -/
abbrev freeOrbit : Action (Type u) G where
  V := G
  ρ := (Action.ofMulAction G G).ρ

/-- The action on the free orbit is left multiplication. -/
private theorem freeOrbit_ρ_apply (σ τ : G) : (freeOrbit G).ρ σ τ = σ * τ := rfl

/-- The free orbit is quasicompact. -/
private theorem isQuasicompact_freeOrbit : IsQuasicompact (freeOrbit G) :=
  isQuasicompact_of_transitive (1 : G) fun x => ⟨x, mul_one x⟩

/-- The one-point `G`-set is quasicompact. -/
private theorem isQuasicompact_point : IsQuasicompact (Action.trivial G PUnit.{u + 1}) :=
  isQuasicompact_of_transitive PUnit.unit fun _ => ⟨1, rfl⟩

/-- Non-instance: for an infinite group `G`, the one-point `G`-set (the terminal object of the
topos of `G`-sets) is not quasiseparated; the square of the free orbit, a product of two
quasicompact objects, has infinitely many orbits. -/
theorem not_isQuasiseparated_point [Infinite G] :
    ¬ IsQuasiseparated (Action.trivial G PUnit.{u + 1}) := by
  intro hqs
  let t : freeOrbit G ⟶ Action.trivial G PUnit.{u + 1} :=
    { hom := TypeCat.ofHom fun _ => PUnit.unit
      comm := fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  have hP := IsPullback.of_hasPullback t t
  have hPqc := hqs t t _ _ isQuasicompact_freeOrbit isQuasicompact_freeOrbit hP
  set P := pullback t t
  set fst := pullback.fst t t
  set snd := pullback.snd t t
  let d : P.V → G := fun p => (fst.hom p)⁻¹ * snd.hom p
  have hd : ∀ (σ : G) (p : P.V), d (P.ρ σ p) = d p := fun σ p => by
    show (fst.hom (P.ρ σ p))⁻¹ * snd.hom (P.ρ σ p) = (fst.hom p)⁻¹ * snd.hom p
    rw [hom_apply_ρ, hom_apply_ρ, freeOrbit_ρ_apply, freeOrbit_ρ_apply, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]
  let orb : P.V → (freeOrbit G ⟶ P) := fun p =>
    { hom := TypeCat.ofHom fun τ : G => P.ρ τ p
      comm := fun σ => ConcreteCategory.hom_ext _ _ fun τ => by
        show P.ρ ((freeOrbit G).ρ σ τ) p = P.ρ σ (P.ρ τ p)
        rw [freeOrbit_ρ_apply, ρ_mul_apply] }
  let R : Presieve P := Presieve.ofArrows (fun _ : P.V => freeOrbit G) orb
  have hR : R.IsJointlyEpimorphic := isJointlyEpimorphic_of_covered fun p =>
    ⟨freeOrbit G, orb p, Presieve.ofArrows.mk p, (1 : G), ρ_one_apply P p⟩
  obtain ⟨R', hle, hfin, hR'⟩ := hPqc R hR
  have hU : Set.range d ⊆ ⋃ s ∈ R'.uncurry, d '' Set.range (s.2.hom : s.1.V → P.V) := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨Y, f, hf, y, rfl⟩ := covered_of_isJointlyEpimorphic hR' p
    exact Set.mem_biUnion (x := ⟨Y, f⟩) hf ⟨f.hom y, ⟨y, rfl⟩, rfl⟩
  have hfin' : (⋃ s ∈ R'.uncurry, d '' Set.range (s.2.hom : s.1.V → P.V)).Finite := by
    refine hfin.biUnion ?_
    rintro ⟨Y, f⟩ hs
    have hf : R f := hle _ _ hs
    rcases hf with ⟨q⟩
    refine (Set.finite_singleton (d q)).subset ?_
    rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
    exact hd τ q
  have hsurj : Function.Surjective d := fun a => by
    let r : freeOrbit G ⟶ freeOrbit G :=
      { hom := TypeCat.ofHom fun τ : G => τ * a
        comm := fun σ => ConcreteCategory.hom_ext _ _ fun τ => by
          show (freeOrbit G).ρ σ τ * a = (freeOrbit G).ρ σ (τ * a)
          rw [freeOrbit_ρ_apply, freeOrbit_ρ_apply, mul_assoc] }
    have w : 𝟙 (freeOrbit G) ≫ t = r ≫ t :=
      Action.hom_ext _ _ (ConcreteCategory.hom_ext _ _ fun _ => rfl)
    have h₁ : fst.hom ((hP.lift _ _ w).hom 1) = 1 :=
      types_congr_hom (congrArg Action.Hom.hom (hP.lift_fst _ _ w)) 1
    have h₂ : snd.hom ((hP.lift _ _ w).hom 1) = 1 * a :=
      types_congr_hom (congrArg Action.Hom.hom (hP.lift_snd _ _ w)) 1
    refine ⟨(hP.lift _ _ w).hom 1, ?_⟩
    show (fst.hom ((hP.lift _ _ w).hom 1))⁻¹ * snd.hom ((hP.lift _ _ w).hom 1) = a
    rw [h₁, h₂, inv_one, one_mul, one_mul]
  exact Set.infinite_univ (α := G) (hsurj.range_eq ▸ hfin'.subset hU)

/-- The one-point `G`-set, for an infinite group `G`, is quasicompact but not qcqs:
qcqs is not quasicompactness alone. -/
theorem isQuasicompact_point_and_not_isQcqs [Infinite G] :
    IsQuasicompact (Action.trivial G PUnit.{u + 1}) ∧
      ¬ IsQcqs (Action.trivial G PUnit.{u + 1}) :=
  ⟨isQuasicompact_point, fun h => not_isQuasiseparated_point h.isQuasiseparated⟩

end GSets

/-- The two-point set `Bool`, an object of the topos of sets `Type`, is qcqs: it is quasicompact,
being finite, and every set is quasiseparated (Scholze–Weinstein §10.3, p. 79).
Catalogue: nt-def-quasicompact-quasiseparated-object. -/
theorem isQcqs_bool_prepWitness : IsQcqs Bool :=
  (isQcqs_types_iff_finite Bool).2 inferInstance

end SitesQuasicompactSanity


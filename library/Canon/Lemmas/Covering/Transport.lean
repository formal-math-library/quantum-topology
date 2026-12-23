import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.Covering.Classification

/-!
# Path transports of quotient covering maps
-/

open Set Topology unitInterval

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- A path transport is determined by its values on small paths: two path transports that agree
on all paths inside suitable neighbourhoods of the points agree on all paths. -/
theorem eq_of_forall_nhds (τ τ' : PathTransport X G)
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ ⦃a b : X⦄ (γ : Path a b), (∀ t, γ t ∈ U) →
      τ.toFun γ = τ'.toFun γ)
    {a b : X} (γ : Path a b) : τ.toFun γ = τ'.toFun γ := by
  choose U hU hτ using h
  have hc₁ : ∀ x, IsOpen (γ ⁻¹' interior (U x)) := fun x => isOpen_interior.preimage γ.continuous
  have hc₂ : (univ : Set I) ⊆ ⋃ x, γ ⁻¹' interior (U x) := fun t _ =>
    mem_iUnion.mpr ⟨γ t, mem_interior_iff_mem_nhds.mpr (hU (γ t))⟩
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  have key : ∀ m, τ.toFun (γ.subpath 0 (t m)) = τ'.toFun (γ.subpath 0 (t m)) := by
    intro m
    induction m with
    | zero => rw [ht0, Path.subpath_self, map_refl, map_refl]
    | succ m ih =>
      rw [← τ.map_subpath_mul γ 0 (t m) (t (m + 1)), ← τ'.map_subpath_mul γ 0 (t m) (t (m + 1)),
        ih]
      congr 1
      obtain ⟨x, hx⟩ := ht m
      refine hτ x _ fun s => ?_
      have hmem : γ.subpath (t m) (t (m + 1)) s ∈ range (γ.subpath (t m) (t (m + 1))) :=
        ⟨s, rfl⟩
      rw [Path.range_subpath_of_le γ _ _ (htmono (Nat.le_succ m))] at hmem
      obtain ⟨r, hr, hrs⟩ := hmem
      rw [← hrs]
      exact interior_subset (hx hr)
  have h1 := key n
  rw [hn n le_rfl, Path.subpath_zero_one, map_cast, map_cast] at h1
  exact h1

end PathTransport

namespace IsQuotientCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {G : Type*} [Group G] [MulAction G E]

/-- The path transport of a quotient covering map relative to a choice of a point in every
fibre: the group element by which the monodromy image of the chosen point over the source
differs from the chosen point over the target. -/
noncomputable def pathTransport (hp : IsQuotientCoveringMap p G) (S : ∀ x, p ⁻¹' {x}) :
    PathTransport X G where
  toFun {x y} γ := hp.fiberEquivGroup (S y)
    (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (S x))
  map_trans {x y z} γ γ' := by
    rw [hp.fiberEquivGroup_eq_iff, Path.Homotopic.Quotient.mk_trans,
      hp.isCoveringMap.monodromy_trans_apply, mul_smul]
    have h1 : (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (S x) : E) =
        hp.fiberEquivGroup (S y)
          (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (S x)) • (S y : E) :=
      (hp.fiberEquivGroup_smul_self (S y)).symm
    have h2 := hp.monodromy_smul (Path.Homotopic.Quotient.mk γ') (S y)
      (hp.fiberEquivGroup (S y)
        (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (S x)))
    rw [hp.fiberEquivGroup_smul_self (S z), ← h2]
    congr 2
    exact Subtype.ext h1
  map_homotopic {x y γ γ'} h := by
    rw [Path.Homotopic.Quotient.eq.mpr h]

/-- The defining property of the path transport of a quotient covering map. -/
theorem pathTransport_smul (hp : IsQuotientCoveringMap p G) (S : ∀ x, p ⁻¹' {x}) {x y : X}
    (γ : Path x y) :
    (hp.pathTransport S).toFun γ • (S y : E) =
      hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) (S x) :=
  hp.fiberEquivGroup_smul_self (S y)


/-- The monodromy image of a translate of a chosen point, in terms of the path transport. -/
theorem monodromy_smul_eq_pathTransport (hp : IsQuotientCoveringMap p G) (S : ∀ x, p ⁻¹' {x})
    {x y : X} (γ : Path x y) (k : G) (hk : k • (S x : E) ∈ p ⁻¹' {x}) :
    (hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) ⟨k • (S x : E), hk⟩ : E) =
      (k * (hp.pathTransport S).toFun γ) • (S y : E) := by
  rw [hp.monodromy_smul (Path.Homotopic.Quotient.mk γ) (S x) k, mul_smul, pathTransport_smul]

variable {E' : Type*} {p' : E' → X} [MulAction G E']

/-- The map between the total spaces of two quotient covering maps that carries a chosen point
of every fibre to a chosen point of the corresponding fibre and commutes with the group. -/
noncomputable def mapOfSections (hp : IsQuotientCoveringMap p G) (S : ∀ x, p ⁻¹' {x})
    (S' : ∀ x, p' ⁻¹' {x}) (a : E) : E' :=
  hp.fiberEquivGroup (S (p a)) ⟨a, rfl⟩ • (S' (p a) : E')

/-- The value of `mapOfSections` at a point over `x`. -/
theorem mapOfSections_eq (hp : IsQuotientCoveringMap p G) (S : ∀ x, p ⁻¹' {x})
    (S' : ∀ x, p' ⁻¹' {x}) (a : E) (x : X) (hx : a ∈ p ⁻¹' {x}) :
    mapOfSections hp S S' a = hp.fiberEquivGroup (S x) ⟨a, hx⟩ • (S' x : E') := by
  obtain rfl : p a = x := hx
  rfl

/-- `mapOfSections` sends a translate of a chosen point to the translate of the corresponding
chosen point. -/
theorem mapOfSections_smul (hp : IsQuotientCoveringMap p G) (S : ∀ x, p ⁻¹' {x})
    (S' : ∀ x, p' ⁻¹' {x}) (k : G) (x : X) :
    mapOfSections hp S S' (k • (S x : E)) = k • (S' x : E') := by
  rw [mapOfSections_eq hp S S' _ x ((hp.map_smul k).trans (S x).2)]
  congr 1
  rw [hp.fiberEquivGroup_eq_iff]

variable [TopologicalSpace E']

/-- Two quotient covering maps for the same group, with a chosen point in every fibre and with
the same path transport, are isomorphic by a homeomorphism over the base that commutes with the
group and carries chosen points to chosen points. -/
theorem exists_isHomeomorph_of_pathTransport_eq [LocallyPathConnectedSpace X]
    (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G)
    (S : ∀ x, p ⁻¹' {x}) (S' : ∀ x, p' ⁻¹' {x})
    (h : ∀ ⦃x y : X⦄ (γ : Path x y),
      (hp.pathTransport S).toFun γ = (hp'.pathTransport S').toFun γ) :
    ∃ φ : E → E', IsHomeomorph φ ∧ (∀ a, p' (φ a) = p a) ∧
      (∀ (g : G) (a : E), φ (g • a) = g • φ a) ∧ ∀ x, φ (S x) = S' x := by
  have hφp : ∀ a, p' (mapOfSections hp S S' a) = p a := fun a =>
    (hp'.map_smul _).trans (S' (p a)).2
  have hφG : ∀ (g : G) (a : E), mapOfSections hp S S' (g • a) = g • mapOfSections hp S S' a := by
    intro g a
    have ha : hp.fiberEquivGroup (S (p a)) ⟨a, rfl⟩ • (S (p a) : E) = a :=
      hp.fiberEquivGroup_smul_self (S (p a))
    conv_lhs => rw [← ha, ← mul_smul, mapOfSections_smul, mul_smul]
    rfl
  have hφS : ∀ x, mapOfSections hp S S' (S x) = S' x := fun x => by
    have := mapOfSections_smul hp S S' 1 x
    simpa using this
  have hφ : Continuous (mapOfSections hp S S') := by
    refine hp.isCoveringMap.continuous_of_map_monodromy hp'.isCoveringMap hφp ?_
    intro a y γ
    induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
    set k := hp.fiberEquivGroup (S (p a)) ⟨a, rfl⟩ with hk
    have ha : k • (S (p a) : E) = a := hp.fiberEquivGroup_smul_self (S (p a))
    have hk1 : k • (S (p a) : E) ∈ p ⁻¹' {p a} := (hp.map_smul k).trans (S (p a)).2
    have hk2 : k • (S' (p a) : E') ∈ p' ⁻¹' {p a} := (hp'.map_smul k).trans (S' (p a)).2
    have e1 : (⟨a, rfl⟩ : p ⁻¹' {p a}) = ⟨k • (S (p a) : E), hk1⟩ := Subtype.ext ha.symm
    have e2 : (⟨mapOfSections hp S S' a, hφp a⟩ : p' ⁻¹' {p a}) = ⟨k • (S' (p a) : E'), hk2⟩ :=
      rfl
    have m1 := monodromy_smul_eq_pathTransport hp S γ k hk1
    have m2 := monodromy_smul_eq_pathTransport hp' S' γ k hk2
    rw [e1, e2, m1, m2, mapOfSections_smul, h γ]
  exact ⟨mapOfSections hp S S', isHomeomorph_of_equivariant hp hp' hφ hφG hφp, hφp, hφG, hφS⟩

end IsQuotientCoveringMap

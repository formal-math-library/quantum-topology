import Canon.Bridge.Proofs.TensorCat.TC.Universe.Discrete.Space
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Homotopic maps of simplicial sets

Two maps are homotopic when they give the same component of the simplicial set of maps. When the
target is a Kan complex this is witnessed by a single homotopy.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite

universe u

namespace Canon

variable {A B X Y : SSet.{u}}

/-- Two maps of simplicial sets lie in one component of the simplicial set of maps. -/
def IsHomotopic (u v : A ⟶ X) : Prop :=
  SSet.π₀.mk (ihomVertex u) = SSet.π₀.mk (ihomVertex v)

/-- In a Kan complex two points of one component are joined by an edge. -/
theorem nonempty_edge_of_π₀_mk_eq [SSet.KanComplex X] {a b : X _⦋0⦌}
    (h : SSet.π₀.mk a = SSet.π₀.mk b) : Nonempty (SSet.Edge a b) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  have src {x y : X _⦋0⦌} (e : SSet.Edge x y) :
      SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm x := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  have tgt {x y : X _⦋0⦌} (e : SSet.Edge x y) :
      SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm y := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]
  induction h with
  | rel x y e => exact e
  | refl x => exact ⟨SSet.Edge.id x⟩
  | symm x y _ ih =>
    obtain ⟨e⟩ := ih
    let f : ∀ (j : Fin 3) (_ : j ≠ 0), (Δ[1] : SSet.{u}) ⟶ X := fun j _ ↦
      if j = 2 then SSet.yonedaEquiv.symm e.edge
      else SSet.yonedaEquiv.symm (SSet.Edge.id x).edge
    obtain ⟨φ, hφ⟩ := SSet.horn.IsCompatible.exists_lift_of_kanComplex (n := 1) (i := 0) (f := f)
      (fun j k hj hk hjk ↦ by
        obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
        exact (src (SSet.Edge.id x)).trans (src e).symm)
    refine ⟨SSet.Edge.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 3) ≫ φ)) ?_ ?_⟩ <;>
      apply SSet.yonedaEquiv.symm.injective <;>
      rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc]
    · refine Eq.trans (congrArg (· ≫ φ)
        (SSet.stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)).symm) ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hφ 2 (by decide))).trans (tgt e))
    · refine Eq.trans (congrArg (· ≫ φ)
        (SSet.stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 0) le_rfl).symm) ?_
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (hφ 1 (by decide))).trans (tgt (SSet.Edge.id x)))
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨e⟩ := ih₁
    obtain ⟨e'⟩ := ih₂
    let f : ∀ (j : Fin 3) (_ : j ≠ 1), (Δ[1] : SSet.{u}) ⟶ X := fun j _ ↦
      if j = 0 then SSet.yonedaEquiv.symm e'.edge else SSet.yonedaEquiv.symm e.edge
    obtain ⟨φ, hφ⟩ := SSet.horn.IsCompatible.exists_lift_of_kanComplex (n := 1) (i := 1) (f := f)
      (fun j k hj hk hjk ↦ by
        obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
        exact (src e').trans (tgt e).symm)
    refine ⟨SSet.Edge.mk (SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3) ≫ φ)) ?_ ?_⟩ <;>
      apply SSet.yonedaEquiv.symm.injective <;>
      rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc]
    · refine Eq.trans (congrArg (· ≫ φ)
        (SSet.stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl).symm) ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hφ 2 (by decide))).trans (src e))
    · refine Eq.trans (congrArg (· ≫ φ)
        (SSet.stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 0) le_rfl)) ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hφ 0 (by decide))).trans (tgt e'))

namespace IsHomotopic

variable {u v w : A ⟶ X}

theorem of_eq (h : u = v) : IsHomotopic u v := h ▸ rfl

theorem symm (h : IsHomotopic u v) : IsHomotopic v u := Eq.symm h

theorem trans (h : IsHomotopic u v) (h' : IsHomotopic v w) : IsHomotopic u w := Eq.trans h h'

theorem of_homotopy (H : A ⊗ Δ[1] ⟶ X) (h₀ : SSet.ι₀ ≫ H = u) (h₁ : SSet.ι₁ ≫ H = v) :
    IsHomotopic u v :=
  π₀_ihomVertex_eq H h₀ h₁

/-- Homotopic maps send a point into one component. -/
theorem π₀_mk_eq (h : IsHomotopic u v) (x : A _⦋0⦌) :
    SSet.π₀.mk (u.app _ x) = SSet.π₀.mk (v.app _ x) := by
  have := congrArg (SSet.mapπ₀ (evalVertex x X)) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, evalVertex_ihomVertex, evalVertex_ihomVertex] at this

theorem precomp (h : IsHomotopic u v) (g : B ⟶ A) : IsHomotopic (g ≫ u) (g ≫ v) := by
  rw [IsHomotopic, ← mapπ₀_pre_ihomVertex, ← mapπ₀_pre_ihomVertex]
  exact congrArg _ h

theorem postcomp (h : IsHomotopic u v) (g : X ⟶ Y) : IsHomotopic (u ≫ g) (v ≫ g) := by
  have key : ∀ u : A ⟶ X, ((ihom A).map g).app _ (ihomVertex u) = ihomVertex (u ≫ g) := fun u ↦ by
    rw [ihomVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
    rfl
  rw [IsHomotopic, ← key, ← key, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk _ (ihomVertex v)]
  exact congrArg _ h

/-- Homotopic maps to a Kan complex are joined by one homotopy. -/
theorem exists_homotopy [SSet.KanComplex X] (h : IsHomotopic u v) :
    ∃ H : A ⊗ Δ[1] ⟶ X, SSet.ι₀ ≫ H = u ∧ SSet.ι₁ ≫ H = v := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq h
  let H : A ⊗ Δ[1] ⟶ X := uncurry (SSet.yonedaEquiv.symm e.edge)
  have hc : ∀ (i : Fin 2) (w : A ⟶ X) (ι : A ⟶ A ⊗ Δ[1]),
      CartesianMonoidalCategory.fst A Δ[0] ≫ ι = A ◁ SSet.stdSimplex.δ i →
      ((ihom A).obj X).δ i e.edge = ihomVertex w → ι ≫ H = w := by
    intro i w ι hι hw
    have hsec : CartesianMonoidalCategory.lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A) ≫
        CartesianMonoidalCategory.fst A Δ[0] = 𝟙 A := CartesianMonoidalCategory.lift_fst _ _
    have hz : CartesianMonoidalCategory.fst A Δ[0] ≫ ι ≫ H =
        CartesianMonoidalCategory.fst A Δ[0] ≫ w := by
      rw [← Category.assoc, hι, ← uncurry_natural_left,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hw, ihomVertex, Equiv.symm_apply_apply,
        uncurry_curry]
    have := congrArg (CartesianMonoidalCategory.lift (𝟙 A)
      (SSet.stdSimplex.isTerminalObj₀.from A) ≫ ·) hz
    simpa only [← Category.assoc, hsec, Category.id_comp] using this
  have δ₁ : SSet.stdSimplex.δ (1 : Fin 2) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) :=
    SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  have δ₀ : SSet.stdSimplex.δ (0 : Fin 2) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) :=
    SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  refine ⟨H, hc 1 u _ ?_ e.src_eq, hc 0 v _ ?_ e.tgt_eq⟩
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [δ₁])
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [δ₀])

end IsHomotopic

/-- A map with a two-sided inverse up to homotopy is a weak equivalence. -/
theorem IsWeakEquivalence.of_isHomotopic {f : X ⟶ Y} {g : Y ⟶ X}
    (h : IsHomotopic (f ≫ g) (𝟙 X)) (k : IsHomotopic (g ≫ f) (𝟙 Y)) : IsWeakEquivalence f := by
  intro Z _
  refine Function.bijective_iff_has_inverse.2
    ⟨SSet.mapπ₀ ((MonoidalClosed.pre g).app Z), ?_, ?_⟩ <;> refine π₀_ihom_induction fun u ↦ ?_
  · rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, ← Category.assoc]
    exact (k.postcomp u).trans (IsHomotopic.of_eq (Category.id_comp u))
  · rw [mapπ₀_pre_ihomVertex, mapπ₀_pre_ihomVertex, ← Category.assoc]
    exact (h.postcomp u).trans (IsHomotopic.of_eq (Category.id_comp u))

/-- The larger of two points of the interval. -/
def intervalMax : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app a := ↾fun x ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ SSet.stdSimplex.asOrderHom x.1 i ⊔ SSet.stdSimplex.asOrderHom x.2 i,
      fun _ _ h ↦ sup_le_sup ((SSet.stdSimplex.asOrderHom x.1).monotone h)
        ((SSet.stdSimplex.asOrderHom x.2).monotone h)⟩)

end Canon

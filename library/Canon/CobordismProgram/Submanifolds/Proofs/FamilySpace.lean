import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GluedKan
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# Spaces of families of members

A class of families says which functions from topological spaces to a type of members are
families; families pull back along continuous maps and glue along finite closed covers.  The
families over the topological simplices form a Kan complex.  For two classes, one smaller than
the other, the inclusion is a weak equivalence when a
larger family whose boundary is small deforms to a small one keeping the boundary small.

## Main definitions

* `CobordismProgram.Submanifolds.FamilyClass`: classes of families.
* `CobordismProgram.Submanifolds.FamilyClass.space`: the Kan complex of families over simplices.
* `CobordismProgram.Submanifolds.FamilyClass.pushHom`: the map given by an operation on members.

## Main results

* `CobordismProgram.Submanifolds.FamilyClass.kanComplex_space`
* `CobordismProgram.Submanifolds.FamilyClass.isWeakEquivalence_inclHom_of_deformation`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set
open CartesianMonoidalCategory (fst snd lift)
open Canon (TopologicalSimplex)

attribute [local instance 10000] FunctorToTypes.monoidalClosed

noncomputable section

namespace CobordismProgram.Submanifolds

/-- A class of families of members: the functions from spaces to members which are families. -/
structure FamilyClass (M : Type) where
  /-- The families. -/
  IsMember {P : Type} [TopologicalSpace P] : (P → M) → Prop
  /-- Families pull back along continuous maps. -/
  comp {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {v : P → M} :
    IsMember v → ∀ φ : C(Q, P), IsMember (v ∘ φ)
  /-- Families glue along finite closed covers. -/
  glue {P ι : Type} [TopologicalSpace P] [Finite ι] {v : P → M} (C : ι → Set P) :
    (∀ j, IsClosed (C j)) → (∀ x, ∃ j, x ∈ C j) → (∀ j, IsMember fun x : C j ↦ v x) → IsMember v

namespace FamilyClass

variable {M N : Type} (F G : FamilyClass M) (H : FamilyClass N)

/-- The families all of whose members satisfy a condition. -/
def sub (p : M → Prop) : FamilyClass M where
  IsMember v := F.IsMember v ∧ ∀ x, p (v x)
  comp hv φ := ⟨F.comp hv.1 φ, fun x ↦ hv.2 (φ x)⟩
  glue C hC hcov hv := ⟨F.glue C hC hcov fun j ↦ (hv j).1, fun x ↦ by
    obtain ⟨j, hj⟩ := hcov x
    exact (hv j).2 ⟨x, hj⟩⟩

/-- A function on the empty space is a family. -/
theorem isMember_of_isEmpty {P : Type} [TopologicalSpace P] [IsEmpty P] (v : P → M) :
    F.IsMember v :=
  F.glue (ι := Empty) (fun j ↦ j.elim) (fun j ↦ j.elim) isEmptyElim fun j ↦ j.elim

/-- The space of families over topological simplices. -/
def space : SSet.{0} where
  obj L := {v : TopologicalSimplex L.unop.len → M // F.IsMember v}
  map α := ↾fun v ↦ ⟨v.1 ∘ TopologicalSimplex.map α.unop, F.comp v.2 _⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (congrFun (congrArg DFunLike.coe (TopologicalSimplex.map_id L.unop)) s)
  map_comp α β := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext <| funext fun s ↦
    congrArg v.1 (congrFun (congrArg DFunLike.coe
      (TopologicalSimplex.map_comp β.unop α.unop)) s)

/-- The pullback of a simplex of the space along a continuous map of topological simplices. -/
def pull {m n : ℕ} (u : C(TopologicalSimplex m, TopologicalSimplex n)) (σ : F.space _⦋n⦌) :
    F.space _⦋m⦌ :=
  ⟨σ.1 ∘ u, F.comp σ.2 u⟩

/-- The families over topological simplices form a Kan complex. -/
theorem kanComplex_space : SSet.KanComplex F.space := by
  refine Canon.kanComplex_of_glue (X := F.space)
    (fun {l} (x : F.space _⦋l⦌) (s : TopologicalSimplex l) ↦
      F.pull (ContinuousMap.const (TopologicalSimplex 0) s) x) ?_ ?_ ?_
  · intro q l g x s
    exact Subtype.ext rfl
  · intro l x y h
    exact Subtype.ext (funext fun s ↦
      congrFun (congrArg Subtype.val (h s)) (stdSimplex.vertex 0))
  intro l l' ι _ C hC hcov r σ _ hov
  choose j hj using hcov
  let v : TopologicalSimplex l' → M := fun x ↦ (σ (j x)).1 (r (j x) ⟨x, hj x⟩)
  have hv : ∀ (i : ι) (x : C i), v x.1 = (σ i).1 (r i x) := fun i x ↦
    congrFun (congrArg Subtype.val (hov (j x.1) i x.1 (hj x.1) x.2)) (stdSimplex.vertex 0)
  have hfam : ∀ i, F.IsMember fun x : C i ↦ v x.1 := fun i ↦ by
    have h := F.comp (σ i).2 (r i)
    rwa [show (fun x : C i ↦ v x.1) = (σ i).1 ∘ r i from funext (hv i)]
  exact ⟨⟨v, F.glue C hC (fun x ↦ ⟨j x, hj x⟩) hfam⟩, fun i x ↦
    Subtype.ext (funext fun _ ↦ hv i x)⟩

/-- The map of spaces given by an operation on members which carries families to families. -/
def pushHom (f : M → N) (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v →
    H.IsMember (f ∘ v)) : F.space ⟶ H.space where
  app _ := ↾fun v ↦ ⟨f ∘ v.1, hf v.1 v.2⟩
  naturality _ _ _ := rfl

variable {F G}

/-- The inclusion of the space of a smaller class of families. -/
def inclHom (h : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember v) :
    F.space ⟶ G.space :=
  F.pushHom G id h

/-- The parameter of a point of the topological interval. -/
def intervalPoint : C(TopologicalSimplex 1, unitInterval) :=
  ⟨fun s ↦ ⟨s.1 1, s.2.1 1, by
    have h := s.2.2
    rw [Fin.sum_univ_two] at h
    linarith [s.2.1 0]⟩,
    Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _⟩

/-- The map of topological simplices of a simplex of a standard simplex. -/
def simplexMap {l : ℕ} {L : SimplexCategoryᵒᵖ} (x : (Δ[l] : SSet.{0}).obj L) :
    C(TopologicalSimplex L.unop.len, TopologicalSimplex l) :=
  TopologicalSimplex.map (SSet.stdSimplex.objEquiv x)

/-- The point of a simplex commutes with maps of simplices. -/
theorem simplexMap_map {k : ℕ} {L L' : SimplexCategoryᵒᵖ} (α : L ⟶ L')
    (x : (Δ[k] : SSet.{0}).obj L) (s : TopologicalSimplex L'.unop.len) :
    simplexMap ((Δ[k] : SSet.{0}).map α x) s =
      simplexMap x (TopologicalSimplex.map α.unop s) :=
  congrFun (congrArg DFunLike.coe
    (TopologicalSimplex.map_comp α.unop (SSet.stdSimplex.objEquiv x))) s

/-- The image of a point under a face has zero coordinates off the face. -/
theorem map_apply_eq_zero {a b : SimplexCategory} (f : a ⟶ b) (s : TopologicalSimplex a.len)
    {j : Fin (b.len + 1)} (hj : ∀ k, f.toOrderHom k ≠ j) :
    (TopologicalSimplex.map f s).1 j = 0 := by
  show FunOnFinite.linearMap ℝ ℝ f.toOrderHom s.1 j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun k hk ↦ absurd (Finset.mem_filter.1 hk).2 (hj k)

/-- The map to the boundary of the topological simplex of a simplex of the boundary. -/
def boundaryMap {l : ℕ} {L : SimplexCategoryᵒᵖ} (x : (∂Δ[l] : SSet.{0}).obj L) :
    C(TopologicalSimplex L.unop.len, {s : TopologicalSimplex l // ∃ j, s.1 j = 0}) :=
  ⟨fun s ↦ ⟨simplexMap x.1 s, by
    obtain ⟨j, hj⟩ := not_forall.1 (show ¬Function.Surjective _ from x.2)
    exact ⟨j, map_apply_eq_zero (SSet.stdSimplex.objEquiv x.1) s fun k hk ↦ hj ⟨k, hk⟩⟩⟩,
    ((simplexMap x.1).continuous).subtype_mk _⟩

/-- A family over a product of a simplex with an interval, as a homotopy. -/
def homotopyOf {l : ℕ} (W : TopologicalSimplex l × unitInterval → M) (hW : G.IsMember W) :
    (Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ G.space where
  app _ := ↾fun z ↦ ⟨W ∘ fun s ↦ (simplexMap z.1 s, intervalPoint (simplexMap z.2 s)),
    G.comp hW ((simplexMap z.1).prodMk (intervalPoint.comp (simplexMap z.2)))⟩
  naturality L L' α := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| funext fun s ↦ by
    exact congrArg W (Prod.ext (simplexMap_map α z.1 s)
      (congrArg intervalPoint (simplexMap_map α z.2 s)))

/-- A simplex of the space takes at a simplex of the standard simplex the values of its top
simplex. -/
theorem app_eq_comp_simplexMap {l : ℕ} (τ : Δ[l] ⟶ G.space) (L : SimplexCategoryᵒᵖ)
    (x : (Δ[l] : SSet.{0}).obj L) :
    (τ.app L x).1 = (SSet.yonedaEquiv τ).1 ∘ simplexMap x := by
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
  have e : τ.app L (SSet.stdSimplex.objEquiv.symm g) = G.space.map g.op (SSet.yonedaEquiv τ) :=
    (congrArg (τ.app L) (SSet.stdSimplex.objEquiv.injective (Category.comp_id g).symm)).trans
      (NatTrans.naturality_apply τ g.op _)
  rw [e, simplexMap, Equiv.apply_symm_apply]
  rfl

/-- A simplex of the larger space whose boundary comes from the smaller one is a family of the
smaller class over the boundary of the topological simplex. -/
theorem isMember_boundary
    (h : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember v) {l : ℕ}
    (σ : (∂Δ[l] : SSet.{0}) ⟶ F.space) (τ : Δ[l] ⟶ G.space)
    (hστ : σ ≫ inclHom h = ∂Δ[l].ι ≫ τ) :
    F.IsMember fun s : {s : TopologicalSimplex l // ∃ j, s.1 j = 0} ↦
      (SSet.yonedaEquiv τ).1 s.1 := by
  let v := (SSet.yonedaEquiv τ).1
  have hσ : ∀ L (x : (∂Δ[l] : SSet.{0}).obj L), (σ.app L x).1 = v ∘ simplexMap x.1 := fun L x ↦
    (congrArg Subtype.val (ConcreteCategory.congr_hom
      (NatTrans.congr_app hστ L) x)).trans (app_eq_comp_simplexMap τ L x.1)
  obtain _ | l := l
  · have : IsEmpty {s : TopologicalSimplex 0 // ∃ j, s.1 j = 0} := ⟨fun ⟨s, j, hj⟩ ↦ by
      have h := s.2.2
      rw [Fin.sum_univ_one, ← Fin.fin_one_eq_zero j, hj] at h
      exact zero_ne_one h⟩
    exact F.isMember_of_isEmpty _
  refine F.glue (fun j ↦ {s | s.1.1 j = 0})
    (fun j ↦ isClosed_eq ((continuous_apply j).comp
      (continuous_subtype_val.comp continuous_subtype_val)) continuous_const)
    (fun s ↦ s.2) fun j ↦ ?_
  let x : (∂Δ[l + 1] : SSet.{0}).obj (op ⦋l⦌) :=
    ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j), fun hsurj ↦ by
      obtain ⟨k, hk⟩ := hsurj j
      exact Fin.succAbove_ne j k hk⟩
  let T : Set {s : TopologicalSimplex (l + 1) // ∃ j, s.1 j = 0} := {s | s.1.1 j = 0}
  have hc : Continuous fun s : T ↦ fun k ↦ s.1.1.1 (j.succAbove k) :=
    continuous_pi fun k ↦ (continuous_apply (j.succAbove k)).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hmem : ∀ s : T, (fun k ↦ s.1.1.1 (j.succAbove k)) ∈ stdSimplex ℝ (Fin (l + 1)) := fun s ↦
    ⟨fun k ↦ s.1.1.2.1 _, by
      have h := s.1.1.2.2
      rwa [Fin.sum_univ_succAbove _ j, show s.1.1.1 j = 0 from s.2, zero_add] at h⟩
  let φ : C(T, TopologicalSimplex l) := ⟨fun s ↦ ⟨_, hmem s⟩, hc.subtype_mk hmem⟩
  have hφ : ∀ s, simplexMap x.1 (φ s) = s.1.1 := fun s ↦ by
    refine Subtype.ext ?_
    show (TopologicalSimplex.map (SimplexCategory.δ j) (φ s)).1 = s.1.1.1
    rw [TopologicalSimplex.map_δ_apply]
    conv_rhs => rw [← Fin.insertNth_self_removeNth j s.1.1.1, show s.1.1.1 j = 0 from s.2]
    rfl
  have := F.comp (σ.app _ x).2 φ
  rwa [hσ, show (v ∘ simplexMap x.1) ∘ φ = fun s ↦ v s.1.1 from
    funext fun s ↦ congrArg v (hφ s)] at this

/-- A deformation of a family of the larger class over a simplex into the smaller class, keeping
the boundary there, deforms a lifting problem of the inclusion to one with a solution. -/
theorem exists_deformedLift
    (h : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember v) {l : ℕ}
    (σ : (∂Δ[l] : SSet.{0}) ⟶ F.space) (τ : Δ[l] ⟶ G.space)
    (hστ : σ ≫ inclHom h = ∂Δ[l].ι ≫ τ) (W : TopologicalSimplex l × unitInterval → M)
    (hW : G.IsMember W) (hW₀ : ∀ s, W (s, 0) = (SSet.yonedaEquiv τ).1 s)
    (hW₁ : F.IsMember fun s ↦ W (s, 1))
    (hWb : F.IsMember fun z : {s : TopologicalSimplex l // ∃ j, s.1 j = 0} × unitInterval ↦
      W (z.1.1, z.2)) :
    ∃ (L : Δ[l] ⟶ F.space) (H : Δ[l] ⊗ Δ[1] ⟶ G.space)
      (S : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ F.space),
      SSet.ι₀ ≫ S = σ ∧ SSet.ι₁ ≫ S = ∂Δ[l].ι ≫ L ∧ SSet.ι₀ ≫ H = τ ∧
        SSet.ι₁ ≫ H = L ≫ inclHom h ∧ ∂Δ[l].ι ▷ Δ[1] ≫ H = S ≫ inclHom h := by
  let v := (SSet.yonedaEquiv τ).1
  have hτ := app_eq_comp_simplexMap τ
  have hσ : ∀ L (x : (∂Δ[l] : SSet.{0}).obj L), (σ.app L x).1 = v ∘ simplexMap x.1 := fun L x ↦
    (congrArg Subtype.val (ConcreteCategory.congr_hom
      (NatTrans.congr_app hστ L) x)).trans (hτ L x.1)
  let S : (∂Δ[l] : SSet.{0}) ⊗ Δ[1] ⟶ F.space :=
    { app := fun _ ↦ ↾fun z ↦ ⟨W ∘ fun s ↦ (simplexMap z.1.1 s, intervalPoint (simplexMap z.2 s)),
        F.comp hWb ((boundaryMap z.1).prodMk (intervalPoint.comp (simplexMap z.2)))⟩
      naturality := fun L L' α ↦ ConcreteCategory.hom_ext _ _ fun z ↦ (Subtype.ext
        (funext fun s ↦ congrArg W (Prod.ext (simplexMap_map α z.1.1 s)
          (congrArg intervalPoint (simplexMap_map α z.2 s))))) }
  have hconst : ∀ (L : SimplexCategoryᵒᵖ) (j : Fin 2) k,
      (SSet.stdSimplex.objEquiv (SSet.stdSimplex.const 1 j L :
        (Δ[1] : SSet.{0}).obj L)).toOrderHom k = j := fun L j k ↦ rfl
  have e₁ : ∀ L, ∀ s, intervalPoint (simplexMap
      (SSet.stdSimplex.const 1 1 L : (Δ[1] : SSet.{0}).obj L) s) = 1 := fun L s ↦ by
    refine Subtype.ext ?_
    show (TopologicalSimplex.map (SSet.stdSimplex.objEquiv
      (SSet.stdSimplex.const 1 1 L : (Δ[1] : SSet.{0}).obj L)) s).1 1 = 1
    have h := (TopologicalSimplex.map (SSet.stdSimplex.objEquiv
      (SSet.stdSimplex.const 1 1 L : (Δ[1] : SSet.{0}).obj L)) s).2.2
    rw [Fin.sum_univ_two, map_apply_eq_zero _ s (j := (0 : Fin 2)) (fun k hk ↦
      absurd ((hconst L 1 k).symm.trans hk) one_ne_zero), zero_add] at h
    exact h
  have e₀ : ∀ L, ∀ s, intervalPoint (simplexMap
      (SSet.stdSimplex.const 1 0 L : (Δ[1] : SSet.{0}).obj L) s) = 0 := fun L s ↦ by
    refine Subtype.ext ?_
    exact map_apply_eq_zero _ s (j := (1 : Fin 2)) fun k hk ↦
      absurd ((hconst L 0 k).symm.trans hk) zero_ne_one
  refine ⟨SSet.yonedaEquiv.symm ⟨_, hW₁⟩, homotopyOf W hW, S, ?_, ?_, ?_, ?_, ?_⟩
  · ext L x
    refine Subtype.ext (Eq.trans ?_ (hσ L x).symm)
    exact funext fun s ↦ (congrArg (fun t ↦ W (simplexMap x.1 s, t)) (e₀ L s)).trans (hW₀ _)
  · ext L x
    exact Subtype.ext (funext fun s ↦ congrArg (fun t ↦ W (simplexMap x.1 s, t)) (e₁ L s))
  · ext L x
    refine Subtype.ext (Eq.trans ?_ (hτ L x).symm)
    exact funext fun s ↦ (congrArg (fun t ↦ W (simplexMap x s, t)) (e₀ L s)).trans (hW₀ _)
  · ext L x
    exact Subtype.ext (funext fun s ↦ congrArg (fun t ↦ W (simplexMap x s, t)) (e₁ L s))
  · rfl

/-- The inclusion is a weak equivalence when every family of the larger class over a simplex
with boundary in the smaller deforms to one of the smaller, keeping the boundary there. -/
theorem isWeakEquivalence_inclHom_of_deformation
    (h : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember v)
    (hdef : ∀ (l : ℕ) (v : TopologicalSimplex l → M), G.IsMember v →
      F.IsMember (fun s : {s : TopologicalSimplex l // ∃ j, s.1 j = 0} ↦ v s.1) →
      ∃ W : TopologicalSimplex l × unitInterval → M, G.IsMember W ∧ (∀ s, W (s, 0) = v s) ∧
        F.IsMember (fun s ↦ W (s, 1)) ∧
        F.IsMember (fun z : {s : TopologicalSimplex l // ∃ j, s.1 j = 0} × unitInterval ↦
          W (z.1.1, z.2))) :
    Canon.IsWeakEquivalence (inclHom h) := by
  have := F.kanComplex_space
  have := G.kanComplex_space
  refine Canon.isWeakEquivalence_of_deformed_lifts (inclHom h) (fst _ _) (fst _ _)
    (by simp [SSet.ι₀]) (by simp [SSet.ι₀]) rfl fun l σ τ hστ ↦ ?_
  obtain ⟨W, hW, hW₀, hW₁, hWb⟩ :=
    hdef l _ (SSet.yonedaEquiv τ).2 (isMember_boundary h σ τ hστ)
  simpa [SSet.ι₁] using exists_deformedLift h σ τ hστ W hW hW₀ hW₁ hWb

end FamilyClass

end CobordismProgram.Submanifolds

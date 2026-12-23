import Canon.AlgebraicTopology.Quasicategory.Operad.UnitObject
import Canon.Lemmas.ComplementaryLemmas.UnitObject.Associative
import Canon.Lemmas.ComplementaryLemmas.UnitObject.CoCartesian

/-!
# Tests for unit objects of a fibration of ∞-operads

Symmetric monoidal ∞-categories have unit objects: a coCartesian edge out of an object over `⟨0⟩`
exhibits one. For the identity of an ∞-operad every edge out of an object over `⟨0⟩` does. The
associative ∞-operad has no unit object over the commutative one.
-/

namespace OperadUnitObjectSanity

universe u

open CategoryTheory Simplicial Opposite SSet ComplementaryLemmas.UnitObject

variable {C O : SSet.{u}}

/-- In an `O`-monoidal ∞-category a coCartesian edge out of an object over `⟨0⟩` exhibits its target as
a unit object. -/
theorem isUnitEdge_of_isCocartesianEdge {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O}
    (hp : IsOMonoidal pO p) {f : C _⦋1⦌} (hf : IsCocartesianEdge p f)
    (h₀ : pO.app _ (p.app _ (C.δ 1 f)) = finStarVertex 0) : IsUnitEdge pO p f := by
  obtain ⟨k, hk, hk'⟩ := exists_isOperadicColimitDiagram_of_isCocartesianEdge hp hf h₀
  exact ⟨h₀, k, ⟨coneEdge, δ_one_coneEdge, δ_zero_coneEdge⟩, hk, hk'⟩

/-- An `O`-monoidal ∞-category over a unital ∞-operad has unit objects. -/
theorem hasUnitObjects_of_isOMonoidal {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O}
    (hp : IsOMonoidal pO p) (hO : IsUnitalOperad pO) : HasUnitObjects pO p := fun X => by
  obtain ⟨f, h₀, hX, hf⟩ := exists_isCocartesianEdge_of_isUnitalOperad hp hO X
  exact ⟨f, hX, isUnitEdge_of_isCocartesianEdge hp hf h₀⟩

/-- Symmetric monoidal ∞-categories have unit objects. -/
theorem hasUnitObjects_of_isOMonoidal_id {p : C ⟶ finPointedNerve.{u}}
    (hp : IsOMonoidal (𝟙 _) p) : HasUnitObjects (𝟙 _) p := fun X => by
  obtain ⟨⟨F⟩, rfl⟩ : ∃ F, F = X := ⟨X, rfl⟩
  obtain ⟨n, rfl⟩ := ComposableArrows.mk₀_surjective F
  obtain ⟨c, -, hc, -⟩ := hp.totalOperad.2.2.2 0 Fin.elim0 fun i => i.elim0
  let e : finPointedNerve.{u} _⦋1⦌ := finStarEdge (n := (n : ℕ)) (FinPointed.ofPartial Fin.elim0)
  have he : finPointedNerve.δ 1 e = finStarVertex 0 := ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  obtain ⟨f, hf, hpf, hf'⟩ := hp.cocartesian.2 c e (he.trans hc.symm)
  refine ⟨f, ?_, isUnitEdge_of_isCocartesianEdge hp hf' (hf.symm ▸ hc)⟩
  rw [δ_naturality_apply, hpf]
  exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- An edge of `N(Fin∗)` out of `⟨0⟩` is active. -/
theorem isActive_of_source_zero {e : finPointedNerve.{u} _⦋1⦌}
    (h : finPointedNerve.δ 1 e = finStarVertex 0) : FinPointed.IsActive e.down.hom := by
  rintro (_ | i) -
  · rfl
  · have hc : e.down.left = FinPointed.of 0 :=
      congrArg (fun a : finPointedNerve.{u} _⦋0⦌ => (a.down.obj 0 : FinPointed)) h
    obtain ⟨k, hk⟩ := i
    rw [hc] at hk
    exact (Nat.not_lt_zero k hk).elim

/-- For the identity every diagram is a weak operadic colimit diagram: the given map is the lift. -/
theorem isWeakOperadicColimit_id {K : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (k : rightCone K ⟶ (activeSubcategory (𝟙 O ≫ pO) : SSet.{u})) :
    IsWeakOperadicColimit pO (𝟙 O) k := by
  intro n a g _ _ hg
  have hle : Subcomplex.range (g ≫ (activeSubcategory pO).ι) ≤ activeSubcategory (𝟙 O ≫ pO) := by
    rw [Category.id_comp]
    rintro _ _ ⟨x, rfl⟩
    exact (g.app _ x).2
  refine ⟨Subcomplex.lift _ hle, ?_, ?_⟩
  · rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, hg, Category.comp_id]
  · rw [Category.comp_id, Subcomplex.lift_ι]

/-- For the identity of an ∞-operad an edge exhibits a unit object exactly when it starts over
`⟨0⟩`. -/
theorem isUnitEdge_id_iff (pO : O ⟶ finPointedNerve.{u}) (f : O _⦋1⦌) :
    IsUnitEdge pO (𝟙 O) f ↔ pO.app _ (O.δ 1 f) = finStarVertex 0 := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hf : IsActiveOver (𝟙 O ≫ pO) f :=
    isActive_of_source_zero ((δ_naturality_apply pO 1 f).symm.trans h)
  obtain ⟨k, hk⟩ := exists_app_coneEdge_eq f hf
  exact ⟨k, ⟨coneEdge, δ_one_coneEdge, δ_zero_coneEdge⟩, hk,
    fun _ T _ => isWeakOperadicColimit_id pO (k ≫ T)⟩

/-- The commutative ∞-operad has unit objects over itself: there is a map from `⟨0⟩` to every `⟨n⟩`. -/
theorem hasUnitObjects_id : HasUnitObjects (𝟙 finPointedNerve.{u}) (𝟙 _) := by
  intro X
  obtain ⟨⟨F⟩, rfl⟩ : ∃ F, F = X := ⟨X, rfl⟩
  obtain ⟨n, rfl⟩ := ComposableArrows.mk₀_surjective F
  refine ⟨finStarEdge (n := (n : ℕ)) (FinPointed.ofPartial Fin.elim0), ?_,
    (isUnitEdge_id_iff _ _).2 ?_⟩
  · exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  · exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)

/-- For the identity an edge out of an object over `⟨0⟩` exhibits its target as a unit object,
component by component. -/
theorem exhibitsUnitObject_id {pO : O ⟶ finPointedNerve.{u}} {f : O _⦋1⦌}
    (h : pO.app _ (O.δ 1 f) = finStarVertex 0) : ExhibitsUnitObject pO (𝟙 O) f := by
  refine fun s hs _ _ => (isUnitEdge_id_iff _ _).2 ?_
  rw [← h, ← hs]
  exact congrArg (pO.app _) (O.δ_comp_δ_apply (i := 1) (j := 1) le_rfl s).symm

/-- An object over `⟨1⟩` is its own only component: an edge that exhibits it as a unit object component
by component exhibits it as a unit object. -/
theorem isUnitEdge_of_exhibitsUnitObject {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O} {f : C _⦋1⦌}
    (h : ExhibitsUnitObject pO p f) (hi : IsInertOver (p ≫ pO) (C.σ 0 (C.δ 0 f)))
    (hf : pO.app _ (p.app _ (C.δ 0 f)) = finStarVertex 1) : IsUnitEdge pO p f := by
  have h0 : C.δ 0 (C.σ 1 f) = C.σ 0 (C.δ 0 f) := C.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl f
  rw [← C.δ_comp_σ_self_apply 1 f]
  refine h (C.σ 1 f) (C.δ_comp_σ_succ_apply 1 f) (h0 ▸ hi) ?_
  rw [h0]
  exact (congrArg (fun x => pO.app _ (p.app _ x)) (C.δ_comp_σ_self_apply 0 (C.δ 0 f))).trans hf

/-- No edge exhibits a unit object if nothing lies over `⟨0⟩`. -/
theorem not_hasUnitObjects_const :
    ¬HasUnitObjects (𝟙 finPointedNerve.{u})
      (yonedaEquiv.symm (finStarVertex 1) : Δ[0] ⟶ finPointedNerve.{u}) := by
  intro h
  obtain ⟨f, h1, hf, -⟩ := h (finStarVertex 1)
  rw [show Δ[0].δ 1 f = Δ[0].δ 0 f from
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)] at hf
  have := h1.symm.trans hf
  exact absurd (show (1 : ℕ) = 0 from congrArg (fun x => x.down.obj 0) this) one_ne_zero

/-- The associative ∞-operad has no unit object over the commutative one: an edge from an object over
`⟨0⟩` to one over `⟨1⟩` exhibits no unit object, as a map out of the sum with a further letter has to
say on which side the letter stands. -/
theorem not_isUnitEdge_assProj (f : assNerve.{u} _⦋1⦌)
    (hf : assProj.app _ (assNerve.δ 0 f) = finStarVertex 1) : ¬IsUnitEdge (𝟙 _) assProj f := by
  rintro ⟨h0, k, e, rfl, hk⟩
  have key (i : Fin 2) (x) (hx : (rightCone Δ[0]).δ i e.edge = x) :
      (activeSubcategory (assProj.{u} ≫ 𝟙 _)).ι.app _ (k.app _ x) =
        assNerve.δ i (k.app _ e.edge).1 := by
    rw [← hx, δ_naturality_apply, δ_naturality_apply]
    rfl
  refine not_isOperadicColimitDiagram_assProj k ?_ ?_ hk
  · rw [key 1 _ e.src_eq]
    exact h0
  · rw [key 0 _ e.tgt_eq]
    exact hf

/-- Identities of the associative ∞-operad are inert. -/
theorem isInertOver_degenerate (x : assNerve.{u} _⦋0⦌) :
    IsInertOver (assProj.{u} ≫ 𝟙 _) (assNerve.σ 0 x) := by
  obtain ⟨⟨F⟩, rfl⟩ : ∃ F, F = x := ⟨x, rfl⟩
  obtain ⟨m, rfl⟩ := ComposableArrows.mk₀_surjective F
  have hm : FinPointed.inert (Ass.toFinPointed.map (𝟙 m)) := fun j => ⟨some j, rfl, fun _ h => h⟩
  have h : assNerve.{u}.σ 0 ⟨ComposableArrows.mk₀ m⟩ = ⟨ComposableArrows.mk₁ (𝟙 m)⟩ :=
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [h]
  exact ⟨hm, isCocartesianEdge_uliftFunctor_nerveMap Ass.toFinPointed _ (isCoCartesian_of_inert _ hm)⟩

/-- Nor does such an edge exhibit its target as a unit object, component by component: the target is
its own only component. -/
theorem not_exhibitsUnitObject_assProj (f : assNerve.{u} _⦋1⦌)
    (hf : assProj.app _ (assNerve.δ 0 f) = finStarVertex 1) :
    ¬ExhibitsUnitObject (𝟙 _) assProj f := fun h =>
  not_isUnitEdge_assProj f hf (isUnitEdge_of_exhibitsUnitObject h (isInertOver_degenerate _) hf)

/-- So the associative ∞-operad has no unit objects over the commutative one. -/
theorem not_hasUnitObjects_assProj : ¬HasUnitObjects (𝟙 _) assProj.{u} := fun h => by
  obtain ⟨f, h1, hf⟩ := h (finStarVertex 1)
  exact not_isUnitEdge_assProj f h1 hf

end OperadUnitObjectSanity

import Canon.AlgebraicGeometry.Surface.Enriques
import Mathlib.Algebra.Field.ZMod

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace AlgebraicGeometry

/-- A scheme with a morphism to the empty scheme is empty. -/
theorem isEmpty_of_hom_empty {X : Scheme.{u}} (g : X ⟶ ∅) : IsEmpty X :=
  ⟨fun x => isEmptyElim (g x)⟩

/-- Degenerate case: the empty scheme, with the identity involution, is a `ℤ/2`-torsor over the
empty scheme. -/
theorem isZModTwoTorsor_empty : Scheme.Hom.IsZModTwoTorsor (𝟙 (∅ : Scheme.{u})) (𝟙 ∅) where
  comp_eq := Category.id_comp _
  involutive := Category.id_comp _
  etale := inferInstance
  surjective := inferInstance
  isIso := by
    have : IsEmpty ↥(pullback (𝟙 (∅ : Scheme.{u})) (𝟙 (∅ : Scheme.{u}))) :=
      isEmpty_of_hom_empty (pullback.fst _ _)
    infer_instance

/-- Non-instance: the action of a `ℤ/2`-torsor is free, so a torsor whose involution is the
identity lives over the empty scheme. -/
theorem Scheme.Hom.IsZModTwoTorsor.isEmpty_of_eq_id {P X : Scheme.{u}} {π : P ⟶ X}
    (h : π.IsZModTwoTorsor (𝟙 P)) : IsEmpty X := by
  let φ : P ⨿ P ⟶ pullback π π :=
    coprod.desc (pullback.lift (𝟙 P) (𝟙 P) rfl) (pullback.lift (𝟙 P) (𝟙 P) rfl)
  have : IsIso φ := h.isIso
  have h1 : (coprod.inl : P ⟶ P ⨿ P) ≫ φ = coprod.inr ≫ φ :=
    (coprod.inl_desc _ _).trans (coprod.inr_desc _ _).symm
  have hinl : (coprod.inl : P ⟶ P ⨿ P) = coprod.inr := (cancel_mono φ).mp h1
  have hP : IsEmpty P := ⟨fun x => by
    have hx : (coprod.inl : P ⟶ P ⨿ P) x = (coprod.inr : P ⟶ P ⨿ P) x := by rw [hinl]
    simp at hx⟩
  refine ⟨fun x => ?_⟩
  obtain ⟨y, -⟩ := h.surjective.surj x
  exact isEmptyElim y

/-- Degenerate case: the identity of the empty scheme is singular (the empty torsor, vacuously
geometrically connected over a base with no points). -/
theorem isSingularEnriques_id_empty : Scheme.Hom.IsSingularEnriques (𝟙 (∅ : Scheme.{u})) :=
  ⟨∅, 𝟙 ∅, 𝟙 ∅, isZModTwoTorsor_empty,
    ⟨fun K _ y _ _ _ _ => isEmptyElim (y (IsLocalRing.closedPoint K))⟩⟩

/-- Non-instance: `Spec K` over itself, `K` a field, is not singular. A `ℤ/2`-torsor `P` over
`Spec K` geometrically connected over `K` is connected, so `P ⨿ P ≅ P ×_K P` is connected, while
the disjoint union of two nonempty schemes is not. -/
theorem not_isSingularEnriques_id_spec (K : Type u) [Field K] :
    ¬ Scheme.Hom.IsSingularEnriques (𝟙 (Spec (.of K))) := by
  rintro ⟨P, π, σ, h, hc⟩
  rw [Category.comp_id] at hc
  have := h.etale
  let φ : P ⨿ P ⟶ pullback π π := coprod.desc (pullback.lift (𝟙 P) (𝟙 P) rfl)
    (pullback.lift (𝟙 P) σ (by rw [Category.id_comp, h.comp_eq]))
  have : IsIso φ := h.isIso
  have : ConnectedSpace P := GeometricallyConnected.connectedSpace_of_subsingleton π
  have hPP : ConnectedSpace (P ⨿ P : Scheme.{u}) :=
    φ.homeomorph.connectedSpace_iff.mpr inferInstance
  have hS : ConnectedSpace (P ⊕ P) := (coprodMk P P).connectedSpace_iff.mpr hPP
  obtain ⟨x⟩ := (inferInstance : Nonempty P)
  rcases isClopen_iff.mp (isClopen_range_inl (X := P) (Y := P)) with h0 | h1
  · exact (Set.eq_empty_iff_forall_notMem.mp h0 (Sum.inl x)) ⟨x, rfl⟩
  · obtain ⟨y, hy⟩ : Sum.inr x ∈ Set.range (Sum.inl : P → P ⊕ P) := h1 ▸ Set.mem_univ _
    exact Sum.inl_ne_inr hy

/-- Singularity is decided both ways on points: the empty scheme is singular
(vacuously), `Spec 𝔽_2` is not. -/
theorem isSingularEnriques_test :
    Scheme.Hom.IsSingularEnriques (𝟙 (∅ : Scheme.{0})) ∧
      ¬ Scheme.Hom.IsSingularEnriques (𝟙 (Spec (.of (ZMod 2)))) :=
  ⟨isSingularEnriques_id_empty, not_isSingularEnriques_id_spec (ZMod 2)⟩

/-- Degenerate case: over the empty scheme the pushout of the empty torsor along the unit of the
trivial group is the empty scheme. -/
theorem nonempty_pushout_empty :
    Nonempty (Scheme.Hom.IsZModTwoTorsor.Pushout isZModTwoTorsor_empty.{0} (𝟙 ∅)
      (𝟙_ (Over (∅ : Scheme.{0}))) (𝟙 _)) := by
  let Q := pullback (𝟙 (∅ : Scheme.{0}) ≫ 𝟙 ∅) (𝟙_ (Over (∅ : Scheme.{0}))).hom
  have : IsEmpty Q := isEmpty_of_hom_empty (pullback.fst _ _)
  let q : Q ⟶ ∅ := pullback.fst _ _ ≫ 𝟙 ∅
  have : IsEmpty ↥(pullback q q) := isEmpty_of_hom_empty (pullback.fst q q ≫ q)
  exact ⟨⟨∅, 𝟙 ∅, q, rfl, ⟨isInitialOfIsEmpty.hom_ext _ _, isInitialOfIsEmpty.hom_ext _ _,
    inferInstance, inferInstance, inferInstance⟩⟩⟩

/-- The pushout is along a homomorphism out of `ℤ/2`: on the image of `P ×_B E ⟶ E`,
translation by `t = η(1)` twice is the identity (`t · t · e = e`). -/
theorem Scheme.Hom.IsZModTwoTorsor.Pushout.snd_translate_translate {X B P : Scheme.{u}}
    {π : P ⟶ X} {σ : P ⟶ P} {h : π.IsZModTwoTorsor σ} {f : X ⟶ B} {E : Over B} [GrpObj E]
    {t : 𝟙_ (Over B) ⟶ E} (D : h.Pushout f E t) :
    pullback.snd (π ≫ f) E.hom ≫ (lift (toUnit E ≫ t) (𝟙 E) ≫ μ).left ≫
      (lift (toUnit E ≫ t) (𝟙 E) ≫ μ).left = pullback.snd (π ≫ f) E.hom := by
  have := congrArg (· ≫ pullback.snd (π ≫ f) E.hom) D.isZModTwoTorsor.involutive
  simp only [Category.assoc, Category.id_comp, pullback.map, pullback.lift_snd,
    pullback.lift_snd_assoc] at this
  exact this

end AlgebraicGeometry

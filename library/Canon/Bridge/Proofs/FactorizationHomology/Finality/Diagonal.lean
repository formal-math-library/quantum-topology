import Canon.Bridge.Proofs.FactorizationHomology.Finality.Pullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalOverBase

/-!
# Siftedness along changes of the base

Cocones under two vertices can be replaced, one at a time, by any weakly equivalent ones over the
base.  So the diagonal property of a right fibration holds at all pairs of vertices as soon as it
holds at their images under a map which is an equivalence on spaces of maps and essentially
surjective, and it then passes to and from the pullback along that map.

## Main results

* `SSet.baseChange.isWeakEquivalence_map_mapAlong`
* `SSet.IsDiagonalEquivalence.iff_of_final`
* `SSet.isDiagonalEquivalence_baseChange_iff`
* `SSet.IsDiagonalEquivalence.isSifted_of_rightFibration`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {Sb S : SSet.{u}}

namespace baseChange

variable {W W' V V' B : SSet.{u}}

/-- Two successive base changes commute. -/
noncomputable def swap (ω : W ⟶ S) (ω' : V ⟶ S) (π : B ⟶ S) :
    (complex ω ((complex ω' π).ι ≫ fst _ _ ≫ π) : SSet.{u}) ⟶
      (complex ω' ((complex ω π).ι ≫ fst _ _ ≫ π) : SSet.{u}) where
  app _ := ↾fun z ↦ ⟨(⟨(z.1.1.1.1, z.1.2), z.2⟩, z.1.1.1.2), z.1.1.2⟩
  naturality _ _ _ := rfl

instance isIso_swap (ω : W ⟶ S) (ω' : V ⟶ S) (π : B ⟶ S) : IsIso (swap ω ω' π) :=
  ⟨swap ω' ω π, rfl, rfl⟩

/-- The projection of a base change, moved along a map over the base. -/
theorem mapAlong_fst {ω : W ⟶ S} {ω' : W' ⟶ S} (φ : W ⟶ W') (hφ : φ ≫ ω' = ω) (π : B ⟶ S) :
    mapAlong φ hφ π ≫ (complex ω' π).ι ≫ fst _ _ ≫ π = (complex ω π).ι ≫ fst _ _ ≫ π :=
  rfl

/-- A map over the base giving weak equivalences of all base changes also does so inside a
further base change. -/
theorem isWeakEquivalence_map_mapAlong (χ : V ⟶ S) {ω : W ⟶ S} {ω' : W' ⟶ S} (φ : W ⟶ W')
    (hφ : φ ≫ ω' = ω)
    (h : ∀ {K : SSet.{u}} (π : K ⟶ S), Canon.IsWeakEquivalence (mapAlong φ hφ π)) (π : B ⟶ S) :
    Canon.IsWeakEquivalence (map χ (mapAlong φ hφ π) (mapAlong_fst φ hφ π)) := by
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.IsWeakEquivalence.of_isIso (swap χ ω' π))).1 ?_
  have e : map χ (mapAlong φ hφ π) (mapAlong_fst φ hφ π) ≫ swap χ ω' π =
      swap χ ω π ≫ mapAlong φ hφ ((complex χ π).ι ≫ fst _ _ ≫ π) := rfl
  refine (congrArg Canon.IsWeakEquivalence e).mpr ?_
  exact (Canon.IsWeakEquivalence.of_isIso _).comp (h _)

/-- Replacing the cocones under two vertices by weakly equivalent ones over the base does not
change whether the map to the product of the base changes is a weak equivalence. -/
theorem isWeakEquivalence_diagonalMap_iff {a b a' b' : (Δ[0] : SSet.{u}) ⟶ S}
    (φ : coconeSpace_o a ⟶ coconeSpace_o a') (hφ : φ ≫ coconeSpace_o.apex a' = coconeSpace_o.apex a)
    (φw : ∀ {K : SSet.{u}} (π : K ⟶ S), Canon.IsWeakEquivalence (mapAlong φ hφ π))
    (ψ : coconeSpace_o b ⟶ coconeSpace_o b') (hψ : ψ ≫ coconeSpace_o.apex b' = coconeSpace_o.apex b)
    (ψw : ∀ {K : SSet.{u}} (π : K ⟶ S), Canon.IsWeakEquivalence (mapAlong ψ hψ π))
    (π : B ⟶ S) :
    Canon.IsWeakEquivalence (diagonalMap a b π) ↔
      Canon.IsWeakEquivalence (diagonalMap a' b' π) := by
  let T : (both a b π : SSet.{u}) ⟶ (both a' b' π : SSet.{u}) :=
    mapAlong φ hφ _ ≫ map (coconeSpace_o.apex a') (mapAlong ψ hψ π) (mapAlong_fst ψ hψ π)
  have hT : Canon.IsWeakEquivalence T :=
    (φw _).comp (isWeakEquivalence_map_mapAlong _ ψ hψ ψw π)
  have e : T ≫ diagonalMap a' b' π =
      diagonalMap a b π ≫ (mapAlong φ hφ π ⊗ₘ mapAlong ψ hψ π) := rfl
  have hw : Canon.IsWeakEquivalence (mapAlong φ hφ π ⊗ₘ mapAlong ψ hψ π) :=
    (φw π).tensorHom (ψw π)
  rw [← Canon.IsWeakEquivalence.comp_iff_left hw, ← Canon.IsWeakEquivalence.comp_iff_right hT]
  exact Iff.of_eq (congrArg Canon.IsWeakEquivalence e).symm

end baseChange

/-- The property passes both ways along maps final over the base. -/
theorem IsDiagonalEquivalence.iff_of_final {K E : SSet.{u}} {p : K ⟶ S} [Quasicategory S]
    (hp : IsRightFibration_o p) (v : E ⟶ K) (hv : ∀ s : (Δ[0] : SSet.{u}) ⟶ S,
      Canon.IsWeakEquivalence (baseChange.map (coconeSpace_o.apex s) (π := v ≫ p) v rfl)) :
    IsDiagonalEquivalence (v ≫ p) ↔ IsDiagonalEquivalence p :=
  ⟨IsDiagonalEquivalence.of_final hp v hv, fun h a b ↦ by
    refine (Canon.IsWeakEquivalence.comp_iff_left ((hv a).tensorHom (hv b))).1 ?_
    rw [← baseChange.bothMap_diagonalMap]
    exact (baseChange.isWeakEquivalence_bothMap a b hp v hv).comp (h a b)⟩

section

variable [Quasicategory Sb] [Quasicategory S] {f : Sb ⟶ S} (hf : IsHomEquivalence f)

include hf in
/-- At the images of two vertices the property is that of the base over them. -/
theorem isWeakEquivalence_diagonalMap_comp_iff {X : SSet.{u}} (π : X ⟶ Sb)
    (a b : (Δ[0] : SSet.{u}) ⟶ Sb) :
    Canon.IsWeakEquivalence (baseChange.diagonalMap (a ≫ f) (b ≫ f) (π ≫ f)) ↔
      Canon.IsWeakEquivalence (baseChange.diagonalMap a b π) := by
  let ω : ∀ c : (Δ[0] : SSet.{u}) ⟶ Sb,
      (baseChange.complex (coconeSpace_o.apex (c ≫ f)) f : SSet.{u}) ⟶ Sb := fun c ↦
    (baseChange.complex (coconeSpace_o.apex (c ≫ f)) f).ι ≫ fst _ _
  have hw : ∀ (c : (Δ[0] : SSet.{u}) ⟶ Sb) {K : SSet.{u}} (ρ : K ⟶ Sb),
      Canon.IsWeakEquivalence (baseChange.mapAlong (coconeSpace_o.underMap f c)
        (coconeSpace_o.underMap_fst f c) ρ) := fun c K ρ ↦
    baseChange.isWeakEquivalence_mapAlong _ _ (baseChange.preservesRightAnodyne_apex c)
      (.pullback (baseChange.preservesRightAnodyne_apex _) f)
      (coconeSpace_o.isWeakEquivalence_mapAlong_underMap c hf) ρ
  let m : ∀ c : (Δ[0] : SSet.{u}) ⟶ Sb,
      (baseChange.complex (coconeSpace_o.apex c) π : SSet.{u}) ⟶
        (baseChange.complex (coconeSpace_o.apex (c ≫ f)) (π ≫ f) : SSet.{u}) := fun c ↦
    baseChange.mapAlong (coconeSpace_o.underMap f c) (coconeSpace_o.underMap_fst f c) π ≫
      baseChange.assoc (coconeSpace_o.apex (c ≫ f)) f π
  have hm : ∀ c, Canon.IsWeakEquivalence (m c) := fun c ↦
    (hw c π).comp (Canon.IsWeakEquivalence.of_isIso _)
  let ρ := (baseChange.complex (ω b) π).ι ≫ fst _ _ ≫ π
  let R : (baseChange.both a b π : SSet.{u}) ⟶
      (baseChange.both (a ≫ f) (b ≫ f) (π ≫ f) : SSet.{u}) :=
    baseChange.mapAlong (coconeSpace_o.underMap f a) (coconeSpace_o.underMap_fst f a) _ ≫
      baseChange.map (ω a) (π' := ρ)
        (baseChange.mapAlong (coconeSpace_o.underMap f b) (coconeSpace_o.underMap_fst f b) π)
        (baseChange.mapAlong_fst _ _ π) ≫
      baseChange.assoc (coconeSpace_o.apex (a ≫ f)) f ρ ≫
      baseChange.map (coconeSpace_o.apex (a ≫ f))
        (baseChange.assoc (coconeSpace_o.apex (b ≫ f)) f π) rfl
  have hR : Canon.IsWeakEquivalence R := by
    have := baseChange.isIso_map (coconeSpace_o.apex (a ≫ f)) (π := ρ ≫ f)
      (π' := (baseChange.complex (coconeSpace_o.apex (b ≫ f)) (π ≫ f)).ι ≫ fst _ _ ≫ π ≫ f)
      (baseChange.assoc (coconeSpace_o.apex (b ≫ f)) f π) rfl
    exact (hw a _).comp ((baseChange.isWeakEquivalence_map_mapAlong (ω a) _ _ (hw b) π).comp
      ((Canon.IsWeakEquivalence.of_isIso _).comp (Canon.IsWeakEquivalence.of_isIso _)))
  have e : R ≫ baseChange.diagonalMap (a ≫ f) (b ≫ f) (π ≫ f) =
      baseChange.diagonalMap a b π ≫ (m a ⊗ₘ m b) := rfl
  rw [← Canon.IsWeakEquivalence.comp_iff_right hR,
    ← Canon.IsWeakEquivalence.comp_iff_left ((hm a).tensorHom (hm b))]
  exact Iff.of_eq (congrArg Canon.IsWeakEquivalence e)

include hf in
/-- Along a map which is an equivalence on spaces of maps and essentially surjective, a right
fibration and its pullback have the property together. -/
theorem isDiagonalEquivalence_baseChange_iff (hs : IsEssentiallySurjective f) {K : SSet.{u}}
    {p : K ⟶ S} (hp : IsRightFibration_o p) :
    IsDiagonalEquivalence ((baseChange.complex f p).ι ≫ snd _ _) ↔ IsDiagonalEquivalence p := by
  let pB := (baseChange.complex f p).ι ≫ snd _ _
  have e : (((baseChange.complex f p).ι ≫ fst _ _) ≫ p) = pB ≫ f :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2
  rw [← IsDiagonalEquivalence.iff_of_final hp ((baseChange.complex f p).ι ≫ fst _ _)
    (isWeakEquivalence_baseChange_pullback hf hs hp rfl), e]
  refine ⟨fun h s t ↦ ?_, fun h a b ↦
    (isWeakEquivalence_diagonalMap_comp_iff hf pB a b).1 (h _ _)⟩
  have hψ : ∀ c : (Δ[0] : SSet.{u}) ⟶ S, ∃ (y : (Δ[0] : SSet.{u}) ⟶ Sb)
      (ψ : coconeSpace_o (y ≫ f) ⟶ coconeSpace_o c)
      (hψ : ψ ≫ coconeSpace_o.apex c = coconeSpace_o.apex (y ≫ f)),
      ∀ {B : SSet.{u}} (π : B ⟶ S), Canon.IsWeakEquivalence (baseChange.mapAlong ψ hψ π) :=
    fun c ↦ by
      obtain ⟨y, d, hd⟩ := hs (yonedaEquiv c)
      have hy : f.app _ y = yonedaEquiv (yonedaEquiv.symm y ≫ f) := by
        rw [yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
      exact ⟨_, coconeSpace_o.exists_mapAlong_of_isEquivalenceEdge
        (d.ofEq rfl hy) (isEquivalenceEdge_of_edge_eq (e := d) rfl hd)⟩
  obtain ⟨a, φ, hφ, φw⟩ := hψ s
  obtain ⟨b, ψ, hψ, ψw⟩ := hψ t
  exact (baseChange.isWeakEquivalence_diagonalMap_iff φ hφ φw ψ hψ ψw (pB ≫ f)).1
    ((isWeakEquivalence_diagonalMap_comp_iff hf pB a b).2 (h a b))

end

/-- A right fibration over a quasicategory with the property has a sifted source. -/
theorem IsDiagonalEquivalence.isSifted_of_rightFibration {K : SSet.{u}} [Quasicategory S]
    {p : K ⟶ S} (h : IsDiagonalEquivalence p) (hp : IsRightFibration_o p)
    (hK : Nonempty (K _⦋0⦌)) : IsSifted_o K := by
  obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := h.exists_factorisation hp
  exact ⟨hK, isCofinal_of_factorisation hi ht htq hiq⟩

end SSet

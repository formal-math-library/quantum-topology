import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Levels

/-!
# Slices of spectra along a linear isometry

Let `Z` be a spectrum over `E`, `i : U → E` a linear isometry and `L ⊆ E` a finite-dimensional
subspace orthogonal to the image of `i`. Then `V ↦ Z(L + iV)` is a spectrum over `U`.

## Main definitions

* `ComplementaryLemmas.Sphere.slice`: this spectrum.
* `ComplementaryLemmas.Sphere.sliceMap`: its functoriality in `Z`.
* `ComplementaryLemmas.Sphere.sliceShift`: the map `Z(L + iV) → Z(L' + iV)` of a vector of `L' - L`.
-/

universe u

open CategoryTheory CoordinateFree OnePoint Topology
open CoordinateFree.IndexingSet (mapIsometry)
open FoundationalLemmas.SphereLSpectrum (allLevels)

noncomputable section

namespace ComplementaryLemmas.Sphere

variable {U E : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- A linear isometry restricts to a homeomorphism of a subspace onto its image. -/
def restrictHomeomorph (i : U →ₗᵢ[ℝ] E) (A : Submodule ℝ U) (B : Submodule ℝ E)
    (h : ∀ b, b ∈ B ↔ ∃ a ∈ A, i a = b) : A ≃ₜ B :=
  IsHomeomorph.homeomorph (fun a : A => (⟨i a, (h _).2 ⟨a, a.2, rfl⟩⟩ : B))
    (isHomeomorph_iff_isEmbedding_surjective.2
      ⟨Isometry.isEmbedding fun x y => i.isometry x y, fun b => by
        obtain ⟨a, ha, hb⟩ := (h b).1 b.2
        exact ⟨⟨a, ha⟩, Subtype.ext hb⟩⟩)

/-- The subspace `L + iV`. -/
abbrev addLevel (L : allLevels E) (i : U →ₗᵢ[ℝ] E) (V : allLevels U) : allLevels E :=
  ⟨L.1 ⊔ (mapIsometry i V).1, by
    have : FiniteDimensional ℝ L.1 := L.2
    have : FiniteDimensional ℝ (mapIsometry i V).1 := (mapIsometry i V).2
    exact (inferInstance : FiniteDimensional ℝ ↥(L.1 ⊔ (mapIsometry i V).1))⟩

theorem addLevel_mono {L L' : allLevels E} (h : L.1 ≤ L'.1) (i : U →ₗᵢ[ℝ] E) {V V' : allLevels U}
    (h' : V.1 ≤ V'.1) : (addLevel L i V).1 ≤ (addLevel L' i V').1 :=
  sup_le_sup h (Submodule.map_mono h')

variable {L : allLevels E} {i : U →ₗᵢ[ℝ] E} (hL : ∀ a, i a ∈ L.1ᗮ)

include hL in
/-- The orthogonal complement of `L` in `L + iV` is `iV`. -/
theorem mem_complement_left (V : allLevels U) (b : E) :
    b ∈ (addLevel L i V).1 ⊓ L.1ᗮ ↔ ∃ a ∈ V.1, i a = b := by
  constructor
  · rintro ⟨hb, hb'⟩
    obtain ⟨l, hl, _, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
    have h := hb' l hl
    rw [inner_add_right] at h
    have h0 : l = 0 := by simpa [hL a l hl] using h
    exact ⟨a, ha, by rw [h0, zero_add]; rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨Submodule.mem_sup_right (Submodule.mem_map_of_mem ha), hL a⟩

include hL in
/-- The orthogonal complement of `L + iV` in `L + iW` is the image of that of `V` in `W`. -/
theorem mem_complement (V W : allLevels U) (b : E) :
    b ∈ (addLevel L i W).1 ⊓ (addLevel L i V).1ᗮ ↔ ∃ a ∈ W.1 ⊓ V.1ᗮ, i a = b := by
  constructor
  · rintro ⟨hb, hb'⟩
    obtain ⟨a, ha, rfl⟩ := (mem_complement_left hL W b).1
      ⟨hb, Submodule.orthogonal_le le_sup_left hb'⟩
    exact ⟨a, ⟨ha, fun v hv => (i.inner_map_map v a).symm.trans
      (hb' _ (Submodule.mem_sup_right (Submodule.mem_map_of_mem hv)))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Submodule.mem_sup_right (Submodule.mem_map_of_mem ha.1), fun z hz => ?_⟩
    obtain ⟨l, hl, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
    rw [inner_add_left, hL a l hl, zero_add]
    exact (i.inner_map_map v a).trans (ha.2 v hv)

/-- `a ↦ i a` from the complement of `V` in `W` to that of `L + iV` in `L + iW`. -/
def complementHomeomorph (V W : allLevels U) :
    ↥(W.1 ⊓ V.1ᗮ) ≃ₜ ↥((addLevel L i W).1 ⊓ (addLevel L i V).1ᗮ) :=
  restrictHomeomorph i _ _ (mem_complement hL V W)

variable (Z : Spectrum.{u, u} (allLevels E))

/-- The prespectrum `V ↦ Z(L + iV)`. -/
def sliceObj : Prespectrum.{u, u} (allLevels U) where
  space V := Z.obj.space (addLevel L i V)
  base _ := Z.obj.base _
  structureMap V W h := (Z.obj.structureMap _ _ (addLevel_mono le_rfl i h)).comp
    ((ContinuousMap.id _).prodMap ⟨(complementHomeomorph hL V W).onePointCongr,
      (complementHomeomorph hL V W).onePointCongr.continuous⟩)
  structureMap_base _ _ _ _ := Z.obj.structureMap_base _ _ _ _
  structureMap_infty _ _ _ x := Z.obj.structureMap_infty _ _ _ x
  structureMap_self _ x := (congrArg (fun c => Z.obj.structureMap _ _ _ (x, OnePoint.some c))
    (Subtype.ext i.map_zero)).trans (Z.obj.structureMap_self _ x)
  structureMap_trans U₁ U₂ U₃ _ _ x a b :=
    (Z.obj.structureMap_trans _ _ _ _ _ x (complementHomeomorph hL U₁ U₂ a)
      (complementHomeomorph hL U₂ U₃ b)).trans
      (congrArg (fun c => Z.obj.structureMap _ _ _ (x, OnePoint.some c))
        (Subtype.ext (i.map_add _ _).symm))

/-- The spectrum `V ↦ Z(L + iV)`. -/
def slice : Spectrum.{u, u} (allLevels U) :=
  ⟨sliceObj hL Z, fun V W h => by
    let e := ((complementHomeomorph hL V W).onePointCongr.symm.arrowCongr
      (Homeomorph.refl (Z.obj.space (addLevel L i W)))).subtype
      (p := fun f => f ∞ = Z.obj.base _) (q := fun f => f ∞ = Z.obj.base _) fun _ => Iff.rfl
    have key : (sliceObj hL Z).adjointStructureMap V W h =
        e ∘ Z.obj.adjointStructureMap _ _ (addLevel_mono le_rfl i h) := rfl
    rw [key]
    exact e.isHomeomorph.comp (Z.property _ _ (addLevel_mono le_rfl i h))⟩

variable {Z}

/-- A map of spectra over `E` gives one of the slices. -/
def sliceMap {Z' : Spectrum.{u, u} (allLevels E)} (f : Z ⟶ Z') : slice hL Z ⟶ slice hL Z' :=
  ObjectProperty.homMk ⟨fun V => f.hom.map (addLevel L i V), fun _ => f.hom.map_base _,
    fun _ _ _ _ => f.hom.map_structureMap _ _ _ _⟩

/-- A vector of `L'` orthogonal to `L` is orthogonal to `L + iV` when the image of `i` is orthogonal
to `L'`. -/
theorem shift_mem {L' : allLevels E} (hL' : ∀ a, i a ∈ L'.1ᗮ) (b : ↥(L'.1 ⊓ L.1ᗮ))
    (V : allLevels U) : (b : E) ∈ (addLevel L' i V).1 ⊓ (addLevel L i V).1ᗮ := by
  refine ⟨Submodule.mem_sup_left b.2.1, fun z hz => ?_⟩
  obtain ⟨l, hl, _, ⟨v, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
  rw [inner_add_left, b.2.2 l hl, zero_add, real_inner_comm]
  exact hL' v b b.2.1

variable (Z) in
/-- The map `Z(L + iV) → Z(L' + iV)` of a vector `b` of the complement of `L` in `L'`. -/
def sliceShift {L' : allLevels E} (hL' : ∀ a, i a ∈ L'.1ᗮ) (h : L.1 ≤ L'.1)
    (b : ↥(L'.1 ⊓ L.1ᗮ)) : slice hL Z ⟶ slice hL' Z :=
  ObjectProperty.homMk
    { map := fun V => (Z.obj.structureMap _ _ (addLevel_mono h i le_rfl)).comp
        ((ContinuousMap.id _).prodMk (.const _ (OnePoint.some ⟨b, shift_mem hL' b V⟩)))
      map_base := fun _ => Z.obj.structureMap_base _ _ _ _
      map_structureMap := fun V W hVW p => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          exact (congrArg (fun y => Z.obj.structureMap _ _ (addLevel_mono h i le_rfl)
              (y, OnePoint.some ⟨(b : E), shift_mem hL' b W⟩))
            ((slice hL Z).obj.structureMap_infty V W hVW x)).trans
            ((Z.obj.structureMap_base _ _ _ _).trans
              ((slice hL' Z).obj.structureMap_infty V W hVW _).symm)
        | coe a =>
          refine (Z.obj.structureMap_trans _ _ _ _ _ _ _ _).trans
            (Eq.trans ?_ (Z.obj.structureMap_trans _ _ _ _ _ _ _ _).symm)
          exact congrArg (fun c => Z.obj.structureMap _ _ _ (x, OnePoint.some c))
            (Subtype.ext (add_comm _ _)) }

end ComplementaryLemmas.Sphere

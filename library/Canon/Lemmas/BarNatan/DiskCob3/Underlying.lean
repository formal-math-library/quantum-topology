/-
Forgetting how a cobordism lies in the cylinder.
-/
import Canon.BarNatan.Cob3
import Canon.Lemmas.BarNatan.DiskCob3.Reading
import Canon.Lemmas.BarNatan.Reading.Boundary
import Canon.Lemmas.BarNatan.Reading.Composite
import Canon.Lemmas.BarNatan.Reading.Isotopy
import Canon.Lemmas.BarNatan.Reading.Smoothing

/-!
# Forgetting the embedding of a cobordism

A smoothing in the disc has a combinatorial type, and a cobordism in the cylinder has an underlying
abstract cobordism between the types of its ends, with the same components and the same genera.
Passing to it is a functor from the category of embedded cobordisms to the category of abstract
cobordisms.

## Main definitions and results

* `BarNatan.DiskCob3.forget k`: the functor.
* `BarNatan.DiskCob3.forget_map_homMk_eq_iff`: its values.
* `BarNatan.DiskCob3.typeIso`: two types of one smoothing are isomorphic through its curtain.
* `BarNatan.DiskCob3.typeIso_hom_comp`: these isomorphisms are natural.
-/

open CategoryTheory Set Metric FurtherNotions

noncomputable section

namespace BarNatan.DiskCob3

open EmbeddedCob3 (stack curtain)

variable {k : ℕ} {S S' S'' : Smoothing (circlePoints k)} {C D : Set (ℂ × ℝ)}

theorem interior_solidCylinder :
    interior CylinderCobordism.solidCylinder = ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [CylinderCobordism.solidCylinder, interior_prod_eq, interior_closedBall _ one_ne_zero,
    interior_Icc]

/-- A stack of cobordisms is vertical near its middle level. -/
theorem exists_mem_stack_iff (hC : IsCobordism S S' C) (hD : IsCobordism S' S'' D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z t, |t - 1 / 2| < ε → ((z, t) ∈ stack C D ↔ (z, 1 / 2) ∈ stack C D) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hC.exists_bottom
  obtain ⟨ε₂, hε₂, h₂⟩ := hD.exists_top
  have key : ∀ z t, |t - 1 / 2| < min ε₁ ε₂ / 2 → ((z, t) ∈ stack C D ↔ z ∈ S'.curve) :=
    fun z t ht => by
      have ht' := abs_lt.1 ht
      have := min_le_left ε₁ ε₂
      have := min_le_right ε₁ ε₂
      rcases lt_trichotomy t (1 / 2) with h | h | h
      · rw [EmbeddedCob3.mem_stack_of_lt hC.subset_solidCylinder h,
          h₂ z _ (by linarith) (by linarith)]
      · rw [h, EmbeddedCob3.mem_stack, h₂ z _ (by linarith) (by linarith),
          h₁ z _ (by linarith) (by linarith), or_self]
      · rw [EmbeddedCob3.mem_stack_of_gt hD.subset_solidCylinder h,
          h₁ z _ (by linarith) (by linarith)]
  have h0 : 0 < min ε₁ ε₂ / 2 := half_pos (lt_min hε₁ hε₂)
  exact ⟨_, h0, fun z t ht => (key z t ht).trans (key z _ (by simpa using h0)).symm⟩

/-! ### Underlying cobordisms -/

section Underlying

variable {O O' O'' : BarNatan.Smoothing k} {c : O.Loop → Set ℂ} {c' : O'.Loop → Set ℂ}
  {c'' : O''.Loop → Set ℂ} (hS : S.IsReading O c) (hS' : S'.IsReading O' c')
  (hS'' : S''.IsReading O'' c'')

/-- The abstract cobordism that underlies an embedded cobordism, between two types of its ends. -/
def underlying (hC : IsCobordism S S' C) : Cobordism O O' :=
  Reading.underlying hS hS' hC.isSurface

theorem isUnderlying_underlying (hC : IsCobordism S S' C) :
    IsUnderlying c c' C (underlying hS hS' hC) :=
  Reading.isUnderlying_underlying hS hS' hC.isSurface

/-- Isotopic cobordisms have the same underlying cobordism. -/
theorem underlying_congr (hC : IsCobordism S S' C) (hD : IsCobordism S S' D) (h : Isotopic C D) :
    underlying hS hS' hC = underlying hS hS' hD := by
  obtain ⟨e, he, rfl⟩ := isotopic_iff.1 h
  rw [interior_solidCylinder] at he
  exact ((isUnderlying_underlying hS hS' hC).image hS hS' hC.isSurface hD.isSurface he).unique
    (isUnderlying_underlying hS hS' hD)

/-- The curtain over a smoothing has the identity as its underlying cobordism. -/
theorem underlying_curtain : underlying hS hS (isCobordism_curtain S) = Cobordism.id O :=
  (isUnderlying_underlying hS hS (isCobordism_curtain S)).unique
    (Reading.isUnderlying_curtain hS (isCobordism_curtain S).isSurface)

/-- The composite of two cobordisms has the composite as its underlying cobordism. -/
theorem underlying_stack (hC : IsCobordism S S' C) (hD : IsCobordism S' S'' D) :
    underlying hS hS'' (hC.stack hD) =
      (underlying hS hS' hC).comp (underlying hS' hS'' hD) :=
  (isUnderlying_underlying hS hS'' (hC.stack hD)).unique
    (.stack hS hS' hS'' hC.isSurface hD.isSurface (isUnderlying_underlying hS hS' hC)
      (isUnderlying_underlying hS' hS'' hD) (exists_mem_stack_iff hC hD)
      (hC.stack hD).isSurface)

/-- Two types of one smoothing are isomorphic through the curtain over it. -/
def typeIso {O₁ : BarNatan.Smoothing k} {c₁ : O₁.Loop → Set ℂ} (hS₁ : S.IsReading O₁ c₁) :
    Cob3.of O ≅ Cob3.of O₁ where
  hom := Cob3.homMk (underlying hS hS₁ (isCobordism_curtain S))
  inv := Cob3.homMk (underlying hS₁ hS (isCobordism_curtain S))
  hom_inv_id := congrArg Cob3.homMk <| (underlying_stack hS hS₁ hS _ _).symm.trans <|
    (underlying_congr hS hS _ _ (isotopic_curtain_stack (isCobordism_curtain S))).trans
      (underlying_curtain hS)
  inv_hom_id := congrArg Cob3.homMk <| (underlying_stack hS₁ hS hS₁ _ _).symm.trans <|
    (underlying_congr hS₁ hS₁ _ _ (isotopic_curtain_stack (isCobordism_curtain S))).trans
      (underlying_curtain hS₁)

/-- The isomorphisms between the types of the smoothings are compatible with the underlying
cobordisms. -/
theorem typeIso_hom_comp {O₁ O₁' : BarNatan.Smoothing k} {c₁ : O₁.Loop → Set ℂ}
    {c₁' : O₁'.Loop → Set ℂ} (hS₁ : S.IsReading O₁ c₁) (hS₁' : S'.IsReading O₁' c₁')
    (hC : IsCobordism S S' C) :
    (typeIso hS hS₁).hom ≫ Cob3.homMk (underlying hS₁ hS₁' hC) =
      Cob3.homMk (underlying hS hS' hC) ≫ (typeIso hS' hS₁').hom :=
  congrArg Cob3.homMk <| (underlying_stack hS hS₁ hS₁' (isCobordism_curtain S) hC).symm.trans <|
    (underlying_congr hS hS₁' _ _ ((isotopic_curtain_stack hC).trans
      (isotopic_stack_curtain hC).symm)).trans
      (underlying_stack hS hS' hS₁' hC (isCobordism_curtain S'))

end Underlying

/-! ### The functor -/

/-- The combinatorial type of a smoothing. -/
def Smoothing.type (S : Smoothing (circlePoints k)) : BarNatan.Smoothing k :=
  (isCurve S).smoothing (strictMono_markAngle k)
    (fun p q => by linarith [(markAngle_mem p).1, (markAngle_mem q).2])
    fun q => (Circle.coe_exp _).symm ▸ rfl

/-- The loops of the type of a smoothing are its closed components. -/
theorem isReading_type (S : Smoothing (circlePoints k)) : S.IsReading S.type Subtype.val :=
  (isCurve S).isReading_smoothing _ _ _

/-- **Forgetting how a cobordism lies in the cylinder**: the functor from the category of embedded
cobordisms to the category of abstract cobordisms. -/
def forget (k : ℕ) : DiskCob3 (circlePoints k) ⥤ Cob3 k where
  obj S := Cob3.of S.type
  map {S S'} := Quotient.lift
    (fun C : {C : Set (ℂ × ℝ) // IsCobordism S S' C} =>
      Cob3.homMk (underlying (isReading_type S) (isReading_type S') C.2))
    fun C D h => congrArg Cob3.homMk (underlying_congr _ _ C.2 D.2 h)
  map_id S := congrArg Cob3.homMk (underlying_curtain (isReading_type S))
  map_comp := by
    rintro S S' S'' ⟨C⟩ ⟨D⟩
    exact congrArg Cob3.homMk (underlying_stack _ (isReading_type S') _ C.2 D.2)

/-- **The values of the functor**: it maps an embedded cobordism to the abstract cobordism with its
components and its genera. -/
theorem forget_map_homMk_eq_iff {hC : IsCobordism S S' C} {X : Cobordism S.type S'.type} :
    (forget k).map (homMk C hC) = Cob3.homMk X ↔ IsUnderlying Subtype.val Subtype.val C X := by
  have h := isUnderlying_underlying (isReading_type S) (isReading_type S') hC
  exact ⟨fun e => (show underlying _ _ hC = X from e) ▸ h, h.unique⟩

end BarNatan.DiskCob3

end

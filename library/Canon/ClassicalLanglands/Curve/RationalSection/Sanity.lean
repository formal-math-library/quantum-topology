import Canon.ClassicalLanglands.Curve.RationalSection
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RootLineDegree
import Canon.Lemmas.ClassicalLanglands.Curve.PowerSeriesDisc
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch

/-!
# Tests of the divisor of a rational section

For the structure sheaf the coefficients are the orders of functions; they are additive and vanish
for a frame. On the spectrum of `k⟦T⟧` the section `T` has coefficient `1` at the closed point and
degree `1`, and it is not a frame. On a smooth projective curve over an algebraically closed field
every non-zero rational function has degree `0`, so there the degree of a line bundle does not
depend on the rational section: multiplying by a function adds the degree of its divisor.
-/

noncomputable section

open CategoryTheory Opposite Order

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The structure sheaf as a module over itself. -/
abbrev unitModule (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- A function regarded as a section of the structure sheaf. -/
def toUnitSection {X : Scheme.{u}} {U : X.Opens} (a : Γ(X, U)) :
    Γ((unitModule X), U) := a

/-- The function `1` is a frame of the structure sheaf. -/
theorem isTrivializingSection_one {X : Scheme.{u}} (V : X.Opens) :
    IsTrivializingSection (unitModule X) (toUnitSection (1 : Γ(X, V))) := by
  intro W h
  refine Function.Bijective.of_comp_iff' Function.bijective_id _ |>.1 ?_
  have : (fun a : Γ(X, W) ↦ a • (unitModule X).presheaf.map
      (homOfLE h).op (toUnitSection 1)) = fun a ↦ toUnitSection a := by
    funext a
    change a * X.presheaf.map (homOfLE h).op 1 = a
    rw [map_one, mul_one]
  rw [this]
  exact Function.bijective_id

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (L : X.Modules)

omit [IsLocallyNoetherian X] in
theorem nonempty_inf {U V : X.Opens} [Nonempty U] [Nonempty V] : Nonempty ↑(U ⊓ V) := by
  have hU : genericPoint X ∈ U := (genericPoint_spec X).mem_open_set_iff U.2 |>.2 (by
    simpa [Set.nonempty_coe_sort] using ‹Nonempty U›)
  have hV : genericPoint X ∈ V := (genericPoint_spec X).mem_open_set_iff V.2 |>.2 (by
    simpa [Set.nonempty_coe_sort] using ‹Nonempty V›)
  exact ⟨⟨_, hU, hV⟩⟩

/-- For the structure sheaf the coefficient is the order of the function. -/
theorem orderAt_unit {U : X.Opens} [Nonempty U] {g : Γ(X, U)} (hg : g ≠ 0) (x : X) :
    orderAt (unitModule X) (toUnitSection g) x =
      ord (X.germToFunctionField U g) x := by
  refine orderAt_eq _ ⟨⊤, toUnitSection 1, trivial, isTrivializingSection_one ⊤, U, le_rfl, le_top,
    ‹_›, g, hg,
    ?_, rfl⟩
  change X.presheaf.map (homOfLE le_rfl).op g = g * X.presheaf.map (homOfLE le_top).op 1
  rw [map_one]
  exact (congrArg (fun φ ↦ φ g) (X.presheaf.map_id (op U))).trans (mul_one g).symm

/-- A frame has no zeros or poles on its open set. -/
theorem orderAt_frame {V : X.Opens} {t : Γ(L, V)} (ht : L.IsTrivializingSection t) {x : X}
    (hx : x ∈ V) :
    L.orderAt t x = 0 := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  refine orderAt_eq L ⟨V, t, hx, ht, V, le_rfl, le_rfl, ‹_›, 1, one_ne_zero, ?_,
    ord_of_isUnit (U := V) isUnit_one hx⟩
  rw [one_smul]

/-- Multiplying a rational section by a function adds the order of the function. -/
theorem orderAt_smul {U : X.Opens} [Nonempty U] {b : Γ(X, U)} (hb : b ≠ 0) {s : Γ(L, U)} {x : X}
    {n : ℤ} (hs : L.HasOrderAt s x n) :
    L.orderAt (b • s) x = ord (X.germToFunctionField U b) x + n := by
  obtain ⟨V, t, hx, ht, W, hU, hV, _, a, ha, hst, rfl⟩ := hs
  have hb' : X.germToFunctionField U b ≠ 0 :=
    (map_ne_zero_iff _ (germToFunctionField_injective X U)).2 hb
  have ha' : X.germToFunctionField W a ≠ 0 :=
    (map_ne_zero_iff _ (germToFunctionField_injective X W)).2 ha
  refine orderAt_eq L ⟨V, t, hx, ht, W, hU, hV, ‹_›, X.presheaf.map (homOfLE hU).op b * a,
    fun h => mul_ne_zero hb' ha' ?_, ?_, ?_⟩
  · rw [← germToFunctionField_map hU b, ← map_mul, h, map_zero]
  · rw [map_smul, hst, mul_smul]
  · rw [map_mul, germToFunctionField_map, ord_mul hb' ha']

/-- Restricting a section to a smaller non-empty open set keeps its divisor. -/
theorem orderAt_restrict {U U' : X.Opens} (h : U' ≤ U) [Nonempty U'] {s : Γ(L, U)} {x : X}
    {n : ℤ} (hs : L.HasOrderAt s x n) :
    L.orderAt (L.presheaf.map (homOfLE h).op s) x = n := by
  obtain ⟨V, t, hx, ht, W, hU, hV, _, a, ha, hst, rfl⟩ := hs
  have := nonempty_inf (U := W) (V := U')
  refine orderAt_eq L ⟨V, t, hx, ht, W ⊓ U', inf_le_right, inf_le_left.trans hV, this,
    X.presheaf.map (homOfLE inf_le_left).op a, fun h0 => ha ?_, ?_, by rw [germToFunctionField_map]⟩
  · apply germToFunctionField_injective X W
    rw [← germToFunctionField_map (inf_le_left : W ⊓ U' ≤ W) a, h0, map_zero, map_zero]
  · rw [map_map_apply, ← map_map_apply L (inf_le_left : W ⊓ U' ≤ W) hU, hst, map_smul,
      map_map_apply]

/-- The degree is the sum of the coefficients weighted by residue degrees. -/
theorem sectionDegree_one {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) :
    sectionDegree (unitModule X) f
      (toUnitSection (1 : Γ(X, ⊤))) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [orderAt_frame _ (isTrivializingSection_one ⊤) trivial, zero_mul]

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.PowerSeriesSpec

open Scheme.Modules PowerSeries

variable (k : Type u) [Field k]

local instance : Nonempty (⊤ : (disc k).Opens) := ⟨⟨IsLocalRing.closedPoint k⟦X⟧, trivial⟩⟩

/-- The section `T` vanishes to first order at the closed point. -/
theorem orderAt_coord :
    orderAt (unitModule (disc k)) (toUnitSection (coord k)) (closedPt k) = 1 := by
  rw [orderAt_unit (coord_ne_zero k), ord_coord]

/-- `T` is not a frame of the structure sheaf. -/
theorem not_isTrivializingSection_coord :
    ¬ IsTrivializingSection (unitModule (disc k)) (toUnitSection (coord k)) := fun h => by
  have := orderAt_frame _ h (x := closedPt k) trivial
  rw [orderAt_coord] at this
  exact one_ne_zero this

/-- Over a subfield `k₀` the divisor of `T` has degree `[k : k₀]`. -/
theorem sectionDegree_coord (k₀ : Type u) [Field k₀] [Algebra k₀ k] :
    sectionDegree (unitModule (disc k)) (discToBase k k₀) (toUnitSection (coord k)) =
      Module.finrank k₀ k := by
  unfold sectionDegree
  rw [finsum_eq_single _ (closedPt k), orderAt_coord, residueDegree_closedPt, one_mul]
  intro x hx
  rw [orderAt_unit (coord_ne_zero k),
    Scheme.ord_eq_zero_of_coheight_neq_one (coheight_ne_one k hx), zero_mul]

end AlgebraicGeometry.PowerSeriesSpec

namespace ClassicalLanglands.CurveBridge

open AlgebraicGeometry Scheme.Modules AlgebraicSet

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f] [IsLocallyNoetherian X]

/-- On a smooth projective curve a non-zero rational function has as many zeros as poles: the
divisor of every non-zero rational section of the structure sheaf has degree `0`. -/
theorem sectionDegree_toUnitSection {U : X.Opens} [Nonempty U] {g : Γ(X, U)} (hg : g ≠ 0) :
    sectionDegree (unitModule X) f (toUnitSection g) = 0 := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  rw [sectionDegree_eq_finsum_place f, ← CurveField.finsum_ord_eq_zero k (X.germToFunctionField U g)]
  refine finsum_congr fun P ↦ ?_
  obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
  rw [Equiv.symm_apply_apply, orderAt_unit hg]
  exact ord_toPlace f x _

/-- **The degree is additive** on a smooth projective curve: multiplying a non-zero rational
section of a line bundle by a non-zero function adds the degree of the divisor of the function. -/
theorem sectionDegree_smul {L : X.Modules} {U₀ U₁ : X.Opens} [Nonempty U₀] [Nonempty U₁]
    (hcov : U₀ ⊔ U₁ = ⊤) {e₀ : Γ(L, U₀)} {e₁ : Γ(L, U₁)} (he₀ : L.IsTrivializingSection e₀)
    (he₁ : L.IsTrivializingSection e₁) {U : X.Opens} [Nonempty U] {b : Γ(X, U)} (hb : b ≠ 0)
    {s : Γ(L, U)} (hs : s ≠ 0) :
    L.sectionDegree f (b • s) =
      sectionDegree (unitModule X) f (toUnitSection b) + L.sectionDegree f s := by
  have hL := hasFrames_of_isTrivializingSection hcov he₀ he₁
  have hbs : b • s ≠ 0 := fun h => hs (toFibre_injective hL U (by
    have h' := congrArg (toFibre L U) h
    rw [toFibre_smul, map_zero] at h'
    rw [map_zero]
    exact (smul_eq_zero.1 h').resolve_left
      ((map_ne_zero_iff _ (X.germToFunctionField_injective U)).2 hb)))
  rw [sectionDegree_eq_of_frames f hcov he₀ he₁ (b • s) hbs,
    sectionDegree_eq_of_frames f hcov he₀ he₁ s hs, sectionDegree_toUnitSection f hb, zero_add]

/-- Any two non-zero rational sections of a line bundle on a smooth projective curve have divisors
of the same degree: the degree of the line bundle. -/
theorem sectionDegree_congr {L : X.Modules} {U₀ U₁ : X.Opens} [Nonempty U₀] [Nonempty U₁]
    (hcov : U₀ ⊔ U₁ = ⊤) {e₀ : Γ(L, U₀)} {e₁ : Γ(L, U₁)} (he₀ : L.IsTrivializingSection e₀)
    (he₁ : L.IsTrivializingSection e₁) {U U' : X.Opens} {s : Γ(L, U)} (hs : s ≠ 0)
    {s' : Γ(L, U')} (hs' : s' ≠ 0) : L.sectionDegree f s = L.sectionDegree f s' :=
  (sectionDegree_eq_of_frames f hcov he₀ he₁ s hs).trans
    (sectionDegree_eq_of_frames f hcov he₀ he₁ s' hs').symm

end ClassicalLanglands.CurveBridge

end

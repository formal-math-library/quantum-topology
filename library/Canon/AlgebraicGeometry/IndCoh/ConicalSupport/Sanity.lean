import Canon.Lemmas.ComplementaryLemmas.ConicalSupport.LocalObjects
import Canon.Lemmas.ComplementaryLemmas.StableExtension
import Mathlib.Topology.Constructions

/-!
# Tests for closed conical supports

* An object whose support misses the zero section is zero.
* The objects with support in a closed conical subset form a stable subcategory.
* An object and its suspension have the same support, and the support of an extension lies in the
  union of the supports of the outer terms.
* The derived self-intersection of a point of a line has the line as its space of singularities,
  and the closed conical subsets of the line are the empty set, the origin and the line.  So
  supports there are given by the class of objects supported at the origin, the quasi-coherent ones.
-/

namespace ComplementaryLemmas.ConicalSupportSanity

noncomputable section

universe w u w₁ w₂

open CategoryTheory Pretriangulated Simplicial SSet SatakeTheory

variable {C : SSet.{u}}

section Laws

variable {k : Type w₁} {P : Type w₂} [MonoidWithZero k] [MulAction k P] [TopologicalSpace P]
  (S : ConicalSupport.{w} C k P)

/-- An object whose support misses the zero section, the points `0 • p`, is zero. -/
theorem isZeroVertex_of_zero_smul_notMem {F : C _⦋0⦌} (h : ∀ p : P, (0 : k) • p ∉ S.supp F) :
    IsZeroVertex C F :=
  (S.supp_eq_bot_iff F).1 (le_bot_iff.1 fun p hp => h p ((S.supp F).smul_mem 0 hp))

variable (hC : IsStableCategory C)
include hC

/-- The objects with support in a closed conical subset form a stable subcategory. -/
theorem isStableSubcategory_supp_le (Λ : SubMulAction k P) (hΛ : IsClosed (Λ : Set P)) :
    IsStableSubcategory C fun F => S.supp F ≤ Λ :=
  InfinityCat.isStableSubcategory_of_colimits.{w} hC _ (S.supp_coconeApex_le Λ hΛ)
    (S.supp_fibre_le Λ hΛ)

/-- An object and its suspension have the same support. -/
theorem supp_eq_of_isSuspension {x y : C _⦋0⦌} (h : InfinityCat.IsSuspension C x y) :
    S.supp x = S.supp y := by
  have key (Λ : SubMulAction k P) (hΛ : IsClosed (Λ : Set P)) : S.supp x ≤ Λ ↔ S.supp y ≤ Λ :=
    FurtherTheory.mem_iff_of_isSuspension hC (isStableSubcategory_supp_le S hC Λ hΛ)
      (fun _ _ ⟨e⟩ ha => S.supp_congr e ▸ ha) h
  exact ((key _ (S.isClosed_supp y)).2 le_rfl).antisymm ((key _ (S.isClosed_supp x)).1 le_rfl)

/-- The support of an extension lies in the union of the supports of the outer terms. -/
theorem supp_le_sup_of_distTriang {T : Triangle (StableHomotopy hC)} (hT : T ∈ distTriang _)
    {x y z : C _⦋0⦌} (e₁ : T.obj₁ ≅ hoObj x) (e₂ : T.obj₂ ≅ hoObj y) (e₃ : T.obj₃ ≅ hoObj z) :
    S.supp y ≤ S.supp x ⊔ S.supp z :=
  mem₂_of_distTriang hC
    (isStableSubcategory_supp_le S hC _ ((S.isClosed_supp x).union (S.isClosed_supp z)))
    (fun _ _ ⟨e⟩ ha => S.supp_congr e ▸ ha) hT e₁ e₂ e₃ le_sup_left le_sup_right

end Laws

section Line

variable {k : Type w₁} [Field k] {hC : IsStableCategory C} (Q : ObjectProperty (StableHomotopy hC))

variable (k) in
/-- The origin of the line. -/
def origin : SubMulAction k k where
  carrier := {0}
  smul_mem' c _ hx := (congrArg (c * ·) hx).trans (mul_zero c)

/-- A conical subset of the line that contains a point other than the origin is the line. -/
theorem eq_top_of_mem {Λ : SubMulAction k k} {x : k} (hx : x ≠ 0) (h : x ∈ Λ) : Λ = ⊤ :=
  top_unique fun y _ => by simpa [hx] using Λ.smul_mem (y / x) h

variable (k) [TopologicalSpace k] [T1Space k] [Q.IsStableUnderShift ℤ]

/-- Supports on the line for a class `Q` of objects closed under shifts: the objects supported at
the origin are those without nonzero maps to `Q`.  The topology of the line is the Zariski topology,
or any other in which points are closed. -/
def line : ConicalSupport.{w} C k k :=
  have (p : k) : ObjectProperty.IsStableUnderShift
      (fun Y : StableHomotopy hC => p = 0 ∨ Q Y) ℤ :=
    ⟨fun n => ⟨fun Y hY => hY.imp_right (Q.le_shift n Y)⟩⟩
  .ofLocalObjects (fun p Y => p = 0 ∨ Q Y) fun _ hF =>
    (FurtherTheory.isZeroVertex_iff_isZero hC).2 <|
      (Limits.IsZero.iff_id_eq_zero (C := StableHomotopy hC) _).2 <| hF 0 _ (Or.inl rfl)

/-- The objects with support at the origin are those without nonzero maps to `Q`. -/
theorem line_supp_le_origin_iff (F : C _⦋0⦌) :
    (line.{w} k Q).supp F ≤ origin k ↔ Q.leftOrthogonal (hoObj F) := by
  refine (ConicalSupport.localSupport_le_iff _ F (origin k) isClosed_singleton).trans
    ⟨fun h Y f hY => h 1 one_ne_zero f (Or.inr hY), fun h p hp Y f hY => h f (hY.resolve_left hp)⟩

/-- Every other object has the whole line as its support. -/
theorem line_supp_eq_top (F : C _⦋0⦌) (hF : ¬ Q.leftOrthogonal (hoObj F)) :
    (line.{w} k Q).supp F = ⊤ := by
  obtain ⟨x, hx, h⟩ := SetLike.not_le_iff_exists.1 (mt (line_supp_le_origin_iff.{w} k Q F).1 hF)
  exact eq_top_of_mem h hx

end Line

end

end ComplementaryLemmas.ConicalSupportSanity

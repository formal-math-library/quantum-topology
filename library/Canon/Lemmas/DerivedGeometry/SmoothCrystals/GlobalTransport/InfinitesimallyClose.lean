import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Infinitesimally close morphisms

Two morphisms of schemes are infinitesimally close when they agree on points and the differences
of the pullbacks of functions vanish at every point. This is an equivalence relation kept by
composition on both sides, and morphisms which agree after a surjection are close.

## Main definitions and results

* `AlgebraicGeometry.InfinitesimallyClose`: the relation.
* `InfinitesimallyClose.isNilpotent`: the differences over a compact open are nilpotent.
* `InfinitesimallyClose.of_surjective`: agreement after a surjection.
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {S T X Y : Scheme.{u}}

/-- Morphisms equal on points, with differences of pullbacks of functions vanishing at every
point. -/
def InfinitesimallyClose (g h : S ⟶ X) : Prop :=
  g.base = h.base ∧ ∀ (U : X.Opens) (V : S.Opens) (hg : V ≤ g ⁻¹ᵁ U) (hh : V ≤ h ⁻¹ᵁ U)
    (r : Γ(X, U)), S.basicOpen (g.appLE U V hg r - h.appLE U V hh r) = ⊥

namespace InfinitesimallyClose

variable {g h i : S ⟶ X}

/-- Every morphism is close to itself. -/
theorem refl (g : S ⟶ X) : InfinitesimallyClose g g :=
  ⟨rfl, fun U V hg hh r => by rw [sub_self, Scheme.basicOpen_zero]⟩

/-- Close morphisms have the same preimages. -/
theorem preimage_eq (hgh : InfinitesimallyClose g h) (U : X.Opens) : g ⁻¹ᵁ U = h ⁻¹ᵁ U :=
  congrArg (fun b => (Opens.map b).obj U) hgh.1

/-- Over a compact open the differences are nilpotent. -/
theorem isNilpotent (hgh : InfinitesimallyClose g h) {U : X.Opens} {V : S.Opens}
    (hV : IsCompact (V : Set S)) (hg : V ≤ g ⁻¹ᵁ U) (hh : V ≤ h ⁻¹ᵁ U) (r : Γ(X, U)) :
    IsNilpotent (g.appLE U V hg r - h.appLE U V hh r) :=
  (Scheme.isNilpotent_iff_basicOpen_eq_bot_of_isCompact hV _).2 (hgh.2 U V hg hh r)

/-- Closeness is symmetric. -/
theorem symm (hgh : InfinitesimallyClose g h) : InfinitesimallyClose h g :=
  ⟨hgh.1.symm, fun U V hh hg r => by
    rw [← neg_sub, ← neg_one_mul, Scheme.basicOpen_mul, hgh.2 U V hg hh r, inf_bot_eq]⟩

/-- Closeness is transitive. -/
theorem trans (hgh : InfinitesimallyClose g h) (hhi : InfinitesimallyClose h i) :
    InfinitesimallyClose g i :=
  ⟨hgh.1.trans hhi.1, fun U V hg hi r => by
    have hh : V ≤ h ⁻¹ᵁ U := hg.trans_eq (hgh.preimage_eq U)
    rw [← sub_add_sub_cancel _ (h.appLE U V hh r)]
    exact le_bot_iff.1 ((S.basicOpen_add_le _ _).trans
      (by rw [hgh.2 U V hg hh r, hhi.2 U V hh hi r, sup_bot_eq]))⟩

/-- Closeness is kept by composition on the right. -/
theorem comp_right (hgh : InfinitesimallyClose g h) (F : X ⟶ Y) :
    InfinitesimallyClose (g ≫ F) (h ≫ F) :=
  ⟨by rw [Scheme.Hom.comp_base, Scheme.Hom.comp_base, hgh.1], fun U V hg hh r => by
    rw [Scheme.Hom.comp_appLE, Scheme.Hom.comp_appLE, CommRingCat.comp_apply,
      CommRingCat.comp_apply]
    exact hgh.2 (F ⁻¹ᵁ U) V hg hh _⟩

/-- Closeness is kept by composition on the left. -/
theorem comp_left (hgh : InfinitesimallyClose g h) (φ : T ⟶ S) :
    InfinitesimallyClose (φ ≫ g) (φ ≫ h) :=
  ⟨by rw [Scheme.Hom.comp_base, Scheme.Hom.comp_base, hgh.1], fun U V hg hh r => by
    have hW : V ≤ φ ⁻¹ᵁ (g ⁻¹ᵁ U) := hg
    rw [← Scheme.Hom.appLE_comp_appLE φ g U (g ⁻¹ᵁ U) V le_rfl hW,
      ← Scheme.Hom.appLE_comp_appLE φ h U (g ⁻¹ᵁ U) V (hgh.preimage_eq U).le hW,
      CommRingCat.comp_apply, CommRingCat.comp_apply, ← map_sub]
    have h₀ := Scheme.basicOpen_appLE φ V (g ⁻¹ᵁ U) hW
      (g.appLE U (g ⁻¹ᵁ U) le_rfl r - h.appLE U (g ⁻¹ᵁ U) (hgh.preimage_eq U).le r)
    rw [h₀, hgh.2]
    simp⟩

/-- Morphisms agreeing after a surjection are close. -/
theorem of_surjective (j : T ⟶ S) [Surjective j] (e : j ≫ g = j ≫ h) :
    InfinitesimallyClose g h := by
  have hb : g.base = h.base := by
    refine TopCat.hom_ext (ContinuousMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := j.surjective x
    exact congrArg (fun f : T ⟶ X => f.base y) e
  refine ⟨hb, fun U V hg hh r => ?_⟩
  have key : j.appLE V (j ⁻¹ᵁ V) le_rfl (g.appLE U V hg r - h.appLE U V hh r) = 0 := by
    rw [map_sub, sub_eq_zero, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    simp only [e]
  have h₀ := Scheme.basicOpen_appLE j (j ⁻¹ᵁ V) V le_rfl
    (g.appLE U V hg r - h.appLE U V hh r)
  rw [key, Scheme.basicOpen_zero] at h₀
  refine le_bot_iff.1 fun x hx => ?_
  obtain ⟨y, rfl⟩ := j.surjective x
  exact h₀.ge ⟨S.basicOpen_le _ hx, hx⟩

end InfinitesimallyClose

end AlgebraicGeometry

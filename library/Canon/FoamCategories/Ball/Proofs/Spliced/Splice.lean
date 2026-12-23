/-
The data that splices the surface of a window next to its last slice.
-/
import Canon.Other.Proofs.Knot.Cobordism.Basic
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Embedding
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.FoamCategories.Lasagna.DrawnLink

/-!
# Splices

A splice at a window between the slices `L` and `L'` is a motion of space inside the disc that
starts at the last slice, slid back, and ends at the last slice itself, with a motion of space
over one of the plane that carries the first slice inside the disc onto the link at the start and
the ends on the rim along the surface.

## Main definitions

* `Canon.LinkCobordism.Splice`: the data.
* `Canon.LinkCobordism.Splice.link`: the link at the start.

## Main results

* `Canon.LinkCobordism.Splice.agreesOn`: outside the disc it is the last slice.
-/

noncomputable section

open Set Function FoamCat
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link}

/-- A splice of the surface in the disc from `a` to `b` next to its slice `L'` at `b`. -/
structure Splice (G : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r a b : ℝ) (L L' : Link) where
  /-- Space outside the open disc of this radius rests. -/
  core : ℝ
  core_pos : 0 < core
  core_lt : core < r
  /-- The slide from the link at the start to the last slice. -/
  slide : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  contDiff_slide : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => slide z.1 z.2
  injective_slide : ∀ τ, Injective (slide τ)
  injective_fderiv_slide : ∀ τ x, Injective (fderiv ℝ (slide τ) x)
  slide_of_notMem : ∀ τ x, (x 0, x 1) ∉ openRoundDisc c core → slide τ x = x
  slide_one : ∀ x, slide 1 x = x
  /-- The motion of space that carries the first slice in the disc. -/
  carry : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)
  /-- The motion of the plane under it. -/
  planeCarry : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  exists_isotopy : ∃ ψ : FoamCat.PlaneIsotopy, ∀ P, ψ.toFun 1 P = planeCarry P
  planeProj_carry : ∀ x, planeProj (carry x) = planeCarry (planeProj x)
  image_roundDisc : planeCarry '' roundDisc c r = roundDisc c r
  carry_lt : ∀ x y, planeProj x = planeProj y → x 2 < y 2 → carry x 2 < carry y 2
  /-- Over the disc the carried first slice is the slid last one. -/
  mem_iff : ∀ x, (x 0, x 1) ∈ roundDisc c r → (carry x ∈ slide 0 '' L'.image ↔ x ∈ L.image)
  /-- It is carried forwards. -/
  forward : ∀ i s, L.shadow i s ∈ roundDisc c r → ∀ j t,
    slide 0 (L'.curve j t) = carry (L.curve i s) → ∃ k : ℝ, 0 < k ∧
      HasDerivAt (fun v => carry (L.curve i v))
        (k • deriv (fun v => slide 0 (L'.curve j v)) t) s
  /-- The points over the rim are carried along the surface. -/
  carry_rim : ∀ ξ : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn ξ (Icc a b) →
    (∀ τ ∈ Icc a b, (ξ τ, τ) ∈ G.carrier ∧ (ξ τ 0 - c.1) ^ 2 + (ξ τ 1 - c.2) ^ 2 = r ^ 2) →
      carry (ξ a) = ξ b
  isGeneric : (L'.embedded (contDiff_slide.comp (contDiff_prodMk_right 0)) (injective_slide 0)
    (injective_fderiv_slide 0)).IsGeneric

namespace Splice

variable {G : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {L L' : Link}
  (S : G.Splice c r a b L L')

theorem contDiff_slide_apply (τ : ℝ) : ContDiff ℝ ∞ (S.slide τ) :=
  S.contDiff_slide.comp (contDiff_prodMk_right τ)

/-- The link at the start: the last slice slid back. -/
def link : Link :=
  L'.embedded (S.contDiff_slide_apply 0) (S.injective_slide 0) (S.injective_fderiv_slide 0)

theorem isGeneric_link : S.link.IsGeneric := S.isGeneric

theorem image_link : S.link.image = S.slide 0 '' L'.image :=
  (iUnion_congr fun i => range_comp (S.slide 0) (L'.curve i)).trans image_iUnion.symm

include S in
theorem openRoundDisc_core_subset : openRoundDisc c S.core ⊆ openRoundDisc c r := fun _ hP =>
  lt_of_lt_of_le (α := ℝ) hP (pow_le_pow_left₀ S.core_pos.le S.core_lt.le 2)

/-- The slide keeps the open inner disc. -/
theorem slide_mem {τ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : (x 0, x 1) ∈ openRoundDisc c S.core) :
    (S.slide τ x 0, S.slide τ x 1) ∈ openRoundDisc c S.core := by
  by_contra h
  exact h (by rwa [S.injective_slide τ (S.slide_of_notMem τ _ h)])

/-- Outside the disc the link at the start is the last slice. -/
theorem agreesOn : S.link.AgreesOn L' (openRoundDisc c r)ᶜ := by
  have hout : ∀ P ∉ openRoundDisc c r, P ∉ openRoundDisc c S.core :=
    fun P hP h => hP (S.openRoundDisc_core_subset h)
  refine ⟨fun x hx => ?_, fun i s hs j t hjt => ?_⟩
  · have hx' := S.slide_of_notMem 0 x (hout _ hx)
    rw [S.image_link]
    refine ⟨fun h => ⟨x, h, hx'⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    rwa [← S.injective_slide 0 (hyx.trans hx'.symm)]
  · -- near such a point the slide is the identity
    have he : ∀ᶠ v in nhds s, S.link.curve i v = L'.curve i v := by
      have h0 : (L'.shadow i s) ∉ roundDisc c S.core := fun h => by
        have h1 : (L'.shadow i s) ∉ openRoundDisc c r := fun h2 => by
          have := S.slide_mem (τ := 0) (x := L'.curve i s)
          by_cases h3 : L'.shadow i s ∈ openRoundDisc c S.core
          · exact hs (S.openRoundDisc_core_subset (this h3))
          · refine hs ?_
            show (S.slide 0 (L'.curve i s) 0, S.slide 0 (L'.curve i s) 1) ∈ _
            rw [S.slide_of_notMem 0 _ h3]
            exact h2
        exact h1 (lt_of_le_of_lt (α := ℝ) h (pow_lt_pow_left₀ S.core_lt S.core_pos.le two_ne_zero))
      filter_upwards [(L'.contDiff_shadow i).continuous.continuousAt.eventually
        ((isClosed_le (by fun_prop) continuous_const).isOpen_compl.mem_nhds h0)] with v hv
      exact S.slide_of_notMem 0 _ fun h => hv (show _ ≤ _ from le_of_lt (α := ℝ) h)
    have hd : deriv (S.link.curve i) s = deriv (L'.curve i) s := Filter.EventuallyEq.deriv_eq he
    obtain ⟨rfl, k, rfl⟩ := L'.eq_imp i j s t (he.self_of_nhds ▸ hjt).symm
    refine ⟨1, one_pos, ?_⟩
    rw [hd, one_smul]
    have hper : (fun v => L'.curve i (v + k)) = L'.curve i :=
      funext fun v => by simpa using (L'.periodic i).int_mul k v
    rw [← deriv_comp_add_const, hper]

end Splice

end Canon.LinkCobordism

end

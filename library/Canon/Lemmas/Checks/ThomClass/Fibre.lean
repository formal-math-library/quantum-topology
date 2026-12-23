/-
The cohomology of a product with a complex vector space relative to the vectors other than zero.
-/
import Canon.Lemmas.RelativeCohomology.DegreeZero
import Canon.Lemmas.RelativeCohomology.LineCrossProduct
import Mathlib.Analysis.Complex.Basic

/-!
# Products with a complex vector space

For every space `X` the pair of `X × ℂ^n` and the subset of the pairs with non-zero second
component has no cohomology in degrees below `2 n`, and a class of degree `2 n` is zero when it
vanishes on every fibre.  The proof is by induction, two real coordinates at a time, as the cross
product with the step class of the line is bijective.

## Main results

* `Checks.ThomClass.isDetected_complex`.
-/

open AlgebraicTopology Set

namespace Checks.ThomClass

variable (R : Type) [CommRing R] {F F' : Type} [TopologicalSpace F] [TopologicalSpace F']

/-- The inclusion of the fibre over a point of a product. -/
def fibreAt (F : Type) [TopologicalSpace F] {X : Type} [TopologicalSpace X] (x : X) : C(F, X × F) :=
  ⟨fun v => (x, v), by fun_prop⟩

/-- The inclusion of a fibre as a map of pairs. -/
theorem mapsTo_fibreAt {X : Type} [TopologicalSpace X] (x : X) (S : Set F) :
    MapsTo (fibreAt F x) S (Prod.snd ⁻¹' S) :=
  fun _ h => h

/-- For every space `X` the product of `X` with the pair `(F, S)` has no cohomology in degrees
below `d`, and a class of degree `d` that vanishes on every fibre is zero. -/
def IsDetected (S : Set F) (d : ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X],
    (∀ k < d, Subsingleton (relativeCohomology R (X × F) R (Prod.snd ⁻¹' S) k)) ∧
      ∀ c : relativeCohomology R (X × F) R (Prod.snd ⁻¹' S) d,
        (∀ x : X, relativeCohomology.map R R d (fibreAt F x) (mapsTo_fibreAt x S) c = 0) → c = 0

variable {R}

/-- The property passes along homeomorphisms of pairs. -/
theorem IsDetected.of_homeomorph {S : Set F} {S' : Set F'} {d : ℕ} (h : IsDetected R S d)
    (e : F' ≃ₜ F) (he : e ⁻¹' S = S') : IsDetected R S' d := by
  subst he
  intro X _
  let E : X × F' ≃ₜ X × F := (Homeomorph.refl X).prodCongr e
  have hE : MapsTo (E : C(X × F', X × F)) (Prod.snd ⁻¹' (e ⁻¹' S)) (Prod.snd ⁻¹' S) :=
    fun _ h => h
  have hE' : MapsTo (E.symm : C(X × F, X × F')) (Prod.snd ⁻¹' S) (Prod.snd ⁻¹' (e ⁻¹' S)) :=
    fun p hp => by
      change e (e.symm p.2) ∈ S
      rwa [e.apply_symm_apply]
  have hb : ∀ k, Function.Bijective (relativeCohomology.map R R k (E : C(X × F', X × F)) hE) :=
    fun k => relativeCohomology.bijective_map_of_inverse R R k _ _ hE hE'
      (ContinuousMap.ext E.symm_apply_apply) (ContinuousMap.ext E.apply_symm_apply)
  refine ⟨fun k hk => ?_, fun c hc => ?_⟩
  · have := (h X).1 k hk
    exact (hb k).2.subsingleton
  · obtain ⟨c, rfl⟩ := (hb d).2 c
    rw [(h X).2 c fun x => ?_, map_zero]
    have he' : MapsTo (e.symm : C(F, F')) S (e ⁻¹' S) := fun v hv => by
      change e (e.symm v) ∈ S
      rwa [e.apply_symm_apply]
    refine Eq.trans ?_ ((congrArg (relativeCohomology.map R R d (e.symm : C(F, F')) he')
      (hc x)).trans (map_zero _))
    have h₁ : MapsTo ((E : C(X × F', X × F)).comp (fibreAt F' x)) (e ⁻¹' S) (Prod.snd ⁻¹' S) :=
      fun _ h => h
    have h₂ : MapsTo (((E : C(X × F', X × F)).comp (fibreAt F' x)).comp (e.symm : C(F, F'))) S
        (Prod.snd ⁻¹' S) := fun v hv => h₁ (he' hv)
    rw [relativeCohomology.map_map R R d _ _ hE _ c h₁,
      relativeCohomology.map_map R R d _ _ h₁ he' c h₂]
    have hcomp : fibreAt F x =
        ((E : C(X × F', X × F)).comp (fibreAt F' x)).comp (e.symm : C(F, F')) :=
      ContinuousMap.ext fun v => Prod.ext rfl (e.apply_symm_apply v).symm
    rw [relativeCohomology.map_congr R R d (mapsTo_fibreAt x S) h₂ hcomp]

/-- In degree zero every pair has the property, as classes are determined by their values. -/
theorem isDetected_zero (S : Set F) : IsDetected R S 0 := by
  intro X _
  refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), fun c hc => ?_⟩
  refine relativeCohomology.eq_zero_of_forall_map_const_eq_zero R c fun p => ?_
  have h₁ : MapsTo (ContinuousMap.const Unit p.2) (∅ : Set Unit) S := mapsTo_empty _ _
  have h₂ : MapsTo ((fibreAt F p.1).comp (ContinuousMap.const Unit p.2)) (∅ : Set Unit)
      (Prod.snd ⁻¹' S) := mapsTo_empty _ _
  have h := relativeCohomology.map_map R R 0 (fibreAt F p.1) (ContinuousMap.const Unit p.2)
    (mapsTo_fibreAt p.1 S) h₁ c h₂
  rw [hc p.1, map_zero] at h
  exact h.symm

/-- In degree zero the product with the line has no cohomology relative to a subset that contains
all points of non-zero height. -/
theorem subsingleton_line_zero {Y : Type} [TopologicalSpace Y] (S : Set Y) :
    Subsingleton (relativeCohomology R (Y × ℝ) R
      (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) 0) := by
  have hsub : (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' Iio 0 : Set (Y × ℝ)) ⊆
      Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) :=
    union_subset_union_right _ (preimage_mono fun _ hx => ne_of_lt hx)
  refine relativeCohomology.subsingleton_of_forall fun φ hφ => ?_
  have : Subsingleton (relativeCohomology R (Y × ℝ) R
      (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' Iio 0) 0) :=
    relativeCohomology.subsingleton_prod_line_negative R R S 0
  have h : φ ∈ relativeCoboundaries R (Y × ℝ) R (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' Iio 0) 0 :=
    mem_relativeCoboundaries_of_subsingleton ⟨relativeCochains_le_of_subset hsub 0 hφ.1, hφ.2⟩
  exact mem_relativeCoboundaries_zero_iff.2 (mem_relativeCoboundaries_zero_iff.1 h)

/-- The property passes to the product with the line, one degree higher. -/
theorem IsDetected.line {S : Set F} (hS : IsOpen S) {d : ℕ} (h : IsDetected R S d) :
    IsDetected R (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (F × ℝ)) (d + 1) := by
  intro X _
  let S' : Set (X × F) := Prod.snd ⁻¹' S
  have hS' : IsOpen S' := hS.preimage continuous_snd
  let E : X × (F × ℝ) ≃ₜ (X × F) × ℝ := (Homeomorph.prodAssoc X F ℝ).symm
  have hE : MapsTo (E : C(X × (F × ℝ), (X × F) × ℝ))
      (Prod.snd ⁻¹' (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)))
      (Prod.fst ⁻¹' S' ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) := fun _ h => h
  have hE' : MapsTo (E.symm : C((X × F) × ℝ, X × (F × ℝ)))
      (Prod.fst ⁻¹' S' ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ))
      (Prod.snd ⁻¹' (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ))) := fun _ h => h
  have hb : ∀ k, Function.Bijective
      (relativeCohomology.map R R k (E : C(X × (F × ℝ), (X × F) × ℝ)) hE) :=
    fun k => relativeCohomology.bijective_map_of_inverse R R k _ _ hE hE'
      (ContinuousMap.ext E.symm_apply_apply) (ContinuousMap.ext E.apply_symm_apply)
  refine ⟨fun k hk => ?_, fun c hc => ?_⟩
  · cases k with
    | zero =>
      have := subsingleton_line_zero (R := R) S'
      exact (hb 0).2.subsingleton
    | succ j =>
      have := (h X).1 j (by omega)
      have := (relativeCohomology.bijective_crossProduct_stepClass R hS' j).2.subsingleton
      exact (hb (j + 1)).2.subsingleton
  · obtain ⟨c, rfl⟩ := (hb (d + 1)).2 c
    obtain ⟨a, rfl⟩ := (relativeCohomology.bijective_crossProduct_stepClass R hS' d).2 c
    have ha : a = 0 := (h X).2 a fun x => by
      have h₁ : MapsTo (fibreAt F x) S S' := fun _ h => h
      have h₂ := relativeCohomology.map_crossProduct R
        (isOpen_preimage_fst_of_isOpen hS' ({0}ᶜ : Set ℝ))
        (isOpen_preimage_snd_of_isOpen S' (B := ({0}ᶜ : Set ℝ)) isOpen_compl_singleton)
        (isOpen_preimage_fst_of_isOpen hS ({0}ᶜ : Set ℝ))
        (isOpen_preimage_snd_of_isOpen S (B := ({0}ᶜ : Set ℝ)) isOpen_compl_singleton)
        (fibreAt F x) (ContinuousMap.id ℝ) h₁ (mapsTo_id _) a
        (relativeCohomology.stepClass R continuous_id id_ne_zero_of_mem_compl_zero)
      rw [relativeCohomology.map_id R R _ 1 (mapsTo_id _), LinearMap.id_apply] at h₂
      refine (relativeCohomology.bijective_crossProduct_stepClass R hS d).1 ?_
      refine (h₂.symm.trans ?_).trans (LinearMap.map_zero₂ _ _).symm
      refine Eq.trans ?_ (hc x)
      exact (relativeCohomology.map_map R R (d + 1) _ (fibreAt (F × ℝ) x) hE (mapsTo_fibreAt x _) _
        (hE.comp (mapsTo_fibreAt x _))).symm
    rw [ha]
    exact (congrArg _ (LinearMap.map_zero₂ _ _)).trans (map_zero _)

/-- A complex vector of dimension `n + 1` as a vector of dimension `n` and two real numbers. -/
noncomputable def splitLast (n : ℕ) : (Fin (n + 1) → ℂ) ≃ₜ ((Fin n → ℂ) × ℝ) × ℝ where
  toFun z := ((fun i => z i.castSucc, (z (Fin.last n)).re), (z (Fin.last n)).im)
  invFun p := Fin.snoc p.1.1 ⟨p.1.2, p.2⟩
  left_inv z := funext fun i => Fin.lastCases (by simp) (fun j => by simp) i
  right_inv p := by simp
  continuous_toFun := by
    refine ((continuous_pi fun i => continuous_apply _).prodMk ?_).prodMk ?_
    · exact Complex.continuous_re.comp (continuous_apply _)
    · exact Complex.continuous_im.comp (continuous_apply _)
  continuous_invFun := continuous_pi fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      have h : (fun p : ((Fin n → ℂ) × ℝ) × ℝ => (⟨p.1.2, p.2⟩ : ℂ)) =
          fun p => (p.1.2 : ℂ) + (p.2 : ℂ) * Complex.I := by
        funext p
        exact Complex.ext (by simp) (by simp)
      rw [h]
      fun_prop
    · simp only [Fin.snoc_castSucc]
      fun_prop

/-- **Products with a complex vector space.**  For every space `X` the product of `X` with the
pair `(ℂ^n, ℂ^n ∖ 0)` has no cohomology in degrees below `2 n`, and its classes of degree `2 n`
are determined by their restrictions to the fibres. -/
theorem isDetected_complex (n : ℕ) : IsDetected R ({0}ᶜ : Set (Fin n → ℂ)) (2 * n) := by
  induction n with
  | zero => exact isDetected_zero _
  | succ n ih =>
    refine IsDetected.of_homeomorph ((ih.line isOpen_compl_singleton).line
      ((isOpen_compl_singleton.preimage continuous_fst).union
        (isOpen_compl_singleton.preimage continuous_snd))) (splitLast n) ?_
    ext z
    change ((¬ (fun i : Fin n => z i.castSucc) = 0 ∨ ¬ (z (Fin.last n)).re = 0) ∨
      ¬ (z (Fin.last n)).im = 0) ↔ ¬ z = 0
    rw [← not_and_or, ← not_and_or, not_iff_not]
    refine ⟨fun h => funext fun i => Fin.lastCases (Complex.ext h.1.2 h.2) (congrFun h.1.1) i,
      ?_⟩
    rintro rfl
    exact ⟨⟨rfl, rfl⟩, rfl⟩

end Checks.ThomClass

import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Maps out of the affine disc

The disc around a tuple of points is local along the neighbourhoods of the graphs: a function that
is invertible on the graphs is invertible. So, when the neighbourhoods are affine, a map from the
disc to any scheme, separated or not, is determined by its restrictions to them: its equaliser with
another one is locally closed and contains the closed points, hence is everything.

## Main results

* `ClassicalLanglands.affineDisc_hom_ext`
* `ClassicalLanglands.IsDiscInclusion.unique_of_isAffine`
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace ClassicalLanglands

/-- A function is invertible if it is so after a surjective change of scheme. -/
theorem isUnit_of_surjective {Z Z' : Scheme.{u}} (f : Z' ⟶ Z) [Surjective f] {s : Γ(Z, ⊤)}
    (h : IsUnit (f.appTop s)) : IsUnit s := by
  refine RingedSpace.isUnit_of_isUnit_germ Z.toSheafedSpace ⊤ s fun z hz => ?_
  have hz' : z ∈ Z.basicOpen s := by
    obtain ⟨z', rfl⟩ := f.surjective z
    have h1 : z' ∈ f ⁻¹ᵁ Z.basicOpen s := by
      rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ h]
      exact trivial
    exact h1
  exact (Z.mem_basicOpen s z hz).1 hz'

/-- Two maps from an affine scheme to any scheme agree if they agree on subschemes that contain the
closed points and see every function. -/
theorem hom_ext_of_closedPoints {R : CommRingCat.{u}} {Y : Scheme.{u}} {ι : Type*}
    {Z : ι → Scheme.{u}} (π : ∀ n, Z n ⟶ Spec R)
    (hcl : ∀ q : PrimeSpectrum R, q.asIdeal.IsMaximal → ∃ n, q ∈ Set.range (π n))
    (hinj : ∀ r : Γ(Spec R, ⊤), (∀ n, (π n).appTop r = 0) → r = 0)
    {u v : Spec R ⟶ Y} (h : ∀ n, π n ≫ u = π n ≫ v) : u = v := by
  let w : ∀ n, Z n ⟶ equalizer u v := fun n => equalizer.lift (π n) (h n)
  have hw : ∀ n, w n ≫ equalizer.ι u v = π n := fun n => equalizer.lift_ι _ _
  have htop : (equalizer.ι u v).coborderRange = ⊤ := by
    refine top_le_iff.1 fun p _ => ?_
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    obtain ⟨n, z, hz⟩ := hcl ⟨m, hm.isPrime⟩ hm
    refine ((PrimeSpectrum.le_iff_specializes p ⟨m, hm.isPrime⟩).1 hpm).mem_open
      (equalizer.ι u v).coborderRange.isOpen (subset_coborder ⟨w n z, ?_⟩)
    rw [← Scheme.Hom.comp_apply, hw]
    exact hz
  have hc : IsClosedImmersion (equalizer.ι u v) := by
    have : IsIso (equalizer.ι u v).coborderRange.ι := by
      rw [htop, ← Scheme.topIso_hom]
      infer_instance
    rw [← (equalizer.ι u v).liftCoborder_ι]
    infer_instance
  have hinj' : Function.Injective (equalizer.ι u v).appTop := by
    rw [injective_iff_map_eq_zero]
    refine fun r hr => hinj r fun n => ?_
    rw [← hw n, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, hr, map_zero]
  have : IsIso (equalizer.ι u v) := IsClosedImmersion.isIso_of_injective_of_isAffine hinj'
  exact (cancel_epi (equalizer.ι u v)).1 (equalizer.condition u v)

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] {x : ι → (S ⟶ X)}

/-- The neighbourhoods of the graphs have the same points. -/
theorem surjective_graphsNeighbourhood_map (x : ι → (S ⟶ X)) {m n : ℕ} (h : m ⟶ n) :
    Surjective ((graphsNeighbourhood x).map h) := by
  refine ⟨fun z => ?_⟩
  let ιm : (graphsNeighbourhood x).obj m ⟶ pullback X.hom S.hom :=
    (graphsIdeal x ^ (m + 1)).subschemeι
  let ιn : (graphsNeighbourhood x).obj n ⟶ pullback X.hom S.hom :=
    (graphsIdeal x ^ (n + 1)).subschemeι
  have hw : (graphsNeighbourhood x).map h ≫ ιn = ιm :=
    Scheme.IdealSheafData.inclusion_subschemeι _
  have hz : ιn z ∈ Set.range ιm := by
    have h1 : ιn z ∈ Set.range (graphsIdeal x ^ (n + 1)).subschemeι := ⟨z, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_pow_succ] at h1
    show ιn z ∈ Set.range (graphsIdeal x ^ (m + 1)).subschemeι
    rwa [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_pow_succ]
  obtain ⟨t, ht⟩ := hz
  refine ⟨t, ?_⟩
  have : IsClosedImmersion ιn :=
    inferInstanceAs (IsClosedImmersion (graphsIdeal x ^ (n + 1)).subschemeι)
  refine ιn.isClosedEmbedding.injective ?_
  rw [← ht, ← hw]
  rfl

/-- A function on the disc that is invertible on the graphs is invertible. -/
theorem isUnit_of_isUnit_discRestrict {r : discRing x} (h : IsUnit (discRestrict x 0 r)) :
    IsUnit r := by
  have hn : ∀ n, IsUnit (discRestrict x n r) := fun n => by
    have := surjective_graphsNeighbourhood_map x (homOfLE (Nat.zero_le n))
    refine isUnit_of_surjective ((graphsNeighbourhood x).map (homOfLE (Nat.zero_le n))) ?_
    exact (map_discRestrict x (homOfLE (Nat.zero_le n)) r).symm ▸ h
  choose u hu using fun n => (hn n).exists_right_inv
  obtain ⟨C, hC⟩ := exists_π_discRing_eq x ⟨fun j => u j.unop, fun {i j} f => by
    refine (hn j.unop).mul_left_cancel (Eq.trans ?_ (hu j.unop).symm)
    rw [← map_discRestrict x f.unop r]
    exact (map_mul ((graphsNeighbourhood x).map f.unop).appTop.hom _ _).symm.trans
      ((congrArg _ (hu i.unop)).trans (map_one _))⟩
  refine IsUnit.of_mul_eq_one C (sub_eq_zero.1 (eq_zero_of_forall_mem_discKer x _ fun n => ?_))
  rw [mem_discKer, map_sub, map_mul, map_one, sub_eq_zero]
  exact (congrArg (discRestrict x n r * ·) (hC (op n))).trans (hu n)

variable [∀ n, IsAffine ((graphsNeighbourhood x).obj n)]

/-- Two maps from the disc to any scheme that agree on the neighbourhoods of the graphs are equal,
when these are affine. -/
theorem affineDisc_hom_ext {Y : Scheme.{u}} {f g : affineDisc x ⟶ Y}
    (h : ∀ n, neighbourhoodToDisc x n ≫ f = neighbourhoodToDisc x n ≫ g) : f = g := by
  have hstep (m : ℕ) :
      Function.Surjective ((graphsNeighbourhood x).map (homOfLE m.le_succ)).appTop.hom := by
    have := isClosedImmersion_graphsNeighbourhood_map x (homOfLE m.le_succ)
    exact Scheme.Hom.app_surjective _ ⊤ (isAffineOpen_top ((graphsNeighbourhood x).obj (m + 1)))
  have hsurj : Function.Surjective (discRestrict x 0) := fun a => by
    obtain ⟨σ, hσ, rfl⟩ := exists_mem_sections_of_surjective
      (((graphsNeighbourhood x).op ⋙ Scheme.Γ) ⋙ forget CommRingCat) hstep 0 a
    obtain ⟨r, hr⟩ := exists_π_discRing_eq x ⟨σ, hσ⟩
    exact ⟨r, hr (op 0)⟩
  refine hom_ext_of_closedPoints (R := discRing x) (neighbourhoodToDisc x)
    (fun q hq => ⟨0, ?_⟩) (fun r hr => ?_) h
  · have hle : RingHom.ker (discRestrict x 0) ≤ q.asIdeal := fun r hr => by
      by_contra hrq
      obtain ⟨a, t, ht, hat⟩ := hq.exists_inv hrq
      refine hq.ne_top (Ideal.eq_top_of_isUnit_mem _ ht (isUnit_of_isUnit_discRestrict ?_))
      rw [eq_sub_of_add_eq' hat, map_sub, map_mul, RingHom.mem_ker.1 hr, mul_zero, sub_zero,
        map_one]
      exact isUnit_one
    have hq' : q ∈ Set.range (PrimeSpectrum.comap (discRestrict x 0)) := by
      rw [range_comap_of_surjective _ _ hsurj]
      exact hle
    obtain ⟨p, hp⟩ := hq'
    obtain ⟨z, hz⟩ := ((graphsNeighbourhood x).obj 0).toSpecΓ.surjective p
    refine ⟨z, ?_⟩
    rw [← hp, ← hz]
    rfl
  · refine (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (discRing x)).hom).1
      ((eq_zero_of_forall_mem_discKer x _ fun n => ?_).trans (map_zero _).symm)
    rw [mem_discKer]
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (appTop_neighbourhoodToDisc x n)) r).symm.trans (hr n)

/-- There is at most one inclusion of the disc, whether or not `X` is separated. -/
theorem IsDiscInclusion.unique_of_isAffine {i j : affineDisc x ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) (hj : IsDiscInclusion x j) : i = j :=
  affineDisc_hom_ext fun n => (hi n).trans (hj n).symm

end ClassicalLanglands

import Canon.ClassicalLanglands.LoopQuotientSheaf
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Action
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Cover
import Canon.Lemmas.RingTheory.Flat.FiniteFamilyDescent

/-!
# The fibres of `LG → LG/L⁺G`

A loop that becomes an arc on a covering is an arc, because its polar coefficients vanish there.
So at every algebra two loops have the same class in the quotient sheaf exactly when they differ
by a unique arc: together with the local lifts this says that `LG → LG/L⁺G` is an `L⁺G`-torsor.

## Main results

* `AlgebraicGeometry.mem_range_toLoopGroup_of_coeff`: a loop without polar part is an arc.
* `AlgebraicGeometry.loopQuotientPoint_eq_iff`: the fibres are the orbits of the arcs.
* `AlgebraicGeometry.loopQuotientPoint_injective_of_faithfullyFlat`: classes of loops are
  separated for faithfully flat maps, of finite presentation or not.
-/

noncomputable section

universe u

open CategoryTheory Opposite HopfAlgebra

namespace AlgebraicGeometry

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] {R : CommAlgCat.{u} k}

/-- A loop without polar part is an arc. -/
theorem mem_range_toLoopGroup_of_coeff {g : LoopGroup k H R}
    (h : ∀ (a : H) (n : ℤ), n < 0 → ((Units.val g).ofConv a).coeff n = 0) :
    g ∈ (ArcGroup.toLoopGroup k H R).range := by
  let ι := LaurentSeries.ofPowerSeriesAlgHom k R
  have hmem : ∀ a, (Units.val g).ofConv a ∈ ι.range := fun a => by
    refine ⟨PowerSeries.mk fun n => ((Units.val g).ofConv a).coeff n, ?_⟩
    refine HahnSeries.ext (funext fun n => ?_)
    change (HahnSeries.ofPowerSeries ℤ R _).coeff n = _
    rw [PowerSeries.coeff_coe]
    split_ifs with hn
    · exact (h a n hn).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.1 hn)]
  have hinj : Function.Injective ι := HahnSeries.ofPowerSeries_injective
  refine ⟨Points.ofAlgHom k H ((AlgEquiv.ofInjective ι hinj).symm.toAlgHom.comp
    ((Units.val g).ofConv.codRestrict ι.range hmem)), ?_⟩
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
  change ι ((AlgEquiv.ofInjective ι hinj).symm ⟨(Units.val g).ofConv a, hmem a⟩) = _
  exact congrArg Subtype.val ((AlgEquiv.ofInjective ι hinj).apply_symm_apply _)

/-- A loop that becomes an arc along maps that are jointly injective on the base is an arc. -/
theorem mem_range_toLoopGroup_of_jointlyInjective {ι : Type*} {Y : ι → CommAlgCat.{u} k}
    (φ : ∀ i, R ⟶ Y i) (hφ : ∀ r : R, (∀ i, (φ i).hom r = 0) → r = 0) {g : LoopGroup k H R}
    (h : ∀ i, loopBaseChange (φ i) g ∈
      (ArcGroup.toLoopGroup k H (Y i)).range) :
    g ∈ (ArcGroup.toLoopGroup k H R).range := by
  refine mem_range_toLoopGroup_of_coeff fun a n hn => hφ _ fun i => ?_
  obtain ⟨b, hb⟩ := h i
  have h1 := congrArg (fun u : LoopGroup k H (Y i) => ((Units.val u).ofConv a).coeff n) hb
  refine h1.symm.trans ?_
  change (HahnSeries.ofPowerSeries ℤ (Y i) ((Units.val b).ofConv a)).coeff n = 0
  rw [PowerSeries.coeff_coe, if_pos hn]

/-- A loop that becomes an arc on an fppf covering is an arc. -/
theorem mem_range_toLoopGroup_of_cover {S : Sieve (op R)}
    (hS : S ∈ affineFppfTopology (CommRingCat.of k) (op R)) {g : LoopGroup k H R}
    (h : ∀ (T : CommAlgCat.{u} k) (φ : R ⟶ T), S φ.op →
      loopBaseChange φ g ∈ (ArcGroup.toLoopGroup k H T).range) :
    g ∈ (ArcGroup.toLoopGroup k H R).range := by
  obtain ⟨ι, _, Y, φ, hmem, hflat, hsurj⟩ := exists_finite_flat_family_of_mem hS
  refine mem_range_toLoopGroup_of_jointlyInjective φ (fun r hr => ?_) fun i => h _ _ (hmem i)
  let : ∀ i, Algebra R (Y i) := fun i => (φ i).hom.toRingHom.toAlgebra
  have : ∀ i, Module.Flat R (Y i) := fun i => RingHom.flat_algebraMap_iff.1 (hflat i)
  exact Algebra.TensorProduct.eq_of_forall_algebraMap_eq hsurj fun i =>
    (hr i).trans (map_zero _).symm

variable (k H R)

/-- At every algebra two loops have the same class exactly when they differ by an arc. -/
theorem loopQuotientPoint_eq_iff (g g' : LoopGroup k H R) :
    loopQuotientPoint k H R g = loopQuotientPoint k H R g' ↔
      g⁻¹ * g' ∈ (ArcGroup.toLoopGroup k H R).range := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨S, hS, hloc⟩ := exists_cover_of_loopQuotientPoint_eq h
    refine mem_range_toLoopGroup_of_cover hS fun T φ hφ => ?_
    obtain ⟨a, ha⟩ := hloc T φ hφ
    refine ⟨a, ?_⟩
    rw [map_mul, map_inv]
    exact (inv_mul_cancel_left (G := LoopGroup k H T) (loopBaseChange φ g) _).symm.trans
      (congrArg _ ha.symm)
  · obtain ⟨a, ha⟩ := h
    exact congrArg (fun c => (toSheafify (affineFppfTopology (CommRingCat.of k))
      (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})).app (op (op R)) (ULift.up c))
      (QuotientGroup.eq.2 ⟨a, ha⟩ : AffineGrassmannian.ofLoop k H R g =
        AffineGrassmannian.ofLoop k H R g')

/-- At every algebra the arcs act simply transitively on the loops with a given class. -/
theorem existsUnique_arc_of_loopQuotientPoint_eq {g g' : LoopGroup k H R}
    (h : loopQuotientPoint k H R g = loopQuotientPoint k H R g') :
    ∃! a : ArcGroup k H R, g * ArcGroup.toLoopGroup k H R a = g' := by
  obtain ⟨a, ha⟩ := (loopQuotientPoint_eq_iff k H R g g').1 h
  refine ⟨a, show _ = _ by rw [ha, mul_inv_cancel_left], fun b hb => ?_⟩
  have : ArcGroup.toLoopGroup k H R b = ArcGroup.toLoopGroup k H R a := by
    rw [ha, ← show _ = g' from hb, inv_mul_cancel_left]
  exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x =>
    HahnSeries.ofPowerSeries_injective
      (congrArg (fun u : LoopGroup k H R => (Units.val u).ofConv x) this)))

/-- Classes of loops that agree after a faithfully flat extension agree. -/
theorem loopQuotientPoint_injective_of_faithfullyFlat {T : CommAlgCat.{u} k} (φ : R ⟶ T)
    (hφ : φ.hom.toRingHom.FaithfullyFlat) {g g' : LoopGroup k H R}
    (h : (loopQuotient k H).map φ (loopQuotientPoint k H R g) =
      (loopQuotient k H).map φ (loopQuotientPoint k H R g')) :
    loopQuotientPoint k H R g = loopQuotientPoint k H R g' := by
  rw [loopQuotientPoint_baseChange, loopQuotientPoint_baseChange, loopQuotientPoint_eq_iff] at h
  refine (loopQuotientPoint_eq_iff k H R g g').2
    (mem_range_toLoopGroup_of_jointlyInjective (fun _ : Unit => φ)
      (fun r hr => hφ.injective ((hr ()).trans (map_zero _).symm)) fun _ => ?_)
  rw [map_mul, map_inv]
  exact h

end AlgebraicGeometry

end

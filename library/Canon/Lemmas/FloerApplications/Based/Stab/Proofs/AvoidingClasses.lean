/-
Lemmas only: classes with a disk that avoids some points.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain

/-!
# Classes with a disk that avoids some points

The classes of Whitney disks with a representative no value of which contains one of given points
are kept by juxtaposition and have inverses of the same kind, and their domains vanish at these
points.

## Main results

* `FarFloer.Based.OneCircle.HasAvoidingRep.juxtapose`: juxtaposition.
* `FarFloer.Based.OneCircle.HasAvoidingRep.exists_inverse`: inverses.
* `FarFloer.Based.OneCircle.HasAvoidingRep.domain_eq_zero`: the domain at the points.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis SymmetricProductSpace

noncomputable section

namespace FarFloer.Based.OneCircle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {x y z : SymmetricProductSpace S d} {o : S}
  {P : Set S}

/-- Some disk of the class has no value with one of the points of `P` among its points. -/
def HasAvoidingRep (P : Set S) (φ : WhitneyClass (torus a) (torus b) x y) : Prop :=
  ∃ u, Quot.mk _ u = φ ∧ ∀ q, ∀ o ∈ P, o ∉ points (u.1 q)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Juxtaposed classes avoid the points. -/
theorem HasAvoidingRep.juxtapose {φ : WhitneyClass (torus a) (torus b) x y}
    {ψ : WhitneyClass (torus a) (torus b) y z} (hφ : HasAvoidingRep P φ)
    (hψ : HasAvoidingRep P ψ) : HasAvoidingRep P (FloerAnalysis.juxtapose φ ψ) := by
  obtain ⟨u, rfl, hu⟩ := hφ
  obtain ⟨v, rfl, hv⟩ := hψ
  refine ⟨⟨juxtaposeDisk u v, isWhitneyDisk_juxtaposeDisk u v⟩, rfl, fun q o ho => ?_⟩
  show o ∉ points (if (q : ℂ).im ≤ 0 then u.1 (lowerHalf q) else v.1 (upperHalf q))
  split_ifs
  exacts [hu _ o ho, hv _ o ho]

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The constant class at a point of both tori that contains none of the points. -/
theorem hasAvoidingRep_refl (hx : x ∈ torus a ∩ torus b) (ho : ∀ o ∈ P, o ∉ points x) :
    HasAvoidingRep P ((classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _)) :=
  ⟨toDisk (Path.refl (constArc x hx)), rfl, fun _ => ho⟩

/-- Inverse classes avoid the points and have the opposite domains. -/
theorem HasAvoidingRep.exists_inverse (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b)
    {φ : WhitneyClass (torus a) (torus b) x y} (hφ : HasAvoidingRep P φ) :
    ∃ ψ : WhitneyClass (torus a) (torus b) y x, HasAvoidingRep P ψ ∧
      FloerAnalysis.juxtapose φ ψ = (classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _) ∧
      ∀ f, IsDomain a b φ f → IsDomain a b ψ (-f) := by
  obtain ⟨u, rfl, hu⟩ := hφ
  set ψ : WhitneyClass (torus a) (torus b) y x :=
    Quot.mk _ (toDisk (toPath (hx := hx) (hy := hy) u).symm)
  have he : FloerAnalysis.juxtapose (Quot.mk _ u) ψ =
      (classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _) := by
    refine (Equiv.eq_symm_apply _).2 ((classEquiv_juxtapose hx hy hx _ _).trans ?_)
    show (Path.Homotopic.Quotient.mk (toPath u)).trans
      (Path.Homotopic.Quotient.mk (toPath (toDisk (toPath u).symm))) = _
    rw [toPath_toDisk, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
  refine ⟨ψ, ⟨_, rfl, fun q o ho => ?_⟩, he, fun f hf p hp n => ?_⟩
  · obtain ⟨⟨t, s⟩, rfl⟩ := surjective_strip q
    show o ∉ points (toDiskMap _ (strip (t, s)))
    rw [toDiskMap_strip]
    exact hu _ o ho
  · obtain ⟨g, hg⟩ := exists_isDomain ψ
    have := (he ▸ isDomain_juxtapose hx hy hx hf hg).eqOn (Signs.isDomain_refl hx) hp
    rw [hg p hp n, show g p = (-f) p by simp only [Pi.add_apply, Pi.zero_apply] at this
                                        simp only [Pi.neg_apply]; linarith]

omit [RiemannSurface S] [Nonempty S] in
/-- A disk that avoids a point has multiplicity zero there. -/
theorem hasMultiplicity_zero_of_avoids {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ q, o ∉ points (u q)) : HasMultiplicity SymmetricProductSpace.mk o u 0 := by
  refine ⟨∅, fun _ => 0, fun z hz => iff_of_false ?_ (Finset.notMem_empty _),
    fun z hz => absurd hz (Finset.notMem_empty _), by simp⟩
  rintro ⟨r, hr, k, hk⟩
  refine hu ⟨z, hz⟩ ?_
  rw [diskExtension, dif_pos hz] at hr
  rw [← hr]
  exact mem_points_mk.2 ⟨k, hk⟩

omit [RiemannSurface S] [Nonempty S] in
/-- The domain vanishes at the points that the class avoids. -/
theorem HasAvoidingRep.domain_eq_zero {φ : WhitneyClass (torus a) (torus b) x y}
    (hφ : HasAvoidingRep P φ) {f : S → ℤ} (hf : IsDomain a b φ f) (hoP : o ∈ P)
    (ho : o ∈ offCurves a b) : f o = 0 := by
  obtain ⟨⟨u, hu⟩, rfl, h⟩ := hφ
  exact ((hf o ho 0).1
    ⟨u, hu, rfl, hasMultiplicity_zero_of_avoids fun q => h q o hoP⟩).symm

end FarFloer.Based.OneCircle

end

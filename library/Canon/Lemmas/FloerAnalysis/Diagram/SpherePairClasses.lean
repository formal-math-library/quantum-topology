/-
The generators, classes of discs and disc counts of the sphere diagram with two basepoints.
-/
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.HeegaardFloer.SphereComplex
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairRegions

/-!
# Classes of discs on the sphere diagram

The two great circles of `SpherePair.diagram` meet at `1` and `-1`.  A class of discs in the first
symmetric product is told apart by its turns about the four reference points; each bigon gives
one of index one, and a constant disc one of multiplicity zero.  For the complex structure the
two bigons without basepoints cancel in the count.

## Main results

* `FloerAnalysis.SpherePair.generator_cases`: the generators are `plus` and `minus`.
* `FloerAnalysis.SpherePair.exists_turns_class`: index and multiplicities of every class.
* `FloerAnalysis.SpherePair.exists_bigon_class`, `FloerAnalysis.SpherePair.exists_constant_class`:
  the classes of the bigons and of a point.
* `FloerAnalysis.SpherePair.diskCount_sym_eq_zero`: no count is non-zero.
-/

open Set Topology OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.SpherePair

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface powerCharted
  power_isManifold power_isManifold_real

/-- The point `1` as a point of the first symmetric product. -/
def plusPoint : SymmetricProductSpace (OnePoint ℂ) 1 := SymmetricProductSpace.mk (pt 1)

/-- The point `-1` as a point of the first symmetric product. -/
def minusPoint : SymmetricProductSpace (OnePoint ℂ) 1 := SymmetricProductSpace.mk (pt (-1))

/-- A crossing of the two great circles gives a generator of the diagram. -/
theorem mk_mem_tori {c : ℂ} (hc : c = 1 ∨ c = -1) :
    SymmetricProductSpace.mk (pt c) ∈
      torus (Set.range ∘ diagram.lower) ∩ torus (Set.range ∘ diagram.upper) := by
  refine (congrArg₂ (fun a b : Fin 1 → Set (OnePoint ℂ) =>
    SymmetricProductSpace.mk (pt c) ∈ torus a ∩ torus b) curves_eq.1 curves_eq.2).mpr ?_
  have h := mem_both_iff.2 (show ((c : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∨
    ((c : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) from hc.imp (congrArg _) (congrArg _))
  exact ⟨⟨pt c, fun k => by rw [Subsingleton.elim k 0]; exact h.1, rfl⟩,
    ⟨pt c, fun k => by rw [Subsingleton.elim k 0]; exact h.2, rfl⟩⟩

/-- The generator at `1`. -/
def plus : diagram.Generator := ⟨plusPoint, mk_mem_tori (Or.inl rfl)⟩

/-- The generator at `-1`. -/
def minus : diagram.Generator := ⟨minusPoint, mk_mem_tori (Or.inr rfl)⟩

/-- Every class of disks has four turns; they give its index and its multiplicities. -/
theorem exists_turns_class {A B : Fin 1 → Set (OnePoint ℂ)} (hA : A = realCircle)
    (hB : B = SphereMaslov.unitCircle) {p q : Fin 1 → OnePoint ℂ} {a b : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hp : p = pt a) (hq : q = pt b)
    (φ : WhitneyClass (torus A) (torus B) (SymmetricProductSpace.mk p)
      (SymmetricProductSpace.mk q)) :
    ∃ n : Fin 4 → ℤ, b - a = 2 * ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) ∧
      (∀ μ, IsMaslovIndex A B φ μ ↔ μ = ∑ i, n i) ∧
      ∀ j m, IsClassMultiplicity A B (regionMark j) φ m → m = n j := by
  subst hA hB
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv
    (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle SphereMaslov.unitCircle
    p q).surjective φ
  induction ψ using Quot.ind with
  | _ u =>
    choose n hn using fun i => exists_turns (im_regionPoint_ne_zero i)
      (norm_regionPoint_ne_one i) u.2
    refine ⟨n, sub_eq_two_mul_turns u.2 ha hb hp hq hn, fun μ => ?_, fun j m hm => ?_⟩
    · exact (ComplexTransport.hasClassMaslovIndex_classEquiv_iff
        (FirstPower.symmDiffeomorph (OnePoint ℂ))
        (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ μ).trans
        (hasClassMaslovIndex_mk_iff u.2 hn μ)
    · exact eq_turns_of_hasClassMultiplicity u.2 (im_regionPoint_ne_zero j)
        (norm_regionPoint_ne_one j) (sameRegion_regionPoint_iff.2 rfl) (hn j)
        ((ComplexTransport.hasClassMultiplicity_classEquiv_iff
          (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
          (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ _ m).1 hm)

/-- The bigon `i` gives a class with multiplicity one in it and zero in the others. -/
theorem exists_bigon_class {A B : Fin 1 → Set (OnePoint ℂ)} (hA : A = realCircle)
    (hB : B = SphereMaslov.unitCircle) (i : Fin 4) {p q : Fin 1 → OnePoint ℂ}
    (hp : p = pt (corner i)) (hq : q = pt (-corner i)) :
    ∃ φ : WhitneyClass (torus A) (torus B) (SymmetricProductSpace.mk p)
      (SymmetricProductSpace.mk q), IsMaslovIndex A B φ 1 ∧
      ∀ j, IsClassMultiplicity A B (regionMark j) φ (if j = i then 1 else 0) := by
  subst hA hB hp hq
  refine ⟨MaslovTransport.classEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ _
    (bigonClass i (isWhitneyDisk_bigon i)), ?_, fun j => ?_⟩
  · exact (ComplexTransport.hasClassMaslovIndex_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ))
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ 1).2
      ((hasClassMaslovIndex_bigonClass_iff _ 1).2 rfl)
  · exact (ComplexTransport.hasClassMultiplicity_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) _ _ _ _ _).2
      ((hasClassMultiplicity_bigonClass_iff _ (im_regionPoint_ne_zero j)
        (norm_regionPoint_ne_one j) (sameRegion_regionPoint_iff.2 rfl) _).2 rfl)

/-- The constant disk at a crossing gives a class with multiplicity zero off the circles. -/
theorem exists_constant_class {A B : Fin 1 → Set (OnePoint ℂ)} (hA : A = realCircle)
    (hB : B = SphereMaslov.unitCircle) {p : Fin 1 → OnePoint ℂ}
    (hp : SymmetricProductSpace.mk p ∈ torus A ∩ torus B) :
    ∃ φ : WhitneyClass (torus A) (torus B) (SymmetricProductSpace.mk p)
      (SymmetricProductSpace.mk p), ∀ j, IsClassMultiplicity A B (regionMark j) φ 0 := by
  subst hA hB
  refine ⟨Quot.mk _ ⟨ContinuousMap.const _ (SymmetricProductSpace.mk p), fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ => hp.1, fun _ _ _ => hp.2⟩, fun j => ?_⟩
  refine ⟨ContinuousMap.const _ (SymmetricProductSpace.mk p), _, rfl, ∅, fun _ => 0,
    fun z hz => ?_, by simp, by simp⟩
  simp only [Finset.notMem_empty, iff_false, not_exists, not_and]
  intro r hr k hk
  have hext : diskExtension (ContinuousMap.const _ (SymmetricProductSpace.mk p)) z =
      SymmetricProductSpace.mk p := by
    unfold diskExtension
    split_ifs
    rfl
  obtain rfl := mk_injective (hr.trans hext)
  obtain ⟨s, hs, he⟩ := hp.1
  obtain rfl := mk_injective he
  have h := hs k
  rw [hk, regionMark, coe_mem_realCircle] at h
  exact im_regionPoint_ne_zero j h

/-- The two generators differ. -/
theorem plus_ne_minus : plus ≠ minus := fun h => by
  have h' := mk_injective (congrArg Subtype.val h)
  have h'' := OnePoint.coe_eq_coe.1 (congrFun h' 0)
  norm_num at h''

/-- The two filtering points differ. -/
theorem regionMark_one_ne_two : regionMark 1 ≠ regionMark 2 := fun h => by
  have h' := congrArg bigonDifference h
  rw [bigonDifference_regionMark, bigonDifference_regionMark] at h'
  simp at h'

/-- The two common points of the circles in the first power of the sphere. -/
theorem eq_plus_or_eq_minus {x : Fin 1 → OnePoint ℂ}
    (hx : x ∈ torus.model qS realCircle ∩ torus.model qS unitCircle) :
    x = pt 1 ∨ x = pt (-1) := by
  obtain ⟨h1, h2⟩ := hx
  rw [FirstPower.mem_torus_model_iff] at h1 h2
  rcases mem_both_iff.1 ⟨h1, h2⟩ with h | h
  · exact Or.inl (funext fun k => by rw [Subsingleton.elim k 0, h])
  · exact Or.inr (funext fun k => by rw [Subsingleton.elim k 0, h])

open Classical in
/-- In the first power of the sphere no pair of crossings has a non-zero count of discs that
avoid the two basepoints. -/
theorem diskCount_eq_zero {x y : Fin 1 → OnePoint ℂ}
    (hx : x ∈ torus.model qS realCircle ∩ torus.model qS unitCircle)
    (hy : y ∈ torus.model qS realCircle ∩ torus.model qS unitCircle) :
    diskCount qS realCircle unitCircle sphereJ x y (fun φ =>
      (∀ μ, HasClassMaslovIndex qS realCircle unitCircle φ μ → μ = 1) ∧ ∀ i,
        (∀ n, HasClassMultiplicity qS realCircle unitCircle (basepoint i) φ n ↔ n = 0) ∧
          ∀ n, HasClassMultiplicity qS realCircle unitCircle (basepoint i) φ n ↔ n = 0) = 0 := by
  have hm : ∀ (k : Fin 4) {x y : Fin 1 → OnePoint ℂ}
      (h : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y (bigon k))
      (i : Fin 2) (n : ℤ), HasClassMultiplicity qS realCircle unitCircle (basepoint i)
        (bigonClass k h) n ↔ n = if ![0, 3] i = k then 1 else 0 := fun k _ _ h i n =>
    hasClassMultiplicity_bigonClass_iff h (im_regionPoint_ne_zero _) (norm_regionPoint_ne_one _)
      (sameRegion_regionPoint_iff.2 rfl) n
  rcases eq_plus_or_eq_minus hx with rfl | rfl <;> rcases eq_plus_or_eq_minus hy with rfl | rfl
  · exact diskCount_self _
  · rw [diskCount_eq_add (i := 1) (j := 2) (by decide) (show IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) (pt 1)
        (pt (-1)) (bigon 1) from isWhitneyDisk_bigon 1)
      (show IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) (pt 1)
        (pt (-1)) (bigon 2) by simpa [corner] using isWhitneyDisk_bigon 2)
      (fun k hk => eq_or_eq_of_pt_corner_one hk.symm), if_pos, if_pos]
    · decide
    all_goals
      refine ⟨fun μ hμ => (hasClassMaslovIndex_bigonClass_iff _ μ).1 hμ,
        fun i => ⟨fun n => ?_, fun n => ?_⟩⟩ <;>
      rw [hm] <;> fin_cases i <;> simp
  · rw [diskCount_eq_add (i := 0) (j := 3) (by decide)
      (by simpa [corner] using isWhitneyDisk_bigon 0)
      (by simpa [corner] using isWhitneyDisk_bigon 3)
      (fun k hk => eq_or_eq_of_pt_corner hk.symm), if_neg, if_neg, add_zero]
    · exact fun h => absurd (((h.2 1).1 1).1 ((hm _ _ _ _).2 rfl)) one_ne_zero
    · exact fun h => absurd (((h.2 0).1 1).1 ((hm _ _ _ _).2 rfl)) one_ne_zero
  · exact diskCount_self _

/-- The coefficients of the differential in the first symmetric product vanish. -/
theorem diskCount_sym_eq_zero {a b : Fin 1 → Set (OnePoint ℂ)} (ha : a = realCircle)
    (hb : b = unitCircle) {x y : SymmetricProductSpace (OnePoint ℂ) 1}
    (hx : x ∈ torus a ∩ torus b) (hy : y ∈ torus a ∩ torus b) :
    diskCount SymmetricProductSpace.mk a b
      (fun _ _ => (Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ) x y
      (fun φ => (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧ ∀ i,
        (∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b (basepoint i) φ n ↔ n = 0) ∧
          ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b (basepoint i) φ n ↔ n = 0) = 0 := by
  subst ha hb
  let e := ComplexTransport.generatorEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ)).toEquiv
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle
  obtain ⟨x', hx'⟩ : ∃ x', e x' = ⟨x, hx⟩ := e.surjective _
  obtain ⟨y', hy'⟩ : ∃ y', e y' = ⟨y, hy⟩ := e.surjective _
  obtain rfl := congrArg Subtype.val hx'
  obtain rfl := congrArg Subtype.val hy'
  refine (ComplexTransport.diskCount_classEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ))
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle
    (ModuliTransport.intertwines_smul_I _) (x' : Fin 1 → OnePoint ℂ) (y' : Fin 1 → OnePoint ℂ)
    fun φ => ?_).trans (diskCount_eq_zero x'.2 y'.2)
  exact and_congr
    (forall_congr' fun μ => imp_congr (ComplexTransport.hasClassMaslovIndex_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ))
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle φ μ) Iff.rfl)
    (forall_congr' fun i => and_congr
      (forall_congr' fun n => iff_congr (ComplexTransport.hasClassMultiplicity_classEquiv_iff
        (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
        (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle _ φ n) Iff.rfl)
      (forall_congr' fun n => iff_congr (ComplexTransport.hasClassMultiplicity_classEquiv_iff
        (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
        (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle _ φ n) Iff.rfl))

/-- The generators are the two crossings. -/
theorem generator_cases (x : diagram.Generator) : x = plus ∨ x = minus := by
  have hx : x.1 ∈ torus realCircle ∩ torus unitCircle :=
    (congrArg₂ (fun a b : Fin 1 → Set (OnePoint ℂ) =>
      x.1 ∈ torus a ∩ torus b) curves_eq.1 curves_eq.2).mp x.2
  obtain ⟨x', hx'⟩ := (ComplexTransport.generatorEquiv
    (FirstPower.symmDiffeomorph (OnePoint ℂ)).toEquiv
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle).surjective ⟨_, hx⟩
  have he := congrArg Subtype.val hx'
  rcases eq_plus_or_eq_minus x'.2 with h | h
  · refine Or.inl (Subtype.ext (he.symm.trans ?_))
    exact (congrArg _ h).trans (FirstPower.symmDiffeomorph_apply _)
  · refine Or.inr (Subtype.ext (he.symm.trans ?_))
    exact (congrArg _ h).trans (FirstPower.symmDiffeomorph_apply _)

end FloerAnalysis.SpherePair

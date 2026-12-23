import Canon.ClassicalLanglands.GraphNeighbourhood
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# Tests of the neighbourhood of a union of graphs
-/

namespace ClassicalLanglands.GraphNeighbourhoodSanity

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {X S T B : Scheme.{u}} {ι κ : Type}

/-- At a point of a section, projecting and applying the section changes nothing. -/
theorem fromSpecResidueField_section {P : Scheme.{u}} (p : P ⟶ S) (σ : S ⟶ P)
    (h : σ ≫ p = 𝟙 S) (s : S) :
    P.fromSpecResidueField (σ s) ≫ p ≫ σ = P.fromSpecResidueField (σ s) := by
  have hinj : Function.Injective (σ.residueFieldMap s).hom := RingHom.injective _
  have hsurj : Function.Surjective (σ.residueFieldMap s).hom := by
    have hcomp : p.residueFieldMap (σ s) ≫ σ.residueFieldMap s =
        (σ ≫ p).residueFieldMap s := (Scheme.residueFieldMap_comp σ p s).symm
    have hiso : IsIso ((σ ≫ p).residueFieldMap s) := by
      rw [Scheme.Hom.residueFieldMap_congr h, Scheme.residueFieldMap_id]
      exact IsIso.comp_isIso' inferInstance (IsIso.id _)
    obtain ⟨j, -, hj⟩ := hiso.out
    rw [← hcomp] at hj
    exact fun a ↦ ⟨(p.residueFieldMap (σ s)).hom (j.hom a), congrArg (fun f ↦ f.hom a) hj⟩
  have : IsIso (σ.residueFieldMap s) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩
  rw [← cancel_epi (Spec.map (σ.residueFieldMap s)),
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, reassoc_of% h]

variable (f : X ⟶ B) (q : S ⟶ B)

/-- A point of `X ×_B S` is on the graph of `p` when its two coordinates agree there. -/
theorem mem_range_graph_iff (p : S ⟶ X) (hp : p ≫ f = q) (g : T ⟶ S) (y : T ⟶ X)
    (hy : y ≫ f = g ≫ q) (t : T) :
    pullback.lift y g hy t ∈ Set.range (pullback.lift p (𝟙 S) (by simp [hp]) : S ⟶ pullback f q) ↔
      T.fromSpecResidueField t ≫ y = T.fromSpecResidueField t ≫ g ≫ p := by
  set σ := pullback.lift p (𝟙 S) (show p ≫ f = 𝟙 S ≫ q by simp [hp]) with hσ
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ⟨g t, ?_⟩⟩
  · have key := fromSpecResidueField_section (pullback.snd f q) σ (pullback.lift_snd _ _ _) s
    rw [hs] at key
    have := congrArg (fun φ ↦ Spec.map ((pullback.lift y g hy).residueFieldMap t) ≫ φ ≫
      pullback.fst f q) key
    simp only [Category.assoc, hσ, pullback.lift_fst,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc,
      pullback.lift_snd_assoc] at this
    exact this.symm
  · have e : T.fromSpecResidueField t ≫ pullback.lift y g hy =
        T.fromSpecResidueField t ≫ g ≫ σ := by
      apply pullback.hom_ext
      · simpa only [σ, Category.assoc, pullback.lift_fst] using h
      · simp only [σ, Category.assoc, pullback.lift_snd, Category.comp_id]
    have := congrArg (fun φ : Spec (T.residueField t) ⟶ pullback f q ↦ φ default) e
    simpa [Scheme.fromSpecResidueField_apply] using this.symm

/-- Lying in the graphs means that the image in `X ×_B S` lies in the union of the graphs. -/
theorem liesInGraphs_iff_range (x : ι → (S ⟶ X)) (hx : ∀ i, x i ≫ f = q) (g : T ⟶ S)
    (y : T ⟶ X) (hy : y ≫ f = g ≫ q) :
    LiesInGraphs x g y ↔
      Set.range (pullback.lift y g hy) ⊆
        ⋃ i, Set.range (pullback.lift (x i) (𝟙 S) (by simp [hx i])) := by
  rw [Set.range_subset_iff]
  refine forall_congr' fun t ↦ ?_
  rw [Set.mem_iUnion]
  exact exists_congr fun i ↦ (mem_range_graph_iff f q (x i) (hx i) g y hy t).symm

/-- Lying off the graphs means that the image in `X ×_B S` does not meet the union of the
graphs. -/
theorem liesOffGraphs_iff_disjoint (x : ι → (S ⟶ X)) (hx : ∀ i, x i ≫ f = q) (g : T ⟶ S)
    (y : T ⟶ X) (hy : y ≫ f = g ≫ q) :
    LiesOffGraphs x g y ↔ Disjoint (Set.range (pullback.lift y g hy))
      (⋃ i, Set.range (pullback.lift (x i) (𝟙 S) (by simp [hx i]) : S ⟶ pullback f q)) := by
  rw [Set.disjoint_left, Set.forall_mem_range]
  refine forall_congr' fun t ↦ ?_
  rw [Set.mem_iUnion, not_exists]
  exact forall_congr' fun i ↦ not_congr (mem_range_graph_iff f q (x i) (hx i) g y hy t).symm

/-- For a separated `X` the union of finitely many graphs is closed. -/
theorem isClosed_graphs [IsSeparated f] [Finite ι] (x : ι → (S ⟶ X)) (hx : ∀ i, x i ≫ f = q) :
    IsClosed (⋃ i, Set.range (pullback.lift (x i) (𝟙 S) (by simp [hx i]) : S ⟶ pullback f q)) := by
  refine isClosed_iUnion_of_finite fun i ↦ ?_
  set σ : S ⟶ pullback f q := pullback.lift (x i) (𝟙 S) (by simp [hx i])
  have : IsClosedImmersion (σ ≫ pullback.snd f q) := by
    rw [pullback.lift_snd]
    infer_instance
  have := IsClosedImmersion.of_comp σ (pullback.snd f q)
  exact σ.isClosedEmbedding.isClosed_range

/-- For a separated `X` the points off the graphs are the points of an open subscheme of
`X ×_B S`, the complement of their union. -/
theorem liesOffGraphs_iff_factors [IsSeparated f] [Finite ι] (x : ι → (S ⟶ X))
    (hx : ∀ i, x i ≫ f = q) :
    ∃ U : (pullback f q).Opens,
      (U : Set ↥(pullback f q)) =
        (⋃ i, Set.range (pullback.lift (x i) (𝟙 S) (by simp [hx i]) : S ⟶ pullback f q))ᶜ ∧
      ∀ {T : Scheme.{u}} (g : T ⟶ S) (y : T ⟶ X) (hy : y ≫ f = g ≫ q),
        LiesOffGraphs x g y ↔ ∃ h : T ⟶ U, h ≫ U.ι = pullback.lift y g hy := by
  refine ⟨⟨_, (isClosed_graphs f q x hx).isOpen_compl⟩, rfl, fun g y hy ↦ ?_⟩
  rw [liesOffGraphs_iff_disjoint f q x hx g y hy]
  refine ⟨fun h ↦ ⟨IsOpenImmersion.lift _ (pullback.lift y g hy) ?_,
    IsOpenImmersion.lift_fac _ _ _⟩, fun ⟨h, e⟩ ↦ ?_⟩
  · rw [Scheme.Opens.range_ι]
    exact Set.disjoint_left.1 h
  · rw [← e, Set.disjoint_left]
    rintro _ ⟨t, rfl⟩
    exact (h t).2

/-- Every point of the graph lies in it. -/
theorem liesInGraphs_point (x : ι → (S ⟶ X)) (g : T ⟶ S) (i : ι) :
    LiesInGraphs x g (g ≫ x i) :=
  fun _ ↦ ⟨i, rfl⟩

/-- A point of the graph is not off it. -/
theorem not_liesOffGraphs_point (x : ι → (S ⟶ X)) (g : T ⟶ S) (i : ι) [Nonempty T] :
    ¬ LiesOffGraphs x g (g ≫ x i) :=
  fun h ↦ h (Classical.arbitrary T) i rfl

/-- With no marked point the neighbourhood is empty and everything is off it. -/
theorem empty_family (x : PEmpty → (S ⟶ X)) (g : T ⟶ S) (y : T ⟶ X) :
    (LiesInGraphs x g y ↔ IsEmpty T) ∧ LiesOffGraphs x g y :=
  ⟨⟨fun h ↦ ⟨fun t ↦ (h t).choose.elim⟩, fun h t ↦ h.elim t⟩, fun _ i ↦ i.elim⟩

/-- Only the image of the family matters, as for diagonals of surjections of finite sets. -/
theorem liesInGraphs_comp_surjective (x : κ → (S ⟶ X)) (φ : ι → κ)
    (hφ : Function.Surjective φ) (g : T ⟶ S) (y : T ⟶ X) :
    (LiesInGraphs (x ∘ φ) g y ↔ LiesInGraphs x g y) ∧
      (LiesOffGraphs (x ∘ φ) g y ↔ LiesOffGraphs x g y) := by
  refine ⟨forall_congr' fun t ↦ (hφ.exists (p := fun i ↦ T.fromSpecResidueField t ≫ y =
    T.fromSpecResidueField t ≫ g ≫ x i)).symm, forall_congr' fun t ↦ (hφ.forall (p := fun i ↦
    T.fromSpecResidueField t ≫ y ≠ T.fromSpecResidueField t ≫ g ≫ x i)).symm⟩

/-- The union of two families: in one or the other at each point, off both. -/
theorem sum_family (x : ι → (S ⟶ X)) (x' : κ → (S ⟶ X)) (g : T ⟶ S) (y : T ⟶ X) :
    (LiesOffGraphs (Sum.elim x x') g y ↔ LiesOffGraphs x g y ∧ LiesOffGraphs x' g y) ∧
      (LiesInGraphs x g y → LiesInGraphs (Sum.elim x x') g y) := by
  refine ⟨⟨fun h ↦ ⟨fun t i ↦ h t (.inl i), fun t i ↦ h t (.inr i)⟩, fun h t i ↦ ?_⟩,
    fun h t ↦ ?_⟩
  · cases i
    · exact h.1 t _
    · exact h.2 t _
  · obtain ⟨i, hi⟩ := h t
    exact ⟨.inl i, hi⟩

/-- Being in the graphs and being off them exclude each other on a non-empty test scheme. -/
theorem not_in_and_off (x : ι → (S ⟶ X)) (g : T ⟶ S) (y : T ⟶ X) [Nonempty T]
    (h : LiesInGraphs x g y) : ¬ LiesOffGraphs x g y := by
  intro h'
  obtain ⟨i, hi⟩ := h (Classical.arbitrary T)
  exact h' _ i hi

/-- Both conditions are stable under base change of the test scheme. -/
theorem comp_test {T' : Scheme.{u}} (x : ι → (S ⟶ X)) (g : T ⟶ S) (y : T ⟶ X) (a : T' ⟶ T)
    (h : LiesInGraphs x g y) : LiesInGraphs x (a ≫ g) (a ≫ y) := by
  intro t
  obtain ⟨i, hi⟩ := h (a t)
  refine ⟨i, ?_⟩
  simpa using congrArg (fun φ ↦ Spec.map (a.residueFieldMap t) ≫ φ) hi

/-- For a point with values in a field the conditions are equality with, respectively difference
from, the marked points. -/
theorem field_point {K : Type u} [Field K] (x : ι → (S ⟶ X)) (g : Spec (.of K) ⟶ S)
    (y : Spec (.of K) ⟶ X) :
    (LiesInGraphs x g y ↔ ∃ i, y = g ≫ x i) ∧ (LiesOffGraphs x g y ↔ ∀ i, y ≠ g ≫ x i) := by
  have : IsIso ((Spec (.of K)).fromSpecResidueField default) := by
    have : IsClosedImmersion ((Spec (.of K)).fromSpecResidueField default) :=
      .of_isPreimmersion _ (isClosed_discrete _)
    have : Surjective ((Spec (.of K)).fromSpecResidueField default) :=
      ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
    exact isIso_of_isClosedImmersion_of_surjective _
  simp [LiesInGraphs, LiesOffGraphs, Unique.forall_iff, cancel_epi]

/-- Of the two rational points of `Spec (ℚ × ℚ)`, either one is off the graph of the other. -/
theorem two_points :
    LiesOffGraphs (fun _ : Unit ↦ Spec.map (CommRingCat.ofHom (RingHom.fst ℚ ℚ))) (𝟙 _)
      (Spec.map (CommRingCat.ofHom (RingHom.snd ℚ ℚ))) := by
  refine (field_point _ _ _).2.mpr fun _ h ↦ ?_
  rw [Category.id_comp] at h
  have := congrArg (fun f ↦ f.hom (1, 0)) (Spec.map_injective h)
  simp at this

/-- Two maps to an affine scheme agree at a point of `Spec B` when their difference takes values in
the ideal of the point. -/
theorem fromSpecResidueField_comp_eq_iff {A B : CommRingCat.{u}} (φ ψ : A ⟶ B) (t : Spec B) :
    (Spec B).fromSpecResidueField t ≫ Spec.map φ = (Spec B).fromSpecResidueField t ≫ Spec.map ψ ↔
      ∀ a, φ.hom a - ψ.hom a ∈ t.asIdeal := by
  obtain ⟨χ, hχ⟩ := Spec.map_surjective ((Spec B).fromSpecResidueField t)
  have hker : RingHom.ker χ.hom = t.asIdeal := by
    have h : (Spec.map χ) (⊥ : PrimeSpectrum ((Spec B).residueField t)) = t := by
      rw [hχ]
      exact Scheme.fromSpecResidueField_apply _ _
    exact congrArg PrimeSpectrum.asIdeal h
  rw [← hχ, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  refine ⟨fun h a ↦ ?_, fun h ↦ CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)⟩
  · rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact congrArg (fun f ↦ f.hom a) h
  · have := h a
    rwa [← hker, RingHom.mem_ker, map_sub, sub_eq_zero] at this

section Affine

variable {A R C : CommRingCat.{u}}

/-- The ideal of the points where two maps from `Spec C` to `Spec A` agree. -/
def incidenceIdeal (φ ψ : A ⟶ C) : Ideal C :=
  Ideal.span (Set.range fun a ↦ φ.hom a - ψ.hom a)

variable (x : ι → (A ⟶ R)) (g : R ⟶ C) (y : A ⟶ C)

/-- For affine schemes and a Noetherian test ring the points in the union of the graphs are those of
the formal completion: a power of the ideal of the union vanishes at them. -/
theorem liesInGraphs_iff_isNilpotent [Fintype ι] [IsNoetherianRing C] :
    LiesInGraphs (fun i ↦ Spec.map (x i)) (Spec.map g) (Spec.map y) ↔
      IsNilpotent (∏ i, incidenceIdeal y (x i ≫ g)) := by
  have h : LiesInGraphs (fun i ↦ Spec.map (x i)) (Spec.map g) (Spec.map y) ↔
      ∀ t : PrimeSpectrum C, ∃ i, incidenceIdeal y (x i ≫ g) ≤ t.asIdeal := by
    refine forall_congr' fun t ↦ exists_congr fun i ↦ ?_
    rw [← Spec.map_comp, fromSpecResidueField_comp_eq_iff, incidenceIdeal, Ideal.span_le]
    exact Set.forall_mem_range.symm
  rw [h]
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ t ↦ ?_⟩
  · obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical C
    refine ⟨n, le_bot_iff.1 ((Ideal.pow_right_mono (fun b hb ↦ ?_) n).trans hn.le)⟩
    refine (nilpotent_iff_mem_prime (R := C)).2 fun P hP ↦ ?_
    obtain ⟨i, hi⟩ := h ⟨P, hP⟩
    exact hi (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i)) hb)
  · obtain ⟨i, -, hi⟩ := (t.isPrime.prod_le (s := Finset.univ)).1
      (t.isPrime.le_of_pow_le (hn.le.trans bot_le))
    exact ⟨i, hi⟩

/-- For affine schemes a point lies off the graphs when its incidence with each of them is empty. -/
theorem liesOffGraphs_iff_eq_top :
    LiesOffGraphs (fun i ↦ Spec.map (x i)) (Spec.map g) (Spec.map y) ↔
      ∀ i, incidenceIdeal y (x i ≫ g) = ⊤ := by
  have h : LiesOffGraphs (fun i ↦ Spec.map (x i)) (Spec.map g) (Spec.map y) ↔
      ∀ (t : PrimeSpectrum C) i, ¬ incidenceIdeal y (x i ≫ g) ≤ t.asIdeal := by
    refine forall₂_congr fun t i ↦ not_congr ?_
    rw [← Spec.map_comp, fromSpecResidueField_comp_eq_iff, incidenceIdeal, Ideal.span_le]
    exact Set.forall_mem_range.symm
  rw [h]
  refine ⟨fun h i ↦ ?_, fun h t i hi ↦ t.isPrime.ne_top (top_le_iff.1 ((h i).ge.trans hi))⟩
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  exact h ⟨m, hm.isPrime⟩ i hle

end Affine

noncomputable section Line

open Polynomial

variable (B : Type) [CommRing B] [Algebra ℚ B]

/-- The structure map of the spectrum of a `ℚ`-algebra. -/
abbrev toPoint : Spec (.of B) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ B))

variable {B}

/-- The point of the affine line over `ℚ` with the coordinate `c` in the ring `B`. -/
abbrev linePoint (c : B) : Spec (.of B) ⟶ Spec (.of ℚ[X]) :=
  Spec.map (CommRingCat.ofHom (aeval c).toRingHom)

/-- At a point of the test scheme the coordinate `c` agrees with the constant `r` when `c - r`
vanishes there. -/
theorem linePoint_eq_iff (c : B) (r : ℚ) (t : Spec (.of B)) :
    (Spec (.of B)).fromSpecResidueField t ≫ linePoint c =
        (Spec (.of B)).fromSpecResidueField t ≫ toPoint B ≫ linePoint r ↔
      c - algebraMap ℚ B r ∈ t.asIdeal := by
  rw [← Spec.map_comp, fromSpecResidueField_comp_eq_iff]
  refine ⟨fun h ↦ by simpa using h (X : ℚ[X]), fun h p ↦ ?_⟩
  have e : algebraMap ℚ B (aeval r p) = aeval (algebraMap ℚ B r) p :=
    (aeval_algebraMap_apply B r p).symm
  change aeval c p - algebraMap ℚ B (aeval r p) ∈ _
  rw [e, aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map]
  exact Ideal.mem_of_dvd _ (sub_dvd_eval_sub c (algebraMap ℚ B r) (p.map (algebraMap ℚ B))) h

/-- **A thickening point.** The point `ε` of the affine line with values in the dual numbers lies in
the graph of the origin, and it is not the origin. -/
theorem thickening_point :
    LiesInGraphs (fun _ : Unit ↦ linePoint (0 : ℚ)) (toPoint (DualNumber ℚ))
        (linePoint DualNumber.eps) ∧
      linePoint DualNumber.eps ≠ toPoint (DualNumber ℚ) ≫ linePoint (0 : ℚ) := by
  refine ⟨fun t ↦ ⟨(), (linePoint_eq_iff _ _ _).2 ?_⟩, fun h ↦ ?_⟩
  · rw [map_zero, sub_zero]
    exact t.isPrime.mem_of_pow_mem 2 (by rw [sq, DualNumber.eps_mul_eps]; exact zero_mem _)
  · rw [← Spec.map_comp] at h
    have h1 := congrArg (fun f ↦ f.hom (X : ℚ[X])) (Spec.map_injective h)
    have h2 : aeval (DualNumber.eps : DualNumber ℚ) (X : ℚ[X]) =
      algebraMap ℚ (DualNumber ℚ) (aeval (0 : ℚ) (X : ℚ[X])) := h1
    rw [aeval_X, aeval_X, map_zero] at h2
    simpa using congrArg TrivSqZeroExt.snd h2

/-- **A point that meets two graphs.** The point of the affine line over two rational points with
the coordinates `0` and `1` lies in the union of the graphs of `0` and `1`, but in neither of the
two graphs. -/
theorem point_on_two_graphs :
    LiesInGraphs (fun b : Bool ↦ linePoint (cond b 1 0 : ℚ)) (toPoint (ℚ × ℚ))
        (linePoint (0, 1)) ∧
      ∀ b : Bool, ¬ LiesInGraphs (fun _ : Unit ↦ linePoint (cond b 1 0 : ℚ)) (toPoint (ℚ × ℚ))
        (linePoint (0, 1)) := by
  refine ⟨fun t ↦ ?_, fun b h ↦ ?_⟩
  · simp only [linePoint_eq_iff]
    have h : ((0, 1) : ℚ × ℚ) * (-1, 0) ∈ t.asIdeal := by
      rw [show ((0, 1) : ℚ × ℚ) * (-1, 0) = 0 by ext <;> simp]
      exact zero_mem _
    refine (t.isPrime.mem_or_mem h).elim (fun h ↦ ⟨false, ?_⟩) fun h ↦ ⟨true, ?_⟩
    · simpa using h
    · convert h using 1
      ext <;> simp
  · obtain ⟨_, h0⟩ := h (PrimeSpectrum.comap (cond b (RingHom.fst ℚ ℚ) (RingHom.snd ℚ ℚ)) ⊥)
    have h1 : (cond b (RingHom.fst ℚ ℚ) (RingHom.snd ℚ ℚ))
        ((0, 1) - algebraMap ℚ (ℚ × ℚ) (cond b 1 0)) = 0 := (linePoint_eq_iff _ _ _).1 h0
    cases b <;> simp at h1

/-- **Neither in nor off.** The universal point of the affine line neither lies in the graph of the
origin nor off it; over the complement of the origin it lies off it. -/
theorem universal_point :
    ¬ LiesInGraphs (fun _ : Unit ↦ linePoint (0 : ℚ)) (toPoint ℚ[X]) (linePoint Polynomial.X) ∧
      ¬ LiesOffGraphs (fun _ : Unit ↦ linePoint (0 : ℚ)) (toPoint ℚ[X])
        (linePoint Polynomial.X) ∧
      LiesOffGraphs (fun _ : Unit ↦ linePoint (0 : ℚ)) (toPoint (LaurentPolynomial ℚ))
        (linePoint (LaurentPolynomial.T 1)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun t _ h ↦ ?_⟩
  · obtain ⟨_, h0⟩ := h (⊥ : PrimeSpectrum ℚ[X])
    have h1 : (X : ℚ[X]) - algebraMap ℚ ℚ[X] 0 = 0 := (linePoint_eq_iff _ _ _).1 h0
    rw [map_zero, sub_zero] at h1
    exact X_ne_zero h1
  · refine h (PrimeSpectrum.comap (evalRingHom (0 : ℚ)) ⊥) () ((linePoint_eq_iff _ _ _).2 ?_)
    rw [map_zero, sub_zero]
    exact eval_X
  · rw [linePoint_eq_iff, map_zero, sub_zero] at h
    exact t.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (LaurentPolynomial.isUnit_T 1))

end Line

end ClassicalLanglands.GraphNeighbourhoodSanity

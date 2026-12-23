/-
The multiplicity of a class of Whitney triangles at a point off the curves.
-/
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.TRI.DiscWinding
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSplice

/-!
# Multiplicities of classes of triangles

At a point off the three families of subsets every class of Whitney triangles in the symmetric
product has exactly one multiplicity, and it is the winding of any representative about the
divisor of the point.  At each of the three vertices, the multiplicity of a splice is the sum of
those of the disc and of the triangle.

## Main results

* `FloerAnalysis.existsUnique_isTriangleMultiplicity`.
* `FloerAnalysis.isTriangleMultiplicity_mk_iff`: it is a winding.
* `FloerAnalysis.isTriangleMultiplicity_spliceFirst`, `…spliceSecond`, `…spliceThird`.
-/

noncomputable section

open Complex Metric Set HeegaardFloer
open scoped Topology unitInterval

namespace FloerAnalysis

/-- Triangles with one class are joined by a homotopy through triangles. -/
theorem triangleClass_mk_eq_mk_iff {X : Type*} [TopologicalSpace X] {Ta Tb Tc : Set X} {x y v : X}
    {u u' : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Ta Tb Tc x y v u)
    (hu' : IsWhitneyTriangle Ta Tb Tc x y v u') :
    (Quot.mk _ ⟨u, hu⟩ : TriangleClass Ta Tb Tc x y v) = Quot.mk _ ⟨u', hu'⟩ ↔
      ContinuousMap.HomotopicWith u u' (IsWhitneyTriangle Ta Tb Tc x y v) := by
  have he : Equivalence fun a b : {u // IsWhitneyTriangle Ta Tb Tc x y v u} =>
      ContinuousMap.HomotopicWith a.1 b.1 (IsWhitneyTriangle Ta Tb Tc x y v) :=
    ⟨fun a => ContinuousMap.HomotopicWith.refl _ a.2, fun h => h.symm, fun h h' => h.trans h'⟩
  exact ⟨fun h => he.eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {p : S} {x x' y y' v v' : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n m : ℤ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off the curves is not among the points of a point of their torus. -/
theorem notMem_points_of_mem_torus (hp : ∀ k, p ∉ a k) {s : SymmetricProductSpace S d}
    (hs : s ∈ torus a) : p ∉ SymmetricProductSpace.points s := by
  obtain ⟨t, ht, rfl⟩ := hs
  intro h
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 h
  exact hp k (ht k)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The boundary of a triangle misses the divisor of a point off the curves. -/
theorem triangle_boundary_off (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k) (hpc : ∀ k, p ∉ c k)
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u) :
    (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ SymmetricProductSpace.points (u z)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ∀ P, SymmetricProductSpace.mk P = diskExtension u z →
        ∀ k, P k ≠ p := by
  have h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      p ∉ SymmetricProductSpace.points (u z) := fun z hz => by
    rcases le_total 0 (z : ℂ).re with hr | hr
    · exact notMem_points_of_mem_torus hpa (hu.2.2.2.1 z hz hr)
    · rcases le_total (z : ℂ).im 0 with hi | hi
      · exact notMem_points_of_mem_torus hpb (hu.2.2.2.2.1 z hz hr hi)
      · exact notMem_points_of_mem_torus hpc (hu.2.2.2.2.2 z hz hr hi)
  refine ⟨h, fun z hz P hP k hk => h ⟨z, sphere_subset_closedBall hz⟩
    (mem_sphere_zero_iff_norm.1 hz) ?_⟩
  rw [← Pinch.diskExtension_coe u ⟨z, sphere_subset_closedBall hz⟩, ← hP]
  exact SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩

/-- Every class of triangles has a multiplicity at a point off the curves. -/
theorem exists_isTriangleMultiplicity (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) :
    ∃ n, IsTriangleMultiplicity p ψ n := by
  induction ψ using Quot.ind with
  | mk u =>
    obtain ⟨u, hu⟩ := u
    obtain ⟨w, ⟨H⟩, n, hn⟩ :=
      CLS.exists_homotopicRel_hasMultiplicity u (triangle_boundary_off hpa hpb hpc hu).1
    have hW : ∀ f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
        (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → f z = u z) →
          IsWhitneyTriangle (torus a) (torus b) (torus c) x y v f := fun f hf =>
      boundaryIn_triangleBoundary.1 fun z hz => by
        rw [hf z hz]
        exact boundaryIn_triangleBoundary.2 hu z hz
    exact ⟨n, w, hW w fun z hz => (H.fst_eq_snd hz).symm, (Quot.sound
      ⟨{ toHomotopy := H.toHomotopy
         prop' := fun t => hW _ fun z hz => H.eq_fst t hz }⟩).symm, hn⟩

omit [RiemannSurface S] [Nonempty S] in
/-- Triangles with one class wind alike about the divisor of a point off the curves. -/
theorem hasDiscWinding_of_homotopicWith [T2Space S] (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (h : ContinuousMap.HomotopicWith u u' (IsWhitneyTriangle (torus a) (torus b) (torus c) x y v))
    (hn : HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) n) :
    HasDiscWinding SymmetricProductSpace.mk p (diskExtension u') n := by
  obtain ⟨H⟩ := h
  set F : ℝ × ℂ → SymmetricProductSpace S d :=
    fun a => diskExtension (H.toHomotopy.curry (projIcc 0 1 zero_le_one a.1)) a.2 with hF
  have hval : ∀ (s : ℝ) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1),
      F (s, z) = H (projIcc 0 1 zero_le_one s, ⟨z, hz⟩) := fun s z hz =>
    Pinch.diskExtension_coe _ ⟨z, hz⟩
  have hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1).domRestrict F =
      fun a => H (projIcc 0 1 zero_le_one a.1.1, ⟨a.1.2, a.2.2⟩) from
      funext fun a => hval a.1.1 a.1.2 a.2.2]
    exact H.continuous.comp ((continuous_projIcc.comp (continuous_fst.comp
      continuous_subtype_val)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  refine (HasDiscWinding.of_homotopy SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff hFc (fun s _ z hz =>
      (triangle_boundary_off hpa hpb hpc (H.prop _)).2 z hz) (hn.congr fun z hz => ?_)).congr
    fun z hz => ?_
  · rw [hval 0 z hz, projIcc_left, Pinch.diskExtension_coe u ⟨z, hz⟩]
    exact (H.apply_zero _).symm
  · rw [hval 1 z hz, projIcc_right, Pinch.diskExtension_coe u' ⟨z, hz⟩]
    exact H.apply_one _

/-- The multiplicity of the class of a triangle is its winding about the divisor. -/
theorem isTriangleMultiplicity_mk_iff (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u) :
    IsTriangleMultiplicity p
        (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) n ↔
      HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) n := by
  have key : ∀ {n}, IsTriangleMultiplicity p
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) n →
        HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) n := by
    rintro n ⟨w, hw, he, hn⟩
    exact hasDiscWinding_of_homotopicWith hpa hpb hpc ((triangleClass_mk_eq_mk_iff hw hu).1 he)
      (hasDiscWinding_of_hasMultiplicity SymmetricProductSpace.isQuotientMap_mk
        SymmetricProductSpace.mk_eq_mk_iff hn)
  refine ⟨key, fun h => ?_⟩
  obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity hpa hpb hpc
    (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus a) (torus b) (torus c) x y v)
  rwa [h.unique SymmetricProductSpace.isQuotientMap_mk.surjective (key hm)]

/-- Every class of triangles has exactly one multiplicity at a point off the curves. -/
theorem existsUnique_isTriangleMultiplicity (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) (ψ : TriangleClass (torus a) (torus b) (torus c) x y v) :
    ∃! n, IsTriangleMultiplicity p ψ n := by
  obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity hpa hpb hpc ψ
  refine ⟨n, hn, fun m hm => ?_⟩
  induction ψ using Quot.ind with
  | mk u =>
    exact ((isTriangleMultiplicity_mk_iff hpa hpb hpc u.2).1 hm).unique
      SymmetricProductSpace.isQuotientMap_mk.surjective
      ((isTriangleMultiplicity_mk_iff hpa hpb hpc u.2).1 hn)

omit [RiemannSurface S] [Nonempty S] in
/-- The winding of a representative of a class of discs with a given multiplicity. -/
theorem hasDiscWinding_of_hasClassMultiplicity [T2Space S] (hpa : ∀ k, p ∉ a k)
    (hpb : ∀ k, p ∉ b k) (hu : IsWhitneyDisk (torus a) (torus b) x y u)
    (h : HasClassMultiplicity SymmetricProductSpace.mk a b p
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus a) (torus b) x y) n) :
    HasDiscWinding SymmetricProductSpace.mk p (diskExtension u) n := by
  obtain ⟨w, hw, he, hn⟩ := h
  obtain ⟨G, hG, hGl, hwind⟩ := ClassMultiplicity.exists_section_hasWinding
    SymmetricProductSpace.isQuotientMap_mk SymmetricProductSpace.mk_eq_mk_iff hpa hpb
    ((WhitneyClass.mk_eq_mk_iff ⟨w, hw⟩ ⟨u, hu⟩).1 he) hn
  exact ⟨G, hG, hGl, hwind⟩

/-- The multiplicity of a splice at the first vertex is the sum. -/
theorem isTriangleMultiplicity_spliceFirst (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) {φ : WhitneyClass (torus a) (torus b) x x'}
    {ψ : TriangleClass (torus a) (torus b) (torus c) x' y v}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n)
    (hm : IsTriangleMultiplicity p ψ m) :
    IsTriangleMultiplicity p (spliceFirst φ ψ) (n + m) := by
  induction φ using Quot.ind with
  | mk u₁ =>
    induction ψ using Quot.ind with
    | mk u₂ =>
      have h := isIncomingNeck_standard
      have he := h.fits_first.eq_node (boundaryIn_discBoundary.2 u₁.2)
        (boundaryIn_triangleBoundary.2 u₂.2)
      rw [spliceFirst_eq h u₁.2 u₂.2 he, isTriangleMultiplicity_mk_iff hpa hpb hpc]
      exact Pinch.hasDiscWinding_splice SymmetricProductSpace.isQuotientMap_mk.surjective he
        (hasDiscWinding_of_hasClassMultiplicity hpa hpb u₁.2 hn)
        ((isTriangleMultiplicity_mk_iff hpa hpb hpc u₂.2).1 hm)

/-- The multiplicity of a splice at the second vertex is the sum. -/
theorem isTriangleMultiplicity_spliceSecond (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) {φ : WhitneyClass (torus b) (torus c) y y'}
    {ψ : TriangleClass (torus a) (torus b) (torus c) x y' v}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk b c p φ n)
    (hm : IsTriangleMultiplicity p ψ m) :
    IsTriangleMultiplicity p (spliceSecond φ ψ) (n + m) := by
  induction φ using Quot.ind with
  | mk u₁ =>
    induction ψ using Quot.ind with
    | mk u₂ =>
      have h := isIncomingNeck_standard
      have he := h.fits_second.eq_node (boundaryIn_discBoundary.2 u₁.2)
        (boundaryIn_triangleBoundary.2 u₂.2)
      rw [spliceSecond_eq h u₁.2 u₂.2 he, isTriangleMultiplicity_mk_iff hpa hpb hpc]
      exact Pinch.hasDiscWinding_splice SymmetricProductSpace.isQuotientMap_mk.surjective he
        (hasDiscWinding_of_hasClassMultiplicity hpb hpc u₁.2 hn)
        ((isTriangleMultiplicity_mk_iff hpa hpb hpc u₂.2).1 hm)

/-- The multiplicity of a splice at the third vertex is the sum. -/
theorem isTriangleMultiplicity_spliceThird (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    (hpc : ∀ k, p ∉ c k) {ψ : TriangleClass (torus a) (torus b) (torus c) x y v'}
    {φ : WhitneyClass (torus a) (torus c) v' v}
    (hm : IsTriangleMultiplicity p ψ m)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a c p φ n) :
    IsTriangleMultiplicity p (spliceThird ψ φ) (m + n) := by
  induction ψ using Quot.ind with
  | mk u₁ =>
    induction φ using Quot.ind with
    | mk u₂ =>
      have h := isOutgoingNeck_standard
      have he := h.fits_third.eq_node (boundaryIn_triangleBoundary.2 u₁.2)
        (boundaryIn_discBoundary.2 u₂.2)
      rw [spliceThird_eq h u₁.2 u₂.2 he, isTriangleMultiplicity_mk_iff hpa hpb hpc]
      exact Pinch.hasDiscWinding_splice SymmetricProductSpace.isQuotientMap_mk.surjective he
        ((isTriangleMultiplicity_mk_iff hpa hpb hpc u₁.2).1 hm)
        (hasDiscWinding_of_hasClassMultiplicity hpa hpc u₂.2 hn)

end FloerAnalysis

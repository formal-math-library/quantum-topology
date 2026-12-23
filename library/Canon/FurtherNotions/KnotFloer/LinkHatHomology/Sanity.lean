/-
Tests for the hat knot Floer homology of links.
-/
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherNotions.KnotFloer.GenusZeroUnknot
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkTransport
import Canon.Lemmas.FurtherNotions.KnotFloer.RelativeGrading
import Canon.Lemmas.FurtherNotions.KnotFloer.TopDegree
import Canon.Models.FurtherNotions.KnotFloer.HandleUnknotHomology
import Canon.Models.FurtherNotions.KnotFloer.TrefoilHomology
import Canon.FurtherNotions.KnotFloer.Knotification.Sanity
import Canon.FurtherNotions.KnotFloer.LinkHatHomology

/-!
# Tests for the hat knot Floer homology of links

* The top degree of a complex without disks, and of one where a disk cancels two of three
  generators.
* The basepoints may be exchanged.  The gradings are unique if Whitney disks lead from one generator
  to all others.  On a diagram of the right-handed trefoil they are `0, -1, -2` and `1, 0, -1`, and
  on one of `κ(L)`, for the unlink `L` with two components, `0, -1` and `0, 0`.
* Every link: the module is finitely generated and zero in almost all bidegrees, is nonzero only in
  degrees in `m / 2 + ℤ`, and is not zero over any nontrivial ring.  It is the same for isotopic
  links and for isomorphic modules.
* A knot needs no handle: its homology is read on its own diagrams.
* One diagram, one homology, if Whitney disks lead from one generator to all others.  On the two
  diagrams above the coherent system of orientations makes no difference either.
* The unknot has one generator, in bidegree `(0, 0)`, and the right-handed trefoil three, in the
  bidegrees `(0, 1)`, `(-1, 0)` and `(-2, -1)`, as in `IsHatHomology`.
* The unlink with two components has two generators, in the bidegrees `(1 / 2, 0)` and
  `(-1 / 2, 0)`.
-/

namespace FurtherNotions.KnotFloer

open HeegaardFloer

open scoped Manifold ContDiff

/-! ### The top degree -/

/-- **Without disks** the top degree is zero when zero is the greatest degree of a generator. -/
theorem IsLinkHatHomology.hasTopDegreeZero_iff_of_eq_zero {G : Type*}
    {δ : Module.End (ZMod 2) (G →₀ ZMod 2)} (hδ : δ = 0) {M : G → ℤ} :
    HasTopDegreeZero δ M ↔ IsGreatest (Set.range M) 0 :=
  iff_of_eq (congrArg (IsGreatest · 0) (setOf_cycle_eq_range hδ))

/-- **When a disk cancels two of three generators**, from `s` to `t`, the top degree is that of the
third. -/
theorem IsLinkHatHomology.hasTopDegreeZero_cancel_iff {G : Type*} {r s t : G} (hrs : r ≠ s)
    (hrt : r ≠ t) (hst : s ≠ t) (hG : ∀ x, x = r ∨ x = s ∨ x = t) {M : G → ℤ} :
    HasTopDegreeZero (Finsupp.lsingle t ∘ₗ Finsupp.lapply s) M ↔ M r = 0 := by
  have hset : {e | ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e},
      (Finsupp.lsingle t ∘ₗ Finsupp.lapply s : Module.End (ZMod 2) (G →₀ ZMod 2)) c = 0 ∧
        c ∉ LinearMap.range (Finsupp.lsingle t ∘ₗ Finsupp.lapply s :
          Module.End (ZMod 2) (G →₀ ZMod 2))} = {M r} := by
    ext e
    constructor
    · rintro ⟨c, hc, hδ, hne⟩
      by_contra he
      have hr : c r = 0 := by
        by_contra h
        exact he (hc (Finsupp.mem_support_iff.2 h)).symm
      have hs : c s = 0 := Finsupp.single_eq_zero.1 hδ
      refine hne ⟨Finsupp.single s (c t), Finsupp.ext fun x => ?_⟩
      show Finsupp.single t (Finsupp.single s (c t) s) x = c x
      rw [Finsupp.single_eq_same]
      rcases hG x with rfl | rfl | rfl
      · rw [Finsupp.single_eq_of_ne hrt, hr]
      · rw [Finsupp.single_eq_of_ne hst, hs]
      · rw [Finsupp.single_eq_same]
    · rintro rfl
      refine ⟨Finsupp.single r 1, Finsupp.single_mem_supported _ _ rfl, ?_, ?_⟩
      · show Finsupp.single t (Finsupp.single r (1 : ZMod 2) s) = 0
        rw [Finsupp.single_eq_of_ne hrs.symm, Finsupp.single_zero]
      · rintro ⟨v, hv⟩
        have h : Finsupp.single t (v s) r = Finsupp.single r (1 : ZMod 2) r :=
          DFunLike.congr_fun hv r
        rw [Finsupp.single_eq_of_ne hrt, Finsupp.single_eq_same] at h
        exact zero_ne_one h
  rw [HasTopDegreeZero, hset]
  exact ⟨fun h => h.1.symm, fun h => h ▸ isGreatest_singleton⟩

/-! ### The gradings -/

/-- **The basepoints may be exchanged**: this turns the gradings into `M - 2 A` and `-A`. -/
theorem IsLinkHatHomology.isGrading_exchange_iff {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {w z : S}
    (hw : ∀ k, w ∉ a k ∧ w ∉ b k) (hz : ∀ k, z ∉ a k ∧ z ∉ b k)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {M A : ↥(torus a ∩ torus b) → ℤ} :
    IsGrading SymmetricProductSpace.mk a b w z J M A ↔
      IsGrading SymmetricProductSpace.mk a b z w J (fun x => M x - 2 * A x) fun x => -A x := by
  have hw' := fun (x y : ↥(torus a ∩ torus b)) (φ : WhitneyClass (torus a) (torus b) x.1 y.1) =>
    FloerAnalysis.CLS.exists_hasClassMultiplicity (fun k => (hw k).1) (fun k => (hw k).2) φ
  have hz' := fun (x y : ↥(torus a ∩ torus b)) (φ : WhitneyClass (torus a) (torus b) x.1 y.1) =>
    FloerAnalysis.CLS.exists_hasClassMultiplicity (fun k => (hz k).1) (fun k => (hz k).2) φ
  have e : (fun x => M x - 2 * A x - 2 * -A x) = M := funext fun x => by ring
  constructor
  · rintro ⟨⟨h1, h2⟩, hM, hA⟩
    refine ⟨⟨fun x y φ μ n h h' => ?_, fun x y φ k l h h' => ?_⟩, hA,
      (congrArg (HasTopDegreeZero _) e).mpr hM⟩
    · obtain ⟨k, hk⟩ := hw' x y φ
      have h3 := h1 x y φ μ k h hk
      have h4 := h2 x y φ k n hk h'
      show M x - 2 * A x - (M y - 2 * A y) = _
      omega
    · have h4 := h2 x y φ l k h' h
      show -A x - -A y = _
      omega
  · rintro ⟨⟨h1, h2⟩, hA, hM⟩
    refine ⟨⟨fun x y φ μ n h h' => ?_, fun x y φ k l h h' => ?_⟩,
      (congrArg (HasTopDegreeZero _) e).mp hM, hA⟩
    · obtain ⟨k, hk⟩ := hz' x y φ
      have h3 : M x - 2 * A x - (M y - 2 * A y) = _ := h1 x y φ μ k h hk
      have h4 : -A x - -A y = _ := h2 x y φ k n hk h'
      omega
    · have h4 : -A x - -A y = _ := h2 x y φ l k h' h
      omega

/-- **The gradings are unique** if Whitney disks lead from one generator to all others. -/
theorem IsLinkHatHomology.IsGrading.unique {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}
    (hz : z ∈ FloerAnalysis.offCurves (Set.range ∘ D.lower) (Set.range ∘ D.upper))
    {x₀ : D.Generator} (hD : ∀ x : D.Generator, Nonempty
      (WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x₀.1 x.1))
    {J : D.StructurePath} {M A M' A' : D.Generator → ℤ}
    (h : IsGrading SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint
      z J M A)
    (h' : IsGrading SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint
      z J M' A') : M = M' ∧ A = A' := by
  have hs := fun x => sub_eq_sub_of_isRelativeGrading hz (hD x) h.1 h'.1
  have hM := eq_of_isGreatest_cycle (fun x y => by have := hs x; have := hs y; omega) h.2.1 h'.2.1
  have hA := eq_of_isGreatest_cycle (fun x y => by
    have := hs x; have := hs y; show M x - 2 * A x - (M y - 2 * A y) = _; omega) h.2.2 h'.2.2
  subst hM
  exact ⟨rfl, funext fun x => by have := congrFun hA x; omega⟩

/-- The knot `K` has a diagram with `n` generators, and for a generic path their Maslov and
Alexander gradings are the pairs `B k`. -/
def IsLinkHatHomology.HasGradings {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1) {n : ℕ} (B : Fin n → ℤ × ℤ) :
    Prop :=
  ∃ (D : AnalyticDiagram o) (z : D.Surface) (g : Fin n → D.Generator),
    Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
      (fun _ => D.inclusion z) K ∧ Function.Bijective g ∧
    D.HoldsForGenericPath fun J => ∃ M A, IsGrading SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint z J M A ∧
        ∀ k, (M (g k), A (g k)) = B k

/-! ### Every link -/

/-- **The image of a knot** under a diffeomorphism that preserves the orientation has the same
homology. -/
theorem IsLinkHatHomology.IsReadOn.mapDiffeo {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {Y₁ : Type} [TopologicalSpace Y₁] [T2Space Y₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
    {o₁ : Manifold.Orientation (𝓡 3) Y₁} (φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y₁) (hφ : o.Preserves o₁ φ)
    {R : Type} [CommRing R] {K : Knot.Link (𝓡 3) Y 1} {H : ℤ → ℤ → ModuleCat.{0} R}
    (h : IsReadOn R o K H) : IsReadOn R o₁ (K.mapDiffeo φ) H := by
  obtain ⟨D, z, or, hD, hK, hP⟩ := h
  exact ⟨FloerAnalysis.pushforwardDiagram D φ hφ, z, or, isAdmissible_pushforwardDiagram φ hφ hD,
    isKnotDiagram_image φ hK, hP⟩

section Links

variable {R : Type} [CommRing R] {m : ℕ}
  {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {H H' : ℚ → ℤ → ModuleCat.{0} R}

/-- **The degrees** in which the homology is not zero are in `m / 2 + ℤ`. -/
theorem IsLinkHatHomology.exists_int_of_nontrivial (h : IsLinkHatHomology R L H) {d : ℚ} {i : ℤ}
    (hd : Nontrivial (H d i)) : ∃ e : ℤ, d = e + m / 2 := by
  by_contra! he
  exact not_subsingleton_iff_nontrivial.2 hd (h.2 d i he)

/-- **The homology is not zero**, over every nontrivial ring. -/
theorem IsLinkHatHomology.exists_nontrivial [Nontrivial R] (h : IsLinkHatHomology R L H) :
    ∃ d i, Nontrivial (H d i) := by
  obtain ⟨⟨Y, _, _, _, _, o, K, -, D, z, or, hD, hK, hP⟩, -⟩ := h
  obtain ⟨J, ⟨hf, M, A, ⟨hMA, h1, -⟩, hH⟩, hJ⟩ := exists_path_nontrivial_piece hD or hP
    (mem_offCurves_of_isKnotDiagram hK) R
  obtain ⟨c, -, hc⟩ := h1.1
  obtain ⟨e, i, hei⟩ := hJ hf ⟨c, hc⟩ M A hMA
  exact ⟨_, i, (hH e i).elim fun f => f.toEquiv.nontrivial⟩

/-- Some part of the complex of a diagram gives the homology in every bidegree. -/
theorem IsLinkHatHomology.exists_piece (h : IsLinkHatHomology R L H) :
    ∃ (G : Type) (_ : Finite G) (δ : Module.End R (G →₀ R)) (M A : G → ℤ), ∀ e i : ℤ,
      Nonempty (H (e + m / 2) i ≃ₗ[R] IsHatHomology.piece δ M A e i) := by
  obtain ⟨⟨Y, _, _, _, _, o, K, -, D, z, or, -, -, hP⟩, -⟩ := h
  obtain ⟨J, -, M, A, -, hH⟩ := FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath hP
  exact ⟨_, AnalyticDiagramSanity.finite_generator D, _, M, A, hH⟩

/-- **Finitely generated.**  Over a Noetherian ring the homology is finitely generated in every
bidegree. -/
theorem IsLinkHatHomology.finite [IsNoetherianRing R] (h : IsLinkHatHomology R L H) (d : ℚ)
    (i : ℤ) : Module.Finite R (H d i) := by
  by_cases hd : ∃ e : ℤ, d = e + m / 2
  · obtain ⟨e, rfl⟩ := hd
    obtain ⟨G, _, δ, M, A, hH⟩ := h.exists_piece
    obtain ⟨f⟩ := hH e i
    exact (Module.Finite.equiv_iff f).2 (inferInstanceAs (Module.Finite R
      (Grid.cyclesModBoundaries δ _ _)))
  · have := h.2 d i fun e he => hd ⟨e, he⟩
    infer_instance

/-- **Finite support.**  The homology is zero in all but finitely many bidegrees. -/
theorem IsLinkHatHomology.finite_setOf_nontrivial (h : IsLinkHatHomology R L H) :
    {p : ℚ × ℤ | Nontrivial (H p.1 p.2)}.Finite := by
  obtain ⟨G, _, δ, M, A, hH⟩ := h.exists_piece
  refine (Set.finite_range fun x : G => ((M x : ℚ) + m / 2, A x)).subset ?_
  rintro ⟨d, i⟩ hp
  obtain ⟨e, rfl⟩ := h.exists_int_of_nontrivial hp
  by_contra hx
  obtain ⟨f⟩ := hH e i
  refine not_subsingleton_iff_nontrivial.2 hp (f.toEquiv.subsingleton_congr.2 ?_)
  refine subsingleton_cyclesModBoundaries (d := δ) fun c hc _ => ⟨0, zero_mem _, ?_⟩
  rw [map_zero, eq_comm, ← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  exact fun x hx' => hx ⟨x, by rw [← (hc hx').1, ← (hc hx').2]⟩

/-- **Isotopic links** have the same homology. -/
theorem IsLinkHatHomology.of_isotopicB (hL : L.IsotopicB L') (h : IsLinkHatHomology R L H) :
    IsLinkHatHomology R L' H := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hL.exists_diffeomorph_family_sphere
  obtain rfl : L.mapDiffeo (ψ 1) = L' := Knot.Link.ext hψ1
  have ho := Manifold.Orientation.preserves_of_diffeomorph_family (Manifold.sphereOrientation 3) ψ
    hψ hψ0 1
  obtain ⟨⟨Y, i₁, i₂, i₃, i₄, o, K, hK, hH⟩, h0⟩ := h
  refine ⟨?_, h0⟩
  cases hK with
  | knot => exact ⟨_, _, _, _, _, _, _, .knot, hH.mapDiffeo _ ho⟩
  | join h h₁ => exact ⟨Y, i₁, i₂, i₃, i₄, o, K, .join (h.mapDiffeo _ ho) h₁, hH⟩

/-- **Isomorphic modules**: what is isomorphic to the homology in every bidegree is it too. -/
theorem IsLinkHatHomology.congr (h : IsLinkHatHomology R L H)
    (e : ∀ d i, Nonempty (H d i ≃ₗ[R] H' d i)) : IsLinkHatHomology R L H' := by
  obtain ⟨⟨Y, i₁, i₂, i₃, i₄, o, K, hK, D, z, or, hD, hd, U, hU, hU', G, hG, hGd, hP⟩, h0⟩ := h
  refine ⟨⟨Y, i₁, i₂, i₃, i₄, o, K, hK, D, z, or, hD, hd, U, hU, hU', G, hG, hGd, fun J hJ => ?_⟩,
    fun d i hdi => (e d i).elim fun f => (f.toEquiv.subsingleton_congr).1 (h0 d i hdi)⟩
  obtain ⟨hf, M, A, hMA, hH⟩ := hP J hJ
  exact ⟨hf, M, A, hMA, fun d i => (e _ _).elim fun f => (hH d i).map f.symm.trans⟩

/-- **Non-example.**  Over a nontrivial ring the zero module belongs to no link. -/
theorem not_isLinkHatHomology_zero [Nontrivial R] :
    ¬ IsLinkHatHomology R L fun _ _ => ModuleCat.of R PUnit := fun h => by
  obtain ⟨d, i, hdi⟩ := h.exists_nontrivial
  exact not_subsingleton_iff_nontrivial.2 hdi (inferInstanceAs (Subsingleton PUnit))

/-- **Non-example.**  The module that is the ring in every bidegree belongs to no link. -/
theorem not_isLinkHatHomology_const [Nontrivial R] :
    ¬ IsLinkHatHomology R L fun _ _ => ModuleCat.of R R :=
  fun h => Set.infinite_univ (h.finite_setOf_nontrivial.subset fun _ _ => ‹Nontrivial R›)

/-- **A knot** is its own `κ`, so its homology is read on its own diagrams, in integral degrees. -/
theorem isLinkHatHomology_knot_iff
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsLinkHatHomology R K H ↔
      IsLinkHatHomology.IsReadOn R (Manifold.sphereOrientation 3) K (fun e i => H e i) ∧
        ∀ (d : ℚ) i, (∀ e : ℤ, d ≠ e) → Subsingleton (H d i) := by
  have h0 : ∀ e : ℤ, (e : ℚ) + (0 : ℕ) / 2 = e := fun e => by simp
  constructor
  · rintro ⟨⟨Y, i₁, i₂, i₃, i₄, o, K', hK, h⟩, hH⟩
    simp only [h0] at h hH
    cases hK with
    | knot => exact ⟨h, hH⟩
    | join h' h₁ => exact (not_joinsComponents_of_knot _ _ h').elim
  · rintro ⟨h, hH⟩
    refine ⟨⟨_, _, inferInstance, _, inferInstance, _, K, .knot, ?_⟩, ?_⟩ <;> simpa only [h0]

end Links

/-! ### One diagram -/

/-- The bigraded module `H` is read on the diagram `D`, with the second basepoint `z` and the
coherent system of orientations `or`. -/
def IsLinkHatHomology.IsReadAt {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (R : Type) [CommRing R] (D : AnalyticDiagram o)
    (z : D.Surface) (or : D.Orientations) (H : ℤ → ℤ → ModuleCat.{0} R) : Prop :=
  D.HoldsForGenericPath fun J =>
    Module.Free ℤ (D.integralHomology or J .hat Set.univ) ∧
    ∃ M A, IsGrading SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        D.basepoint z J M A ∧
      ∀ e i, Nonempty (H e i ≃ₗ[R] IsHatHomology.piece
        (IsHatHomology.differential SymmetricProductSpace.mk (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) D.basepoint z J
          (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) R) M A e i)

section Diagrams

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {R : Type} [CommRing R]

/-- The modules of a knot are those read on its admissible diagrams. -/
theorem IsLinkHatHomology.isReadOn_iff_exists_isReadAt {K : Knot.Link (𝓡 3) Y 1}
    {H : ℤ → ℤ → ModuleCat.{0} R} :
    IsReadOn R o K H ↔ ∃ (D : AnalyticDiagram o) (z : D.Surface) (or : D.Orientations),
      D.IsAdmissible ∧ Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K ∧ IsReadAt R D z or H :=
  Iff.rfl

variable {D : AnalyticDiagram o} {z : D.Surface} {or : D.Orientations}
  {H H' : ℤ → ℤ → ModuleCat.{0} R}

/-- What is isomorphic to a module read on a diagram is read on it too. -/
theorem IsLinkHatHomology.IsReadAt.congr (h : IsReadAt R D z or H)
    (e : ∀ d i, Nonempty (H d i ≃ₗ[R] H' d i)) : IsReadAt R D z or H' :=
  AnalyticDiagram.holdsForGenericPath_mono h fun _ ⟨hf, M, A, hMA, hH⟩ =>
    ⟨hf, M, A, hMA, fun d i => (e d i).elim fun f => (hH d i).map f.symm.trans⟩

/-- **One diagram, one homology**: the modules read on a diagram are isomorphic, if Whitney disks
lead from one generator to all others. -/
theorem IsLinkHatHomology.IsReadAt.nonempty_equiv
    (hz : z ∈ FloerAnalysis.offCurves (Set.range ∘ D.lower) (Set.range ∘ D.upper))
    {x₀ : D.Generator} (hD : ∀ x : D.Generator, Nonempty
      (WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x₀.1 x.1))
    (h : IsReadAt R D z or H) (h' : IsReadAt R D z or H') (e i : ℤ) :
    Nonempty (H e i ≃ₗ[R] H' e i) := by
  obtain ⟨J, ⟨-, M, A, hMA, hH⟩, -, M', A', hMA', hH'⟩ :=
    FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and h h')
  obtain ⟨rfl, rfl⟩ := hMA.unique hz hD hMA'
  exact (hH e i).elim fun f => (hH' e i).map fun f' => f.trans f'.symm

end Diagrams

/-! ### Values -/

/-- The free module with one generator in each of the bidegrees `D i`. -/
noncomputable abbrev IsLinkHatHomology.freeOn (R : Type) [CommRing R] {n : ℕ}
    (D : Fin n → ℚ × ℤ) (d : ℚ) (i : ℤ) : ModuleCat.{0} R :=
  ModuleCat.of R ({k // D k = (d, i)} →₀ R)

/-- Without disks the homology is free on the generators. -/
theorem IsLinkHatHomology.nonempty_freeOn_equiv {R : Type} [CommRing R] {G : Type*}
    {δ : Module.End R (G →₀ R)} (hδ : δ = 0) {n : ℕ} {g : Fin n → G} (hg : Function.Bijective g)
    {M A : G → ℤ} {c : ℚ} {D : Fin n → ℚ × ℤ} (hD : ∀ k, D k = (M (g k) + c, A (g k))) (e i : ℤ) :
    Nonempty (freeOn R D (e + c) i ≃ₗ[R] IsHatHomology.piece δ M A e i) := by
  obtain rfl := funext hD
  subst hδ
  exact (IsHatHomology.nonempty_piece_zero M A e i).map fun f => (f.trans (Finsupp.domLCongr
    ((Equiv.ofBijective g hg).subtypeEquiv fun k => by simp [Prod.ext_iff]).symm)).symm

/-- A free module read on diagrams of `κ(L)`, with degrees in `m / 2 + ℤ`, is the homology of `L`.
-/
theorem isLinkHatHomology_freeOn {R : Type} [CommRing R] {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) {n : ℕ} {D : Fin n → ℚ × ℤ}
    (hD : ∀ k, ∃ e : ℤ, (D k).1 = e + m / 2)
    (h : IsLinkHatHomology.IsReadOn R o K fun e i => IsLinkHatHomology.freeOn R D (e + m / 2) i) :
    IsLinkHatHomology R L (IsLinkHatHomology.freeOn R D) := by
  refine ⟨⟨Y, _, inferInstance, _, inferInstance, o, K, hK, h⟩, fun d i hd => ?_⟩
  have : IsEmpty {k // D k = (d, i)} := ⟨fun ⟨k, hk⟩ =>
    (hD k).elim fun e he => hd e ((congrArg Prod.fst hk).symm.trans he)⟩
  exact inferInstanceAs (Subsingleton ({k // D k = (d, i)} →₀ R))

/-- **Value: the unknot** has one generator, in Maslov and Alexander grading zero. -/
theorem isLinkHatHomology_unknot (R : Type) [CommRing R] :
    IsLinkHatHomology R Knot.unknot.toSphere (IsLinkHatHomology.freeOn R ![(0, 0)]) := by
  obtain ⟨or⟩ := GenusZero.nonempty_orientations
  obtain ⟨hU⟩ := GenusZero.nonempty_unique
  refine isLinkHatHomology_freeOn .knot (fun k => ⟨0, by fin_cases k; simp⟩)
    ⟨SphereDiagram.analyticDiagram, OnePoint.infty, or, GenusZero.isAdmissible,
      GenusZero.isKnotDiagram, AnalyticDiagramSanity.holdsForGenericPath_of_forall _ fun J _ => ?_⟩
  have hM : IsGreatest (Set.range (0 : SphereDiagram.analyticDiagram.Generator → ℤ)) 0 :=
    ⟨⟨hU.default, rfl⟩, by rintro _ ⟨x, rfl⟩; exact le_rfl⟩
  have h0 := fun v => (IsLinkHatHomology.hasTopDegreeZero_iff_of_eq_zero
    (GenusZero.hatDifferential_eq_zero v J)).2 hM
  refine ⟨GenusZero.free_integralHomology or J, 0, 0, ⟨GenusZero.isRelativeGrading _, h0 _, h0 _⟩,
    fun e i => ?_⟩
  refine IsLinkHatHomology.nonempty_freeOn_equiv (differential_eq_zero_of_index
    fun x y φ => not_hasClassMaslovIndex rfl φ) (g := fun _ => hU.default)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, (hU.uniq x).symm⟩⟩ (fun k => ?_) e i
  fin_cases k
  exact Prod.ext (by norm_num : (0 : ℚ) = (0 : ℤ) + (0 : ℕ) / 2) rfl

/-! ### The trefoil -/

section Trefoil

open FurtherTheory.TrefoilDiagram Set FloerAnalysis

variable {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)}

/-- **The gradings of the trefoil**, for a regular path on its diagram. -/
theorem IsLinkHatHomology.isGrading_trefoil_iff (hJ : IsRegularPath J)
    {M A : ↥(torus (range ∘ lowerCurve) ∩ torus (range ∘ upperCurve)) → ℤ} :
    IsGrading SymmetricProductSpace.mk (range ∘ lowerCurve) (range ∘ upperCurve) wPoint zPoint J M A
      ↔ M = maslovGrading ∧ A = alexanderGrading := by
  have hne : ∀ {i j}, i ≠ j → gen i ≠ gen j := fun h e => h (gen_bijective.1 e)
  have hG : ∀ x, x = gen 0 ∨ x = gen 1 ∨ x = gen 2 := fun x => by
    obtain ⟨i, rfl⟩ := gen_bijective.2 x
    fin_cases i <;> simp
  have hw := hasTopDegreeZero_cancel_iff (r := gen 0) (s := gen 1) (t := gen 2) (hne (by decide))
    (hne (by decide)) (hne (by decide)) hG (M := M)
  have hz := hasTopDegreeZero_cancel_iff (r := gen 2) (s := gen 1) (t := gen 0) (hne (by decide))
    (hne (by decide)) (hne (by decide)) (fun x => by rcases hG x with h | h | h <;> simp [h])
      (M := fun x => M x - 2 * A x)
  have e : ∀ {δ δ' : Module.End (ZMod 2) (Gen →₀ ZMod 2)} {M : Gen → ℤ} {P : Prop}, δ = δ' →
      (HasTopDegreeZero δ' M ↔ P) → (HasTopDegreeZero δ M ↔ P) := fun h h' => h ▸ h'
  refine (and_congr isRelativeGrading_iff (and_congr (e (hatDifferential_eq hJ) hw)
    (e (Trefoil.hatDifferential_zPoint hJ) hz))).trans ⟨fun ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ => ?_, ?_⟩
  · constructor <;> funext x <;> obtain ⟨i, rfl⟩ := gen_bijective.2 x <;> fin_cases i <;>
      simp [maslovGrading, alexanderGrading] <;> omega
  · rintro ⟨rfl, rfl⟩
    simp [maslovGrading, alexanderGrading]

/-- **Values of the gradings**: a diagram of the right-handed trefoil has three generators, with the
Maslov gradings `0, -1, -2` and the Alexander gradings `1, 0, -1`. -/
theorem IsLinkHatHomology.exists_hasGradings_trefoil (h : Int.gcd 3 2 = 1) :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.IsotopicB (Knot.torusKnot 3 2 h) ∧
        HasGradings (Manifold.sphereOrientation 3) K ![(0, 1), (-1, 0), (-2, -1)] := by
  obtain ⟨or⟩ : Nonempty analyticDiagram.Orientations :=
    nonempty_orientation_waves (AnalyticBridge.data analyticDiagram Nat.one_pos)
  refine ⟨_, Manifold3.TrefoilDiagram.isotopic_torusKnot_knot.symm, analyticDiagram, zPoint, gen,
    Trefoil.isKnotDiagram_analyticDiagram, gen_bijective, AnalyticDiagram.holdsForGenericPath_mono
      (Trefoil.holdsForGenericPath or) fun J hJ => ⟨maslovGrading, alexanderGrading,
        (IsLinkHatHomology.isGrading_trefoil_iff hJ.1).2 ⟨rfl, rfl⟩, fun k => ?_⟩⟩
  fin_cases k <;> simp [maslovGrading, alexanderGrading]

/-- The trefoil has three generators on its diagram. -/
theorem isReadAt_trefoil (R : Type) [CommRing R] (or : analyticDiagram.Orientations) :
    IsLinkHatHomology.IsReadAt R analyticDiagram zPoint or fun e i =>
      IsLinkHatHomology.freeOn R ![(0, 1), (-1, 0), (-2, -1)] (e + (0 : ℕ) / 2) i := by
  refine AnalyticDiagram.holdsForGenericPath_mono (Trefoil.holdsForGenericPath or)
    fun J ⟨hreg, hfree⟩ => ⟨hfree, maslovGrading, alexanderGrading,
      (IsLinkHatHomology.isGrading_trefoil_iff hreg).2 ⟨rfl, rfl⟩, fun e i => ?_⟩
  refine IsLinkHatHomology.nonempty_freeOn_equiv (IsHatHomology.differential_trefoil or J R)
    gen_bijective (fun k => ?_) e i
  fin_cases k <;> simp [maslovGrading, alexanderGrading]

/-- **The homology of the trefoil and no other** is read on its diagram, for every coherent system
of orientations. -/
theorem IsLinkHatHomology.isReadAt_trefoil_iff {R : Type} [CommRing R]
    {or : analyticDiagram.Orientations} {H : ℤ → ℤ → ModuleCat.{0} R} :
    IsReadAt R analyticDiagram zPoint or H ↔
      ∀ e i : ℤ, Nonempty (H e i ≃ₗ[R] freeOn R ![(0, 1), (-1, 0), (-2, -1)] e i) := by
  have h0 := isReadAt_trefoil R or
  simp only [Nat.cast_zero, zero_div, add_zero] at h0
  refine ⟨fun h e i => h.nonempty_equiv
    (mem_offCurves_of_isKnotDiagram Trefoil.isKnotDiagram_analyticDiagram) (x₀ := gen 1)
      (fun x => ?_) h0 e i, fun h => h0.congr fun e i => (h e i).map LinearEquiv.symm⟩
  obtain ⟨j, rfl⟩ := gen_bijective.2 x
  exact exists_class_from_middle j

/-- **Value: the right-handed trefoil** has three generators, in the Maslov gradings `0, -1, -2` and
the Alexander gradings `1, 0, -1`. -/
theorem isLinkHatHomology_rightTrefoil (R : Type) [CommRing R] (h : Int.gcd 3 2 = 1) :
    IsLinkHatHomology R (Knot.torusKnot 3 2 h)
      (IsLinkHatHomology.freeOn R ![(0, 1), (-1, 0), (-2, -1)]) :=
  IsLinkHatHomology.of_isotopicB Manifold3.TrefoilDiagram.isotopic_torusKnot_knot.symm
    (isLinkHatHomology_freeOn .knot
      (fun k => by fin_cases k; exacts [⟨0, by simp⟩, ⟨-1, by simp⟩, ⟨-2, by simp⟩])
      ((nonempty_orientation_waves (AnalyticBridge.data analyticDiagram Nat.one_pos)).elim fun or =>
        ⟨analyticDiagram, zPoint, or, Trefoil.isAdmissible, Trefoil.isKnotDiagram_analyticDiagram,
          isReadAt_trefoil R or⟩))

/-- **The homology of a knot**: as links with one component the unknot and the right-handed trefoil
have the same homology as knots. -/
theorem exists_isLinkHatHomology_of_isHatHomology (R : Type) [CommRing R] (h : Int.gcd 3 2 = 1)
    {H : ℤ → ℤ → ModuleCat.{0} R} {K : Knot.Link (𝓡 3) (Metric.sphere 0 1) 1}
    (hK : K = Knot.unknot.toSphere ∨ K = Knot.torusKnot 3 2 h) (hH : IsHatHomology R K H) :
    ∃ H', IsLinkHatHomology R K H' ∧ ∀ m s : ℤ, Nonempty (H m s ≃ₗ[R] H' m s) := by
  have e : ∀ {n : ℕ} {D : Fin n → ℤ × ℤ} {D' : Fin n → ℚ × ℤ},
      (∀ k, D' k = (((D k).1 : ℚ), (D k).2)) → ∀ m s : ℤ,
        Nonempty (freeOn R D m s ≃ₗ[R] IsLinkHatHomology.freeOn R D' m s) := fun hD m s =>
    ⟨Finsupp.domLCongr (Equiv.subtypeEquivRight fun k => by rw [hD]; simp [Prod.ext_iff])⟩
  obtain rfl | rfl := hK
  · exact ⟨_, isLinkHatHomology_unknot R, fun m s => (hH.nonempty_equiv_of_unknot m s).elim fun f =>
      (e (fun k => by fin_cases k; simp) m s).map f.trans⟩
  · exact ⟨_, isLinkHatHomology_rightTrefoil R h, fun m s =>
      (hH.nonempty_equiv_of_rightTrefoil m s).elim fun f =>
        (e (fun k => by fin_cases k <;> simp) m s).map f.trans⟩

end Trefoil

/-! ### The unlink -/

section Unlink

open HandleUnknot FurtherTheory.OrientationSystems.SphereCircle
open FloerAnalysis.SphereCircleFinger (inclusion)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- **The gradings of the unknot** in `S² × S¹` on its diagram, for a generic path. -/
theorem holdsForGenericPath_isGrading_iff : knotDiagram.HoldsForGenericPath fun J => ∀ M A,
    IsLinkHatHomology.IsGrading SymmetricProductSpace.mk (Set.range ∘ knotDiagram.lower)
      (Set.range ∘ knotDiagram.upper) knotDiagram.basepoint (HandleUnknot.basepoint 1) J M A ↔
        M = (fun x => degree x.1) ∧ A = fun _ => 0 := by
  have hw := inclusion_basepoint_mem (x := -1) (by norm_num)
  have hz := inclusion_basepoint_mem (x := 1) (by norm_num)
  obtain ⟨hwu, hwl⟩ := basepoint_notMem (-1)
  obtain ⟨hzu, hzl⟩ := basepoint_notMem 1
  obtain ⟨or, -⟩ := (areEquivalent_iff_nonempty_hat_equiv hw hwu hwl).2.1
  refine AnalyticDiagram.holdsForGenericPath_mono (holdsForGenericPath hw hwu hwl hz hzu hzl or)
    fun J ⟨hhat, _⟩ M A => ?_
  have h0 : IsLinkHatHomology.IsGrading (X := knotDiagram.SymProduct) SymmetricProductSpace.mk
      (Set.range ∘ knotDiagram.lower) (Set.range ∘ knotDiagram.upper) knotDiagram.basepoint
      (HandleUnknot.basepoint 1) J (fun x => degree x.1) fun _ => 0 := by
    refine ⟨isRelativeGrading hw hwu hwl hz hzu hzl,
      (IsLinkHatHomology.hasTopDegreeZero_iff_of_eq_zero (hhat _ (Or.inl rfl))).2
        (isGreatest_degree hw),
      (IsLinkHatHomology.hasTopDegreeZero_iff_of_eq_zero (hhat _ (Or.inr rfl))).2 ?_⟩
    exact (congrArg (fun f : knotDiagram.Generator → ℤ => IsGreatest (Set.range f) 0)
      (funext fun x => by simp)).mpr (isGreatest_degree hw)
  refine ⟨fun h => h.unique (mem_offCurves_of_isKnotDiagram isKnotDiagram_knotDiagram)
    (x₀ := source hw) (fun x => (nonempty_generator_and_diskClass hw).2 _ x) h0, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact h0

variable {R : Type} [CommRing R]

/-- The homology read on the diagram of the unknot in `S² × S¹`, with a coherent system of
orientations that is allowed. -/
theorem isReadAt_handleUnknot {or : knotDiagram.Orientations}
    (hor : Module.Free ℤ (hatGroup _ or)) {c : ℚ} :
    IsLinkHatHomology.IsReadAt R knotDiagram (HandleUnknot.basepoint 1) or
      fun e i => IsLinkHatHomology.freeOn R ![(c, 0), (c - 1, 0)] (e + c) i := by
  have hw := inclusion_basepoint_mem (x := -1) (by norm_num)
  have hz := inclusion_basepoint_mem (x := 1) (by norm_num)
  obtain ⟨hwu, hwl⟩ := basepoint_notMem (-1)
  obtain ⟨hzu, hzl⟩ := basepoint_notMem 1
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (holdsForGenericPath hw hwu hwl hz hzu hzl or) holdsForGenericPath_isGrading_iff)
    fun J ⟨⟨_, hcount, ⟨f⟩⟩, hMA⟩ => ?_
  have hfree : Module.Free ℤ (knotDiagram.integralHomology or J .hat Set.univ) :=
    Module.Free.of_equiv f.toIntLinearEquiv
  have hδ := differential_eq hw hwu hwl hz hzu hzl or J R
  rw [hcount.2 hfree, Int.cast_zero] at hδ
  refine ⟨hfree, _, _, (hMA _ _).2 ⟨rfl, rfl⟩, fun e i => ?_⟩
  refine IsLinkHatHomology.nonempty_freeOn_equiv (hδ.trans (zero_smul R _)) (bijective_crossings hw)
    (fun k => ?_) e i
  fin_cases k
  · exact Prod.ext (by simp [degree_source hw]) rfl
  · exact Prod.ext (by simp [degree_target hw]; ring) rfl

/-- **The system of orientations is unique up to equivalence** on the diagram of the unknot in
`S² × S¹`, and all systems that are allowed give the same homology. -/
theorem IsLinkHatHomology.exists_isReadAt_handleUnknot_iff :
    ∃ or₀ : knotDiagram.Orientations, ∀ or (H : ℤ → ℤ → ModuleCat.{0} R),
      IsReadAt R knotDiagram (HandleUnknot.basepoint 1) or H ↔
        knotDiagram.AreEquivalent or or₀ Set.univ ∧
          ∀ e i : ℤ, Nonempty (H e i ≃ₗ[R] freeOn R ![(0, 0), (-1, 0)] e i) := by
  have hw := inclusion_basepoint_mem (x := -1) (by norm_num)
  have hz := inclusion_basepoint_mem (x := 1) (by norm_num)
  obtain ⟨hwu, hwl⟩ := basepoint_notMem (-1)
  obtain ⟨hzu, hzl⟩ := basepoint_notMem 1
  obtain ⟨hor, ⟨or₀, ⟨f₀⟩⟩, -⟩ := areEquivalent_iff_nonempty_hat_equiv hw hwu hwl
  have h0 : ∀ {or}, Module.Free ℤ (hatGroup hw or) → IsReadAt R knotDiagram
      (HandleUnknot.basepoint 1) or fun e i => freeOn R ![(0, 0), (-1, 0)] e i := fun hf => by
    simpa using isReadAt_handleUnknot (R := R) hf (c := 0)
  refine ⟨or₀, fun or H => ⟨fun h => ?_, fun ⟨h, hH⟩ => ?_⟩⟩
  · obtain ⟨J, ⟨hJ, -⟩, -, -, ⟨f⟩⟩ := FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and h (holdsForGenericPath hw hwu hwl hz hzu hzl or))
    have hf : Module.Free ℤ (hatGroup hw or) := Module.Free.of_equiv f.symm.toIntLinearEquiv
    obtain ⟨g⟩ := (free_hatGroup_iff hw hwu hwl).1 hf
    exact ⟨(hor or or₀).2 ⟨g.trans f₀.symm⟩, h.nonempty_equiv
      (mem_offCurves_of_isKnotDiagram isKnotDiagram_knotDiagram) (x₀ := source hw)
      (fun x => (nonempty_generator_and_diskClass hw).2 _ x) (h0 hf)⟩
  · obtain ⟨g⟩ := (hor or or₀).1 h
    exact (h0 ((free_hatGroup_iff hw hwu hwl).2 ⟨g.trans f₀⟩)).congr
      fun e i => (hH e i).map LinearEquiv.symm

/-- **Value: the unlink** with two components has two generators, in the Maslov gradings `1 / 2` and
`-1 / 2` and in Alexander grading zero. -/
theorem isLinkHatHomology_unlink (R : Type) [CommRing R] : IsLinkHatHomology R unlink
    (IsLinkHatHomology.freeOn R ![(1 / 2, 0), (-1 / 2, 0)]) := by
  have hw := inclusion_basepoint_mem (x := -1) (by norm_num)
  obtain ⟨hwu, hwl⟩ := basepoint_notMem (-1)
  obtain ⟨or, hor⟩ := (areEquivalent_iff_nonempty_hat_equiv hw hwu hwl).2.1
  have h := isReadAt_handleUnknot (R := R) ((free_hatGroup_iff hw hwu hwl).2 hor)
    (c := (1 : ℕ) / 2)
  have hc : ![(((1 : ℕ) : ℚ) / 2, (0 : ℤ)), ((1 : ℕ) / 2 - 1, 0)] = ![(1 / 2, 0), (-1 / 2, 0)] := by
    norm_num
  rw [hc] at h
  exact isLinkHatHomology_freeOn isKnotification_unlink
    (fun k => by fin_cases k; exacts [⟨0, by norm_num⟩, ⟨-1, by norm_num⟩])
      ⟨knotDiagram, HandleUnknot.basepoint 1, or, isAdmissible hw hwu hwl,
        isKnotDiagram_knotDiagram, h⟩

/-- **Values of the gradings**: for the unlink `L` with two components the knot `κ(L)` has a diagram
with two generators, with the Maslov gradings `0, -1` and the Alexander grading zero. -/
theorem IsLinkHatHomology.exists_hasGradings_unlink :
    ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + 1)) (Y : Type)
      (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (o : Manifold.Orientation (𝓡 3) Y) (K : Knot.Link (𝓡 3) Y 1),
      IsKnotification o K (Manifold.sphereOrientation 3) L ∧
        HasGradings o K ![(0, 0), (-1, 0)] := by
  have hw := inclusion_basepoint_mem (x := -1) (by norm_num)
  refine ⟨unlink, _, _, inferInstance, _, inferInstance, _, unknot, isKnotification_unlink,
    knotDiagram, HandleUnknot.basepoint 1, _, isKnotDiagram_knotDiagram, bijective_crossings hw,
    AnalyticDiagram.holdsForGenericPath_mono holdsForGenericPath_isGrading_iff
      fun J h => ⟨_, _, (h _ _).2 ⟨rfl, rfl⟩, fun k => ?_⟩⟩
  fin_cases k
  exacts [Prod.ext (degree_source hw) rfl, Prod.ext (degree_target hw) rfl]

/-- **Half-integral degrees**: some links with two components have homology in Maslov grading
`1 / 2`. -/
theorem exists_isLinkHatHomology_half (R : Type) [CommRing R] [Nontrivial R] :
    ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (1 + 1))
      (H : ℚ → ℤ → ModuleCat.{0} R), IsLinkHatHomology R L H ∧ Nontrivial (H (1 / 2) 0) :=
  have : Nonempty {k : Fin 2 // ![((1 : ℚ) / 2, (0 : ℤ)), (-1 / 2, 0)] k = (1 / 2, 0)} := ⟨0, rfl⟩
  ⟨unlink, _, isLinkHatHomology_unlink R, inferInstanceAs (Nontrivial ({k : Fin 2 //
    ![((1 : ℚ) / 2, (0 : ℤ)), (-1 / 2, 0)] k = (1 / 2, 0)} →₀ R))⟩

end Unlink

end FurtherNotions.KnotFloer

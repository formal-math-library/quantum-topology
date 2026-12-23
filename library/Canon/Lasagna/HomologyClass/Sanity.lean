/-
Tests for the homology classes of lasagna fillings.
-/
import Canon.Kirby.TwoHandlebody.Sanity
import Canon.Lasagna.Cable
import Canon.Lasagna.Filling.Sanity
import Canon.Lasagna.HomologyClass
import Canon.Lasagna.HomologyClass.Witnesses.DottedSphere
import Canon.Lasagna.KhovanovTheory.Sanity
import Canon.Lasagna.SkeinModule.Sanity
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FurtherTheory.Lasagna.Reversal
import Canon.Lemmas.FurtherTheory.Lasagna.Union
import Canon.Lemmas.KhovanovStudies.EmptyLink.Value
import Canon.Lemmas.Lasagna.ConstantTheory
import Canon.Lemmas.Lasagna.Decomposition.ClassDegree
import Canon.Lemmas.Lasagna.Decomposition.HasClass
import Canon.Lemmas.Lasagna.Decomposition.Homogeneous
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.EmptyLink
import Canon.Lemmas.Lasagna.HandleClass.Coordinates
import Canon.Lemmas.Lasagna.TorusSlice
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.HalfSpaceT2
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Lemmas.Lasagna.Transport.ClassPiece
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.ChainSupport
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# Tests for `Lasagna.Filling.HasClass`

* Every filling represents exactly one class.
* The filling without balls and without surface represents `0` and nothing else.
* Balls without surface represent `0`.
* The torus `T × 0` of `T × ℝ`, framed along the line, is a filling without balls of non-zero
  class.
* A positively framed torus `T × 0` represents the fundamental class with sign `+1`.
* The empty link of the 3-sphere has no vectors; it is the only link without points, and the only
  one without components, so it is not the round unknot.
* A filling lies in the summand of its class, and summands of different classes are disjoint.
* For every algebra the summands are independent and span the module with empty boundary link, and
  so do their parts of given bidegree.
* In every 2-handlebody the summand at each class of the second homology is not zero for the
  rank-one algebra, and in the 4-ball less an axis the summand at some class other than `0` is not
  zero for `KhR₂`; in `ℝ⁴` the summand at `0` is the whole module.
* A filling that is not zero in the module lies in one summand only, and diffeomorphisms carry the
  summands to those of the images.
* A diffeomorphism carries the class to its image in homology; isotopic fillings have one class,
  and replacing the balls inside a ball by that ball keeps it.
* The class of a disjoint union is the sum of the classes, and reversing the orientation of a
  filling negates its class.
* A filling with any boundary link represents exactly one class relative to the link, which for the
  empty link is the image of its class.  The connecting map sends it to the sum of the components of
  the link, and it is not zero unless the link is empty, as for a paraboloid in the half-space.
* The classes of two fillings with the same boundary link differ by a class of the manifold, and a
  disjoint filling with empty boundary link adds its class.
* A link is empty exactly if it has no points, and exactly if it has no components; the surface
  of a filling with empty boundary link misses the boundary.
* A cable is the empty link exactly if it has no strands, every map carries the empty link to the
  empty link and to no other, and `KhR₂` of the empty link is the ground field in bidegree
  `(0, 0)`.
* In every foam `KhR_N` algebra over a field the empty link has one line, in bidegree `(0, 0)`,
  and for `N ≥ 2` not the values of the round unknot.
* Only the empty link is carried to the empty link, and the `KhR₂` skein module of the closed
  4-ball with empty boundary link is the ground field.
-/

noncomputable section

namespace Lasagna

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

/-- Every filling with empty boundary link represents exactly one class. -/
theorem existsUnique_hasClass {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
    {o : Manifold.Orientation I W} {ι : Type} [Finite ι] {L : ι → SphereLink}
    (F : Filling o (OrientedFramedLink.empty I W) L) : ∃! x, F.HasClass x :=
  let ⟨x, hx⟩ := F.exists_hasClass
  ⟨x, hx, fun _ h => h.unique hx⟩

/-- The fillings of the thickened torus `T × ℝ` without balls and with empty boundary link. -/
abbrev TorusFilling : Type :=
  Filling (Manifold.TorusOverHalfSpace.orientation.prod (Manifold.Orientation.euclidean 1))
    (OrientedFramedLink.empty ((𝓡∂ 2).prod (𝓡 1))
      (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)))
    (Fin.elim0 : Fin 0 → SphereLink)

/-- The positive bases of the torus are positive bases of the surface of the filling. -/
def TorusFilling.IsPositive (F : TorusFilling) : Prop :=
  ∀ s (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
      (Manifold.TorusOverHalfSpace.orientation.toFun s) →
    ((⟨torusSlice s, mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) torusSlice s (b 0)⟩ :
        TangentBundle ((𝓡∂ 2).prod (𝓡 1))
          (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1))),
      (⟨torusSlice s, mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) torusSlice s (b 1)⟩ :
        TangentBundle ((𝓡∂ 2).prod (𝓡 1))
          (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)))) ∈ F.surface.frames

/-- In the thickened torus a filling without balls represents one class only. -/
theorem torus_hasClass_unique :
    ∀ (F : TorusFilling) (x x' : (singularHomologyB ℤ 2).obj
        (TopCat.of (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)))),
      F.HasClass x → F.HasClass x' → x = x' :=
  fun _ _ _ h h' => h.unique h'

/-- The zero chain is a fundamental cycle of the surface without points. -/
theorem isFundamentalCycle_emptySurface :
    Manifold.IsFundamentalCycle emptySurfaceOrientation (0 : singularChain EmptySurface 2) :=
  ⟨finrank_euclideanSpace_fin, by simp, fun x => isEmptyElim x⟩

/-- A singular chain of a space without points is zero. -/
theorem singularChain_eq_zero_of_isEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] {n : ℕ}
    (z : singularChain X n) : z = 0 :=
  Finsupp.ext fun σ => (IsEmpty.false
    (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌) σ (stdSimplex.vertex (0 : Fin (n + 1))))).elim

omit [T2Space W] in
/-- The zero chain has class zero. -/
theorem cycleClass_complexChain_zero :
    cycleClass ℤ (singularChainComplexB ℤ W) 2 (complexChain (0 : singularChain W 2)) = 0 := by
  have h : complexChain (0 : singularChain W 2) = 0 := map_zero _
  rw [h]
  unfold cycleClass
  split_ifs with hx
  · have e : (⟨(0 : (singularChainComplexB ℤ W).X 2), hx⟩ :
        LinearMap.ker ((singularChainComplexB ℤ W).sc 2).g.hom) = 0 := Subtype.ext rfl
    exact (congrArg _ (congrArg _ e)).trans ((congrArg _ (map_zero _)).trans (map_zero _))
  · rfl

/-- Balls without surface represent zero. -/
theorem hasClass_balls {ι : Type} [Finite ι] (b : ι → Ball o)
    (hb : Pairwise fun i j => Disjoint (b i).image (b j).image) :
    (Filling.balls b hb).HasClass 0 := by
  refine ⟨EmptySurface, inferInstance, inferInstance, inferInstance, inferInstance,
    IsManifold.empty _, emptySurfaceOrientation, ⟨isEmptyElim, continuous_of_discreteTopology⟩,
    0, 0, fun x => isEmptyElim x, fun x => isEmptyElim x, ?_, fun x => isEmptyElim x, isFundamentalCycle_emptySurface,
    zero_mem _, by simp, ?_⟩
  · exact Set.range_eq_empty _
  · simp [cycleClass_complexChain_zero]
    rfl

/-- The filling without balls and without surface represents zero. -/
theorem hasClass_empty : (Filling.empty : Filling o _ _).HasClass 0 := by
  refine ⟨EmptySurface, inferInstance, inferInstance, inferInstance, inferInstance,
    IsManifold.empty _, emptySurfaceOrientation, ⟨isEmptyElim, continuous_of_discreteTopology⟩,
    0, 0, fun x => isEmptyElim x, fun x => isEmptyElim x, ?_, fun x => isEmptyElim x, isFundamentalCycle_emptySurface,
    zero_mem _, by simp, ?_⟩
  · exact Set.range_eq_empty _
  · simp [cycleClass_complexChain_zero]
    rfl

/-- It represents no other class. -/
theorem hasClass_empty_iff (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) :
    (Filling.empty : Filling o _ _).HasClass x ↔ x = 0 := by
  refine ⟨?_, fun h => h ▸ hasClass_empty⟩
  rintro ⟨S, iT, iH, iC, iS, iM, oS, j, z, c, -, -, hj, -, -, hc, -, rfl⟩
  have : IsEmpty S := ⟨fun s => (hj.le (Set.mem_range_self s) : j s ∈ (∅ : Set W))⟩
  have hz : z = 0 := singularChain_eq_zero_of_isEmpty z
  have hc0 : c = 0 := by
    obtain ⟨w, rfl⟩ := hc
    have : IsEmpty (⋃ i : Fin 0, ((Filling.empty : Filling o _ _).ball i).image : Set W) := by
      simp
    rw [singularChain_eq_zero_of_isEmpty w, map_zero]
  subst hz hc0
  simp [cycleClass_complexChain_zero]
  rfl

/-- In the thickened torus too, a filling without balls and without surface represents `0`
only. -/
theorem torus_hasClass_eq_zero_of_empty :
    ∀ (F : TorusFilling) (x : (singularHomologyB ℤ 2).obj
        (TopCat.of (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)))),
      F.surface.carrier = ∅ → F.HasClass x → x = 0 := by
  intro F x hF
  rintro ⟨S, iT, iH, iC, iS, iM, oS, j, z, c, -, -, hj, -, -, hc, -, rfl⟩
  have : IsEmpty S := ⟨fun s => by simpa [hF] using hj.le (Set.mem_range_self s)⟩
  have hz : z = 0 := singularChain_eq_zero_of_isEmpty z
  have hc0 : c = 0 := by
    obtain ⟨w, rfl⟩ := hc
    have : IsEmpty (⋃ i : Fin 0, (F.ball i).image :
        Set (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1))) := by simp
    rw [singularChain_eq_zero_of_isEmpty w, map_zero]
  subst hz hc0
  simp [cycleClass_complexChain_zero]
  rfl

/-- A labelled filling lies in the summand of each class that it represents. -/
theorem mk_mem_classPiece {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    (F : LabelledFilling A o (OrientedFramedLink.empty I W))
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) (h : F.filling.HasClass x) :
    SkeinModule.mk F ∈ SkeinModule.classPiece o A x :=
  Submodule.subset_span ⟨F, h, rfl⟩

/-- `complexChain` reads a finitely supported chain as the chain with these coefficients. -/
theorem complexChain_coefficients {X : Type} [TopologicalSpace X] (y : singularChain X 2) :
    complexChain y = (singularChainLinearEquivFinsupp ℤ X 2).symm y := by
  rw [singularChain_eq_sum_smul_ofSimplex ℤ 2 ((singularChainLinearEquivFinsupp ℤ X 2).symm y),
    LinearEquiv.apply_symm_apply]
  exact Finsupp.linearCombination_apply ℤ y

/-- In the thickened torus the summands of two classes are disjoint. -/
theorem torus_classPiece_disjoint :
    ∀ x x' : (singularHomologyB ℤ 2).obj
        (TopCat.of (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1))), x ≠ x' →
      Disjoint
        (SkeinModule.classPiece (Manifold.TorusOverHalfSpace.orientation.prod
          (Manifold.Orientation.euclidean 1)) (ConstantTheory.constantTheory ℚ) x)
        (SkeinModule.classPiece (Manifold.TorusOverHalfSpace.orientation.prod
          (Manifold.Orientation.euclidean 1)) (ConstantTheory.constantTheory ℚ) x') := by
  classical
  intro x x' hne
  let o' := Manifold.TorusOverHalfSpace.orientation.prod (Manifold.Orientation.euclidean 1)
  let A := ConstantTheory.constantTheory ℚ
  choose cls hcls using fun F : LabelledFilling A o' (OrientedFramedLink.empty _ _) =>
    F.filling.exists_hasClass
  have h : SkeinModule.classPiece o' A = fun α => Submodule.span ℚ
      ((fun F => SkeinModule.mk F) '' {F | cls F = α}) := funext fun α =>
    congrArg (fun S => Submodule.span ℚ (SkeinModule.mk '' S)) (Set.ext fun F =>
      ⟨fun hF => (hcls F).unique hF, fun hF => hF ▸ hcls F⟩)
  have hind : iSupIndep (SkeinModule.classPiece o' A) := h ▸
    Finsupp.iSupIndep_span_mkQ_fiber (relatorSpan A o') cls (filter_mem_relators_of_class cls hcls)
  exact hind.pairwiseDisjoint hne

/-- The torus in its thickening. -/
def torusInclusion : C(Manifold.TorusOverHalfSpace,
    Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)) :=
  ⟨fun t => (t, 0), continuous_id.prodMk continuous_const⟩

/-- **Example.**  In `T × ℝ` the torus `T × 0`, framed along the line, is a filling without balls
that represents a class other than zero. -/
theorem exists_hasClass_ne_zero :
    ∃ (F : TorusFilling) (x : (singularHomologyB ℤ 2).obj
        (TopCat.of (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1)))),
      F.HasClass x ∧ x ≠ 0 := by
  let T := Manifold.TorusOverHalfSpace
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let ν : T → TangentBundle ((𝓡∂ 2).prod (𝓡 1)) (T × EuclideanSpace ℝ (Fin 1)) := fun t =>
    (equivTangentBundleProd (𝓡∂ 2) T (𝓡 1) (EuclideanSpace ℝ (Fin 1))).symm
      (Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2) : T → Type) t,
        (⟨0, e₁⟩ : TangentBundle (𝓡 1) (EuclideanSpace ℝ (Fin 1))))
  have hj : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) ∞ torusInclusion :=
    contMDiff_id.prodMk contMDiff_const
  have hd : ∀ t (w : TangentSpace (𝓡∂ 2) t),
      mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) torusInclusion t w = (w, 0) := fun t w => by
    have h := ((hasMFDerivAt_id (I := 𝓡∂ 2) t).prodMk
      (hasMFDerivAt_const (I := 𝓡∂ 2) (I' := 𝓡 1) (0 : EuclideanSpace ℝ (Fin 1)) t)).mfderiv
    exact congrArg (fun φ => φ w) h
  have hbd : ((𝓡∂ 2).prod (𝓡 1)).boundary (T × EuclideanSpace ℝ (Fin 1)) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  have hbT : (𝓡∂ 2).boundary T = ∅ := Manifold.TorusOverHalfSpace.boundary_eq_empty
  have hinj : Function.Injective torusInclusion := fun s t h => congrArg Prod.fst h
  let S : Surface ((𝓡∂ 2).prod (𝓡 1)) (T × EuclideanSpace ℝ (Fin 1)) :=
    { carrier := Set.range torusInclusion
      boundary := torusInclusion '' (𝓡∂ 2).boundary T
      frames := {p | ∃ (s : T) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
          (Manifold.TorusOverHalfSpace.orientation.toFun s) ∧
        p = (⟨torusInclusion s, mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) torusInclusion s (b 0)⟩,
          ⟨torusInclusion s, mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod (𝓡 1)) torusInclusion s (b 1)⟩)}
      normal := Set.range ν
      exists_parametrization' := by
        refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          Manifold.TorusOverHalfSpace.orientation, torusInclusion, ν, hj, hinj, fun s u w h => ?_,
          contMDiff_equivTangentBundleProd_symm.comp
            ((Bundle.contMDiff_zeroSection ℝ _).prodMk contMDiff_const),
          fun _ => rfl, fun s w h => ?_, rfl, rfl, rfl, rfl⟩
        · rw [hd, hd] at h
          exact congrArg Prod.fst h
        · have h2 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
          have h3 : e₁ = 0 := congrArg Prod.snd (h2.trans (hd s w))
          simpa [e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h3 }
  let F : Filling (Manifold.TorusOverHalfSpace.orientation.prod (Manifold.Orientation.euclidean 1))
      (OrientedFramedLink.empty ((𝓡∂ 2).prod (𝓡 1)) (T × EuclideanSpace ℝ (Fin 1)))
      (Fin.elim0 : Fin 0 → SphereLink) :=
    { ball := Fin.elim0
      surface := S
      disjoint' := fun i => i.elim0
      inter_image' := fun i => i.elim0
      crosses' := fun i => i.elim0
      inter_boundary' := by rw [hbd, Set.inter_empty]; exact (Set.image_empty _).symm
      crosses_boundary' := fun v hv => hv.elim
      framing_boundary' := Set.empty_subset _
      boundary_eq' := by simp [S, hbT, OrientedFramedLink.carrier, OrientedFramedLink.empty] }
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace
    Manifold.TorusOverHalfSpace.orientation (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have hz0 : singularChainBoundary T 2 z = 0 := hz.boundary_eq_zero
  have hbz : singularChainBoundary (T × EuclideanSpace ℝ (Fin 1)) 2
      (singularChainPush 2 torusInclusion z + 0) = 0 := by
    rw [add_zero, singularChainBoundary_singularChainPush, hz0, map_zero]
  refine ⟨F, cycleClass ℤ (singularChainComplexB ℤ (T × EuclideanSpace ℝ (Fin 1))) 2
      (complexChain (singularChainPush 2 torusInclusion z + 0)),
    ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Manifold.TorusOverHalfSpace.orientation, torusInclusion, z, 0, hj, hinj, rfl,
      fun s b hb => ⟨s, b, hb, rfl⟩, hz, zero_mem _, hbz, rfl⟩, fun h0 => ?_⟩
  rw [add_zero] at hbz
  rw [add_zero, complexChain_coefficients] at h0
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ℤ 2 _
    (isCycle_singularChainLinearEquivFinsupp_symm _ hbz)).1 h0
  have hw' : singularChainBoundary _ 3 (singularChainLinearEquivFinsupp ℤ _ 3 w) =
      singularChainPush 2 torusInclusion z := by
    apply (singularChainLinearEquivFinsupp ℤ _ 2).symm.injective
    rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply]
    exact hw
  let p : C(T × EuclideanSpace ℝ (Fin 1), T) := ⟨Prod.fst, continuous_fst⟩
  refine hz.zsmul_ne_boundary one_ne_zero
    (singularChainPush 3 p (singularChainLinearEquivFinsupp ℤ _ 3 w)) ?_
  rw [singularChainBoundary_singularChainPush, hw', one_smul, ← singularChainPush_comp]
  exact Finsupp.mapDomain_id

/-- **Value.**  A torus filling of `T × ℝ` without balls, positively framed as `T × 0`, represents
the image of the fundamental class of the torus, and not its negative. -/
theorem torus_hasClass_push :
    ∀ (F : TorusFilling) (z : singularChain Manifold.TorusOverHalfSpace 2),
      F.surface.carrier = Set.range torusSlice → F.IsPositive →
      Manifold.IsFundamentalCycle Manifold.TorusOverHalfSpace.orientation z →
      F.HasClass (cycleClass ℤ
        (singularChainComplexB ℤ (Manifold.TorusOverHalfSpace × EuclideanSpace ℝ (Fin 1))) 2
        ((singularChainLinearEquivFinsupp ℤ _ 2).symm (singularChainPush 2 torusSlice z))) := by
  intro F z hcar hfr hz
  refine ⟨Manifold.TorusOverHalfSpace, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.TorusOverHalfSpace.orientation, torusSlice, z, 0, contMDiff_torusSlice,
    injective_torusSlice, hcar.symm, hfr, hz, zero_mem _, ?_, ?_⟩
  · exact (congrArg _ (add_zero _)).trans (boundary_push_torusSlice hz)
  · rw [complexChain_coefficients]
    exact congrArg _ (congrArg _ (add_zero _).symm)

/-- The empty link of the 3-sphere has no tangent vectors and no framing vectors, though the sphere
has links with points. -/
theorem sphere_empty_vectors :
    (OrientedFramedLink.empty (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).tangents = ∅ ∧
      (OrientedFramedLink.empty (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).framing = ∅ :=
  ⟨rfl, rfl⟩

/-- **The link without components.**  A link of the 3-sphere is empty exactly if it has no
points, and exactly if a parametrised link on its points has no components; the round unknot has
one component and is not empty. -/
theorem sphere_eq_empty_iff :
    (∀ L : SphereLink, (L = SphereLink.empty ↔ L.carrier = ∅) ∧
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        L.carrier = K.carrier → (L = SphereLink.empty ↔ n = 0)) ∧
      roundUnknot ≠ SphereLink.empty :=
  ⟨fun L => ⟨L.eq_empty_iff_carrier_eq_empty, fun _ K hK => L.eq_empty_iff_numComponents K hK⟩,
    fun h => Set.eq_empty_iff_forall_notMem.1
      ((roundUnknot.eq_empty_iff_carrier_eq_empty).1 h) _ ⟨_, ⟨0, 1, one_pos, rfl⟩, rfl⟩⟩


/-- **Naturality.**  An orientation-preserving diffeomorphism carries a filling of class `x` to one
of class the image of `x` in homology. -/
theorem hasClass_push {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type} [TopologicalSpace W']
    [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W'] {o' : Manifold.Orientation I' W'}
    (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f)
    (hbd : (OrientedFramedLink.empty I W).IsMappedTo f (OrientedFramedLink.empty I' W'))
    {ι : Type} [Finite ι] {L : ι → SphereLink}
    (F : Filling o (OrientedFramedLink.empty I W) L)
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) (hx : F.HasClass x) :
    (F.push f hf hbd).HasClass
      (((singularHomologyB ℤ 2).map (TopCat.ofHom ⟨f, f.continuous⟩)).hom x) := by
  obtain ⟨S, _, _, _, _, _, oS, j, z, c, hj, hinj, hr, hfr, hz, hc, hcyc, rfl⟩ := hx
  let φ : C(W, W') := ⟨f, f.continuous⟩
  have hballs : ∀ p ∈ ⋃ i, (F.ball i).image, φ p ∈ ⋃ i, ((F.push f hf hbd).ball i).image := by
    intro p hp
    obtain ⟨i, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
    exact Set.mem_iUnion.2 ⟨i, q, hq, rfl⟩
  change singularChainBoundary W 2 (singularChainPush 2 j z + c) = 0 at hcyc
  have hpush : singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c =
      singularChainPush 2 φ (singularChainPush 2 j z + c) := by
    rw [map_add, singularChainPush_comp]
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oS,
    φ.comp j, z, singularChainPush 2 φ c, f.contMDiff.comp hj, f.injective.comp hinj, ?_,
    fun s b hb => ?_, hz, singularChainPush_mem_singularChainsIn 2 φ hballs hc, ?_, ?_⟩
  · show Set.range (f ∘ j) = f '' F.surface.carrier
    rw [Set.range_comp, hr]
  · refine ⟨_, hfr s b hb, ?_⟩
    have hchain : mfderiv (𝓡∂ 2) I' (f ∘ j) s =
        (mfderiv I I' f (j s)).comp (mfderiv (𝓡∂ 2) I j s) :=
      mfderiv_comp s (f.mdifferentiable (by simp) (j s)) ((hj s).mdifferentiableAt (by simp))
    exact Prod.ext (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E' =>
        (⟨f (j s), T (b 0)⟩ : TangentBundle I' W')) hchain).symm
      (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E' =>
        (⟨f (j s), T (b 1)⟩ : TangentBundle I' W')) hchain).symm
  · change singularChainBoundary W' 2
      (singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c) = 0
    rw [hpush, singularChainBoundary_singularChainPush, hcyc, map_zero]
  · change _ = cycleClass ℤ (singularChainComplexB ℤ W') 2
      (complexChain (singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c))
    rw [hpush]
    simp only [complexChain_coefficients]
    refine Eq.trans ?_ (homologyMap_cycleClass_symm φ _ hcyc)
    rfl

/-- **Isotopy.**  Fillings carried to one another by a map homotopic to the identity, so isotopic
fillings, represent the same class. -/
theorem hasClass_isotopy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
    {o : Manifold.Orientation I W} {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink}
    {L' : ι' → SphereLink} (F : Filling o (OrientedFramedLink.empty I W) L)
    (F' : Filling o (OrientedFramedLink.empty I W) L') (f : W → W) (e : ι ≃ ι')
    (g : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Φ : C(unitInterval × W, W))
    (hf : ContMDiff I I ∞ f) (hi : Function.Injective f) (h0 : ∀ p, Φ (0, p) = p)
    (h1 : ∀ p, Φ (1, p) = f p) (h : IsCarriedTo f e g F.ball L F.surface F'.ball L' F'.surface)
    {x : (singularHomologyB ℤ 2).obj (TopCat.of W)} (hx : F.HasClass x) : F'.HasClass x :=
  hx.of_isCarriedTo hf hi Φ h0 h1 h

/-- **Insertion.**  A filling and the one in which the balls inside a bigger ball are replaced by it
represent the same class. -/
theorem hasClass_insertion {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
    {o : Manifold.Orientation I W} {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink}
    {L₂ : ι₂ → SphereLink} {K : SphereLink} (D : Diagram L₁ K)
    (F₂ : Filling o (OrientedFramedLink.empty I W) fun i : Option ι₂ => i.elim K L₂)
    (F : Filling o (OrientedFramedLink.empty I W) (Sum.elim L₁ L₂))
    (h : IsInsertion D F₂.ball F₂.surface F.ball F.surface)
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) : F.HasClass x ↔ F₂.HasClass x :=
  Filling.hasClass_iff_of_isInsertion D F₂ F h x

/-- The balls and the surface of the filling `G` are those of two disjoint fillings together. -/
def IsDisjointUnion {bd bd' : OrientedFramedLink I W} {ι ι' : Type} [Finite ι] [Finite ι']
    {L : ι → SphereLink} {L' : ι' → SphereLink} (F : Filling o bd L) (F' : Filling o bd' L')
    (G : Filling o bd (Sum.elim L L')) : Prop :=
  (∀ i, (G.ball (.inl i)).image = (F.ball i).image) ∧
    (∀ i, (G.ball (.inr i)).image = (F'.ball i).image) ∧
    G.surface.carrier = F.surface.carrier ∪ F'.surface.carrier ∧
    Disjoint F.surface.carrier F'.surface.carrier ∧
    F.surface.frames ∪ F'.surface.frames ⊆ G.surface.frames

/-- **Additivity.**  A filling whose balls and surface are those of two disjoint fillings together
represents the sum of their classes. -/
theorem hasClass_union {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink}
    {L' : ι' → SphereLink} (F : Filling o (OrientedFramedLink.empty I W) L)
    (F' : Filling o (OrientedFramedLink.empty I W) L')
    (G : Filling o (OrientedFramedLink.empty I W) (Sum.elim L L')) (h : IsDisjointUnion F F' G)
    (x y : (singularHomologyB ℤ 2).obj (TopCat.of W)) (hx : F.HasClass x) (hy : F'.HasClass y) :
    G.HasClass (x + y) := by
  obtain ⟨hl, hr, hcar, hdis, hfr⟩ := h
  refine Filling.ExistsChain.union hl hr hcar hdis hfr hx hy ?_
  rintro u v ⟨hu, rfl⟩ ⟨hv, rfl⟩
  refine ⟨by rw [map_add, hu, hv, add_zero], ?_⟩
  simp only [complexChain_coefficients]
  refine ((cycleClass_add ℤ 2 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ hu)
    (isCycle_singularChainLinearEquivFinsupp_symm _ hv)).symm).trans ?_
  rw [← LinearEquiv.map_add]

/-- **Reversal.**  The filling with the same balls and the same surface with the opposite
orientation represents the opposite class. -/
theorem hasClass_reverse {ι : Type} [Finite ι] {L : ι → SphereLink}
    (F : Filling o (OrientedFramedLink.empty I W) L)
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) (hx : F.HasClass x) :
    ∃ F' : Filling o (OrientedFramedLink.empty I W) fun i => (L i).reverse,
      F'.ball = F.ball ∧ F'.surface.carrier = F.surface.carrier ∧
        F'.surface.frames = Prod.swap ⁻¹' F.surface.frames ∧ F'.HasClass (-x) :=
  ⟨F.reverse, rfl, rfl, rfl, hx.neg⟩

section Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink} {L' : ι' → SphereLink}
  {bd : OrientedFramedLink I W}

/-- **The relative class.**  A filling with any boundary link represents exactly one class relative
to this link, that of a chain of the filling with boundary on the link. -/
theorem existsUnique_hasRelativeClass (F : Filling o bd L) :
    ∃ x, (∀ x', F.HasRelativeClass x' ↔ x' = x) ∧
      F.ExistsChain fun y => singularChainBoundary W 2 y ∈ singularChainsIn W bd.carrier 1 ∧
        x = relativeClass bd.carrier y :=
  let ⟨x, hx⟩ := F.exists_hasRelativeClass
  ⟨x, fun _ => ⟨fun h => h.unique hx, fun h => h ▸ hx⟩, hx⟩

/-- **The boundary of the relative class** is the sum of the components of the link, each run once
in its direction. -/
theorem boundary_eq_of_hasRelativeClass (F : Filling o bd L) {n : ℕ} (K : Knot.Link I W n)
    (c : Fin n → C(Circle, bd.carrier))
    (hK : bd.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧
      v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩})
    (hc : ∀ i t, (c i (Circle.exp t) : W) = K i t) {x} (hx : F.HasRelativeClass x) :
    (relativeHomology.boundary ℤ Set.univ bd.carrier (Set.subset_univ _) 1).hom x =
      ∑ i, cycleClass ℤ (singularChainComplexB ℤ bd.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ bd.carrier 1).symm (loopChain (c i))) :=
  hx.boundary_eq hK hc

/-- The relative class is not zero unless the link is empty. -/
theorem ne_zero_of_hasRelativeClass (F : Filling o bd L) {x} (hx : F.HasRelativeClass x)
    (h : bd ≠ OrientedFramedLink.empty I W) : x ≠ 0 :=
  hx.ne_zero (Set.nonempty_iff_ne_empty.2 fun h' => h (bd.eq_empty_iff_carrier_eq_empty.2 h'))

/-- **The empty link.**  A filling with empty boundary link represents a class exactly if it
represents the image of this class relative to the link. -/
theorem hasClass_iff_relative (F : Filling o (OrientedFramedLink.empty I W) L)
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) : F.HasClass x ↔ F.HasRelativeClass
      ((ZeroSetChart.toRelative ℤ (OrientedFramedLink.empty I W).carrier 2).hom x) :=
  F.hasClass_iff_hasRelativeClass x

/-- **The torsor.**  The classes of two fillings with the same boundary link differ by a class of
the manifold. -/
theorem exists_sub_eq_of_hasRelativeClass (F : Filling o bd L) (F' : Filling o bd L') {x x'}
    (hx : F.HasRelativeClass x) (hx' : F'.HasRelativeClass x') :
    ∃ y, (ZeroSetChart.toRelative ℤ bd.carrier 2).hom y = x - x' :=
  hx.exists_sub_eq hx'

omit [FiniteDimensional ℝ E] in
/-- **The action.**  A disjoint filling with empty boundary link that is added to a filling adds its
class. -/
theorem hasRelativeClass_union (F : Filling o bd L)
    (F' : Filling o (OrientedFramedLink.empty I W) L') (G : Filling o bd (Sum.elim L L'))
    (h : IsDisjointUnion F F' G) {x y} (hx : F.HasRelativeClass x) (hy : F'.HasClass y) :
    G.HasRelativeClass (x + (ZeroSetChart.toRelative ℤ bd.carrier 2).hom y) :=
  let ⟨hl, hr, hcar, hdis, hfr⟩ := h
  hx.add hl hr hcar hdis hfr hy

/-- **Example.**  A paraboloid in the half-space is a filling of a circle in the boundary, with a
class relative to this circle that is not zero. -/
theorem exists_hasRelativeClass_ne_zero (o : Manifold.Orientation (𝓡∂ 4) (EuclideanHalfSpace 4)) :
    ∃ (bd : OrientedFramedLink (𝓡∂ 4) (EuclideanHalfSpace 4))
      (F : Filling o bd (Fin.elim0 : Fin 0 → SphereLink)) (x : _),
      bd ≠ OrientedFramedLink.empty (𝓡∂ 4) (EuclideanHalfSpace 4) ∧ F.HasRelativeClass x ∧
        x ≠ 0 := by
  obtain ⟨bd, F, hbd, -⟩ := exists_filling_boundary_link o
  obtain ⟨x, hx⟩ := F.exists_hasRelativeClass
  exact ⟨bd, F, x, fun h => hbd.ne_empty (bd.eq_empty_iff_carrier_eq_empty.1 h), hx, hx.ne_zero hbd⟩

end Relative

/-- **The summands.**  For every algebra the summands at the classes are independent and together
are the whole module with empty boundary link. -/
theorem classPiece_independent_spans {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {W : Type} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
    (o : Manifold.Orientation I W) {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) :
    iSupIndep (SkeinModule.classPiece o A) ∧ ⨆ x, SkeinModule.classPiece o A x = ⊤ := by
  classical
  choose cls hcls using fun F : LabelledFilling A o (OrientedFramedLink.empty I W) =>
    F.filling.exists_hasClass
  refine ⟨?_, eq_top_iff.2 fun y _ => ?_⟩
  · have h : SkeinModule.classPiece o A = fun α => Submodule.span R
        ((fun F => SkeinModule.mk F) '' {F | cls F = α}) := funext fun α =>
      congrArg (fun S => Submodule.span R (SkeinModule.mk '' S)) (Set.ext fun F =>
        ⟨fun hF => (hcls F).unique hF, fun hF => hF ▸ hcls F⟩)
    exact h ▸ Finsupp.iSupIndep_span_mkQ_fiber (relatorSpan A o) cls
      (filter_mem_relators_of_class cls hcls)
  · obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
    induction v using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ (hf trivial) (hg trivial)
    | single F r =>
      rw [← Finsupp.smul_single_one, map_smul]
      exact Submodule.smul_mem _ r
        (Submodule.mem_iSup_of_mem (cls F) (Submodule.subset_span ⟨F, hcls F, rfl⟩))

section Levels

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {R : Type} [CommRing R] {N : ℕ}
  (A : Theory.{0} R N)

/-- **Example.**  Every framed link has a 2-handlebody, and in each one the summand at every class
of the second homology `ℤᵐ` is not zero for the rank-one algebra: parallel cores of the handles,
with the label `1` on their cable, represent the class, and their value is `1`. -/
theorem twoHandlebody_classPiece_ne_bot {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W), Kirby.IsTwoHandlebody L W o) ∧
    ∀ (W : Type) [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
      [IsManifold (𝓡∂ 4) ∞ W] (o : Manifold.Orientation (𝓡∂ 4) W), Kirby.IsTwoHandlebody L W o →
      Nonempty ((singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ)) ∧
        ∀ x, SkeinModule.classPiece o (ConstantTheory.constantTheory ℚ) x ≠ ⊥ := by
  constructor
  · obtain ⟨W, i₁, i₂, i₃, o, hW⟩ := Kirby.exists_isTwoHandlebody L
    obtain ⟨hs, -, ht, -⟩ := hW.compact_finrank
    exact ⟨W, i₁, ht, i₂, hs, o, hW⟩
  rintro W _ _ _ _ o ⟨-, T, -, φ, g, η, hd⟩
  obtain ⟨κ, hκ, -⟩ := IsHandleMaps.exists_isHandleCoordinates (T := T) (o := o) (g := g) (η := η)
    ⟨φ, hd⟩
  refine ⟨⟨κ⟩, fun x h => ?_⟩
  obtain ⟨F, hF, y, hy⟩ := hκ.2.1 (fun i => (κ x i).toNat, fun i => (-κ x i).toNat)
  obtain rfl : y = x := κ.injective ((hκ.2.2 _ F y hF hy).trans (funext fun i => by simp))
  let G : LabelledFilling (ConstantTheory.constantTheory ℚ) o (OrientedFramedLink.empty (𝓡∂ 4) W) :=
    ⟨1, _, F, fun _ => 0, fun _ => ConstantTheory.scalar ℚ 0 1⟩
  have h0 : SkeinModule.mk G = 0 := (Submodule.mem_bot ℚ).1
    (h ▸ Submodule.subset_span ⟨G, hy, rfl⟩)
  obtain ⟨ε, hε⟩ := exists_linearMap_fillingValue ℚ (o := o)
    (bd := OrientedFramedLink.empty (𝓡∂ 4) W)
  have h1 := (hε G).symm.trans ((congrArg ε h0).trans (map_zero ε))
  simp [fillingValue, G, ConstantTheory.coefficient_scalar] at h1

/-- **Example.**  In the 4-ball less the axis on which three coordinates vanish the sphere about the
axis has a class that is not zero, and the summand at this class is not zero for `KhR₂`. -/
theorem axisComplement_classPiece_ne_bot :
    ∃ x : (singularHomologyB ℤ 2).obj (TopCat.of axisComplement), x ≠ 0 ∧
      ∀ {k : Type} [Field k] [CharZero k] (A : Theory.{0} k 2), A.IsKhRTwo →
        SkeinModule.classPiece ((Manifold.ClosedBall.orientation 4).restrictOpens axisComplement)
          A x ≠ ⊥ :=
  exists_classPiece_ne_bot_of_isKhRTwo

/-- **One level only.**  A labelled filling that is not zero in the module lies in the summand of
its class and in no other. -/
theorem mk_mem_classPiece_iff [FiniteDimensional ℝ E]
    (F : LabelledFilling A o (OrientedFramedLink.empty I W)) (hF : SkeinModule.mk F ≠ 0)
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) :
    SkeinModule.mk F ∈ SkeinModule.classPiece o A x ↔ F.filling.HasClass x := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨F, h, rfl⟩⟩
  obtain ⟨y, hy⟩ := F.filling.exists_hasClass
  by_contra hx
  exact hF (Submodule.disjoint_def.1 (SkeinModule.iSupIndep_classPiece.pairwiseDisjoint
    fun e : x = y => hx (e ▸ hy)) _ h (Submodule.subset_span ⟨F, hy, rfl⟩))

/-- **The trigrading.**  The parts of given class and bidegree are independent and make up the
module, and those of one class make up its summand. -/
theorem classPiece_trigraded [FiniteDimensional ℝ E] :
    iSupIndep (fun p : (singularHomologyB ℤ 2).obj (TopCat.of W) × (ℤ × ℤ) =>
        SkeinModule.classPiece o A p.1 ⊓
          SkeinModule.gradedPiece A o (OrientedFramedLink.empty I W) p.2) ∧
      (⨆ p : (singularHomologyB ℤ 2).obj (TopCat.of W) × (ℤ × ℤ),
        SkeinModule.classPiece o A p.1 ⊓
          SkeinModule.gradedPiece A o (OrientedFramedLink.empty I W) p.2) = ⊤ ∧
      ∀ x, SkeinModule.classPiece o A x = ⨆ p, SkeinModule.classPiece o A x ⊓
        SkeinModule.gradedPiece A o (OrientedFramedLink.empty I W) p := by
  refine ⟨SkeinModule.iSupIndep_classPiece_inf_gradedPiece,
    SkeinModule.iSup_classPiece_inf_gradedPiece, fun x =>
    le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun p => inf_le_left)⟩
  rintro _ ⟨F, hF, rfl⟩
  exact Submodule.mem_iSup_of_mem F.degree
    ⟨Submodule.subset_span ⟨F, hF, rfl⟩, Submodule.subset_span ⟨F, rfl, rfl⟩⟩

/-- **No second homology.**  In `ℝ⁴` the summand at `0` is the whole module. -/
theorem euclidean_classPiece_zero :
    SkeinModule.classPiece (Manifold.Orientation.euclidean 4) A 0 = ⊤ := by
  have hs : Subsingleton ((singularHomologyB ℤ 2).obj (TopCat.of (EuclideanSpace ℝ (Fin 4)))) :=
    subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ)) two_ne_zero _
  rw [eq_top_iff, ← SkeinModule.span_range_mk, Submodule.span_le]
  rintro _ ⟨F, rfl⟩
  obtain ⟨y, hy⟩ := F.filling.exists_hasClass
  exact Submodule.subset_span ⟨F, Subsingleton.elim y 0 ▸ hy, rfl⟩

/-- **Naturality of the levels.**  An orientation-preserving diffeomorphism induces isomorphisms of
second homology and of the modules that carry the summand at each class onto the summand at its
image. -/
theorem classPiece_diffeomorph {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type} [TopologicalSpace W']
    [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W'] {o' : Manifold.Orientation I' W'}
    (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f) :
    ∃ (h : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ]
        (singularHomologyB ℤ 2).obj (TopCat.of W'))
      (Φ : SkeinModule A o (OrientedFramedLink.empty I W) ≃ₗ[R]
        SkeinModule A o' (OrientedFramedLink.empty I' W')),
      ∀ x, (SkeinModule.classPiece o A x).map Φ.toLinearMap = SkeinModule.classPiece o' A (h x) :=
  let ⟨h, Φ, _, hx, _⟩ := SkeinModule.exists_linearEquiv_classPiece A f hf
  ⟨h, Φ, hx⟩

end Levels

/-- **The empty link.**  It is the one link without points and the one without components; the
round unknot is not it; and the surface of a filling with this boundary misses the boundary. -/
theorem orientedFramedLink_empty_iff :
    (∀ (L : OrientedFramedLink I W),
      (L = OrientedFramedLink.empty I W ↔ L.carrier = ∅) ∧
      ∀ (n : ℕ) (K : Knot.Link I W n), L.carrier = K.carrier →
        (L = OrientedFramedLink.empty I W ↔ n = 0)) ∧
    roundUnknot ≠ OrientedFramedLink.empty (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    ∀ {ι : Type} [Finite ι] {L : ι → SphereLink} (F : Filling o (OrientedFramedLink.empty I W) L),
      F.surface.carrier ∩ I.boundary W = ∅ := by
  refine ⟨fun L => ⟨L.eq_empty_iff_carrier_eq_empty, fun _ K hK => L.eq_empty_iff_numComponents K hK⟩,
    fun h => Set.eq_empty_iff_forall_notMem.1
      ((roundUnknot.eq_empty_iff_carrier_eq_empty).1 h) _ ⟨_, ⟨0, 1, one_pos, rfl⟩, rfl⟩,
    fun {ι} _ {L} F => ?_⟩
  rw [F.inter_boundary']
  simp [OrientedFramedLink.carrier, OrientedFramedLink.empty]

/-- In the 3-sphere the empty link is the one link without points. -/
theorem sphere_empty_carrier :
    (OrientedFramedLink.empty (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).carrier = ∅ ∧
      ∀ L : SphereLink, L.carrier = ∅ →
        L = OrientedFramedLink.empty (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨(OrientedFramedLink.eq_empty_iff_carrier_eq_empty _).1 rfl,
    fun L h => L.eq_empty_iff_carrier_eq_empty.2 h⟩

/-- **Cables.**  A cable is the empty link exactly if it has no copy of any component in either
direction. -/
theorem cable_eq_empty_iff {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    cable T k = OrientedFramedLink.empty (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
      ∀ i, k.1 i = 0 ∧ k.2 i = 0 := by
  rw [OrientedFramedLink.eq_empty_iff_carrier_eq_empty]
  constructor
  · intro h i
    by_contra hne
    obtain ⟨a⟩ : Nonempty (Strand k) := by
      by_cases h1 : k.1 i = 0
      · exact ⟨⟨i, .inr ⟨0, Nat.pos_of_ne_zero fun h2 => hne ⟨h1, h2⟩⟩⟩⟩
      · exact ⟨⟨i, .inl ⟨0, Nat.pos_of_ne_zero h1⟩⟩⟩
    exact Set.eq_empty_iff_forall_notMem.1 h _ ⟨_, ⟨a, 0, 1, one_pos, rfl⟩, rfl⟩
  · intro h
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨_, ⟨⟨i, j⟩, -⟩, rfl⟩
    rcases j with j | j
    · exact Fin.elim0 ((h i).1 ▸ j)
    · exact Fin.elim0 ((h i).2 ▸ j)

/-- **Naturality of the empty link.**  A map carries the empty link to a link exactly if that
link is empty. -/
theorem isMappedTo_empty_iff {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type} [TopologicalSpace W']
    [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W'] (f : W → W')
    (L : OrientedFramedLink I' W') :
    (OrientedFramedLink.empty I W).IsMappedTo f L ↔ L = OrientedFramedLink.empty I' W' := by
  refine ⟨fun h => ?_, fun h => h ▸ ⟨Set.image_empty _, Set.image_empty _⟩⟩
  rw [OrientedFramedLink.eq_empty_iff_carrier_eq_empty, OrientedFramedLink.carrier, ← h.1]
  simp [OrientedFramedLink.empty]

/-- **Value.**  In a theory of `gl₂` Khovanov–Rozansky homology over a field of characteristic zero
the empty link has the field in bidegree `(0, 0)` and nothing in the others, as the unit of
disjoint union must. -/
theorem khR_empty {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2} (hA : A.IsKhRTwo) :
    Nonempty (A.space (OrientedFramedLink.empty (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (0, 0) ≃ₗ[k] k) ∧
      ∀ (p : ℤ × ℤ) (y : A.space (OrientedFramedLink.empty (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) p), p ≠ (0, 0) → y = 0 :=
  ⟨KhovanovTheorySanity.space_empty hA, KhovanovTheorySanity.space_empty_eq_zero hA⟩

/-- **No other link goes to the empty link.**  A link carried to the empty link is empty. -/
theorem eq_empty_of_isMappedTo_empty {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type*}
    [TopologicalSpace W'] [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W'] (f : W → W')
    (L : OrientedFramedLink I W) (h : L.IsMappedTo f (OrientedFramedLink.empty I' W')) :
    L = OrientedFramedLink.empty I W := by
  refine L.eq_empty_iff_carrier_eq_empty.2 ?_
  have ht : L.tangents = ∅ := Set.image_eq_empty.1 h.1
  rw [OrientedFramedLink.carrier, ht, Set.image_empty]

/-- **Value.**  For such a theory the skein lasagna module of the closed 4-ball with empty
boundary link is the ground field. -/
theorem closedBall_empty_khRTwo : ∀ (k : Type) [Field k] [CharZero k] (A : Theory.{0} k 2),
    A.IsKhRTwo →
      Nonempty (SkeinModule A (Manifold.ClosedBall.orientation 4)
        (OrientedFramedLink.empty (𝓡∂ 4) (Manifold.ClosedBall 4)) ≃ₗ[k] k) := by
  intro k _ _ A hA
  classical
  obtain ⟨F, Φ, -, -⟩ := exists_ball_linearEquiv A
  obtain ⟨e⟩ := KhovanovTheorySanity.space_empty hA
  have hs : Function.Surjective
      (DirectSum.lof k (ℤ × ℤ) (fun p => A.space SphereLink.empty p) (0, 0)) := fun x => by
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of p v =>
      by_cases hp : p = (0, 0)
      · subst hp
        exact ⟨v, rfl⟩
      · exact ⟨0, by rw [KhovanovTheorySanity.space_empty_eq_zero hA p v hp]; simp⟩
    | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩
  have hi : Function.Injective
      (DirectSum.lof k (ℤ × ℤ) (fun p => A.space SphereLink.empty p) (0, 0)) :=
    DirectSum.of_injective (β := fun p => A.space SphereLink.empty p) (0, 0)
  exact ⟨(Φ.symm.trans (LinearEquiv.ofBijective _ ⟨hi, hs⟩).symm).trans e⟩

/-- **Value at every level.**  In a foam `KhR_N` algebra over a field the empty link has one
line, in bidegree `(0, 0)`; for `N ≥ 2` the round unknot has other values. -/
theorem foamKhR_empty {k : Type} [Field k] {N : ℕ} {A : Theory.{0} k N}
    (hA : FoamCat.IsFoamKhRAlgebra A) :
    (∀ p : ℤ × ℤ, Module.finrank k (A.space (OrientedFramedLink.empty (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) p) = if p = (0, 0) then 1 else 0) ∧
      (2 ≤ N → ¬ ∀ p : ℤ × ℤ, Nonempty (A.space (OrientedFramedLink.empty (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) p ≃ₗ[k] A.space roundUnknot p)) :=
  ⟨KhovanovStudies.EmptyLink.finrank_space hA,
    KhovanovStudies.EmptyLink.not_linearEquiv_roundUnknot hA⟩

end Lasagna

end

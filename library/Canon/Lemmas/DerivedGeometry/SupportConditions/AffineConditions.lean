import Canon.DerivedGeometry.SupportCompatibility
import Canon.Lemmas.DerivedGeometry.SingularSupport.HomogeneousLocus
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre
import Canon.Lemmas.DerivedGeometry.SupportConditions.AffineSmoothPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothPoints

/-!
# Support conditions on an affine

Let the affines smooth over a prestack be quasi-smooth of finite type, and let one of them map to
all others, as the identity of an affine does.  Then a support condition is its subset there, and
every subset occurs; it is conical if this subset is closed and conical.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 4.1.5 and 8.2.3.

## Main results

* `DerivedGeometry.Prestack.SupportCondition.bijective_apply`, and `bijective_apply_spec` for affines.
* `DerivedGeometry.Prestack.isConicalSupportCondition_iff_apply`, and
  `isConicalSupportCondition_spec_iff` for affines.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat

noncomputable section

namespace DerivedGeometry

namespace DG

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{u} k} [Fact (IsSemifree A)]
  [Fact (IsSemifree B)] [Fact (IsSemifree C)] {f : A ⟶ B}

/-- If the codifferential is bijective on classes, every class has a related one. -/
private theorem exists_isRelatedClass_of_tangentClassMap
    (hf : Function.Bijective (tangentClassMap f)) (ξ : DegreeTwoClass A) :
    ∃ η, IsRelatedClass f ξ η := by
  simp only [isRelatedClass_iff_tangentClassMap]
  exact hf.2 _

/-- The map of singularities keeps the weights of functions. -/
theorem singularityMap_mem_degreePart (hf) {p : ℕ} {x : SingularityRing A}
    (hx : x ∈ degreePart A p) : singularityMap (f := f) hf x ∈ degreePart B p := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [singularityMap_algebraMap, degreePart, pow_zero, Submodule.one_eq_range]
    exact LinearMap.mem_range_self _ _
  | add x y i hx hy ex ey => exact (map_add (singularityMap hf) x y).symm ▸ add_mem ex ey
  | mem_mul m hm i x hx ex =>
    obtain ⟨ξ, rfl⟩ := hm
    obtain ⟨η, h⟩ := exists_isRelatedClass_of_tangentClassMap hf ξ
    rw [map_mul, singularityMap_ι hf h, degreePart, pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ η) ex

/-- The preimage of a closed conical subset is closed and conical. -/
theorem isConicClosed_preimage_singularityMap (hf) {N : Set (PrimeSpectrum (SingularityRing A))}
    (hN : IsConicClosed N) :
    IsConicClosed (PrimeSpectrum.comap (singularityMap (f := f) hf) ⁻¹' N) := by
  let S := {x | x ∈ PrimeSpectrum.vanishingIdeal N ∧ ∃ p, x ∈ degreePart A p}
  have hS : N = PrimeSpectrum.zeroLocus S := by
    refine Set.Subset.antisymm (fun q hq x hx => (PrimeSpectrum.mem_vanishingIdeal _ _).1 hx.1 q hq)
      fun q hq => ?_
    rw [← hN.1.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    exact fun x hx => Ideal.span_le.2 hq (hN.2 hx)
  rw [hS, PrimeSpectrum.preimage_comap_zeroLocus]
  refine isConicClosed_zeroLocus _ ?_
  rintro _ ⟨x, ⟨-, p, hp⟩, rfl⟩
  exact ⟨p, singularityMap_mem_degreePart hf hp⟩

/-- If the maps of `H₀` and the related classes compose, so do the maps of singularities. -/
theorem singularityMap_eq_comp (hf) {g : B ⟶ C} {h : A ⟶ C} (hg) (hh)
    (h₀ : ∀ a, zeroHomologyMap h a = zeroHomologyMap g (zeroHomologyMap f a))
    (h₁ : ∀ ξ η ζ, IsRelatedClass f ξ η → IsRelatedClass g η ζ → IsRelatedClass h ξ ζ) :
    singularityMap (f := h) hh =
      (singularityMap (f := g) hg).comp (singularityMap (f := f) hf) := by
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply]
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => rw [singularityMap_algebraMap, singularityMap_algebraMap,
      singularityMap_algebraMap, h₀]
  | ι ξ =>
    obtain ⟨η, hη⟩ := exists_isRelatedClass_of_tangentClassMap hf ξ
    obtain ⟨ζ, hζ⟩ := exists_isRelatedClass_of_tangentClassMap hg η
    rw [singularityMap_ι hf hη, singularityMap_ι hg hζ, singularityMap_ι hh (h₁ ξ η ζ hη hζ)]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- If only equal classes are related along the identity, the map of singularities along it is the
identity. -/
theorem singularityMap_eq_id (h) (h' : ∀ ξ η, IsRelatedClass (𝟙 A) ξ η → ξ = η) :
    singularityMap (f := 𝟙 A) h = RingHom.id _ := by
  refine RingHom.ext fun x => ?_
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => rw [singularityMap_algebraMap, zeroHomologyMap_id]; rfl
  | ι ξ =>
    obtain ⟨η, hη⟩ := exists_isRelatedClass_of_tangentClassMap h ξ
    rw [singularityMap_ι h hη, h' ξ η hη]
    rfl
  | mul a b ha hb => rw [map_mul, ha, hb, map_mul]
  | add a b ha hb => rw [map_add, ha, hb, map_add]

end DG

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
include hft hqs

/-- A map of affines smooth over the prestack has a map of singularities, and a point lies over its
image. -/
private theorem exists_liesOver_iff {y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1)
    (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ e.edge) :
    ∃ h, ∀ q p, DG.LiesOver φ q p ↔
      PrimeSpectrum.comap (DG.singularityMap (f := φ) h) q = p :=
  have hb := tangentClassMap_bijective_of_smoothPoints Y hft hqs e φ hφ
  ⟨hb, fun _ _ => DG.liesOver_iff hb⟩

/-- The maps of singularities of a triangle compose. -/
theorem singularityMap_of_triangle {x y z : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {a : Edge x y}
    {b : Edge y z} {c : Edge x z} (t : Edge.CompStruct a b c)
    {f : (algebraOf ((smoothPoints.algebra Y).app _ x)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y)).1}
    {g : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ z)).1}
    {h : (algebraOf ((smoothPoints.algebra Y).app _ x)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ z)).1}
    (hf : (algebraEdge f).edge = (smoothPoints.algebra Y).app _ a.edge)
    (hg : (algebraEdge g).edge = (smoothPoints.algebra Y).app _ b.edge)
    (hh : (algebraEdge h).edge = (smoothPoints.algebra Y).app _ c.edge) (bf) (bg) (bh) :
    DG.singularityMap (f := h) bh =
      (DG.singularityMap (f := g) bg).comp (DG.singularityMap (f := f) bf) := by
  have t' : Edge.CompStruct (chartEdge a) (chartEdge b) (chartEdge c) := t.map (smoothPoints Y).ι
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x.1)).1) :=
    hft x
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) :=
    hft y
  exact DG.singularityMap_eq_comp bf bg bh (zeroHomologyMap_apply_of_triangle t' hf hg hh)
    fun ξ η ζ => isRelatedClass_of_triangle t' hf hg hh (hqs x) (hqs y)

variable {o : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (ho : IsStronglyInitial o)
include ho

/-- If one of the affines smooth over the prestack maps to all others, a support condition is on each
of them the preimage of its subset there. -/
theorem SupportCondition.exists_apply_eq_preimage (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ (φ : (algebraOf ((smoothPoints.algebra Y).app _ o)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y)).1) (h : _),
      ∀ N : SupportCondition Y,
        N y = PrimeSpectrum.comap (DG.singularityMap (f := φ) h) ⁻¹' N o := by
  obtain ⟨e⟩ := ho.nonempty_edge y
  obtain ⟨φ, hφ⟩ := exists_algebraMap_of_edge (chartEdge e)
  obtain ⟨h, hl⟩ := exists_liesOver_iff hft hqs e φ hφ
  exact ⟨φ, h, fun N => Set.ext fun q => N.mem_iff_of_liesOver e hφ ((hl _ _).2 rfl)⟩

/-- So it is conical if it is so there. -/
theorem isConicalSupportCondition_iff_apply {N : SupportCondition Y} :
    IsConicalSupportCondition Y N ↔ DG.IsConicClosed (N o) := by
  refine ⟨fun h => h o, fun h y => ?_⟩
  obtain ⟨φ, hφ, hN⟩ := SupportCondition.exists_apply_eq_preimage hft hqs ho y
  exact hN N ▸ DG.isConicClosed_preimage_singularityMap hφ h

/-- **Support conditions at an initial affine** are its subset there, and every subset occurs. -/
theorem SupportCondition.bijective_apply : Function.Bijective fun N : SupportCondition Y => N o := by
  refine ⟨fun N N' h => SupportCondition.ext (Set.ext fun c => ?_), fun C => ?_⟩
  · obtain ⟨⟨y, q⟩, rfl⟩ := Quot.exists_rep c
    obtain ⟨φ, hφ, hN⟩ := SupportCondition.exists_apply_eq_preimage hft hqs ho y
    exact Set.ext_iff.1 ((hN N).trans ((congrArg _ h).trans (hN N').symm)) q
  have e (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : Edge o y := (ho.nonempty_edge y).some
  choose φ hφ using fun y => exists_algebraMap_of_edge (chartEdge (e y))
  have hb (y) := (exists_liesOver_iff hft hqs (e y) (φ y) (hφ y)).fst
  refine ⟨.ofCharts fun y => PrimeSpectrum.comap (DG.singularityMap (hb y)) ⁻¹' C,
    (SupportCondition.ofCharts_apply (fun y y' a ψ hψ q p hq => ?_) o).trans ?_⟩
  · obtain ⟨hψ', hl⟩ := exists_liesOver_iff hft hqs a ψ hψ
    obtain ⟨t⟩ := ho.nonempty_compStruct (e y) a (e y')
    rw [← (hl _ _).1 hq,
      singularityMap_of_triangle hft hqs t (hφ y) hψ (hφ y') (hb y) hψ' (hb y')]
    rfl
  · have hi : (algebraEdge (𝟙 (algebraOf ((smoothPoints.algebra Y).app _ o)).1)).edge =
        (smoothPoints.algebra Y).app _ (Edge.id o).edge := algebraEdge_id_dgPoints o.1
    have hi' := (exists_liesOver_iff hft hqs (Edge.id o) _ hi).fst
    have hid := DG.singularityMap_eq_id hi' fun ξ η => eq_of_isRelatedClass_id hft hqs o
    obtain ⟨t⟩ := ho.nonempty_compStruct (Edge.id o) (Edge.id o) (e o)
    have h := singularityMap_of_triangle hft hqs t hi hi (hφ o) hi' hi' (hb o)
    show PrimeSpectrum.comap (DG.singularityMap (hb o)) ⁻¹' C = C
    rw [h, hid]
    rfl

omit [Algebra ℚ k] [IsNoetherianRing k] hft hqs ho

variable {F : Type u} [Field F] [CharZero F] {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
  (hR : Algebra.FiniteType F R.1.zeroHomology ∧ DG.IsQuasiSmoothAlgebra R)
include hR

/-- **On a quasi-smooth affine of finite type a support condition is a subset of its
singularities.** -/
theorem SupportCondition.bijective_apply_spec : Function.Bijective
    fun N : SupportCondition (Spec ((toAnimated F).app _ (algebraVertex R))) =>
      N ⟨_, Spec.dgIdentityPoint_mem_smoothPoints (algebraVertex R)⟩ :=
  SupportCondition.bijective_apply (fun y => (finiteType_isQuasiSmooth_smoothPoints_spec hR y).1)
    (fun y => (finiteType_isQuasiSmooth_smoothPoints_spec hR y).2)
    (isStronglyInitial_smoothPoints_spec (algebraVertex R))

/-- The conical ones are the closed conical subsets. -/
theorem isConicalSupportCondition_spec_iff
    {N : SupportCondition (Spec ((toAnimated F).app _ (algebraVertex R)))} :
    IsConicalSupportCondition _ N ↔
      DG.IsConicClosed (N ⟨_, Spec.dgIdentityPoint_mem_smoothPoints (algebraVertex R)⟩) :=
  isConicalSupportCondition_iff_apply
    (fun y => (finiteType_isQuasiSmooth_smoothPoints_spec hR y).1)
    (fun y => (finiteType_isQuasiSmooth_smoothPoints_spec hR y).2)
    (isStronglyInitial_smoothPoints_spec (algebraVertex R))

end Prestack

end DerivedGeometry

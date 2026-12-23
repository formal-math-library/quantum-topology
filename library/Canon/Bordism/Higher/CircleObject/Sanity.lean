import Canon.Bordism.Higher.CircleObject
import Canon.Bordism.Higher.Comparison.Sanity
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.FurtherTheory.CircleObject.EveryFibre
import Canon.Lemmas.FurtherTheory.CircleObject.PlaneCurve

/-!
# Tests for circles as objects of bordisms of surfaces

For the tautological bundle of the planes of `ℝ^3` the tube over the unit circle, with its Gauss
map, is a circle, as are tubes of every radius over every interval.  An object without points is
none, and neither is the tube over two concentric circles, although a circle lies in its fibre.
Whether an object is a circle is decided by any one closed curve embedded as its fibre, and by the
fibre over any one height of its interval: the fibres over all of them are diffeomorphic.
-/

namespace HigherBord.CircleObjectSanity

open CategoryTheory Opposite Simplicial Bundle HigherCat
open scoped Manifold ContDiff
open FurtherTheory.CircleObject (Surface underlying twoCircles)

/-- The bundle of the planes of `ℝ^3`. -/
abbrev Planes : RealGrassmannian (1 + 1) (EuclideanSpace ℝ (Fin 2 ⊕ Fin (0 + 1))) → Type :=
  RealGrassmannian.Tautological (1 + 1) (EuclideanSpace ℝ (Fin 2 ⊕ Fin (0 + 1)))

/-- The objects of surfaces with a map to these planes. -/
abbrev Curve : Type :=
  ((((PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1))) Planes (1 + 1) (0 + 1)).obj (1 : ℕ)).obj
    (op (zeroIndex 1))) _⦋0⦌)

/-- The tube over the unit circle, with some structure, is a circle. -/
theorem exists_isCircleObject : ∃ p : Curve, IsCircleObject p := by
  let I : IntSimplex 0 0 := IntSimplex.const 0 0 (-1) 1 (by norm_num)
  obtain ⟨σ, hI, hM⟩ := ComparisonSanity.exists_prod_box (k := fun _ : Fin (0 + 1) => 0)
    (fun _ => I) ComparisonSanity.isSubmanifold_unitCircle ComparisonSanity.isClosed_unitCircle
    ComparisonSanity.isBounded_unitCircle
  let p : Curve := ⟨(fun _ => I, fun _ => σ.gaussStr.graphInf),
    ⟨2, fun _ => ⟨σ.gaussStr, hI, rfl⟩⟩, Subsingleton.pairwise⟩
  refine ⟨p, BordismB.circle.forget, ComparisonSanity.hoopInf, ⟨Diffeomorph.refl _ _ _⟩, ?_⟩
  have h : (((PBordStrGamma.forget (F := EuclideanSpace ℝ (Fin (1 + 1))) (E := Planes) (1 + 1)
      (0 + 1)).app (1 : ℕ)).app _).app (op ⦋0⦌) p = ComparisonSanity.tube :=
    Subtype.ext (Prod.ext rfl (funext fun _ =>
      (StrSimplex.image_graphInf σ.gaussStr).trans (congrArg _ hM)))
  rw [h]
  exact ComparisonSanity.isEmbeddedClosedManifold_circle

/-- An object without points is not a circle. -/
theorem not_isCircleObject (p : ((((PBordStrGamma (EuclideanSpace ℝ (Fin (1 + 1))) Planes (1 + 1)
      (0 + 1)).obj (1 : ℕ)).obj (op (zeroIndex 1))) _⦋0⦌))
    (hp : GraphInf.support _ _ (p.1.2 0) = ∅) : ¬ IsCircleObject p := by
  rintro ⟨C, j, ⟨e⟩, h⟩
  exact (ComparisonSanity.isEmpty_of_total_eq_empty h hp).false (e.symm (1 : Circle))

/-- There is an object without points. -/
theorem exists_not_isCircleObject : ∃ p : Curve, ¬ IsCircleObject p := by
  let I : IntSimplex 0 0 := IntSimplex.unitFamily 0 0
  let σ := PBordSimplex.empty (k := fun _ : Fin (0 + 1) => 0) 2 (1 + 1) fun _ => I
  refine ⟨⟨(fun _ => I, fun _ => σ.gaussStr.graphInf),
    ⟨2, fun _ => ⟨σ.gaussStr, rfl, rfl⟩⟩, Subsingleton.pairwise⟩, not_isCircleObject _ ?_⟩
  exact (StrSimplex.image_graphInf σ.gaussStr).trans (Set.image_empty _)

/-! ### The fibre is a circle, not merely a curve with a circle in it -/

/-- The tube of every radius other than zero over every interval is a circle: neither the radius
nor the place of the interval on the line matters. -/
theorem isCircleObject_scaledTube (c : ℝ) (hc : c ≠ 0) (I : IntSimplex 0 0) :
    ∃ p : Surface, PBordGamma.intervals (underlying p) (Fin.addNat 0 0) = I ∧ IsCircleObject p :=
  have ⟨p, j, h, h'⟩ := FurtherTheory.CircleObject.exists_scaledObject hc I
  ⟨p, h, BordismB.circle.forget, j, ⟨Diffeomorph.refl _ _ _⟩, h'⟩

/-- The curve read off an object is unique up to diffeomorphism: if some closed curve is embedded
as the fibre, then the object is a circle exactly when that curve is diffeomorphic to the circle.
So neither the choice of the curve nor that of the embedding matters. -/
theorem isCircleObject_iff_of_isEmbedded {T : Type} [TopologicalSpace T] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : T → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (p : NUpleSimplicialSpace.Obj ((PBordStrGamma F E (1 + 1) (0 + 1)).obj (1 : ℕ)))
    {C : Unoriented.BordismB.ClosedManifold 1} {j : C.carrier → TotalInf (1 + 0) 0}
    (h : PBordGamma.IsEmbeddedClosedManifold
      ((((PBordStrGamma.forget (F := F) (E := E) (1 + 1) (0 + 1)).app (1 : ℕ)).app _).app
        (op ⦋0⦌) p) C j) :
    IsCircleObject p ↔ Nonempty (C.carrier ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) := by
  refine ⟨?_, fun e => ⟨C, j, e, h⟩⟩
  rintro ⟨C', j', ⟨e'⟩, h'⟩
  obtain ⟨e, -⟩ := ComparisonSanity.exists_diffeomorph h h'
  exact ⟨e.trans e'⟩

/-- An object whose fibre is `S¹ ⊔ S¹`, however embedded, is not a circle. -/
theorem not_isCircleObject_of_two_circles (p : Surface)
    (j : twoCircles.carrier → TotalInf (1 + 0) 0)
    (h : PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) (underlying p) twoCircles j) :
    ¬ IsCircleObject p := fun hp =>
  have ⟨e⟩ := (isCircleObject_iff_of_isEmbedded p h).1 hp
  FurtherTheory.CircleObject.isEmpty_twoCircles_diffeomorph_circle.false e

/-- The tube over two concentric circles shows that there is such an object: a circle lies in
its fibre, as one component, and yet it is not a circle. -/
theorem exists_twoCircles_not_isCircleObject :
    ∃ (p : Surface) (j : twoCircles.carrier → TotalInf (1 + 0) 0) (i : Circle → TotalInf (1 + 0) 0),
      PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) (underlying p) twoCircles j ∧
        Set.range i ⊆ PBordGamma.total (underlying p) 0 ∩ {y | y.2.1 (Fin.addNat 0 0) =
          PBordGamma.midpoint (underlying p) (Fin.addNat 0 0) 0} ∧
        ¬ IsCircleObject p := by
  obtain ⟨p, j, i, h, rfl⟩ :=
    FurtherTheory.CircleObject.exists_twinObject (IntSimplex.unitFamily 0 0)
  obtain ⟨_, _, -, -, -, -, hr⟩ := id h
  exact ⟨p, j, j ∘ Sum.inl, h, (Set.range_comp_subset_range _ _).trans hr.subset,
    not_isCircleObject_of_two_circles p j h⟩

/-- The fibre of a circle over the midpoint of its interval is homeomorphic to the circle, so it
has points and a single component. -/
theorem nonempty_fibre_homeomorph_circle (p : Surface) (hp : IsCircleObject p) :
    Nonempty ((PBordGamma.total (underlying p) 0 ∩ {y | y.2.1 (Fin.addNat 0 0) =
        PBordGamma.midpoint (underlying p) (Fin.addNat 0 0) 0} :
          Set (TotalInf (1 + 0) 0)) ≃ₜ Circle) := by
  obtain ⟨C, j, ⟨e⟩, h⟩ := hp
  obtain ⟨_, _, -, -, -, -, hr⟩ := id h
  have hj := ((ComparisonSanity.continuous h).isClosedEmbedding
    (ComparisonSanity.injective h)).isEmbedding.toHomeomorph
  exact ⟨(hj.trans (Homeomorph.setCongr hr)).symm.trans e.toHomeomorph⟩

/-- Only the embedded surface counts: two objects with the same underlying embedded surface,
whatever their structures, are both circles or neither. -/
theorem isCircleObject_congr {p q : Surface} (h : underlying p = underlying q) :
    IsCircleObject p ↔ IsCircleObject q := by
  constructor <;> rintro ⟨C, j, e, he⟩
  · refine ⟨C, j, e, ?_⟩
    change PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) (underlying q) C j
    rw [← h]
    exact he
  · refine ⟨C, j, e, ?_⟩
    change PBordGamma.IsEmbeddedClosedManifold (k := 1) (l := 0) (underlying p) C j
    rw [h]
    exact he

/-! ### The fibre may be taken over any height of the interval -/

/-- The curve `C` is smoothly embedded as the part at the height `t` of the surface of `q`. -/
def IsFibreAt (q : (((PBordGamma (1 + 1) (1 + 0)).obj (1 : ℕ)).obj (op fun _ => ⦋0⦌)) _⦋0⦌) (t : ℝ)
    (C : Type) [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] : Prop :=
  ∃ (r : ℕ) (j : C → (Fin r → ℝ) × (Fin (1 + 0) → ℝ)),
    ContMDiff (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + 0) → ℝ)) ∞ j ∧ Function.Injective j ∧
    (∀ x, Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin (1 + 0) → ℝ)) j x)) ∧
    Set.range (fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0)) =
      PBordGamma.total q 0 ∩ {y | y.2.1 (Fin.addNat 0 0) = t}

/-- **The fibres over the interval are diffeomorphic** (Ehresmann's theorem, as the height is a
proper submersion over the interval): the closed curve that is the fibre over one height `s` of the
interval is the fibre over every other height `t`. -/
theorem isFibreAt_iff (q : (((PBordGamma (1 + 1) (1 + 0)).obj (1 : ℕ)).obj (op fun _ => ⦋0⦌)) _⦋0⦌)
    (C : Unoriented.BordismB.ClosedManifold 1) {s t : ℝ}
    (hs : s ∈ Set.Ioo ((PBordGamma.intervals q (Fin.addNat 0 0)).a 0 (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q (Fin.addNat 0 0)).b 0 (ExtSimplex.vertex 0)))
    (ht : t ∈ Set.Ioo ((PBordGamma.intervals q (Fin.addNat 0 0)).a 0 (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q (Fin.addNat 0 0)).b 0 (ExtSimplex.vertex 0))) :
    IsFibreAt q s C.carrier ↔ IsFibreAt q t C.carrier :=
  ⟨fun ⟨_, _, h, hi, hd, hr⟩ =>
      FurtherTheory.CircleObject.exists_embedding_fibre (k := 1) q hs ht h hi hd hr,
    fun ⟨_, _, h, hi, hd, hr⟩ =>
      FurtherTheory.CircleObject.exists_embedding_fibre (k := 1) q ht hs h hi hd hr⟩

/-- **The choice of the midpoint is harmless.**  An object is a circle exactly when the circle is
the fibre of its surface `q` over `t`, for any one height `t` of its interval. -/
theorem isCircleObject_iff_isFibreAt {T : Type} [TopologicalSpace T] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : T → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (p : NUpleSimplicialSpace.Obj ((PBordStrGamma F E (1 + 1) (0 + 1)).obj (1 : ℕ)))
    {q : (((PBordGamma (1 + 1) (1 + 0)).obj (1 : ℕ)).obj (op fun _ => ⦋0⦌)) _⦋0⦌}
    (hq : (((PBordStrGamma.forget (F := F) (E := E) (1 + 1) (0 + 1)).app (1 : ℕ)).app _).app
      (op ⦋0⦌) p = q) {t : ℝ}
    (ht : t ∈ Set.Ioo ((PBordGamma.intervals q (Fin.addNat 0 0)).a 0 (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q (Fin.addNat 0 0)).b 0 (ExtSimplex.vertex 0))) :
    IsCircleObject p ↔ IsFibreAt q t Circle := by
  have hm : PBordGamma.midpoint q (Fin.addNat 0 0) 0 ∈
      Set.Ioo ((PBordGamma.intervals q (Fin.addNat 0 0)).a 0 (ExtSimplex.vertex 0))
        ((PBordGamma.intervals q (Fin.addNat 0 0)).b 0 (ExtSimplex.vertex 0)) := by
    have := ht.1.trans ht.2
    unfold PBordGamma.midpoint
    constructor <;> linarith
  refine Iff.trans (b := IsFibreAt q _ Circle) ?_ (isFibreAt_iff q BordismB.circle.forget hm ht)
  subst hq
  constructor
  · rintro ⟨C, j, ⟨e⟩, r, J, hs, hi, hd, hj, hr⟩
    refine ⟨r, J ∘ e.symm, hs.comp e.symm.contMDiff, hi.comp e.symm.injective, fun x => ?_, ?_⟩
    · rw [mfderiv_comp x (hs.mdifferentiableAt (by simp))
        (e.symm.contMDiff.mdifferentiableAt (by simp))]
      exact (hd _).comp (e.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
    · rw [← hr, show j = _ from funext hj]
      exact e.symm.surjective.range_comp
        (fun x => Total.toInf ((J x).1, (J x).2, ExtSimplex.vertex 0))
  · rintro ⟨r, J, hs, hi, hd, hr⟩
    exact ⟨BordismB.circle.forget, _, ⟨Diffeomorph.refl _ _ _⟩, r, J, hs, hi, hd, fun _ => rfl, hr⟩

end HigherBord.CircleObjectSanity

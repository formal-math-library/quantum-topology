import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.DGExamples.EvenClosedGenerator
import Canon.Lemmas.DerivedGeometry.DGExamples.OddUnit
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.AffineScheme

/-!
# Coconnective derived schemes

An animated algebra is `d`-truncated if its homotopy groups vanish above degree `d`.  Over the
rationals the algebras of affine opens that cover a derived scheme decide whether those of all its
affine opens are `d`-truncated: near each prime an affine open agrees with one of the given ones up
to localisations, these are flat, and a module vanishes if it does so locally.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, chapter 2, 3.3.8.

## Main results

* `ComplementaryLemmas.DerivedScheme.isTruncated_of_cover`: all affine opens, from those of a cover;
* `ComplementaryLemmas.DerivedScheme.isTruncated_spec_iff`: the affine opens of an affine;
* `ComplementaryLemmas.DerivedScheme.isTruncated_one_closedOddVertex`,
  `ComplementaryLemmas.DerivedScheme.not_isTruncated_zero_closedOddVertex`: one homotopy group;
* `ComplementaryLemmas.DerivedScheme.exists_forall_not_isTruncated`: homotopy in all even degrees.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry CommDGAlgCat

noncomputable section

namespace ComplementaryLemmas.DerivedScheme

variable {k : Type u} [CommRing k]

/-- The homology of an algebra vanishes in a degree when its homology module does. -/
theorem homologyVanishes_self_iff (A : CommDGAlgCat.{u} k) (n : ℤ) :
    (DGModule.self A.obj).HomologyVanishes n ↔ Subsingleton (A.homologyModule n) := by
  refine ⟨fun h => subsingleton_of_forall_eq 0 fun c => ?_, fun _ x hx =>
    (toHomologyModule_eq_zero_iff (⟨x, hx⟩ : homogeneousCycles A n)).1 (Subsingleton.elim _ _)⟩
  obtain ⟨c, rfl⟩ := toHomologyModule_surjective _ c
  exact (toHomologyModule_eq_zero_iff c).2 (h c.2)

variable [Algebra ℚ k]

/-- An animated algebra is truncated exactly when the homology of a semifree model vanishes above
the degree. -/
theorem isTruncated_toAnimated_iff (σ : (DGAlgebra k) _⦋0⦌) {d : ℕ} :
    animatedAlgebras.IsTruncated d ((toAnimated k).app _ σ) ↔
      ∀ n : ℕ, d < n → (DGModule.self (simplexAlgebra σ (0 : Fin 1)).1.obj).HomologyVanishes n :=
  forall₂_congr fun n _ => (homotopyGroupEquiv σ (0 : Fin 1) n).symm.subsingleton_congr.trans
    (homologyVanishes_self_iff _ _).symm

/-- The same for the algebra of a chart. -/
theorem isTruncated_chart_iff {Z : Prestack k} (y : Prestack.AffineChart Z) {d : ℕ} :
    animatedAlgebras.IsTruncated d (Z.proj.app _ y.1.1.1) ↔
      ∀ n : ℕ, d < n → (DGModule.self y.algebra.1.obj).HomologyVanishes n := by
  rw [y.proj_eq]
  exact isTruncated_toAnimated_iff _

/-- Localising an algebra at a cycle of degree zero keeps its homology zero. -/
theorem homologyVanishes_localisation {R : CommDGAlgCat.{u} k} (a : R.zeroCycles) {n : ℤ}
    (h : (DGModule.self R.obj).HomologyVanishes n) :
    (DGModule.self (Localisation.algebra a).obj).HomologyVanishes n :=
  have := (homologyVanishes_self_iff _ _).1 h
  (homologyVanishes_self_iff _ _).2
    (DGExamples.subsingleton_of_isSemilinearBaseChange ((Localisation.isFlatMap_incl a).2 n))

/-- The homology of an algebra vanishes in a degree if that of its localisations at cycles whose
classes generate the unit ideal does. -/
theorem homologyVanishes_of_localisations {R : CommDGAlgCat.{u} k}
    (s : Set R.zeroCycles) (hs : Ideal.span (R.toZeroHomology '' s) = ⊤) (n : ℤ)
    (h : ∀ a ∈ s, (DGModule.self (Localisation.algebra a).obj).HomologyVanishes n) :
    (DGModule.self R.obj).HomologyVanishes n := by
  obtain ⟨e, he⟩ := exists_zeroHomologyEquiv R
  refine (homologyVanishes_self_iff _ _).2
    (LinearMap.IsSemilinearBaseChange.subsingleton_of_localisation
      (fun x : s => zeroCycleClass R x.1) ?_ (fun x => (Localisation.isFlatMap_incl x.1).2 n)
      (fun x => Localisation.isLocalization_homologyZeroMap x.1)
      fun x => (homologyVanishes_self_iff _ _).1 (h x.1 x.2))
  have := congrArg (Ideal.map e.toRingHom) hs
  rw [Ideal.map_span, Ideal.map_top] at this
  rw [← this]
  congr 1
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x.1, x.2, rfl⟩, he _⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨⟨a, ha⟩, (he _).symm⟩

/-- **Coconnectivity is local.**  If the algebras of affine opens that cover a prestack are
`d`-truncated, then so are those of all its affine opens. -/
theorem isTruncated_of_cover {Z : Prestack k} {ι : Type*} {y : ι → Z.points _⦋0⦌} {d : ℕ}
    (hy : ∀ i, Prestack.IsAffineOpenPoint Z (y i))
    (hc : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (y i) x))
    (ht : ∀ i, animatedAlgebras.IsTruncated d (Z.proj.app _ (y i))) {z : Z.points _⦋0⦌}
    (hz : Prestack.IsAffineOpenPoint Z z) : animatedAlgebras.IsTruncated d (Z.proj.app _ z) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  choose c e he using fun i => Prestack.exists_chart_of_isAffineOpenPoint hT (hy i)
  obtain ⟨w, g, hg⟩ := Prestack.exists_chart_of_isAffineOpenPoint hT hz
  refine (animatedAlgebras.isTruncated_iff_of_isInvertibleEdge (g.map Z.proj) (hg.map _)).2
    ((isTruncated_chart_iff w).2 fun n hn => ?_)
  refine homologyVanishes_of_localisations
    {a | (DGModule.self (Localisation.algebra a).obj).HomologyVanishes n} ?_ n fun a ha => ha
  by_contra htop
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ htop
  have := hp.isPrime
  obtain ⟨x, f, hx, hunit⟩ := w.exists_field_point p
  obtain ⟨i, ⟨f'⟩⟩ := hc x hx
  obtain ⟨I⟩ := (he i).nonempty_invStruct
  obtain ⟨f'', -⟩ := InfinityCat.exists_compStruct I.inv f'
  obtain ⟨b, a, u, v, hu, hv, φ, -, ha, -, -, -, hφ, -⟩ :=
    Prestack.exists_common_basicOpen hT (Prestack.exists_basicOpen hT) (c i) w hx f'' f
  refine (hunit _).1 ha (hle (Ideal.subset_span ⟨a, ?_, rfl⟩))
  have hb := homologyVanishes_localisation b ((isTruncated_chart_iff (c i)).1
    ((animatedAlgebras.isTruncated_iff_of_isInvertibleEdge ((e i).map Z.proj)
      ((he i).map _)).1 (ht i)) n hn)
  rw [← hu, homologyVanishes_self_iff] at hb
  have hv' := (homologyVanishes_self_iff _ _).2
    ((Equiv.ofBijective _ (hφ.bijective_homologyModuleMap (n : ℤ))).subsingleton_congr.1 hb)
  rwa [hv] at hv'

/-- **The affine opens of an affine** are all `d`-truncated exactly when its algebra is. -/
theorem isTruncated_spec_iff (A : (animatedAlgebras k) _⦋0⦌) {d : ℕ} :
    (∀ y, (Prestack.Spec A).IsAffineOpenPoint y →
      animatedAlgebras.IsTruncated d ((Prestack.Spec A).proj.app _ y)) ↔
        animatedAlgebras.IsTruncated d A := by
  have hv := AffineOpenPoints.isAffineOpenPoint_identityPoint A
  refine ⟨fun h => Prestack.Spec.proj_identityPoint A ▸ h _ hv, fun h y hy => ?_⟩
  refine isTruncated_of_cover (y := fun _ : Unit => Prestack.Spec.identityPoint A) (fun _ => hv)
    (fun x _ => ⟨(), (AffineOpenPoints.isStronglyInitial_identityPoint A).nonempty_edge x⟩)
    (fun _ => ?_) hy
  rwa [Prestack.Spec.proj_identityPoint]

/-- The algebra of one closed generator of degree one has no homotopy above degree one. -/
theorem isTruncated_one_closedOddVertex :
    animatedAlgebras.IsTruncated 1 DGExamples.closedOddVertex :=
  fun _ hn => DGExamples.subsingleton_homotopyGroup_closedOdd hn

/-- But it has homotopy in degree one. -/
theorem not_isTruncated_zero_closedOddVertex :
    ¬animatedAlgebras.IsTruncated 0 DGExamples.closedOddVertex := fun h =>
  not_subsingleton_iff_nontrivial.2 DGExamples.nontrivial_homotopyGroup_one (h 1 one_pos)

/-- The algebra of one closed generator of degree two has homotopy in every even degree, so it is
truncated in no degree. -/
theorem exists_forall_not_isTruncated :
    ∃ A : (animatedAlgebras ℚ) _⦋0⦌, ∀ d, ¬animatedAlgebras.IsTruncated d A := by
  refine ⟨(toAnimated ℚ).app _ (algebraVertex DGExamples.evenAlgebra), fun d h => ?_⟩
  obtain ⟨a, ha, hda, hb⟩ := DGExamples.exists_cycle_evenAlgebra (d + 1)
  obtain ⟨b, -, h⟩ := (isTruncated_toAnimated_iff _).1 h (2 * (d + 1)) (by omega)
    (x := a) ⟨by exact_mod_cast ha, hda⟩
  exact hb b h

end ComplementaryLemmas.DerivedScheme

end

/-
The vertices of the curve complex as homotopy classes.
-/
import Canon.Lemmas.Checks.Surface.Proofs.TrivialLoop
import Canon.Surface.CurveGraph
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.Isotopy

/-!
# The vertices of the curve complex

For Masur and Minsky (p. 6) a vertex of the curve complex of a closed surface with punctures is a
non-trivial homotopy class of simple closed curves that are not peripheral.
`Surface.EssentialCurveClass` consists of isotopy classes of curves that bound no disc.  The two
descriptions agree: a curve bounds a disc exactly when it is null-homotopic, and homotopic curves
are isotopic.

## Main result

* `Checks.CurveComplex.exists_equiv_homotopyClass`
-/

open Set Topology
open scoped Manifold ContDiff unitInterval

universe u

namespace Checks.CurveComplex

open Surface

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] {Q : Set M}

/-- Homotopic curves of which one is not contractible are isotopic. -/
theorem isotopicB_of_curveHomotopic (o : Manifold.Orientation (𝓡 2) M) (hQ : Q.Finite)
    {C D : Set ↥Qᶜ} (hC : ¬ IsContractibleCurve C) (h : CurveHomotopic C D) : IsotopicB C D := by
  have hpre (A : Set ↥Qᶜ) : ((↑) ⁻¹' ((↑) '' A : Set M) : Set ↥Qᶜ) = A :=
    preimage_image_eq A Subtype.val_injective
  have hsub (A : Set ↥Qᶜ) : ((↑) '' A : Set M) ⊆ Qᶜ := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  obtain ⟨G, hG, g0, gQ, g1⟩ := exists_isotopy_image_iUnion_of_curveHomotopic o hQ (n := 1)
    (C := fun _ => (↑) '' C) (D := fun _ => (↑) '' D)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => hsub C) (fun _ => hsub D)
    (fun _ => by rwa [hpre]) fun _ => by rwa [hpre, hpre]
  obtain ⟨R, hR, r0, hRC⟩ := exists_restrict_isotopy hG g0 gQ
  rw [iUnion_const, iUnion_const] at g1
  refine ⟨fun p => R p.1 p.2, hR.comp (continuous_fst.prodMk (continuous_subtype_val.comp
    continuous_snd)), fun t => (R t).isEmbedding.comp .subtypeVal, fun x => by simp [r0], ?_⟩
  have := (hRC _ (hsub C)).2
  rw [g1, hpre, hpre] at this
  rw [← this, range_comp' (R 1), Subtype.range_coe]

omit [CompactSpace M] [IsManifold (𝓡 2) ∞ M] in
/-- A curve is essential when it is a simple closed curve that is neither null-homotopic nor
peripheral. -/
theorem isEssentialCurve_iff (hQ : Q.Finite) {C : Set ↥Qᶜ} : IsEssentialCurve C ↔
    IsSimpleClosedCurve C ∧ ¬ IsContractibleCurve C ∧ ¬ IsPeripheralLoop C := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ↥Qᶜ :=
    inferInstanceAs (ChartedSpace _ (⟨Qᶜ, hQ.isClosed.isOpen_compl⟩ : TopologicalSpace.Opens M))
  rw [TrivialLoop.isContractibleCurve_iff]
  rfl

/-- **The vertices of the curve complex are homotopy classes.**  On a closed oriented surface less a
finite set of punctures the classes of essential curves are the free homotopy classes of simple
closed curves that are neither null-homotopic nor peripheral. -/
theorem exists_equiv_homotopyClass (o : Manifold.Orientation (𝓡 2) M) (hQ : Q.Finite) :
    ∃ e : EssentialCurveClass ↥Qᶜ ≃ Quot fun C D : {C : Set ↥Qᶜ // IsSimpleClosedCurve C ∧
        ¬ IsContractibleCurve C ∧ ¬ IsPeripheralLoop C} => CurveHomotopic (C : Set ↥Qᶜ) D,
      ∀ C (hC : IsEssentialCurve C),
        e (EssentialCurveClass.mk C hC) = Quot.mk _ ⟨C, (isEssentialCurve_iff hQ).1 hC⟩ := by
  have hH : Equivalence fun C D : {C : Set ↥Qᶜ // IsSimpleClosedCurve C ∧
      ¬ IsContractibleCurve C ∧ ¬ IsPeripheralLoop C} => CurveHomotopic (C : Set ↥Qᶜ) D :=
    ⟨fun C => .refl C.2.1, .symm, .trans⟩
  have hI : Equivalence fun A B : {C : Set ↥Qᶜ // IsMulticurve C} => IsotopicB (A : Set ↥Qᶜ) B :=
    ⟨fun A => .refl A.1, .symm, .trans⟩
  choose C hC hCa using fun a : EssentialCurveClass ↥Qᶜ => a.exists_mk
  let f : EssentialCurveClass ↥Qᶜ → Quot fun C D : {C : Set ↥Qᶜ // IsSimpleClosedCurve C ∧
      ¬ IsContractibleCurve C ∧ ¬ IsPeripheralLoop C} => CurveHomotopic (C : Set ↥Qᶜ) D :=
    fun a => Quot.mk _ ⟨C a, (isEssentialCurve_iff hQ).1 (hC a)⟩
  have hf : ∀ D (hD : IsEssentialCurve D),
      f (EssentialCurveClass.mk D hD) = Quot.mk _ ⟨D, (isEssentialCurve_iff hQ).1 hD⟩ := by
    intro D hD
    refine Quot.sound (.of_isotopicB (hC _).1 ?_)
    exact hI.eqvGen_iff.1 (Quot.eqvGen_exact (congrArg Subtype.val (hCa (.mk D hD))))
  refine ⟨.ofBijective f ⟨fun a b h => ?_, fun q => ?_⟩, hf⟩
  · rw [← hCa a, ← hCa b]
    exact Subtype.ext (Quot.sound (isotopicB_of_curveHomotopic o hQ
      ((isEssentialCurve_iff hQ).1 (hC a)).2.1 (hH.eqvGen_iff.1 (Quot.eqvGen_exact h))))
  · obtain ⟨⟨D, hD⟩, rfl⟩ := Quot.exists_rep q
    exact ⟨_, hf D ((isEssentialCurve_iff hQ).2 hD)⟩

end Checks.CurveComplex

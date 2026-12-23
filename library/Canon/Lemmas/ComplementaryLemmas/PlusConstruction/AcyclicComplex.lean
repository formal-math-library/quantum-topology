/-
An acyclic complex with perfect, nontrivial fundamental group.
-/
import Canon.Lemmas.ComplementaryLemmas.PlusConstruction.DoubleCone
import Canon.Lemmas.ComplementaryLemmas.PlusConstruction.PathTranslation
import Canon.Lemmas.Manifold3.PoincareSphere
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.GroupTheory.IsPerfect

/-!
# An acyclic complex with perfect fundamental group

Complexes of commutators have the homology of a point, and their fundamental groups are perfect.
Five elements of the binary icosahedral group are commutators of one another, so the complex with
the corresponding five loops and five squares maps to the Poincaré sphere in such a way that its
loops stay nontrivial.

## Main results

* `ComplementaryLemmas.CommutatorComplex.isZero_singularHomologyFunctor`: no homology in positive degrees.
* `ComplementaryLemmas.CommutatorComplex.isPerfect_fundamentalGroup`: the fundamental group is perfect.
* `ComplementaryLemmas.exists_acyclic_isPerfect`: a space with the homology of a point and perfect,
  nontrivial fundamental group, such that every map which is trivial on the fundamental group is
  null-homotopic.  So the map to a point is Quillen's plus construction at the whole group.
-/

open CategoryTheory Limits AlgebraicTopology Set
open scoped commutatorElement Quaternion unitInterval

universe u v w

namespace ComplementaryLemmas

namespace CommutatorComplex

variable {ι : Type w} {a b : ι → ι}

/-- The complex is path connected. -/
theorem pathConnectedSpace [Nonempty ι] : PathConnectedSpace (CommutatorComplex a b) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h : ∀ p : CommutatorComplex a b, Joined (mk a b i₀ 0 0) p := by
    intro p
    obtain ⟨⟨i, s, t⟩, rfl⟩ := Quot.exists_rep p
    exact ⟨{
      toFun := fun r => mk a b i (min r s) t
      continuous_toFun := (continuous_mk a b i).comp
        ((continuous_id.min continuous_const).prodMk continuous_const)
      source' := by
        rw [min_eq_left unitInterval.nonneg']
        exact mk_side a b i i₀ t 0 (.inl rfl) (.inl rfl)
      target' := by
        rw [min_eq_right unitInterval.le_one']
        rfl }⟩
  exact ⟨⟨mk a b i₀ 0 0⟩, fun p q => (h p).symm.trans (h q)⟩

/-- **The complex is acyclic.** -/
theorem isZero_singularHomologyFunctor [Nonempty ι] {R : Type v} [Ring R]
    (G : ModuleCat.{max w v} R) {n : ℕ} (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor (ModuleCat.{max w v} R) n).obj G).obj
      (TopCat.of (CommutatorComplex a b))) :=
  DoubleCone.isZero_singularHomologyFunctor G (x₀ := mk a b (Classical.arbitrary ι) 0 0)
    (nullhomotopic_path _) hn

/-- **The fundamental group of the complex is perfect.** -/
theorem isPerfect_fundamentalGroup [Nonempty ι] (x : CommutatorComplex a b) :
    Group.IsPerfect (FundamentalGroup (CommutatorComplex a b) x) := by
  have := pathConnectedSpace (a := a) (b := b)
  let G : ModuleCat.{w} ℤ := ModuleCat.of ℤ (ULift.{w} ℤ)
  have h := ModuleCat.isZero_iff_subsingleton.1
    (isZero_singularHomologyFunctor (a := a) (b := b) (R := ℤ) G one_ne_zero)
  have h' : Subsingleton (Abelianization (FundamentalGroup (CommutatorComplex a b) x)) :=
    (Hurewicz.hurewiczAddEquiv (B₀ := G) ULift.moduleEquiv x).toEquiv.subsingleton
  refine ⟨(Subgroup.eq_top_iff' _).2 fun g => ?_⟩
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  exact Subsingleton.elim _ _

/-- Homotopies of loops to commutators of one another give a map of the complex. -/
theorem exists_map_loop {Y : Type*} [TopologicalSpace Y] {y : Y} (γ : ι → Path y y)
    (h : ∀ i, (γ i).Homotopic (commutatorLoop (γ (a i)) (γ (b i)))) :
    ∃ f : C(CommutatorComplex a b, Y), ∀ i s, f (mk a b i s 0) = γ i s := by
  let F := fun i => (h i).some
  have hend : ∀ i (s t : I), (s = 0 ∨ s = 1) → F i (t, s) = y := by
    rintro i s t (rfl | rfl)
    · exact (F i).source t
    · exact (F i).target t
  obtain ⟨f, hf⟩ := exists_continuousMap a b (fun i => (F i).toContinuousMap.comp .prodSwap)
    (fun i j s s' t t' h h' => (hend i s t h).trans (hend j s' t' h').symm)
    (fun i s h => ((F i).apply_one s).trans
      ((commutatorLoop_eq_fst _ _ h).trans ((F (a i)).apply_zero _).symm))
    (fun i s h => ((F i).apply_one s).trans
      ((commutatorLoop_eq_snd _ _ h).trans ((F (b i)).apply_zero _).symm))
  exact ⟨f, fun i s => (hf i s 0).trans ((F i).apply_zero s)⟩

/-- If elements of a fundamental group are commutators of one another and not all trivial, the
complex of these commutators is not simply connected. -/
theorem nontrivial_fundamentalGroup {Y : Type*} [TopologicalSpace Y] {y : Y}
    (g : ι → FundamentalGroup Y y) (hg : ∀ i, g i = ⁅g (a i), g (b i)⁆) {i₀ : ι} (h : g i₀ ≠ 1) :
    Nontrivial (FundamentalGroup (CommutatorComplex a b) (mk a b i₀ 0 0)) := by
  choose γ hγ using fun i => Path.Homotopic.Quotient.mk_surjective (g i)⁻¹.toPath
  obtain ⟨f, hf⟩ := exists_map_loop (a := a) (b := b) γ fun i => by
    rw [← Path.Homotopic.Quotient.eq, commutatorLoop]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hγ]
    change (g i)⁻¹ = ((g (b i))⁻¹⁻¹ * (g (a i))⁻¹⁻¹) * ((g (b i))⁻¹ * (g (a i))⁻¹)
    rw [hg i, commutatorElement_def]
    group
  rw [← not_subsingleton_iff_nontrivial]
  intro hs
  have h1 : Path.Homotopic.Quotient.mk (loop a b i₀ i₀) = .refl _ :=
    hs.elim (FundamentalGroup.fromPath (.mk (loop a b i₀ i₀))) 1
  have hy : y = f (mk a b i₀ 0 0) := by rw [hf, (γ i₀).source]
  have h2 : γ i₀ = ((loop a b i₀ i₀).map f.continuous).cast hy hy := by
    ext s
    exact (hf i₀ s).symm
  have h3 : Path.Homotopic.Quotient.mk (γ i₀) = .refl y := by
    rw [h2, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map, h1]
    exact Path.Homotopic.Quotient.refl_cast' hy
  exact h (inv_eq_one.1 ((hγ i₀).symm.trans h3))

end CommutatorComplex

open BinaryIcosahedral in
/-- The binary icosahedral group has five nontrivial elements each of which is a commutator of two
of them. -/
theorem exists_commutators_binaryIcosahedral :
    ∃ (a b : Fin 5 → Fin 5) (g : Fin 5 → Quaternion.binaryIcosahedral),
      (∀ i, g i = ⁅g (a i), g (b i)⁆) ∧ ∀ i, g i ≠ 1 := by
  let Z : Fin 5 → Coords := ![sC, tC, c8 2 0 (-2) 0 (-2) 0 (-2) 0, c8 1 1 0 0 1 (-1) 2 0,
    c8 2 0 (-2) 0 2 0 (-2) 0]
  let a : Fin 5 → Fin 5 := ![1, 4, 4, 0, 2]
  let b : Fin 5 → Fin 5 := ![4, 3, 1, 1, 3]
  -- the products of the two elements, in both orders
  let P : Fin 5 → Coords := ![c8 (-1) 1 (-2) 0 1 1 0 0, c8 1 1 1 (-1) 2 0 0 0,
    c8 (-1) 1 0 0 2 0 (-1) (-1), c8 0 0 (-1) 1 1 1 2 0, c8 2 0 (-1) (-1) 1 (-1) 0 0]
  let Q : Fin 5 → Coords := ![c8 (-1) 1 0 0 2 0 (-1) (-1), c8 1 1 (-2) 0 0 0 1 (-1),
    c8 (-1) 1 (-2) 0 1 1 0 0, c8 0 0 1 1 2 0 (-1) 1, c8 2 0 0 0 (-1) (-1) 1 (-1)]
  have hP : ∀ i, qmul (Z (a i)) (Z (b i)) = scale4 (P i) := by decide +kernel
  have hQ : ∀ i, qmul (Z (b i)) (Z (a i)) = scale4 (Q i) := by decide +kernel
  have hZ : ∀ i, qmul (Z i) (Q i) = scale4 (P i) := by decide +kernel
  have hmem : ∀ i, Z i ∈ elems := by decide +kernel
  have hne : ∀ i, Z i ≠ oneC := by decide +kernel
  choose g hg hgZ using fun i => Quaternion.exists_mem_binaryIcosahedral_of_mem_elems (hmem i)
  refine ⟨a, b, fun i => ⟨g i, hg i⟩, fun i => ?_, fun i h => ?_⟩
  · rw [commutatorElement_def, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    refine Subtype.ext (Subtype.ext ?_)
    change (g i : ℍ[ℝ]) * g (b i) * g (a i) = g (a i) * g (b i)
    rw [hgZ, hgZ, hgZ, mul_assoc, toQuat_mul (hQ i), toQuat_mul (hZ i), toQuat_mul (hP i)]
  · have h1 : g i = 1 := congrArg Subtype.val h
    refine hne i (toQuat_injective ?_)
    rw [toQuat_oneC, ← hgZ, h1, Metric.unitSphere.coe_one]

/-- **An acyclic space with perfect, nontrivial fundamental group.**  The space has the homology of
a point, its fundamental group is perfect and not trivial, and every map that is trivial on the
fundamental group factors up to homotopy through the map to a point, in one way up to homotopy. -/
theorem exists_acyclic_isPerfect (A : ModuleCat.{u} ℤ) :
    ∃ (B : Type u) (_ : TopologicalSpace B) (b₀ : B),
      Nontrivial (FundamentalGroup B b₀) ∧ Group.IsPerfect (FundamentalGroup B b₀) ∧
      (∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj A).map
        (TopCat.ofHom (ContinuousMap.const B PUnit.unit.{u + 1})))) ∧
      ∀ (Z : Type v) [TopologicalSpace Z] (f : C(B, Z)),
        (∀ γ, FundamentalGroup.map f b₀ γ = 1) →
          ∃ g : C(PUnit.{u + 1}, Z), (g.comp (ContinuousMap.const B PUnit.unit)).Homotopic f ∧
            ∀ g' : C(PUnit.{u + 1}, Z),
              (g'.comp (ContinuousMap.const B PUnit.unit)).Homotopic f → g'.Homotopic g := by
  obtain ⟨a, b, g, hg, hg1⟩ := exists_commutators_binaryIcosahedral
  obtain ⟨P⟩ : Nonempty Manifold3.PoincareSphere := inferInstance
  obtain ⟨e⟩ := Manifold3.PoincareSphere.nonempty_fundamentalGroup_mulEquiv P
  let a' : ULift.{u} (Fin 5) → ULift.{u} (Fin 5) := fun i => ⟨a i.down⟩
  let b' : ULift.{u} (Fin 5) → ULift.{u} (Fin 5) := fun i => ⟨b i.down⟩
  have := CommutatorComplex.pathConnectedSpace (a := a') (b := b')
  refine ⟨CommutatorComplex a' b', inferInstance, .mk a' b' ⟨0⟩ 0 0, ?_, ?_, fun n => ?_,
    fun Z _ f hf => ?_⟩
  · refine CommutatorComplex.nontrivial_fundamentalGroup (a := a') (b := b')
      (fun i => e.symm (g i.down)) (fun i => ?_) fun h => hg1 0 ?_
    · rw [hg, map_commutatorElement]
    · exact e.symm.injective (h.trans (map_one _).symm)
  · exact CommutatorComplex.isPerfect_fundamentalGroup _
  · cases n with
    | zero => exact isIso_singularHomologyFunctor_zero_map _ _
    | succ n =>
      have h1 := CommutatorComplex.isZero_singularHomologyFunctor (a := a') (b := b') A
        n.succ_ne_zero
      have h2 := isZero_singularHomologyFunctor_of_contractibleSpace A n.succ_ne_zero
        PUnit.{u + 1}
      exact isIso_of_source_target_iso_zero _ h1.isoZero h2.isoZero
  · obtain ⟨z, hz⟩ := CommutatorComplex.nullhomotopic_of_loop f ⟨0⟩ fun i =>
      Path.Homotopic.Quotient.eq.1 (hf (.fromPath (.mk (CommutatorComplex.loop a' b' ⟨0⟩ i))))
    refine ⟨.const _ z, hz.symm, fun g' hg' => ?_⟩
    obtain ⟨H⟩ := hg'.trans hz
    exact ContinuousMap.homotopic_const_iff.2 ⟨H.evalAt (.mk a' b' ⟨0⟩ 0 0)⟩

end ComplementaryLemmas

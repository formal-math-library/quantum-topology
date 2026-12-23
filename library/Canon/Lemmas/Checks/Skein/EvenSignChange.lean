/-
The even skein algebras of a surface at a parameter and at its negative.
-/
import Canon.Lemmas.Checks.Skein.SystemDiagram
import Canon.Lemmas.Skein.Centre.WildSets
import Canon.Lemmas.Skein.ChebyshevFrobenius.CurveTransparency
import Canon.Lemmas.Skein.ChebyshevFrobenius.EvenCrossings
import Canon.Lemmas.Skein.ChebyshevFrobenius.LevelTransverseFinite
import Canon.Lemmas.Skein.SurfaceFraming
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.NormalCurve.Loop
import Canon.Skein.Even

/-!
# The even skein algebras at `A` and `-A`

The skein algebras of a surface at the parameters `A` and `-A` are not canonically isomorphic, but
the subalgebras of the even skeins are: part (b) of Proposition 3.3 on page 13 of Frohman,
Kania-Bartoszynska and Lê (Unicity for representations) says that there is an isomorphism between
them which sends every even diagram to itself.  This file proves it for every oriented surface
without boundary, over every commutative ring.  That the even skeins form a subalgebra is part (a),
`Checks.exists_subalgebra_toSubmodule_eq_evenSubmodule`.

Multiplying every link diagram of the surface by the parity of its number of crossings turns the
skein relations at `A` into those at `-A`.  This gives a linear isomorphism of the skein algebras
which fixes the multicurves and which multiplies the product of two systems of curves, transverse to
each other, by the parity of the number of their common points.  That number is even if one of the
systems is an even diagram.

## Main definitions

* `Checks.IsSignChange`: the linear maps from the skein algebra at `A` to the one at `-A` which
  multiply links by the parity of the number of their crossings.

## Main statements

* `Checks.exists_isSignChange`: a sign change exists and is an isomorphism.
* `Checks.IsSignChange.map_mul`: it respects the product of an even skein with any skein.
* `Checks.existsUnique_algEquiv_even`: the isomorphism of the even skein algebras.
-/

open Set Function Surface Skein Skein.SurfaceDiagram Skein.Fibred
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Multiplying the class of every diagram by the parity of its number of crossings changes the
sign of the parameter. -/
theorem exists_linearMap_sign (T : Set F → Prop) (R : Type*) [CommRing R] (A : Rˣ) (B : Set F) :
    ∃ σ : LoopSkein T R A B →ₗ[R] LoopSkein T R (-A) B, ∀ D : SurfaceDiagram B,
      σ (LoopSkein.mk T R A D) = (-1 : R) ^ D.crossings.ncard • LoopSkein.mk T R (-A) D := by
  let f : DiagramClass B → LoopSkein T R (-A) B :=
    Quot.lift (fun D => (-1 : R) ^ D.crossings.ncard • LoopSkein.mk T R (-A) D) fun D D' h => by
      simp only [IsotopicB.ncard_crossings h, LoopSkein.mk_eq_of_isotopic T R (-A) h]
  let g : (DiagramClass B →₀ R) →ₗ[R] LoopSkein T R (-A) B := Finsupp.linearCombination R f
  have hg : ∀ D : SurfaceDiagram B, g (D.single R) =
      (-1 : R) ^ D.crossings.ncard • LoopSkein.mk T R (-A) D := fun D => by
    change Finsupp.linearCombination R f (Finsupp.single (DiagramClass.mk D) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have hker : Submodule.span R (loopRelators T R A B) ≤ LinearMap.ker g := by
    rw [Submodule.span_le]
    rintro x (⟨D, DA, DB, h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · change g (D.single R - (A : R) • DA.single R - ((A⁻¹ : Rˣ) : R) • DB.single R) = 0
      rw [map_sub, map_sub, map_smul, map_smul, hg, hg, hg,
        LoopSkein.mk_eq_of_isKauffmanTriple T R (-A) h, ← h.ncard_crossings.1,
        show DB.crossings.ncard = DA.crossings.ncard by
          have := h.ncard_crossings
          omega, pow_succ, inv_neg, Units.val_neg, Units.val_neg]
      module
    · change g (D.single R + ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        D'.single R) = 0
      rw [map_add, map_smul, hg, hg, LoopSkein.mk_eq_of_isLoopRemovalOf T R (-A) h,
        h.crossings_eq, inv_neg, Units.val_neg, Units.val_neg]
      module
  exact ⟨Submodule.liftQ _ g hker, fun D => (Submodule.liftQ_apply _ _ _).trans (hg D)⟩
variable [T2Space F]

/-- A linear map from the skein algebra of the surface at `A` to the skein algebra at `-A` is a
**sign change** if it multiplies the class of the vertical bands over every stacked system of simple
closed curves by the parity of the number of its crossings. -/
def IsSignChange {o : Manifold.Orientation (𝓡∂ 2) F} {R : Type*} [CommRing R] {A : Rˣ}
    (J : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R (-A)) : Prop :=
  ∀ (n : ℕ) (c : Fin n → ℝ → F) (m r : Fin n → ℝ), IsStackedSystem c m r →
    ∀ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = ⋃ i, range (c i) ×ˢ Icc (m i - r i) (m i + r i) →
      J (SkeinModule.mk (thickenedOrientation o) R A L) =
        (-1 : R) ^ {y | ∃ i j, i ≠ j ∧ y ∈ range (c i) ∩ range (c j)}.ncard •
          SkeinModule.mk (thickenedOrientation o) R (-A) L

/-- **Changing the sign of the parameter.**  There is a linear isomorphism from the skein algebra of
an oriented surface at `A` to the skein algebra at `-A` which is a sign change. -/
theorem exists_isSignChange (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ J : SkeinAlgebra o R A ≃ₗ[R] SkeinAlgebra o R (-A), IsSignChange J.toLinearMap := by
  have hp : IsSmoothlyFibred (thickenedOrientation o) (Prod.fst : F × ℝ → F) :=
    isSmoothlyFibred_of_isSectioned (isFibred_fst (by simp) o) isSectioned_fst
  have hT : ∀ C : Set F, Surface.BoundsSmoothDisk C → IsTrivialLoop C := fun C hC => Or.inl hC
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  obtain ⟨b', hb'⟩ := exists_basis_curveClass_smoothMulticurveClass o R (-A)
  obtain ⟨b₀, hb₀⟩ := exists_basis_loopSkein_smoothMulticurveClass (F := F) R (-A)
  obtain ⟨Φ, hΦ, -⟩ := exists_linearMap_shadow hp R A hT
  obtain ⟨Φ', hΦ', -⟩ := exists_linearMap_shadow hp R (-A) hT
  obtain ⟨σ, hσ⟩ := exists_linearMap_sign IsTrivialLoop R A (∅ : Set F)
  -- the diagram without crossings on a multicurve of each class
  have key : ∀ a : SmoothMulticurveClass F, ∃ D : SurfaceDiagram (∅ : Set F), D.crossings = ∅ ∧
      Φ (b a) = LoopSkein.mk IsTrivialLoop R A D ∧
      Φ' (b' a) = LoopSkein.mk IsTrivialLoop R (-A) D ∧
      b₀ a = LoopSkein.mk IsTrivialLoop R (-A) D := fun a => by
    obtain ⟨C, hC⟩ := a.exists_mem
    have hCs := SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
    obtain ⟨n, c, hc, rfl⟩ := hCs.exists_isCurveSystem
    have hd : Pairwise (onFun Disjoint fun i => range (c i)) := fun i j hij =>
      Set.disjoint_left.2 (by
        rintro _ ⟨t, rfl⟩ ⟨t', h⟩
        exact hij (hc.eq_imp i j t t' h.symm).1)
    obtain ⟨L, hL⟩ := exists_framedLink_iUnion_range_prod_Icc hc.contMDiff hc.periodic
      hc.mfderiv_ne_zero hc.eq_imp hc.isInteriorPoint (show (-1 : ℝ) < 1 by norm_num)
    obtain ⟨D, hD, hD0, hDv⟩ := exists_diagram o R hT
      (isStackedSystem_of_disjoint hc.isLoop hd (fun _ => 0) (r := fun _ => 1) fun _ => one_pos)
    have hL' : (L : Set (F × ℝ)) = ⋃ i, range (c i) ×ˢ Icc ((0 : ℝ) - 1) (0 + 1) := by
      rw [hL, iUnion_prod_const, zero_sub, zero_add]
    have hD0' : D.crossings = ∅ := by
      rw [hD0]
      refine eq_empty_of_forall_notMem ?_
      rintro y ⟨i, j, hij, hi, hj⟩
      exact Set.disjoint_left.1 (hd hij) hi hj
    refine ⟨D, hD0', ?_, ?_, ?_⟩
    · rw [hb a _ hC, curveClass_eq_mk_of_coe_eq o R A hL]
      exact IsLinkValue.unique hp hT (hΦ L) (hDv A L hL')
    · rw [hb' a _ hC, curveClass_eq_mk_of_coe_eq o R (-A) hL]
      exact IsLinkValue.unique hp hT (hΦ' L) (hDv (-A) L hL')
    · obtain ⟨-, rfl⟩ := hC
      rw [← hb₀ D (hD ▸ hCs) hD0']
      congr 1
      simp only [hD]
  set J : SkeinAlgebra o R A ≃ₗ[R] SkeinAlgebra o R (-A) := b.equiv b' (Equiv.refl _) with hJ
  have hcomp : Φ' ∘ₗ J.toLinearMap = σ ∘ₗ Φ := b.ext fun a => by
    obtain ⟨D, h0, h1, h2, -⟩ := key a
    change Φ' (J (b a)) = σ (Φ (b a))
    rw [hJ, Module.Basis.equiv_apply, Equiv.refl_apply, h1, h2, hσ, h0, ncard_empty, pow_zero,
      one_smul]
  have hinj : Injective Φ' := by
    have h1 : Φ' = (b'.equiv b₀ (Equiv.refl _)).toLinearMap := b'.ext fun a => by
      obtain ⟨D, -, -, h2, h3⟩ := key a
      change Φ' (b' a) = b'.equiv b₀ (Equiv.refl _) (b' a)
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, h2, h3]
    rw [h1]
    exact (b'.equiv b₀ (Equiv.refl _)).injective
  refine ⟨J, fun n c m r h L hL => hinj ?_⟩
  obtain ⟨D, -, hD, hDv⟩ := exists_diagram o R hT h
  rw [map_smul, IsLinkValue.unique hp hT (hΦ' L) (hDv (-A) L hL), ← hD, ← hσ,
    ← IsLinkValue.unique hp hT (hΦ L) (hDv A L hL)]
  exact LinearMap.congr_fun hcomp _

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- Two systems of disjoint curves which are transverse to each other form a stacked system, the
first lying above the second. -/
theorem isStackedSystem_append {k l : ℕ} {a : Fin k → ℝ → F} {b : Fin l → ℝ → F}
    (ha : ∀ i, KCF.IsLoop (𝓡∂ 2) (a i)) (had : Pairwise (onFun Disjoint fun i => range (a i)))
    (hb : ∀ i, KCF.IsLoop (𝓡∂ 2) (b i)) (hbd : Pairwise (onFun Disjoint fun i => range (b i)))
    (htr : ∀ i j t t', a i t = b j t' → KCF.IsTransverseAt (𝓡∂ 2) (a i) (b j) t t') :
    IsStackedSystem (Fin.append a b) (Fin.append (fun _ => 3) fun _ => 0) fun _ => 1 := by
  have hane : ∀ i j, i ≠ j → ∀ t t', a i t ≠ a j t' := fun i j hij t t' h =>
    Set.disjoint_left.1 (had hij) (mem_range_self t) (h ▸ mem_range_self t')
  have hbne : ∀ i j, i ≠ j → ∀ t t', b i t ≠ b j t' := fun i j hij t t' h =>
    Set.disjoint_left.1 (hbd hij) (mem_range_self t) (h ▸ mem_range_self t')
  -- two different curves that meet belong to different systems
  have key : ∀ i j, i ≠ j → ∀ t t', Fin.append a b i t = Fin.append a b j t' →
      (∃ i' j', i = Fin.castAdd l i' ∧ j = Fin.natAdd k j') ∨
        ∃ i' j', i = Fin.natAdd k i' ∧ j = Fin.castAdd l j' := by
    intro i j hij t t' h
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at h
        exact absurd h (hane i j (fun e => hij (e ▸ rfl)) t t')
      | right j => exact Or.inl ⟨i, j, rfl, rfl⟩
    | right i =>
      induction j using Fin.addCases with
      | left j => exact Or.inr ⟨i, j, rfl, rfl⟩
      | right j =>
        simp only [Fin.append_right] at h
        exact absurd h (hbne i j (fun e => hij (e ▸ rfl)) t t')
  refine ⟨fun i => ?_, fun _ => one_pos, fun i j hij ⟨t, t', h⟩ => ?_, fun i j hij t t' h => ?_,
    fun i j k hij hjk hik t t' t'' h h' => ?_⟩
  · induction i using Fin.addCases with
    | left i => exact (Fin.append_left a b i).symm ▸ ha i
    | right i => exact (Fin.append_right a b i).symm ▸ hb i
  · rcases key i j hij t t' h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ <;>
      simp only [Fin.append_left, Fin.append_right] <;> norm_num
  · rcases key i j hij t t' h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ <;>
      simp only [Fin.append_left, Fin.append_right] at h ⊢
    · exact htr i j t t' h
    · exact fun x y e => (htr j i t' t h.symm y x (by rw [add_comm]; exact e)).symm
  · rcases key i j hij t t' h with ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ <;>
      rcases key _ k hjk t' t'' h' with ⟨x, y, hx, rfl⟩ | ⟨x, y, hx, rfl⟩ <;>
        rcases key _ _ hik t t'' (h.trans h') with ⟨u, v, hu, hv⟩ | ⟨u, v, hu, hv⟩ <;>
          simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hx hu hv <;> omega

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
  [TopologicalSpace F] in
/-- The points where two curves of two systems of disjoint curves meet. -/
theorem crossings_append {k l : ℕ} {a : Fin k → ℝ → F} {b : Fin l → ℝ → F}
    (had : Pairwise (onFun Disjoint fun i => range (a i)))
    (hbd : Pairwise (onFun Disjoint fun i => range (b i))) :
    {y | ∃ i j, i ≠ j ∧ y ∈ range (Fin.append a b i) ∩ range (Fin.append a b j)} =
      (⋃ i, range (a i)) ∩ ⋃ j, range (b j) := by
  ext y
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left] at hi
      induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left] at hj
        exact (Set.disjoint_left.1 (had fun e => hij (congrArg _ e)) hi hj).elim
      | right j => exact ⟨⟨i, hi⟩, j, Fin.append_right a b j ▸ hj⟩
    | right i =>
      rw [Fin.append_right] at hi
      induction j using Fin.addCases with
      | left j => exact ⟨⟨j, Fin.append_left a b j ▸ hj⟩, i, hi⟩
      | right j =>
        rw [Fin.append_right] at hj
        exact (Set.disjoint_left.1 (hbd fun e => hij (congrArg _ e)) hi hj).elim
  · rintro ⟨⟨i, hi⟩, j, hj⟩
    refine ⟨Fin.castAdd l i, Fin.natAdd k j, fun e => ?_, ?_, ?_⟩
    · simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at e
      omega
    · rwa [Fin.append_left]
    · rwa [Fin.append_right]

/-- An even diagram has an even number of points in common with every system of disjoint curves
which is transverse to it. -/
theorem even_ncard_inter (o : Manifold.Orientation (𝓡∂ 2) F) {k l : ℕ} {a : Fin k → ℝ → F}
    {b : Fin l → ℝ → F} (ha : ∀ i, KCF.IsLoop (𝓡∂ 2) (a i))
    (had : Pairwise (onFun Disjoint fun i => range (a i)))
    (hae : IsEvenDiagram (⋃ i, range (a i))) (hb : ∀ i, KCF.IsLoop (𝓡∂ 2) (b i))
    (hbd : Pairwise (onFun Disjoint fun i => range (b i)))
    (htr : ∀ i j t t', a i t = b j t' → KCF.IsTransverseAt (𝓡∂ 2) (a i) (b j) t t') :
    Even ((⋃ i, range (a i)) ∩ ⋃ j, range (b j)).ncard := by
  have hfin : ((⋃ i, range (a i)) ∩ ⋃ j, range (b j)).Finite := by
    obtain ⟨D, -, hD, -⟩ := exists_diagram o ℤ (T := Surface.BoundsSmoothDisk) (fun _ h => h)
      (isStackedSystem_append ha had hb hbd htr)
    rw [← crossings_append had hbd, ← hD]
    exact D.finite_crossings
  rw [inter_iUnion, ncard_iUnion_of_finite
    (fun j => hfin.subset (inter_subset_inter_right _ (subset_iUnion _ j)))
    (fun j j' h => (hbd h).mono inter_subset_right inter_subset_right), finsum_eq_sum_of_fintype]
  refine Finset.even_sum _ fun j _ => ?_
  rw [iUnion_inter, ncard_iUnion_of_finite
    (fun i => hfin.subset (inter_subset_inter (subset_iUnion (fun i => range (a i)) i)
      (subset_iUnion (fun j => range (b j)) j)))
    (fun i i' h => (had h).mono inter_subset_left inter_subset_left), finsum_eq_sum_of_fintype]
  exact KCF.even_sum_ncard_inter_of_isEvenDiagram (by simp) o ha had hae (hb j) fun i => htr i j

/-- **Parallel copies in general position.**  A system of disjoint curves has parallel copies, with
the same class in the skein algebra at every parameter, which are transverse to given curves. -/
theorem exists_parallel_copies (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
    {k l : ℕ} {a : Fin k → ℝ → F} (ha : ∀ i, KCF.IsLoop (𝓡∂ 2) (a i)) {c : Fin l → Set F}
    (hc : ∀ i, IsSmoothSimpleClosedCurve (c i)) (hd : Pairwise (onFun Disjoint c)) :
    ∃ b : Fin l → ℝ → F, (∀ i, KCF.IsLoop (𝓡∂ 2) (b i)) ∧
      Pairwise (onFun Disjoint fun i => range (b i)) ∧
      (∀ i j t t', a i t = b j t' → KCF.IsTransverseAt (𝓡∂ 2) (a i) (b j) t t') ∧
      ∀ A : Rˣ, curveClass o R A (⋃ i, c i) = curveClass o R A (⋃ i, range (b i)) := by
  obtain ⟨τ, hτ, hτc⟩ := exists_isBandFamily_range_eq o hc hd
  have hτ1 : ∀ j, IsBandFamily (𝓡∂ 2) fun _ : Fin 1 => τ j := fun j =>
    ⟨fun _ => hτ.1 j, fun _ => hτ.2.1 j, fun _ => hτ.2.2.1 j, fun _ _ s t s' t' ht ht' h =>
      ⟨Subsingleton.elim _ _, (hτ.2.2.2.1 j j s t s' t' ht ht' h).2⟩, fun _ => hτ.2.2.2.2 j⟩
  choose v hv hvt using fun j => KCF.exists_level_forall_isTransverseAt (by simp) (hτ1 j) ha
  refine ⟨fun j s => τ j (s, v j), fun j => KCF.isLoop_level (hτ1 j) (hv j).le,
    fun i j hij => Set.disjoint_left.2 ?_, fun i j t t' h x y e => ?_, fun A => ?_⟩
  · rintro _ ⟨s, rfl⟩ ⟨s', h⟩
    exact hij (hτ.2.2.2.1 i j s _ s' _ (hv i).le (hv j).le h.symm).1
  · exact (hvt j i t' t h.symm y x (by rw [add_comm]; exact e)).symm
  · have h1 := curveClass_iUnion_level o R A hτ (fun _ => 1) (fun i _ => v i)
      (fun i _ => (hv i).le) fun i => injective_of_subsingleton _
    have h2 := curveClass_iUnion_level o R A hτ (fun _ => 1) (fun _ _ => 0)
      (fun _ _ => by simp) fun i => injective_of_subsingleton _
    simp only [iUnion_const] at h1 h2
    rw [h1, ← h2]
    simp only [hτc]

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The vertical bands over a stacked system form a framed link. -/
theorem IsStackedSystem.exists_framedLink [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {n : ℕ}
    {c : Fin n → ℝ → F} {m r : Fin n → ℝ} (h : IsStackedSystem c m r) :
    ∃ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = ⋃ i, range (c i) ×ˢ Icc (m i - r i) (m i + r i) :=
  ⟨⟨_, n, _, isBandFamily_verticalBand_const h.pos (fun i => (h.isLoop i).contMDiff)
    (fun i => (h.isLoop i).periodic) (fun i => (h.isLoop i).mfderiv_ne_zero)
    (fun i => (h.isLoop i).eq_add_int) h.lt_abs_sub fun i => (h.isLoop i).isInteriorPoint, rfl⟩,
    bandSet_verticalBand_const c m h.pos⟩

variable {o : Manifold.Orientation (𝓡∂ 2) F} {R : Type*} [CommRing R] {A : Rˣ}
  {J : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R (-A)}

/-- A sign change fixes the classes of the systems of disjoint curves. -/
theorem IsSignChange.map_curveClass_iUnion (hJ : IsSignChange J) {n : ℕ} {c : Fin n → ℝ → F}
    (hc : ∀ i, KCF.IsLoop (𝓡∂ 2) (c i)) (hd : Pairwise (onFun Disjoint fun i => range (c i))) :
    J (curveClass o R A (⋃ i, range (c i))) = curveClass o R (-A) (⋃ i, range (c i)) := by
  have h := isStackedSystem_of_disjoint hc hd (fun _ => 0) (r := fun _ => 1) fun _ => one_pos
  obtain ⟨L, hL⟩ := h.exists_framedLink
  have hL' : (L : Set (F × ℝ)) = (⋃ i, range (c i)) ×ˢ Icc (-1) 1 := by
    rw [hL, ← iUnion_prod_const, zero_sub, zero_add]
  have h0 : {y | ∃ i j, i ≠ j ∧ y ∈ range (c i) ∩ range (c j)} = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro y ⟨i, j, hij, hi, hj⟩
    exact Set.disjoint_left.1 (hd hij) hi hj
  rw [curveClass_eq_mk_of_coe_eq o R A hL', curveClass_eq_mk_of_coe_eq o R (-A) hL']
  refine (hJ n c _ _ h L hL).trans ?_
  rw [h0, ncard_empty, pow_zero, one_smul]

/-- A sign change respects the product of an even diagram with a system of disjoint curves which is
transverse to it. -/
theorem IsSignChange.map_mul_iUnion (hJ : IsSignChange J) {k l : ℕ} {a : Fin k → ℝ → F}
    {b : Fin l → ℝ → F} (ha : ∀ i, KCF.IsLoop (𝓡∂ 2) (a i))
    (had : Pairwise (onFun Disjoint fun i => range (a i)))
    (hae : IsEvenDiagram (⋃ i, range (a i))) (hb : ∀ i, KCF.IsLoop (𝓡∂ 2) (b i))
    (hbd : Pairwise (onFun Disjoint fun i => range (b i)))
    (htr : ∀ i j t t', a i t = b j t' → KCF.IsTransverseAt (𝓡∂ 2) (a i) (b j) t t') :
    J (curveClass o R A (⋃ i, range (a i)) * curveClass o R A (⋃ j, range (b j))) =
      curveClass o R (-A) (⋃ i, range (a i)) * curveClass o R (-A) (⋃ j, range (b j)) := by
  have h := isStackedSystem_append ha had hb hbd htr
  obtain ⟨U, hU⟩ := h.exists_framedLink
  have hv : ∀ {n : ℕ} {c : Fin n → ℝ → F}, (∀ i, KCF.IsLoop (𝓡∂ 2) (c i)) →
      Pairwise (onFun Disjoint fun i => range (c i)) →
      ∃ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (L : Set (F × ℝ)) = (⋃ i, range (c i)) ×ˢ Icc (-1) 1 := fun hc hd => by
    obtain ⟨L, hL⟩ := (isStackedSystem_of_disjoint hc hd (fun _ => 0) (r := fun _ => 1)
      fun _ => one_pos).exists_framedLink
    exact ⟨L, by rw [hL, ← iUnion_prod_const, zero_sub, zero_add]⟩
  obtain ⟨K, hK⟩ := hv ha had
  obtain ⟨L, hL⟩ := hv hb hbd
  have hprod : ∀ B : Rˣ, curveClass o R B (⋃ i, range (a i)) *
      curveClass o R B (⋃ j, range (b j)) = SkeinModule.mk (thickenedOrientation o) R B U := by
    intro B
    rw [curveClass_eq_mk_of_coe_eq o R B hK, curveClass_eq_mk_of_coe_eq o R B hL]
    refine SkeinAlgebra.mk_mul_mk_eq_mk_union_add_height o R B (c := 3) (fun p hp q hq _ => ?_) ?_
    · rw [hK] at hp
      rw [hL] at hq
      linarith [hp.2.1, hq.2.2]
    · rw [hU, hK, hL, prodMap_image_prod, image_id, image_add_const_Icc, iUnion_prod_const,
        iUnion_prod_const]
      refine Subset.antisymm (iUnion_subset fun i => ?_)
        (union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_))
      · induction i using Fin.addCases with
        | left i =>
          refine subset_union_of_subset_left (subset_iUnion_of_subset i ?_) _
          rw [Fin.append_left, Fin.append_left]
          norm_num
        | right j =>
          refine subset_union_of_subset_right (subset_iUnion_of_subset j ?_) _
          rw [Fin.append_right, Fin.append_right]
          norm_num
      · refine subset_iUnion_of_subset (Fin.castAdd l i) ?_
        rw [Fin.append_left, Fin.append_left]
        norm_num
      · refine subset_iUnion_of_subset (Fin.natAdd k j) ?_
        rw [Fin.append_right, Fin.append_right]
        norm_num
  refine (congrArg J (hprod A)).trans ((hJ _ _ _ _ h U hU).trans ?_)
  rw [crossings_append had hbd, (even_ncard_inter o ha had hae hb hbd htr).neg_one_pow, one_smul,
    hprod]

/-- A sign change fixes the unit. -/
theorem IsSignChange.map_one (hJ : IsSignChange J) : J 1 = 1 := by
  have h := hJ 0 Fin.elim0 Fin.elim0 Fin.elim0 (isStackedSystem_of_disjoint (fun i => i.elim0)
    (fun i => i.elim0) _ fun i => i.elim0) ∅ (by rw [iUnion_of_empty]; rfl)
  refine h.trans ?_
  rw [show {y : F | ∃ i j : Fin 0, i ≠ j ∧ y ∈ range (Fin.elim0 i : ℝ → F) ∩
    range (Fin.elim0 j : ℝ → F)} = ∅ from eq_empty_of_forall_notMem fun y ⟨i, _⟩ => i.elim0,
    ncard_empty, pow_zero, one_smul]
  rfl

variable [BoundarylessManifold (𝓡∂ 2) F]

/-- A sign change fixes the class of every subset of a surface without boundary. -/
theorem IsSignChange.map_curveClass (hJ : IsSignChange J) (α : Set F) :
    J (curveClass o R A α) = curveClass o R (-A) α := by
  have h : ∀ (n : ℕ) (c : Fin n → ℝ → F), (∀ i, KCF.IsLoop (𝓡∂ 2) (c i)) →
      Pairwise (onFun Disjoint fun i => range (c i)) →
      inwardCopy (𝓡∂ 2) α = ⋃ i, range (c i) → J (curveClass o R A α) = curveClass o R (-A) α :=
    fun n c hc hd hU => by
      rw [inwardCopy_of_boundaryless] at hU
      rw [hU]
      exact hJ.map_curveClass_iUnion hc hd
  rcases curveClass_eq_one_or_exists_isLoop o R A α with h1 | ⟨n, c, hc, hd, hU⟩
  · rcases curveClass_eq_one_or_exists_isLoop o R (-A) α with h2 | ⟨n, c, hc, hd, hU⟩
    · rw [h1, h2]
      exact hJ.map_one
    · exact h n c hc hd hU
  · exact h n c hc hd hU

/-- A sign change respects the product of an even skein with any skein. -/
theorem IsSignChange.map_mul (hJ : IsSignChange J) {x : SkeinAlgebra o R A}
    (hx : x ∈ evenSubmodule o R A) (y : SkeinAlgebra o R A) : J (x * y) = J x * J y := by
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R A
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x₁ x₂ _ _ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  | smul r x _ h => rw [smul_mul_assoc, map_smul, h, map_smul, smul_mul_assoc]
  | mem x hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    rcases curveClass_eq_one_or_exists_isLoop o R A α with h1 | ⟨k, a, ha, had, hU⟩
    · rw [h1]
      refine (congrArg J (one_mul y)).trans ?_
      rw [show J (1 : SkeinModule (thickenedOrientation o) R A) = 1 from hJ.map_one, one_mul]
    · rw [inwardCopy_of_boundaryless] at hU
      subst hU
      have h : J ∘ₗ LinearMap.mulLeft R (curveClass o R A (⋃ i, range (a i))) =
          LinearMap.mulLeft R (J (curveClass o R A (⋃ i, range (a i)))) ∘ₗ J := b.ext fun d => by
        obtain ⟨C, hC⟩ := d.exists_mem
        obtain ⟨l, c, hc, hd, rfl⟩ := SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
        obtain ⟨e, he, hed, htr, hce⟩ := exists_parallel_copies o R ha (fun i => (hc i).1) hd
        rw [hb d _ hC, hce]
        refine (hJ.map_mul_iUnion ha had hα he hed htr).trans ?_
        rw [← hJ.map_curveClass_iUnion ha had, ← hJ.map_curveClass_iUnion he hed]
        rfl
      exact LinearMap.congr_fun h y

/-- **The even skein algebras at `A` and `-A`.**  Part (b) of Proposition 3.3: for an oriented
surface without boundary there is exactly one isomorphism from the algebra of even skeins at `A` to
the algebra of even skeins at `-A` which sends every even diagram to itself. -/
theorem existsUnique_algEquiv_even (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
    (A : Rˣ) {S : Subalgebra R (SkeinAlgebra o R A)} {S' : Subalgebra R (SkeinAlgebra o R (-A))}
    (hS : Subalgebra.toSubmodule S = evenSubmodule o R A)
    (hS' : Subalgebra.toSubmodule S' = evenSubmodule o R (-A)) :
    ∃! h : S ≃ₐ[R] S', ∀ α, IsEvenDiagram α →
      ∀ x : S, (x : SkeinAlgebra o R A) = curveClass o R A α →
        (h x : SkeinAlgebra o R (-A)) = curveClass o R (-A) α := by
  obtain ⟨J, hJ⟩ := exists_isSignChange o R A
  have hmap : (evenSubmodule o R A).map J.toLinearMap = evenSubmodule o R (-A) := by
    rw [evenSubmodule, evenSubmodule, Submodule.map_span, image_image]
    congr 1
    exact image_congr fun α _ => hJ.map_curveClass α
  have hmemS : ∀ x : SkeinAlgebra o R A, x ∈ S ↔ x ∈ evenSubmodule o R A := fun x => by
    rw [← hS, Subalgebra.mem_toSubmodule]
  have hmem : ∀ x : SkeinAlgebra o R A, J x ∈ S' ↔ x ∈ S := fun x => by
    rw [hmemS, ← Subalgebra.mem_toSubmodule, hS', ← hmap]
    exact ⟨fun ⟨z, hz, h⟩ => J.injective h ▸ hz, fun h => ⟨x, h, rfl⟩⟩
  have hsymm : ∀ y : S', J.symm y ∈ S := fun y =>
    (hmem _).1 ((J.apply_symm_apply (y : SkeinAlgebra o R (-A))).symm ▸ y.2)
  refine ⟨{
    toFun := fun x => ⟨J x, (hmem x).2 x.2⟩
    invFun := fun y => ⟨J.symm y, hsymm y⟩
    left_inv := fun x => Subtype.ext (J.symm_apply_apply x)
    right_inv := fun y => Subtype.ext (J.apply_symm_apply y)
    map_mul' := fun x y => Subtype.ext (hJ.map_mul ((hmemS x).1 x.2) y)
    map_add' := fun x y => Subtype.ext (map_add J (x : SkeinAlgebra o R A) y)
    commutes' := fun r => Subtype.ext ?_ }, fun α _ x hx => ?_,
    fun h hh => AlgEquiv.ext fun x => Subtype.ext ?_⟩
  · change J (algebraMap R _ r) = algebraMap R _ r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]
    exact congrArg (r • ·) hJ.map_one
  · exact (congrArg J hx).trans (hJ.map_curveClass α)
  · have key : ∀ z ∈ evenSubmodule o R A, ∀ hz : z ∈ S,
        (h ⟨z, hz⟩ : SkeinAlgebra o R (-A)) = J z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | zero => exact fun hz => by rw [map_zero]; exact congrArg Subtype.val (map_zero h)
      | add z₁ z₂ h₁ h₂ e₁ e₂ =>
        intro hz
        rw [map_add, ← e₁ ((hmemS _).2 h₁), ← e₂ ((hmemS _).2 h₂)]
        exact congrArg Subtype.val (map_add h ⟨z₁, (hmemS _).2 h₁⟩ ⟨z₂, (hmemS _).2 h₂⟩)
      | smul r z h₁ e₁ =>
        intro hz
        rw [map_smul, ← e₁ ((hmemS _).2 h₁)]
        exact congrArg Subtype.val (map_smul h r ⟨z, (hmemS _).2 h₁⟩)
      | mem z hz =>
        obtain ⟨α, hα, rfl⟩ := hz
        exact fun hz => (hh α hα _ rfl).trans (hJ.map_curveClass α).symm
    exact key x ((hmemS x).1 x.2) x.2
end Checks

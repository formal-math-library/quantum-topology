/-
Homology spheres by surgery on framed closures of pure braids.
-/
import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Export.FiniteType.CrossingLinking
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Manifold3.SurgerySplitHomology
import Canon.Lemmas.ReshetikhinTuraev.ClosedBraidLinking

/-!
# Homology spheres by surgery on framed closures of pure braids

A surgery on a framed link of the 3-sphere with unimodular linking matrix gives a homology sphere.
For the closure of a pure braid the linking numbers are half the crossing counts.

## Main results

* `Export.isIntegralHomologySphere_of_isUnit_det`
* `Export.exists_homologySphere_isSurgery_of_pure`
* `Export.crossingCount_self`, `Export.crossingCount_mul_of_toPerm_eq_one`
-/

noncomputable section

open scoped Manifold ContDiff commutatorElement
open Metric (sphere)
open Set unitInterval FundamentalGroup

namespace Export

open Braid

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Knot.Tube L}

/-- Surgery along a link of the 3-sphere whose matrix of framings and linking numbers is
unimodular gives an integral homology sphere. -/
theorem isIntegralHomologySphere_of_isUnit_det
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) oM)
    {f : Fin n → ℤ} (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = f i)
    (hA : IsUnit (L.linkingMatrix f).det) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hpcM := hs.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨hM, hT, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  have : CompactSpace M :=
    Manifold3.SurgeryData.compactSpace he.isEmbedding hhs hbh hcov hdet hglue
  have hX : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  obtain ⟨y₀⟩ : Nonempty L.complement := inferInstance
  let P : ∀ i, Path (T.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  let ec : C(L.complement, M) := ⟨e, he.continuous⟩
  let φ : FundamentalGroup L.complement y₀ →* Abelianization (FundamentalGroup M (e y₀)) :=
    Abelianization.of.comp (FundamentalGroup.map ec y₀)
  let g : Fin n → ℤ → ℤ → FundamentalGroup L.complement y₀ := fun i a c =>
    fundamentalGroupMulEquivOfPath (P i)
      (fromPath (Path.Homotopic.Quotient.mk (T.torusLoop i a c)))
  choose χ hχ1 hχ2 hχ3 _ hχ5 using fun b => T.exists_monoidHom_torusLoop_sphere P b
  -- the winding numbers of the parallels are the entries of the matrix
  have hχl : ∀ b i, χ b (g i 0 1) = Multiplicative.ofAdd (L.linkingMatrix f b i) := by
    intro b i
    by_cases hbi : b = i
    · subst hbi
      rw [Knot.Link.linkingMatrix, Matrix.of_apply, if_pos rfl]
      exact hχ3 b (f b) ((Knot.Tube.hasFraming_iff_corePair T hT b (f b)).2 (hf b))
    · rw [Knot.Link.linkingMatrix, Matrix.of_apply, if_neg hbi]
      exact hχ5 b hT i hbi
  let m : Fin n → Abelianization (FundamentalGroup M (e y₀)) := fun i => φ (g i 1 0)
  let ρ : FundamentalGroup L.complement y₀ →* Abelianization (FundamentalGroup M (e y₀)) :=
    φ * ∏ b, (zpowersHom _ (m b)⁻¹).comp (χ b)
  have hρ : ∀ c, ρ c = φ c * ∏ b, (m b)⁻¹ ^ (χ b c).toAdd := by
    intro c
    show φ c * (∏ b, (zpowersHom _ (m b)⁻¹).comp (χ b)) c = _
    rw [MonoidHom.finsetProd_apply]
    rfl
  have hρ1 : ∀ c, ρ c = 1 := by
    refine T.eq_one_of_forall_torusLoop ρ P fun i => ?_
    show ρ (g i 1 0) = 1
    rw [hρ, Finset.prod_eq_single i]
    · rw [hχ1 i]
      show m i * (m i)⁻¹ ^ (1 : ℤ) = 1
      rw [zpow_one, mul_inv_cancel]
    · intro b _ hbi
      rw [hχ2 b i (Ne.symm hbi)]
      exact zpow_zero _
    · exact fun hi => absurd (Finset.mem_univ i) hi
  -- the parallels die, so the columns of the matrix kill the meridians
  have hcol : ∀ i, ∏ b, m b ^ L.linkingMatrix f b i = 1 := by
    intro i
    obtain ⟨γ, hγ⟩ := exists_circleMap (T.torusLoop i 0 1)
    have hk := Manifold3.SurgeryData.killsLoop_map_of_forall_apply_eq he.continuous
      (fun i => (hhs i).continuous) i 0 1 γ (fun z => by
        obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
        have h1 := hglue i (γ (Circle.exp (2 * Real.pi * t))) 0 0 (2 * Real.pi * t) (by
          rw [hγ, T.coe_torusLoop]
          congr 2
          · push_cast
            ring
          · push_cast
            ring_nf)
        rw [h1, Circle.coe_exp]
        congr 2
        push_cast
        ring_nf) y₀
    have h2 : RepresentsLoop (g i 0 1) γ :=
      (representsLoop_mulEquivOfPath_iff (P i)).2 (representsLoop_fromPath _ γ hγ)
    have h3 : φ (g i 0 1) = 1 := by
      show Abelianization.of (FundamentalGroup.map ec y₀ (g i 0 1)) = 1
      rw [hk _ h2, map_one]
    have h4 := hρ1 (g i 0 1)
    simp only [hρ, h3, one_mul, hχl, toAdd_ofAdd, inv_zpow] at h4
    rwa [Finset.prod_inv_distrib, inv_eq_one] at h4
  have hm : ∀ i, φ (g i 1 0) = 1 := by
    intro j
    have hsum : ∀ b, (m b) ^ (1 : Matrix (Fin n) (Fin n) ℤ) b j =
        ∏ i, (m b ^ L.linkingMatrix f b i) ^ (L.linkingMatrix f)⁻¹ i j := fun b => by
      rw [← Matrix.mul_nonsing_inv _ hA, Matrix.mul_apply]
      induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih, zpow_mul]
    have h1 : ∏ b, (m b) ^ (1 : Matrix (Fin n) (Fin n) ℤ) b j = m j := by
      rw [Finset.prod_eq_single j (fun b _ hb => by rw [Matrix.one_apply_ne hb, zpow_zero])
        (fun hj => absurd (Finset.mem_univ j) hj), Matrix.one_apply_eq, zpow_one]
    show m j = 1
    rw [← h1, Finset.prod_congr rfl (fun b _ => hsum b), Finset.prod_comm]
    exact Finset.prod_eq_one fun i _ => by rw [Finset.prod_zpow, hcol, one_zpow]
  have hφ : ∀ c, φ c = 1 := T.eq_one_of_forall_torusLoop φ P hm
  have hsurj := Manifold3.SurgeryData.map_surjective_of_pathConnectedSpace he.isEmbedding hhs hbh
    hcov hdet hglue y₀
  have hB : Subsingleton (Abelianization (FundamentalGroup M (e y₀))) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨a'', rfl⟩ := hsurj a'
    obtain ⟨b'', rfl⟩ := hsurj b'
    exact (hφ a'').trans (hφ b'').symm
  obtain ⟨γ⟩ := hpcM.joined x (e y₀)
  exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv x).mpr
      (MulEquiv.abelianizationCongr
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)).toEquiv.subsingleton⟩

/-- A framed link of the 3-sphere with unimodular linking matrix is a surgery presentation of an
integral homology sphere. -/
theorem exists_homologySphere_isSurgery_of_isUnit_det
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hA : IsUnit (L.toLink.linkingMatrix L.framing).det) :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧
        Kirby.IsSurgery L M.carrier M.orientation := by
  obtain ⟨T, hT, hlk⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing
  obtain ⟨oM, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) T hT
    (p := fun _ => 0) (q := fun _ => 1) (r := fun _ => -1) (s := fun _ => 0)
    fun _ => by norm_num
  obtain ⟨e, g, h1, h2, h3⟩ := Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
  have hM := isIntegralHomologySphere_of_isUnit_det hs hlk hA
  have := hs.1
  have := hM.2.2.1
  exact ⟨⟨_, oM⟩, hM, inferInstance, T, hlk, e, g, h1, h2, h3⟩

/-- A strand does not cross itself. -/
theorem crossingCount_self (β : BraidGroup n) (a : Fin n) :
    crossingCount β id s(a, a) = 0 := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := ⟨_, FreeGroup.mk_toWord⟩
  rw [crossingCount_mk_eq]
  suffices h : ∀ (w : List (Fin (n - 1) × Bool)) (lab : Fin n → Fin n), Function.Injective lab →
      weightedExponent (fun x y => if s(x, y) = s(a, a) then (1 : ℤ) else 0) w lab = 0 by
    convert h w id Function.injective_id
  intro w
  induction w with
  | nil => exact fun _ _ => rfl
  | cons g w ih =>
    intro lab hlab
    rw [weightedExponent_cons, ih _ (hlab.comp (Equiv.injective _)), add_zero]
    have hne : ∀ x y : Fin n, x ≠ y → ¬ s(lab x, lab y) = s(a, a) := fun x y hxy h => by
      rw [Sym2.eq_iff, or_self] at h
      exact hxy (hlab (h.1.trans h.2.symm))
    rw [if_neg (hne _ _ (by simp [Fin.ext_iff])), if_neg (hne _ _ (by simp [Fin.ext_iff]))]
    simp

/-- After a pure braid the counts add. -/
theorem crossingCount_mul_of_toPerm_eq_one {a b : BraidGroup n}
    (ha : BraidGroup.toPerm n a = 1) (z : Sym2 (Fin n)) :
    crossingCount (a * b) id z = crossingCount a id z + crossingCount b id z := by
  classical
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n a
  obtain ⟨y, rfl⟩ := BraidGroup.mk_surjective n b
  obtain ⟨u, rfl⟩ : ∃ u, FreeGroup.mk u = x := ⟨_, FreeGroup.mk_toWord⟩
  obtain ⟨v, rfl⟩ : ∃ v, FreeGroup.mk v = y := ⟨_, FreeGroup.mk_toWord⟩
  rw [← map_mul, FreeGroup.mul_mk, crossingCount_mk_eq, crossingCount_mk_eq, crossingCount_mk_eq,
    weightedExponent_append, strandPerm_eq_toPerm_inv, ha]
  rfl

/-- A commutator of pure braids has no count. -/
theorem crossingCount_commutator {a b : BraidGroup n} (ha : BraidGroup.toPerm n a = 1)
    (hb : BraidGroup.toPerm n b = 1) (z : Sym2 (Fin n)) : crossingCount ⁅a, b⁆ id z = 0 := by
  have h1 : crossingCount (1 : BraidGroup n) id z = 0 := by
    have := crossingCount_mul_of_toPerm_eq_one (n := n) (map_one _) z (b := 1)
    rw [one_mul] at this
    linarith
  have ea := crossingCount_mul_of_toPerm_eq_one ha z (b := a⁻¹)
  have eb := crossingCount_mul_of_toPerm_eq_one hb z (b := b⁻¹)
  rw [mul_inv_cancel, h1] at ea eb
  rw [commutatorElement_def,
    crossingCount_mul_of_toPerm_eq_one (by simp [map_mul, map_inv, ha, hb]),
    crossingCount_mul_of_toPerm_eq_one (by simp [map_mul, ha, hb]),
    crossingCount_mul_of_toPerm_eq_one ha]
  linarith

/-- **A pure braid with unimodular matrix presents a homology sphere.** -/
theorem exists_homologySphere_isSurgery_of_pure {γ : BraidGroup n}
    (hγ : BraidGroup.toPerm n γ = 1) {φ : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hd : ∀ p, A p p = φ p) (ho : ∀ p q, p ≠ q → 2 * A p q = crossingCount γ id s(p, q))
    (hA : IsUnit A.det) :
    ∃ (M : BordismB.ClosedOrientedManifold 3)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧
        (IsBraidClosureThrough γ id L.toLink ∧
           ∀ p, L.framing p = φ p) ∧ Kirby.IsSurgery L M.carrier M.orientation := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n γ
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := ⟨_, FreeGroup.mk_toWord⟩
  have hs : ∀ c k, (strandPerm w).SameCycle c k ↔ c = k := fun c k => by
    rw [strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv, hγ, Equiv.Perm.sameCycle_one]
  have hf : ∀ k : Fin n, ∃! c : Fin n, (strandPerm w).SameCycle (id c) k := fun k =>
    ⟨k, (hs k k).2 rfl, fun c hc => (hs c k).1 hc⟩
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
    ⟨(ClosedBraid.closedBraid w id hf).toSphere, φ⟩
  have hL := ClosedBraid.isClosedBraidFrom_closedBraid w id hf
  have hM : L.toLink.linkingMatrix L.framing = A := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · rw [Knot.Link.linkingMatrix, Matrix.of_apply, if_pos rfl, hd]
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hab, Knot.Link.sphereLinkingNumber_toSphere,
        ReshetikhinTuraev.linkingNumber_eq_linkingMatrix hL hab]
      refine mul_left_cancel₀ (two_ne_zero' ℤ) ?_
      rw [ho a b hab]
      exact two_mul_linkingMatrix_eq_crossingCount w (lab := id) (fun p q =>
        (ReshetikhinTuraev.Component.mk_eq_mk_iff w p q).trans (hs p q) |>.symm) hab
  obtain ⟨M, hH, hS⟩ := exists_homologySphere_isSurgery_of_isUnit_det L (by rwa [hM])
  exact ⟨M, L, hH, ⟨⟨w, id, _, rfl, hL, Knot.Link.IsotopicB.refl _,
    fun p => Equiv.Perm.SameCycle.refl _ _⟩, fun p => rfl⟩, hS⟩

end Export

end

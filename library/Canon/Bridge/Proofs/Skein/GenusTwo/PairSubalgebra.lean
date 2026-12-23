/-
The classes near two curves crossing once are polynomials in the classes of the two curves.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Bridge.Proofs.Skein.GenusTwo.CrossEmbedding
import Canon.Bridge.Proofs.Skein.GenusTwo.CrossTransverse
import Canon.Lemmas.Skein.Punctured.Commutators

/-!
# The subalgebra of two curves crossing once

On the once-punctured torus the classes of the slopes `(1, 0)` and `(0, 1)` generate the skein
algebra as soon as `A² - A⁻²` is invertible: the three classes of the presentation of Bullock and
Przytycki generate it, and a deformed commutator gives the third from the first two.  Two curves
of a surface which cross once lie in an embedded punctured torus, with the orientation pulled
back, so the class of every curve near their union lies in the subalgebra their classes generate.

## Main results

* `Skein.Punctured.adjoin_slopeClass_pair_eq_top`: two classes generate.
* `Skein.exists_isOpen_curveClass_mem_adjoin_pair`: the neighbourhood of two crossing curves.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace Punctured

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- If `A² - A⁻²` is invertible, the classes of the meridian and the longitude generate the skein
algebra of the once-punctured torus. -/
theorem adjoin_slopeClass_pair_eq_top
    (hA : IsUnit ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)) :
    Algebra.adjoin R {slopeClass o' R A (1, 0), slopeClass o' R A (0, 1)} = ⊤ := by
  obtain ⟨ε, c, hε, hP1, hP2⟩ := exists_sign_unit_slopeClass_relations o' R A
  have h3 := adjoin_slopeClass_eq_top o' R A hε hP1 (u := (1, 0)) (v := (0, 1)) (c := c)
    (by norm_num) (hP2 _ _ (by norm_num))
  refine eq_top_iff.2 (h3.symm.trans_le (Algebra.adjoin_le ?_))
  set B := Algebra.adjoin R {slopeClass o' R A (1, 0), slopeClass o' R A (0, 1)}
  have hu : slopeClass o' R A (1, 0) ∈ B := Algebra.subset_adjoin (mem_insert _ _)
  have hv : slopeClass o' R A (0, 1) ∈ B :=
    Algebra.subset_adjoin (mem_insert_of_mem _ (mem_singleton _))
  refine insert_subset hu (insert_subset hv (singleton_subset_iff.2 ?_))
  have h := congrArg (((hA.unit⁻¹ : Rˣ) : R) • ·)
    (slopeClass_deformed_commutators o' R A hε hP1 (u := (1, 0)) (v := (0, 1)) (by norm_num)).1
  simp only [smul_smul, IsUnit.val_inv_mul, one_smul] at h
  rw [← h]
  exact B.smul_mem (B.sub_mem (B.smul_mem (B.mul_mem hu hv) _)
    (B.smul_mem (B.mul_mem hv hu) _)) _

end Punctured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] (o : Manifold.Orientation (𝓡 2) S)
  (R : Type*) [CommRing R] (A : Rˣ)

omit [T2Space S] in
/-- A curve in the range of a smooth injective map with bijective differentials is the image of a
system of curves over which the vertical band is a framed link. -/
theorem exists_framedLink_image_eq_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] {f : M → S} (hf : ContMDiff I (𝓡 2) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Bijective (mfderiv I (𝓡 2) f x)) (c : Canon.SimpleClosedCurve (𝓡 2) S)
    (hc : c.range ⊆ Set.range f) :
    ∃ (C : Set M) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)),
      (L : Set (M × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 ∧ f '' C = c.range := by
  choose g hg using fun t => hc ⟨t, rfl⟩
  have hloc : ∀ x, IsLocalDiffeomorphAt I (𝓡 2) ∞ f x := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => hf y) (hd x)
  have hgs : ContMDiff 𝓘(ℝ, ℝ) I ∞ g := fun t => by
    have hl := hloc (g t)
    have hmem : ∀ᶠ s in 𝓝 t, c.toFun s ∈ hl.localInverse.source :=
      c.contMDiff_toFun.continuous.continuousAt.eventually
        (hl.localInverse.open_source.mem_nhds (hg t ▸ hl.localInverse_mem_source))
    refine ((hg t ▸ hl.localInverse_contMDiffAt).comp t (c.contMDiff_toFun t)).congr_of_eventuallyEq
      ?_
    filter_upwards [hmem] with s hs
    exact hinj ((hg s).trans (hl.localInverse_right_inv hs).symm)
  have hgd : ∀ t, mfderiv 𝓘(ℝ, ℝ) I g t ≠ 0 := fun t h0 => by
    have h := mfderiv_comp t (hf.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp))
    rw [h0, ContinuousLinearMap.comp_zero, show f ∘ g = c.toFun from funext hg] at h
    exact c.immersion t (by rw [h]; rfl)
  obtain ⟨L, hL⟩ := exists_framedLink_iUnion_range_prod_Icc (I := I)
    (γ := fun _ : Fin 1 => g) (fun _ => hgs)
    (fun _ t => hinj ((hg _).trans ((c.periodic t).trans (hg t).symm))) (fun _ => hgd)
    (fun i j t t' e => ⟨Subsingleton.elim i j,
      c.injective_mod t t' ((hg t).symm.trans ((congrArg f e).trans (hg t')))⟩)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (a := -1) (b := 1) (by norm_num)
  rw [iUnion_const] at hL
  refine ⟨range g, L, hL, ?_⟩
  rw [← range_comp]
  exact congrArg range (funext hg)

/-- **Two curves crossing once generate near their union.**  If `A² - A⁻²` is invertible and the
curves `a`, `b` cross transversely in one point, then the class of every curve lying in some
neighbourhood of their union is in the subalgebra generated by their classes. -/
theorem exists_isOpen_curveClass_mem_adjoin_pair
    (hA : IsUnit ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2))
    {a b : Canon.SimpleClosedCurve (𝓡 2) S} (h0 : a 0 = b 0) (ht : a.IsTransverse b)
    (h1 : ∀ s t, a s = b t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m) :
    ∃ U : Set S, IsOpen U ∧ a.range ⊆ U ∧ b.range ⊆ U ∧
      ∀ c : Canon.SimpleClosedCurve (𝓡 2) S, c.range ⊆ U →
        curveClass o R A c.range ∈
          Algebra.adjoin R {curveClass o R A a.range, curveClass o R A b.range} := by
  obtain ⟨e, w, hes, hfb, hcore, -⟩ := Canon.exists_isFibredBand o.toOther h0 ht
    (fun s t h => (h1 s t h).1) isOpen_univ (subset_univ _)
  obtain ⟨e', w', δ, hδ, hfb', hcore', -, hswap⟩ := Canon.exists_isFibredBand_swap o.toOther hes
    hfb hcore (fun s t h => (h1 t s h.symm).2) isOpen_univ (subset_univ _)
  obtain ⟨f, hf, hinj, hd, hb, ha⟩ :=
    Punctured.exists_map_of_fibredBands hδ hfb hfb' hcore hcore' hswap h1
  -- the punctured torus with the orientation pulled back
  let o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus :=
    o.comap f (hf.of_le (by simp)) hd
  have ho : o'.Preserves o f := Manifold.Orientation.preserves_comap o f (hf.of_le (by simp)) hd
  let F := SkeinAlgebra.mapAlgHom (R := R) (A := A) hf hinj ho
  have himage : ∀ {u : ℤ × ℤ}, IsCoprime u.1 u.2 → F (Punctured.slopeClass o' R A u) =
      curveClass o R A (f '' Punctured.pSet ![Punctured.slopeLoop u]) := fun {u} hu => by
    obtain ⟨L, hL⟩ := Punctured.exists_framedLink_pSet
      (Punctured.isPMulti_single (Punctured.isPLoop_slopeLoop hu))
    exact SkeinAlgebra.mapAlgHom_curveClass hf hinj ho hL
  have hopen : IsOpen (Set.range f) := by
    have hl : IsLocalDiffeomorph ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ f := fun x =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (.of_forall fun y => hf y) (hd x)
    exact hl.isOpenMap.isOpen_range
  refine ⟨Set.range f, hopen, ha ▸ image_subset_range _ _, hb ▸ image_subset_range _ _,
    fun c hc => ?_⟩
  obtain ⟨C, L, hL, hC⟩ := exists_framedLink_image_eq_range hf hinj hd c hc
  rw [← hC, ← SkeinAlgebra.mapAlgHom_curveClass (R := R) (A := A) hf hinj ho hL]
  have htop := congrArg (Subalgebra.map F) (Punctured.adjoin_slopeClass_pair_eq_top o' R A hA)
  rw [Algebra.map_top, AlgHom.map_adjoin, image_pair, himage (by norm_num [isCoprime_one_left]),
    himage (by norm_num [isCoprime_one_right]), hb, ha, pair_comm] at htop
  rw [htop]
  exact ⟨_, rfl⟩

end Skein

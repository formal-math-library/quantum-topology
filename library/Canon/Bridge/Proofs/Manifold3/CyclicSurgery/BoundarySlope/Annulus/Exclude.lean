/-
The surface of a minimal split is not an annulus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Annulus.Band
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Annulus.Parallel
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Annulus.Strand
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.SplitType
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.ComponentSides
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse

/-!
# No annulus among the minimal surfaces

A separating annulus of one boundary slope in an irreducible manifold bounded by a torus with
malnormal periods has a strand that is homotopic into it, so on one of its sides it is boundary
parallel.

## Main results

* `CyclicSurgery.Split.not_nullhomotopic_circle_zpow`: circles with injective periods.
* `CyclicSurgery.false_of_annulus`: no annulus.
-/

open Set Function Topology Real FundamentalGroup
open scoped Manifold ContDiff unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

namespace Split

/-- With injective periods no power of the first circle is null-homotopic in the manifold. -/
theorem not_nullhomotopic_circle_zpow {M : Type} [TopologicalSpace M] (S : Split M)
    [PathConnectedSpace S.surface] (x₀ : S.surface) (hper : Injective (S.periodHom x₀))
    {d : ℤ} (hd : d ≠ 0) (w : Circle) :
    ¬ ContinuousMap.Nullhomotopic
      (⟨fun z => S.torus (z ^ d, w), S.torus.continuous.comp (by fun_prop)⟩ : C(Circle, M)) := by
  intro hnull
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  let f : C(Circle, M) := ⟨fun z => S.torus (z ^ d, Circle.exp (π * ((1 : ℤ) : ℝ) / S.num)),
    S.torus.continuous.comp (by fun_prop)⟩
  have hf : f.Nullhomotopic := by
    obtain ⟨y, hy⟩ := hnull
    refine ⟨y, .trans ?_ hy⟩
    exact ⟨{ toFun := fun p => S.torus (p.2 ^ d,
               Circle.exp ((1 - (p.1 : ℝ)) * (π * ((1 : ℤ) : ℝ) / S.num) + (p.1 : ℝ) * s))
             continuous_toFun := S.torus.continuous.comp (by fun_prop)
             map_zero_left := fun z => by simp [f]
             map_one_left := fun z => by simp }⟩
  let v : C(S.surface, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let sg : Path (v (S.mark (0, 1))) (v (S.mark (d, 1))) :=
    { toFun := fun t => S.plane (Path.segment (lattice (0, 1)) (lattice (d, 1)) t)
      continuous_toFun := S.plane.continuous.comp (Path.continuous _)
      source' := congrArg S.plane (Path.source _)
      target' := congrArg S.plane (Path.target _) }
  have hmark : S.mark (d, 1) = S.mark (0, 1) := by
    have h := S.mark_add (0, 1) d 0
    simpa using h
  let L : Path (v (S.mark (0, 1))) (v (S.mark (0, 1))) := sg.cast rfl (congrArg v hmark).symm
  have hL : ∀ t : I, L t = f (Circle.exp (2 * π * t)) := fun t => by
    show S.plane (Path.segment (lattice (0, 1)) (lattice (d, 1)) t) = _
    rw [segment_apply_eq]
    refine congrArg S.torus (Prod.ext ?_ ?_)
    · show Circle.exp _ = Circle.exp (2 * π * t) ^ d
      rw [← Circle.exp_zsmul]
      congr 1
      simp [lattice]
      ring
    · show Circle.exp _ = Circle.exp _
      congr 1
      simp [lattice]
  have hLnull : L.Homotopic (Path.refl _) := by
    refine Canon.homotopic_refl_of_nullhomotopic_circleCurve ?_
    rwa [show L.circleCurve = f from ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
      rw [Path.circleCurve_exp, hL]]
  have hid : classThrough v x₀ (Path.refl (v (S.mark (0, 1)))) = 1 :=
    left_eq_mul.1 ((classThrough_trans v x₀ (Path.refl (v (S.mark (0, 1))))
      (Path.refl (v (S.mark (0, 1))))).trans
      (classThrough_congr v x₀ (Path.Homotopic.Quotient.eq.1 (by simp)))).symm
  have h1 : S.periodHom x₀ (.ofAdd (d, 0)) = classThrough v x₀ sg := by
    show S.globalClass x₀ (0, 1) ((0, 1) + (d, 2 * (S.num : ℤ) * 0)) = _
    rw [show ((0 : ℤ), (1 : ℤ)) + (d, 2 * (S.num : ℤ) * 0) = (d, 1) by simp]
    exact congrArg FundamentalGroup.fromPath (congrArg qmk (Path.ext (funext fun t => by
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
      split_ifs <;> rfl)))
  have h2 : S.periodHom x₀ (.ofAdd (d, 0)) = 1 := by
    rw [h1, classThrough_eq v x₀ (q := L) rfl hmark fun t => rfl, classThrough_congr v x₀ hLnull,
      hid]
  exact hd (by simpa using hper (h2.trans (map_one _).symm))

variable {M : Type} [TopologicalSpace M] (S : Split M) (hnum : S.num = 1)

include hnum in
/-- Where the torus meets the surface. -/
theorem torus_mem_surface_iff (q : Circle × Circle) :
    S.torus q ∈ S.surface ↔ (q.2 : ℂ).im = 0 := by
  show S.collar (q, 0) ∈ S.pieceOne ∧ S.collar (q, 0) ∈ S.pieceTwo ↔ _
  rw [S.collar_mem_pieceOne, S.collar_mem_pieceTwo, ← le_antisymm_iff, hnum, pow_one]

include hnum in
/-- An annulus map meets the surface in its rims. -/
theorem annulusMap_mem_surface_iff (k : ℕ) (p : Circle × I) :
    S.annulusMap k p ∈ S.surface ↔ p.2 = 0 ∨ p.2 = 1 := by
  refine (S.torus_mem_surface_iff hnum _).trans ?_
  show (Circle.exp (π * (k + p.2)) : ℂ).im = 0 ↔ _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    show π * (k + (p.2 : ℝ)) = π * p.2 + k * π by ring,
    sin_add_nat_mul_pi, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 h
    have hn' : (n : ℝ) = p.2 := mul_left_cancel₀ pi_ne_zero ((mul_comm _ _).trans hn)
    have h0 : 0 ≤ n := by exact_mod_cast hn' ▸ p.2.2.1
    have h1 : n ≤ 1 := by exact_mod_cast hn' ▸ p.2.2.2
    interval_cases n
    · exact .inl (Subtype.ext (by simpa using hn'.symm))
    · exact .inr (Subtype.ext (by simpa using hn'.symm))
  · rintro (h | h) <;> simp [h]

/-- An annulus map is injective. -/
theorem injective_annulusMap (k : ℕ) : Injective (S.annulusMap k) := fun p p' h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Prod.fst (S.isOpenEmbedding_collar.injective h))
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h2
  have e : ((p.2 : I) : ℝ) - p'.2 = 2 * n := mul_left_cancel₀ pi_ne_zero (by linarith)
  have h0 : (n : ℝ) < 1 := by linarith [p.2.2.2, p'.2.2.1]
  have h0' : (-1 : ℝ) < n := by linarith [p.2.2.1, p'.2.2.2]
  obtain rfl : n = 0 := by
    have a : n < 1 := by exact_mod_cast h0
    have b : -1 < n := by exact_mod_cast h0'
    omega
  exact Prod.ext h1 (Subtype.ext (by push_cast at e; linarith))

/-- The torus outside an annulus map lies in a connected part of it off the surface. -/
theorem exists_isPreconnected_compl (hnum : S.num = 1) (k : ℕ) :
    ∃ K : Set M, IsPreconnected K ∧ Disjoint K S.surface ∧ K ⊆ range S.torus ∧
      range S.torus ⊆ range (S.annulusMap k) ∪ K := by
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  refine ⟨(fun q : Circle × ℝ => S.torus (q.1, Circle.exp q.2)) ''
    (univ ×ˢ Ioo (π * (k + 1)) (π * (k + 2))),
    (isPreconnected_univ.prod isPreconnected_Ioo).image _
      (S.torus.continuous.comp (by fun_prop)).continuousOn, disjoint_left.2 ?_,
    image_subset_iff.2 fun q _ => mem_range_self _, ?_⟩
  · rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩ hmem
    have h := (S.torus_mem_surface_iff hnum _).1 hmem
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 (show sin t = 0 by
      rwa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h)
    have h1 : ((k : ℤ) + 1 : ℝ) < n := by
      push_cast; nlinarith [ht.1, pi_pos]
    have h2 : (n : ℝ) < ((k : ℤ) + 2 : ℝ) := by
      push_cast; nlinarith [ht.2, pi_pos]
    have a : (k : ℤ) + 1 < n := by exact_mod_cast h1
    have b : n < (k : ℤ) + 2 := by exact_mod_cast h2
    omega
  · rintro _ ⟨⟨u, w⟩, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    set a := π * k
    set s' := toIcoMod Real.two_pi_pos a s with hs'
    have hexp : Circle.exp s' = Circle.exp s := Circle.exp_eq_exp.2
      ⟨-toIcoDiv Real.two_pi_pos a s, by
        rw [hs', ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos a s
    rcases le_or_gt s' (a + π) with h | h
    · refine .inl ⟨(u, ⟨(s' - a) / π, div_nonneg (by linarith [hmem.1]) pi_pos.le,
        (div_le_one pi_pos).2 (by linarith)⟩), ?_⟩
      show S.torus (u, Circle.exp (π * (k + (s' - a) / π))) = _
      rw [mul_add, mul_div_cancel₀ _ pi_ne_zero, add_sub_cancel, hexp]
    · refine .inr ⟨(u, s'), ⟨mem_univ _, by show π * (k + 1) < s'; linarith, ?_⟩, ?_⟩
      · show s' < π * (k + 2); linarith [hmem.2]
      · show S.torus (u, Circle.exp s') = _
        rw [hexp]

end Split

open NormalSurfaces.AnnulusCut in
/-- **No annulus.**  The hypotheses are those that a minimal split of one slope comes with, with
an annulus as surface. -/
theorem false_of_annulus {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) {τ : Circle × Circle → M} {G : Set M} (P : Split M)
    (R : C(M, M)) (Ψ : Circle × Circle ≃ₜ Circle × Circle) (hnum : P.num = 1)
    (hG : TopManifold.IsProperSubmanifold 3 2 G) (hGc : IsConnected G)
    (hGp : ¬ Manifold3.IsBoundaryParallel G) (hsep : ¬ IsPreconnected Gᶜ)
    (hτ : ∀ q, P.torus q = τ (Ψ q)) (hsurf : P.surface = R ⁻¹' G) (hRτ : ∀ q, R (τ q) = τ q)
    (hRrel : R.HomotopicRel (ContinuousMap.id M) (range τ))
    (hsec : ∃ e : C(M, M), ∀ y, R (e y) = y)
    (hbd : range P.torus = TopManifold.boundary 3 M) (hpc : IsPathConnected P.surface)
    (h₁ : IsPathConnected P.pieceOne) (h₂ : IsPathConnected P.pieceTwo)
    (hflat : ∀ n ∈ P.surface, n ∉ range P.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hinj : Manifold3.IsPi1Injective P.surface)
    (hg : Surface.IsOfType P.surface 0 (2 * P.num) 0)
    (hper : ∀ [PathConnectedSpace P.surface] (x₀ : P.surface), Injective (P.periodHom x₀) ∧
      ∀ v ≠ 1, ∀ h, h * P.periodHom x₀ v * h⁻¹ ∈ (P.periodHom x₀).range →
        h ∈ (P.periodHom x₀).range) : False := by
  obtain ⟨e, he⟩ := hsec
  have hR : ∀ q, R (P.torus q) = P.torus q := fun q => by rw [hτ, hRτ]
  have hRid : R.Homotopic (ContinuousMap.id M) := hRrel.map fun H => H.toHomotopy
  have : PathConnectedSpace P.surface := isPathConnected_iff_pathConnectedSpace.1 hpc
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have horC := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hor
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hor3 : Manifold3.IsOrientableManifold M :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, hor⟩
  have hirr' : Canon.IsIrreducible M := hirr.toOther hM
  have hMc := hirr'.1
  have hbdC : range P.torus = Canon.manifoldBoundary 3 M :=
    hbd.trans (TopManifold.boundary_eq_other_of_other hMc)
  have hemb : IsEmbedding P.torus :=
    P.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  obtain ⟨-, -, hb⟩ := P.exists_isOfType_surface horC hbd hpc hflat
  -- a point of the trace
  have htrace : ∀ q, P.torus q ∈ G ↔ (q.2 : ℂ).im = 0 := fun q => by
    rw [← P.torus_mem_surface_iff hnum, hsurf, mem_preimage, hR]
  set g₀ := P.torus ((1 : Circle), (1 : Circle))
  have hg₀ : g₀ ∈ G := (htrace _).2 (by simp)
  have hg₀b : g₀ ∈ Canon.manifoldBoundary 3 M := hbdC ▸ mem_range_self _
  have hcomp : connectedComponentIn G g₀ = G :=
    (connectedComponentIn_subset G g₀).antisymm
      (hGc.isPreconnected.subset_connectedComponentIn hg₀ subset_rfl)
  obtain ⟨A, B, hA, hB, hcov, hint, -, -, -, hbch, hich⟩ :=
    exists_sides hM hG hg₀ (hcomp.symm ▸ hsep)
  rw [hcomp] at hint hbch hich
  -- the group of the annulus
  let v : C(P.surface, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let Rs : C(P.surface, ↥(A ∩ B)) :=
    ⟨fun z => ⟨R z, hint.symm.subset (hsurf.subset z.2)⟩, by fun_prop⟩
  let Es : C(↥(A ∩ B), P.surface) := ⟨fun z => ⟨e z, hsurf.symm.subset (by
    rw [mem_preimage, he]; exact hint.subset z.2)⟩, by fun_prop⟩
  let zG : ↥(A ∩ B) := ⟨g₀, hint.symm.subset hg₀⟩
  let x₀ : P.surface := Es zG
  obtain ⟨hcomm, hnt, -⟩ := P.loop_one_eq_or_eq_inv x₀ hnum hg hb
  have hEinj : Injective (FundamentalGroup.map Es zG) := by
    refine FundamentalGroup.map_injective_of_homotopic_id (g := Rs) ?_ zG
    rw [show Rs.comp Es = ContinuousMap.id ↥(A ∩ B) from
      ContinuousMap.ext fun z => Subtype.ext (he z)]
  have hcommG : ∀ a b : FundamentalGroup ↥(A ∩ B) zG, a * b = b * a := fun a b =>
    hEinj (by rw [map_mul, map_mul]; exact hcomm _ _)
  have hRinj : Injective (FundamentalGroup.map Rs x₀) := fun a b hab => by
    let H : v.Homotopy (R.comp v) :=
      (hRid.some.symm.comp (ContinuousMap.Homotopy.refl v)).cast (by ext; rfl) rfl
    refine hinj x₀ ((fundamentalGroupMulEquivOfPath (H.evalAt x₀)).injective ?_)
    rw [← map_eq_mulEquivOfPath_evalAt H, ← map_eq_mulEquivOfPath_evalAt H,
      show R.comp v = (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(A ∩ B), M)).comp Rs from
        ContinuousMap.ext fun _ => rfl]
    simp only [FundamentalGroup.map_comp_apply, hab]
  have hntG : Nontrivial (FundamentalGroup ↥(A ∩ B) (Rs x₀)) := hRinj.nontrivial
  have hzG : Rs x₀ = zG := Subtype.ext (he g₀)
  rw [hzG] at hntG
  obtain ⟨c, hc, hcG⟩ := exists_band_of_sides hMc horC hA hB hcov (hint.symm ▸ hGc)
    (hint.symm ▸ ⟨g₀, hg₀, hg₀b⟩)
    (fun x hx hxb => by
      obtain ⟨Φ, hxΦ, -, hΦ⟩ := hbch x (hint.subset hx)
        ((TopManifold.boundary_eq_other_of_other hMc).ge hxb)
      exact ⟨Φ, hxΦ, fun y hy => ⟨(hΦ y hy).1, (hΦ y hy).2.1⟩⟩)
    (fun x hx hxb => hich x (hint.subset hx) fun h =>
      hxb ((TopManifold.boundary_eq_other_of_other hMc).le h)) hcommG
  -- both sides come close to the trace
  obtain ⟨hgA, hgB⟩ : g₀ ∈ closure Aᶜ ∧ g₀ ∈ closure Bᶜ := by
    obtain ⟨Φ, hgΦ, -, hΦ⟩ := hbch g₀ hg₀ ((TopManifold.boundary_eq_other_of_other hMc).ge hg₀b)
    obtain ⟨W, -, hgW, hWΦ, -, -, -, -, hcl, -, -⟩ := exists_ball_chart IsInducing.subtypeVal
      (by
        rw [Subtype.range_coe_subtype]
        exact convex_halfSpace_ge (show IsLinearMap ℝ fun x : EuclideanSpace ℝ (Fin 3) => x 0 from
          ⟨fun _ _ => rfl, fun _ _ => rfl⟩) 0)
      (fun w hw t => by
        rw [Subtype.range_coe_subtype] at hw ⊢
        show 0 ≤ (w + vert t) 0
        have hw' : 0 ≤ w 0 := hw
        simpa [vert] using hw') Φ hgΦ (show g₀ ∈ A ∩ B from hint.symm.subset hg₀) fun y hy => by
        rw [mem_inter_iff, (hΦ y hy).1, (hΦ y hy).2.1, le_antisymm_iff]
        exact and_comm
    obtain ⟨h1, h2⟩ := hcl g₀ ⟨hgW, hint.symm.subset hg₀⟩
    exact ⟨closure_mono (fun y hy h => not_le.2 hy.2 ((hΦ y (hWΦ hy.1)).1.1 h)) h2,
      closure_mono (fun y hy h => not_le.2 hy.2 ((hΦ y (hWΦ hy.1)).2.1.1 h)) h1⟩
  -- the rim is a circle of the torus
  have htori : ∀ x ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) x ≃ₜ Circle × Circle) := by
    intro x hx
    let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    rw [← hbdC] at hx ⊢
    rw [(isPreconnected_range P.torus.continuous).connectedComponentIn hx]
    exact ⟨hemb.toHomeomorph.symm⟩
  have hcore : ∀ d : ℤ, d ≠ 0 → ¬ ContinuousMap.Nullhomotopic
      (⟨fun z => c ((z ^ d, 0), 0), hc.isOpenEmbedding.continuous.comp (by fun_prop)⟩ :
        C(Circle, M)) := by
    let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have hrim : ∀ z : Circle, c ((z, 0), 0) ∈ range P.torus := fun z =>
      hbdC ▸ (hc.mem_boundary _).2 (.inl rfl)
    choose r hr using hrim
    have hrc : Continuous r := hemb.continuous_iff.2
      ((hc.isOpenEmbedding.continuous.comp (by fun_prop : Continuous fun z : Circle =>
        (((z, (0 : I)) : Circle × I), (0 : ℝ)))).congr fun z => (hr z).symm)
    have hr2 : ∀ z, (r z).2 = 1 ∨ (r z).2 = Circle.exp π := fun z => by
      refine eq_one_or_eq_exp_pi ((htrace _).1 ?_)
      rw [hr]
      exact hint.subset (hcG.subset ⟨(z, 0), rfl⟩)
    have hconst : ∀ z, (r z).2 = (r 1).2 := fun z => by
      by_contra hne
      have hre : Continuous fun z => ((r z).2 : ℂ).re := by fun_prop
      obtain ⟨y, hy⟩ : (0 : ℝ) ∈ range fun z => ((r z).2 : ℂ).re := by
        rcases hr2 z with h | h <;> rcases hr2 1 with h' | h'
        · exact absurd (h.trans h'.symm) hne
        · exact intermediate_value_univ 1 z hre
            (by simp [h, h', Circle.coe_exp, Complex.exp_pi_mul_I])
        · exact intermediate_value_univ z 1 hre
            (by simp [h, h', Circle.coe_exp, Complex.exp_pi_mul_I])
        · exact absurd (h.trans h'.symm) hne
      simp only at hy
      rcases hr2 y with h | h <;> simp [h, Circle.coe_exp, Complex.exp_pi_mul_I] at hy
    have hη : Injective fun z => (r z).1 := fun a b h => by
      have hab : r a = r b := Prod.ext h ((hconst a).trans (hconst b).symm)
      have hcc := (hr a).symm.trans ((congrArg P.torus hab).trans (hr b))
      exact (Prod.mk.inj (Prod.mk.inj (hc.isOpenEmbedding.injective hcc)).1).1
    obtain ⟨η, hη'⟩ := exists_homeomorph_of_injective (by fun_prop) hη
    intro d hd hnull
    let zp : ℤ → C(Circle, Circle) := fun j => ⟨fun z => z ^ j, continuous_zpow j⟩
    let f : C(Circle, Circle) := (η : C(Circle, Circle)).comp (zp d)
    obtain ⟨j, hj, hfj⟩ : ∃ j : ℤ, j ≠ 0 ∧ f.Homotopic (zp j) := by
      refine ⟨Circle.degree f, ?_, Circle.homotopic_of_degree_eq (Circle.degree_zpow _).symm⟩
      rw [Circle.degree_comp, Circle.degree_zpow]
      rcases Circle.degree_homeomorph η with h | h <;> simp [h, hd]
    refine P.not_nullhomotopic_circle_zpow x₀ (hper x₀).1 hj (r 1).2 ?_
    obtain ⟨y, hy⟩ := hnull
    let k : C(Circle, M) :=
      ⟨fun u => P.torus (u, (r 1).2), P.torus.continuous.comp (by fun_prop)⟩
    refine ⟨y, (ContinuousMap.Homotopic.comp (.refl k) hfj.symm).trans ?_⟩
    rwa [show k.comp f = ⟨fun z => c ((z ^ d, 0), 0), hc.isOpenEmbedding.continuous.comp
      (by fun_prop)⟩ from ContinuousMap.ext fun z => show P.torus (η (z ^ d), (r 1).2) = c _ by
      rw [hη', ← hconst, Prod.mk.eta, hr]]
  -- the strand
  obtain ⟨k, ρσ, hρσ, hσ⟩ := P.exists_segment_homotopic x₀ hnum hg hb hM h₁ h₂ hflat (hinj x₀)
    (hper x₀).1 fun h hh => (hper x₀).2 _ (fun e0 => by simp at e0) h hh
  have harc : ∀ {A' : Set M}, A' ∩ Canon.manifoldBoundary 3 M ⊆ range (P.annulusMap k) →
      ∀ {a b : M} (η : Path a b), a ∈ range (fun p => c (p, 0)) →
        b ∈ range (fun p => c (p, 0)) → (∀ t, η t ∈ A' ∩ Canon.manifoldBoundary 3 M) →
        ∃ ρ : Path a b, (∀ t, ρ t ∈ range fun p => c (p, 0)) ∧ η.Homotopic ρ := by
    intro A' hA' a b η ha hb' hη
    choose l hl using fun t => hA' (hη t)
    have hψ : IsEmbedding (P.annulusMap k) :=
      ((P.annulusMap k).continuous.isClosedEmbedding (P.injective_annulusMap k)).isEmbedding
    have hfix : ∀ t, R (η t) = η t := fun t => by
      obtain ⟨q, hq⟩ := hbdC.ge (hη t).2
      rw [← hq, hR]
    have hend : ∀ t, η t ∈ range (fun p => c (p, 0)) → (l t).2 = 0 ∨ (l t).2 = 1 := fun t h => by
      rw [← P.annulusMap_mem_surface_iff hnum k, hl, hsurf, mem_preimage, hfix]
      exact hint.subset (hcG.subset h)
    let l' : Path (l 0) (l 1) :=
      ⟨⟨l, hψ.continuous_iff.2 (η.continuous.congr fun t => (hl t).symm)⟩, rfl, rfl⟩
    obtain ⟨ρ, hρ, hlρ⟩ := exists_homotopic_of_spanning (P.annulusMap k)
      (fun u i hi => (P.annulusMap_mem_surface_iff hnum k _).2 hi) hρσ hσ l'
      (hend 0 (η.source.symm ▸ ha)) (hend 1 (η.target.symm ▸ hb'))
    have e₀ : a = R (P.annulusMap k (l 0)) := by rw [hl, hfix, η.source]
    have e₁ : b = R (P.annulusMap k (l 1)) := by rw [hl, hfix, η.target]
    refine ⟨(ρ.map R.continuous).cast e₀ e₁, fun t => ?_, ?_⟩
    · rw [hcG, hint]
      exact hsurf.subset (hρ t)
    · have h := (hlρ.map R).pathCast e₀ e₁
      convert h using 1
      ext t
      show η t = R (P.annulusMap k (l t))
      rw [hl, hfix]
  obtain ⟨K, hK, hKd, hKT, hKcov⟩ := P.exists_isPreconnected_compl hnum k
  have hside : ∀ {A' : Set M}, K ⊆ A'ᶜ →
      A' ∩ Canon.manifoldBoundary 3 M ⊆ range (P.annulusMap k) := fun h y ⟨hy, hyb⟩ => by
    rw [← hbdC] at hyb
    exact (hKcov hyb).resolve_right fun hyK => h hyK hy
  have hg₀c : g₀ ∈ range fun p => c (p, 0) := hcG.symm.subset (hint.symm.subset hg₀)
  refine hGp ?_
  rw [← hint, ← hcG]
  rcases IsPreconnected.subset_or_subset hB.isOpen_compl hA.isOpen_compl
      (disjoint_left.2 fun y h1 h2 => (hcov.ge (mem_univ y)).elim h2 h1)
      (fun y hy => (em (y ∈ B)).elim (fun h => .inr fun hA' => disjoint_left.1 hKd hy (by
        obtain ⟨q, rfl⟩ := hKT hy
        rw [hsurf, mem_preimage, hR]
        exact hint.subset ⟨hA', h⟩)) .inl) hK with h | h
  · exact isBoundaryParallel_of_band hirr' hor3 htori hc hB hA ((union_comm _ _).trans hcov)
      ((inter_comm _ _).trans hcG.symm) hg₀c hgB hgA hcore (harc (hside h))
  · exact isBoundaryParallel_of_band hirr' hor3 htori hc hA hB hcov hcG.symm hg₀c hgA hgB hcore
      (harc (hside h))

end CyclicSurgery

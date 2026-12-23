/-
The sign of the product of the two top classes of the square of the Fermat surface.
-/
import Canon.Lemmas.AlgebraicTopology.BoxChain
import Canon.Lemmas.AlgebraicTopology.CupLocal
import Canon.Lemmas.CassonGordon.CyclicSurface.DedekindValue
import Canon.Lemmas.CassonGordon.Pairing.SquareEuclidean
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.SpherePointCocycle
import Canon.Lemmas.Manifold.SphereProductCupSquare

/-!
# The sign of the square of the Fermat surface

The top classes of the two factors are multiples of classes concentrated at a point of each
factor.  Their cup product is computed on a cube around the pair of points, where it is the
product of the values on two triangles, so the two top classes pair positively in the form of
the product orientation.  Hence the signature of the classes fixed by the action of weights
`(1, q)` is `-4 N² s(q, N)`, with no sign left open.

## Main results

* `Knot.CassonGordon.SquareSurface.selfPairing_topFst_topSnd_pos`.
* `Knot.CassonGordon.SquareSurface.signatureOn_fixedPart_chainOrientation`,
  `Knot.CassonGordon.SquareSurface.signatureOn_fixedPart_realOrientation`.
-/

open Set Function Module AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A continuous map of a normed space into a manifold, which sends only `c` to `x` and whose
derivative at `c` in the chart at `x` is a given isomorphism. -/
theorem exists_continuousMap_hasFDerivAt_extChartAt {F E M : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] (x : M) (L : F ≃L[ℝ] E) (c : F) :
    ∃ g : C(F, M), g c = x ∧ (∀ u, g u = x → u = c) ∧
      HasFDerivAt (fun u => extChartAt 𝓘(ℝ, E) x (g u)) (L : F →L[ℝ] E) c := by
  set e := chartAt E x with he
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x)
    (e.map_source (mem_chart_source E x))
  let f : E → E := fun w => (r ^ 2 / (r ^ 2 + ‖w‖ ^ 2)) • w
  have hf : ∀ w, e x + f w ∈ e.target := fun w => hball (by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hr (show 0 < r ^ 2 + ‖w‖ ^ 2 - r * ‖w‖ by
      nlinarith [sq_nonneg (r - ‖w‖), mul_pos hr hr])])
  have hn : DifferentiableAt ℝ (fun w : E => r ^ 2 + ‖w‖ ^ 2) 0 :=
    (differentiableAt_const (r ^ 2)).add (differentiableAt_id.norm_sq ℝ)
  have hz : (fun w : E => r ^ 2 + ‖w‖ ^ 2) 0 ≠ 0 := by simp [hr.ne']
  have hs : DifferentiableAt ℝ (fun w : E => r ^ 2 / (r ^ 2 + ‖w‖ ^ 2)) 0 :=
    by simpa only [div_eq_mul_inv] using (hn.fun_inv hz).const_mul (r ^ 2)
  have hfd : HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0 := by
    have h := hs.hasFDerivAt.smul (hasFDerivAt_id (0 : E))
    simp [hr.ne'] at h
    exact h
  have hfc : Continuous f :=
    (continuous_const.div (by fun_prop) fun w => by positivity).smul continuous_id
  let g : C(F, M) := ⟨fun u => e.symm (e x + f (L (u - c))),
    e.continuousOn_symm.comp_continuous
      (continuous_const.add (hfc.comp (L.continuous.comp (continuous_id.sub continuous_const))))
      fun u => hf _⟩
  refine ⟨g, ?_, fun u hu => ?_, ?_⟩
  · show e.symm (e x + f (L (c - c))) = x
    simp [f, e]
  · have h := congrArg e (show e.symm (e x + f (L (u - c))) = x from hu)
    rw [e.right_inv (hf _), add_eq_left, smul_eq_zero] at h
    rcases h with h | h
    · exact absurd h (by positivity)
    · exact sub_eq_zero.1 (L.injective (h.trans (map_zero L).symm))
  · have e1 : (fun u => extChartAt 𝓘(ℝ, E) x (g u)) = fun u => e x + f (L (u - c)) := by
      funext u
      show e (e.symm (e x + f (L (u - c)))) = _
      rw [e.right_inv (hf _)]
    rw [e1]
    have h1 : HasFDerivAt (fun u => L (u - c)) (L : F →L[ℝ] E) c :=
      L.hasFDerivAt.comp c ((hasFDerivAt_id c).sub_const c)
    have h2 : HasFDerivAt f (ContinuousLinearMap.id ℝ E) (L (c - c)) := by
      rw [sub_self, map_zero]
      exact hfd
    simpa using (h2.comp c h1).const_add (e x)

section Local

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

open Manifold.FlatTorus (cubeVertex)

/-- The first simplex of the cube, read through a map which only sends an interior point of it to
`y` and carries the standard basis to a positive frame there, represents the orientation. -/
theorem isLocalCycleAt_affineChain_cubeVertex_one {o : Orientation I M} {d : ℕ}
    (hd : finrank ℝ E = d) (g : C(EuclideanSpace ℝ (Fin d), M)) {p : EuclideanSpace ℝ (Fin d)}
    {y : M} (hy : g p = y) (hint : I.IsInteriorPoint y) (hgp : ∀ q, g q = y → q = p)
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] E)
    (hL : HasFDerivAt (fun q => extChartAt I y (g q))
      (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E) p)
    {t₀ : stdSimplex ℝ (Fin (d + 1))} (ht₀ : ∀ k, 0 < t₀ k)
    (h₀ : SingularSimplex.affine (cubeVertex (1 : Equiv.Perm (Fin d))) t₀ = p)
    (ho : (((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map L.toLinearEquiv).reindex
      (finCongr hd.symm)).orientation = o.toFun y) :
    IsLocalCycleAt o (affineChain g (cubeVertex (1 : Equiv.Perm (Fin d)))) y := by
  obtain ⟨B, hB1, hB2⟩ := Manifold.FlatTorus.exists_basis_cubeVertex (d := d) one_pos
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
    ((B.map L.toLinearEquiv).reindex (finCongr L.toLinearEquiv.finrank_eq) :
      Basis (Fin (finrank ℝ E)) ℝ E)
  have hbo : b.orientation = o.toFun y := by
    refine Eq.trans ?_ ho
    show ((B.map L.toLinearEquiv).reindex _).orientation = _
    rw [Basis.orientation_reindex, Basis.orientation_map, hB2, Basis.orientation_reindex,
      Basis.orientation_map]
    simp [Orientation.euclidean, Orientation.ofModel]
    rfl
  have hloc := isLocalCycleAt_single_affineSimplexOn_of_eq (o := o) hd
    (g := g) (D := Set.univ) g.continuous.continuousOn Filter.univ_mem hy hint
    (fun q _ h => hgp q h) L hL (cubeVertex 1) (fun _ => Set.mem_univ _) t₀ ht₀ h₀ b
    (fun i k hk => by
      show ((B.map L.toLinearEquiv).reindex _) i = _
      rw [Basis.reindex_apply, Basis.map_apply, hB1 _ k (by simpa using hk), one_smul]
      rfl)
    1 (Or.inl ⟨hbo, rfl⟩)
  exact hloc

/-- **Rational point cocycles.** -/
theorem IsLocalCycleAt.exists_ratCocycle_isVanishingOn_compl_singleton [T2Space M]
    [FiniteDimensional ℝ E]
    {o : Orientation I M} {d : ℕ} (hE : finrank ℝ E = d + 1) {z : singularChain M (d + 1)}
    {x : M} (hx : I.IsInteriorPoint x) (hz : IsLocalCycleAt o z x) :
    ∃ φ : singularCochain M ℚ (d + 1), singularCoboundary ℚ M ℚ (d + 1) φ = 0 ∧
      IsVanishingOn φ {x}ᶜ ∧ Finsupp.linearCombination ℤ φ z = 1 := by
  obtain ⟨ρ, hρ, hρx, hρz⟩ := hz.exists_cocycle_isVanishingOn_compl_singleton hE hx
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have h1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  refine ⟨π.toAddMonoidHom ∘ ρ, ?_, fun σ hσ => ?_, ?_⟩
  · rw [singularCoboundary_comp_addMonoidHom_ringChange ℝ ℚ, hρ]
    funext τ
    exact map_zero π
  · show π (ρ σ) = 0
    rw [hρx σ hσ, map_zero]
  · rw [linearCombination_comp_addMonoidHom, hρz]
    exact h1

end Local

end Manifold

namespace Knot.CassonGordon.SquareSurface

open CyclicSurface
open Manifold.FlatTorus (cubeVertex cubeCentre)

/-- The plane. -/
private abbrev R2 := EuclideanSpace ℝ (Fin 2)
/-- Euclidean four-space. -/
private abbrev R4 := EuclideanSpace ℝ (Fin 4)

variable {N : ℕ} [NeZero N] [Fact (1 < N)] {b : ZMod N}

/-- The projection of the square to the first factor. -/
abbrev fstMap : C(SquareSurface N b, CyclicSurface N) :=
  ⟨Prod.fst, continuous_fst (X := CyclicSurface N) (Y := CyclicSurface N)⟩

/-- The projection of the square to the second factor. -/
abbrev sndMap : C(SquareSurface N b, CyclicSurface N) :=
  ⟨Prod.snd, continuous_snd (X := CyclicSurface N) (Y := CyclicSurface N)⟩

/-- The plane as the complex line, with the standard basis going to `(1, i)`. -/
def planeEquiv : R2 ≃L[ℝ] ℂ :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.equiv lineBasis
    (finCongr Complex.finrank_real_complex.symm)).toContinuousLinearEquiv

/-- The first two coordinates. -/
def leftCoord : R4 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q 0, q 1]
      map_add' := fun q q' => by ext i; fin_cases i <;> simp
      map_smul' := fun r q => by ext i; fin_cases i <;> simp }

/-- The last two coordinates. -/
def rightCoord : R4 →L[ℝ] R2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q 2, q 3]
      map_add' := fun q q' => by ext i; fin_cases i <;> simp
      map_smul' := fun r q => by ext i; fin_cases i <;> simp }

/-- **The two top classes pair positively.** -/
theorem selfPairing_topFst_topSnd_pos :
    0 < Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := b))
      (rfl : 2 + 2 = 4) topFst topSnd := by
  classical
  set hO := isOrientation_chainOrientation (N := N) (b := b)
  let x : CyclicSurface N := lastVertex 0
  have hd2 : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hd4 : finrank ℝ (ℂ × ℂ) = 4 := by rw [finrank_prod, hd2]
  have hx : 𝓘(ℝ, ℂ).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace
    (CyclicSurface.orientation (N := N)) (n := 2) hd2
  obtain ⟨φ, hφ, hφx, hφμ⟩ :=
    Manifold.IsLocalCycleAt.exists_ratCocycle_isVanishingOn_compl_singleton (d := 1) hd2 hx
      (hμ.2.2 x hx)
  -- its real cochain
  set ρ := realCochain φ with hρdef
  have hρ : singularCoboundary ℝ (CyclicSurface N) ℝ 2 ρ = 0 := by
    rw [hρdef, realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ, hφ]
    funext τ
    simp
  have hρx : IsVanishingOn ρ {x}ᶜ := fun σ hσ => by
    show ((φ σ : ℚ) : ℝ) = 0
    rw [hφx σ hσ, Rat.cast_zero]
  have hρμ : Finsupp.linearCombination ℤ ρ μ = 1 := by
    rw [hρdef, realCochain, linearCombination_comp_addMonoidHom, hφμ]
    simp
  -- the value on a triangle around the point
  have hval : ∀ (g : C(R2, CyclicSurface N)) (c : R2), g c = x → (∀ u, g u = x → u = c) →
      HasFDerivAt (fun u => extChartAt 𝓘(ℝ, ℂ) x (g u)) (planeEquiv : R2 →L[ℝ] ℂ) c →
      0 < c 1 → c 1 < c 0 → c 0 < 1 →
      ρ (SingularSimplex.affineSimplex g ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) = 1 := by
    intro g c hgc hg hL h0 h1 h2
    obtain ⟨t, ht, ht'⟩ := exists_pos_affine_triangle_eq h0 h1 h2
    have hv : cubeVertex (1 : Equiv.Perm (Fin 2)) = ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] := by
      have h1 : ∀ i : Fin 2, (1 : Equiv.Perm (Fin 2)).symm i = i := fun _ => rfl
      funext k
      fin_cases k <;> ext j <;> fin_cases j <;> simp [h1, Manifold.FlatTorus.cubeVertex_apply]
    have ho : ((((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
        planeEquiv.toLinearEquiv).reindex (finCongr hd2.symm)).orientation) =
        (CyclicSurface.orientation (N := N)).toFun x := by
      rw [orientation_apply]
      refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
      simp [planeEquiv]
    have hloc := Manifold.isLocalCycleAt_affineChain_cubeVertex_one
      (o := CyclicSurface.orientation (N := N)) hd2 g hgc hx hg planeEquiv hL ht
      (hv.symm ▸ ht') ho
    have h := (Manifold.IsLocalCycleAt.homologousRel hd2 hx hloc
      (hμ.2.2 x hx)).linearCombination_eq hρx hρ
    rw [hρμ, affineChain, Finsupp.linearCombination_single, one_smul, hv] at h
    exact h
  obtain ⟨g₁, hg₁c, hg₁, hg₁d⟩ := Manifold.exists_continuousMap_hasFDerivAt_extChartAt x
    planeEquiv (!₂[4 / 5, 3 / 5] : R2)
  obtain ⟨g₂, hg₂c, hg₂, hg₂d⟩ := Manifold.exists_continuousMap_hasFDerivAt_extChartAt x
    planeEquiv (!₂[2 / 5, 1 / 5] : R2)
  let g : C(R4, SquareSurface N b) :=
    ⟨fun q => (g₁ (leftCoord q), g₂ (rightCoord q)),
      ((g₁.continuous.comp leftCoord.continuous).prodMk
        (g₂.continuous.comp rightCoord.continuous) :)⟩
  let y : SquareSurface N b := (x, x)
  have hl : leftCoord (cubeCentre 4) = !₂[4 / 5, 3 / 5] := by
    ext i
    fin_cases i <;> simp [leftCoord, Manifold.FlatTorus.cubeCentre_apply] <;> norm_num
  have hr : rightCoord (cubeCentre 4) = !₂[2 / 5, 1 / 5] := by
    ext i
    fin_cases i <;> simp [rightCoord, Manifold.FlatTorus.cubeCentre_apply] <;> norm_num
  have hgc : g (cubeCentre 4) = y := by
    show (g₁ (leftCoord _), g₂ (rightCoord _)) = (x, x)
    rw [hl, hr, hg₁c, hg₂c]
  have hg : ∀ q, g q = y → q = cubeCentre 4 := fun q hq => by
    have e1 := (hg₁ _ (congrArg Prod.fst hq)).trans hl.symm
    have e2 := (hg₂ _ (congrArg Prod.snd hq)).trans hr.symm
    have a0 : q 0 = cubeCentre 4 0 := congrArg (fun v : R2 => v 0) e1
    have a1 : q 1 = cubeCentre 4 1 := congrArg (fun v : R2 => v 1) e1
    have a2 : q 2 = cubeCentre 4 2 := congrArg (fun v : R2 => v 0) e2
    have a3 : q 3 = cubeCentre 4 3 := congrArg (fun v : R2 => v 1) e2
    ext i
    fin_cases i
    exacts [a0, a1, a2, a3]
  -- the fundamental cycle is the cube near the point
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO isCompact_univ
  have hzc : singularChainBoundary (SquareSurface N b) 4 z = 0 := by
    have h : singularChainBoundary (SquareSurface N b) 4 z ∈
      singularChainsIn (SquareSurface N b) (univ : Set (SquareSurface N b))ᶜ (4 - 1) := hz.1
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) h h
  let B : Basis (Fin (finrank ℝ (ℂ × ℂ))) ℝ (ℂ × ℂ) :=
    (lineBasis.prod lineBasis).reindex (_root_.Orientation.finSumFinrankEquiv ℝ ℂ ℂ)
  let L : R4 ≃L[ℝ] ℂ × ℂ :=
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv B
      (finCongr hd4.symm)).toContinuousLinearEquiv
  have hLe : (L : R4 →L[ℝ] ℂ × ℂ) = ((planeEquiv : R2 →L[ℝ] ℂ).comp leftCoord).prod
      ((planeEquiv : R2 →L[ℝ] ℂ).comp rightCoord) := by
    refine ContinuousLinearMap.coe_injective
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun k => ?_)
    obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective k
    show L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (finSumFinEquiv u)) =
      (planeEquiv (leftCoord ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (finSumFinEquiv u))),
        planeEquiv (rightCoord ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (finSumFinEquiv u))))
    have hu : finCongr hd4.symm (finSumFinEquiv u) =
        _root_.Orientation.finSumFinrankEquiv ℝ ℂ ℂ
          (u.map (finCongr hd2.symm) (finCongr hd2.symm)) := by
      apply Fin.ext
      rcases u with i | i
      · rfl
      · show 2 + (i : ℕ) = finrank ℝ ℂ + i
        rw [hd2]
    have h4 : L ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (finSumFinEquiv u)) =
        B (finCongr hd4.symm (finSumFinEquiv u)) :=
      Basis.equiv_apply _ _ _ _
    rw [h4, hu, Basis.reindex_apply, Equiv.symm_apply_apply]
    have h2 : ∀ i, planeEquiv ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) =
        lineBasis (finCongr hd2.symm i) := fun i => Basis.equiv_apply _ _ _ _
    have hcl : ∀ i : Fin 2, leftCoord ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (Fin.castAdd 2 i)) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i ∧
        rightCoord ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Fin.castAdd 2 i)) = 0 ∧
        rightCoord ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Fin.natAdd 2 i)) =
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i ∧
        leftCoord ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Fin.natAdd 2 i)) = 0 := by
      intro i
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext j <;> fin_cases i <;> fin_cases j <;>
        simp [leftCoord, rightCoord]
    cases u with
    | inl i =>
      rw [finSumFinEquiv_apply_left, (hcl i).1, (hcl i).2.1, h2, map_zero]
      simp
    | inr i =>
      rw [finSumFinEquiv_apply_right, (hcl i).2.2.1, (hcl i).2.2.2, h2, map_zero]
      simp
  have hL : HasFDerivAt (fun q => extChartAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) y (g q))
      (L : R4 →L[ℝ] ℂ × ℂ) (cubeCentre 4) := by
    rw [hLe]
    refine HasFDerivAt.prodMk ?_ ?_
    · exact (hl ▸ hg₁d).comp (cubeCentre 4) leftCoord.hasFDerivAt
    · exact (hr ▸ hg₂d).comp (cubeCentre 4) rightCoord.hasFDerivAt
  have hyint : (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)).IsInteriorPoint y :=
    BoundarylessManifold.isInteriorPoint
  have ho : (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map L.toLinearEquiv).reindex
      (finCongr hd4.symm)).orientation = (orientation (N := N) (b := b)).toFun y := by
    rw [show (orientation (N := N) (b := b)).toFun y =
        _root_.Orientation.prod (E := ℂ) (F := ℂ) lineOrientation lineOrientation from
      (Manifold.Orientation.prod_toFun (CyclicSurface.orientation (N := N))
        (CyclicSurface.orientation (N := N)) y).trans
        (congrArg₂ (_root_.Orientation.prod (E := ℂ) (F := ℂ)) (orientation_apply _)
          (orientation_apply _)),
      lineOrientation, _root_.Orientation.prod_basis_orientation]
    refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
    simp [L, B]
  have hloc := Manifold.isLocalCycleAt_affineChain_cubeVertex_one
    (o := orientation (N := N) (b := b)) hd4 g hgc hyint hg L hL
    (t₀ := stdSimplex.barycenter)
    (fun k => lt_of_lt_of_eq (by positivity)
      (stdSimplex.barycenter_apply (𝕜 := ℝ) (X := Fin (4 + 1)) k).symm)
    Manifold.FlatTorus.affine_cubeVertex_one_barycenter ho
  have hzbox : HomologousRel {y}ᶜ z (boxChain g) :=
    HomologousRel.trans (Manifold.IsLocalCycleAt.homologousRel hd4 hyint (hz.2 y trivial) hloc)
      (homologousRel_boxChain g hg).symm
  -- the value
  let α : singularCochain (SquareSurface N b) ℝ 2 := singularCochainMap ℝ ℝ 2 fstMap ρ
  let β : singularCochain (SquareSurface N b) ℝ 2 := singularCochainMap ℝ ℝ 2 sndMap ρ
  have hA : IsOpen ((fstMap (N := N) (b := b)) ⁻¹' {x}ᶜ) :=
    isOpen_compl_singleton.preimage (fstMap (N := N) (b := b)).continuous
  have hB : IsOpen ((sndMap (N := N) (b := b)) ⁻¹' {x}ᶜ) :=
    isOpen_compl_singleton.preimage (sndMap (N := N) (b := b)).continuous
  have hAB : ({y}ᶜ : Set (SquareSurface N b)) ⊆
      (fstMap (N := N) (b := b)) ⁻¹' {x}ᶜ ∪ (sndMap (N := N) (b := b)) ⁻¹' {x}ᶜ := by
    intro p hp
    by_contra hcon
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, not_or,
      not_not] at hcon
    exact hp (Prod.ext hcon.1 hcon.2)
  have hα : singularCoboundary ℝ (SquareSurface N b) ℝ 2 α = 0 := by
    rw [← singularCochainMap_singularCoboundary, hρ, map_zero]
  have hβ : singularCoboundary ℝ (SquareSurface N b) ℝ 2 β = 0 := by
    rw [← singularCochainMap_singularCoboundary, hρ, map_zero]
  have hlq : ∀ q, leftCoord q = !₂[q 0, q 1] := fun q => rfl
  have hrq : ∀ q, rightCoord q = !₂[q 2, q 3] := fun q => rfl
  have hbox := singularChainBoundary_boxChain_mem g
    (A := (fstMap (N := N) (b := b)) ⁻¹' {x}ᶜ) (B := (sndMap (N := N) (b := b)) ⁻¹' {x}ᶜ)
    (fun q hq h => by
      have e := hg₁ _ h
      have h0 : q 0 = 4 / 5 := congrArg (fun v : R2 => v 0) e
      have h1 : q 1 = 3 / 5 := congrArg (fun v : R2 => v 1) e
      rw [h0, h1] at hq
      norm_num at hq)
    (fun q hq h => by
      have e := hg₂ _ h
      have h0 : q 2 = 2 / 5 := congrArg (fun v : R2 => v 0) e
      have h1 : q 3 = 1 / 5 := congrArg (fun v : R2 => v 1) e
      rw [h0, h1] at hq
      norm_num at hq)
  have hab : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 α β) z = 1 := by
    rw [(linearCombination_cochainCup_eq_of_homologousRel hA hB hAB hα hβ
      (hρx.singularCochainMap ℝ fstMap) (hρx.singularCochainMap ℝ sndMap)
      (by rw [hzc]; exact Submodule.zero_mem _) hbox hzbox).1,
      (linearCombination_cochainCup_boxChain g fstMap sndMap g₁ g₂ (fun q => rfl) (fun q => rfl)
        hg₁ hg₂ hρx hρx).1,
      hval g₁ _ hg₁c hg₁ hg₁d (by norm_num) (by norm_num) (by norm_num),
      hval g₂ _ hg₂c hg₂ hg₂d (by norm_num) (by norm_num) (by norm_num), mul_one]
  let φ₁ : singularCochain (SquareSurface N b) ℚ 2 := singularCochainMap ℚ ℚ 2 fstMap φ
  let φ₂ : singularCochain (SquareSurface N b) ℚ 2 := singularCochainMap ℚ ℚ 2 sndMap φ
  have habQ : Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 φ₁ φ₂) z = 1 := by
    have hcast : (realCochain (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 φ₁ φ₂) :
        singularCochain (SquareSurface N b) ℝ 4) =
        cochainCupAux (LinearMap.mul ℝ ℝ) 2 2 4 α β := by
      funext σ
      simp [realCochain, cochainCupAux_apply, φ₁, φ₂, α, β, ρ, singularCochainMap_apply]
    have h : Finsupp.linearCombination ℤ
        (realCochain (cochainCupAux (LinearMap.mul ℚ ℚ) 2 2 4 φ₁ φ₂)) z = 1 := by
      rw [hcast]
      exact hab
    rw [realCochain, linearCombination_comp_addMonoidHom] at h
    exact (Rat.cast_inj (α := ℝ)).1 (by simpa using h)
  have hmem : φ ∈ singularCocyclesB ℚ (CyclicSurface N) ℚ 2 := mem_singularCocycles_iff.2 hφ
  have hmap : ∀ f : C(SquareSurface N b, CyclicSurface N),
      singularCochainMap ℚ ℚ 2 f φ ∈ singularCocyclesB ℚ (SquareSurface N b) ℚ 2 := fun f =>
    mem_singularCocycles_iff.2 (by rw [← singularCochainMap_singularCoboundary, hφ, map_zero])
  have hone : Oriented.selfPairing hO (rfl : 2 + 2 = 4)
      (singularCohomologyB.map ℚ ℚ 2 fstMap (cocycleClass hmem))
      (singularCohomologyB.map ℚ ℚ 2 sndMap (cocycleClass hmem)) = 1 := by
    show Oriented.selfPairing hO (rfl : 2 + 2 = 4) (cocycleClass (hmap fstMap))
      (cocycleClass (hmap sndMap)) = 1
    rw [Oriented.selfPairing_mk_eq hO rfl (hmap _) (hmap _) isCompact_univ
      (fun σ hσ => by
        rw [compl_univ] at hσ
        exact (hσ (stdSimplex.vertex 0)).elim) hz]
    exact habQ
  rw [eq_totalDegree_smul_topClass (cocycleClass hmem), map_smul, map_smul, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hone
  set κ := Oriented.selfPairing hO (rfl : 2 + 2 = 4) (topFst (N := N) (b := b)) topSnd with hκ
  change totalDegree (cocycleClass hmem) * (totalDegree (cocycleClass hmem) * κ) = 1 at hone
  nlinarith [sq_nonneg (totalDegree (cocycleClass hmem))]

/-- **The weighted signatures**, for the complex orientations. -/
theorem signatureOn_weighted (w : MonoidAlgebra ℚ (Multiplicative (ZMod N)))
    (hw : w.mapDomain (·⁻¹) = w) :
    ((Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := b))
        (rfl : 2 + 2 = 4)).weighted
      (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N b) 2) w).signatureOn ⊤ =
      ∑ i, ∑ i', (SignType.sign (characterValue w (i + b * i')) : SignType) *
        (eigenSignature i * eigenSignature i') := by
  obtain ⟨κ, -, hfs, h⟩ := exists_signatureOn_weighted_of_formula (N := N) (b := b)
  have hpos : (0 : ℚ) < κ := hfs ▸ selfPairing_topFst_topSnd_pos
  rw [h w hw, sign_pos (Rat.cast_pos.2 hpos), SignType.coe_one, one_mul]

/-- **The invariant signature is `-4 N² s(q, N)`.** -/
theorem signatureOn_fixedPart_chainOrientation (q : ℤ) :
    (((Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := (q : ZMod N)))
        (rfl : 2 + 2 = 4)).signatureOn
      (LinearMap.BilinForm.fixedPart (⊤ : Subgroup (Multiplicative (ZMod N)))
        (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N (q : ZMod N)) 2)) : ℤ) : ℚ) =
      -(4 * (N : ℚ) ^ 2 * dedekindSum q N) ∧
    (Oriented.selfPairing (isOrientation_chainOrientation (N := N) (b := (q : ZMod N)))
        (rfl : 2 + 2 = 4)).signatureOn ⊤ = 0 := by
  simpa using fixedPart_signature_of_weighted (ε := 1) (N := N) q
    fun w hw => (signatureOn_weighted w hw).trans (one_mul _).symm

/-- **The invariant signature in real coordinates.** -/
theorem signatureOn_fixedPart_realOrientation (q : ℤ) :
    (((Oriented.selfPairing (isOrientation_realOrientation (N := N) (b := (q : ZMod N)))
        (k := 2) rfl).signatureOn
      (LinearMap.BilinForm.fixedPart (⊤ : Subgroup (Multiplicative (ZMod N)))
        (cohomologyRep (Multiplicative (ZMod N)) (SquareSurface N (q : ZMod N)) 2)) : ℤ) : ℚ) =
      -(4 * (N : ℚ) ^ 2 * dedekindSum q N) ∧
    (Oriented.selfPairing (isOrientation_realOrientation (N := N) (b := (q : ZMod N)))
        (k := 2) rfl).signatureOn ⊤ = 0 := by
  rw [selfPairing_realOrientation]
  exact signatureOn_fixedPart_chainOrientation q

end Knot.CassonGordon.SquareSurface

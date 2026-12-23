/-
The cut systems of a diagram with one basepoint through a generator.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Supplier
import Canon.Lemmas.Manifold.CircleExp
import Canon.Manifold.Orientation.ModelChange

/-!
# The cut systems of a diagram

The surface of a diagram, charted over the real plane and oriented by its complex structure, is
carried to the diagram by a positive diffeomorphism.  With one basepoint the circles of each family
give a cut system of it, and a generator gives a common tuple of the two systems once the upper
circles are renumbered.

## Main definitions

* `FloerAnalysis.PointedDiagram.target`: the surface of a diagram as a closed Riemann surface.
* `FloerAnalysis.MinusParity.circleCurve`: the curve of an embedded circle read through a
  diffeomorphism.

## Main results

* `FloerAnalysis.MinusParity.exists_systems`: the cut systems and the tuple of a generator.
-/

open Set Function Canon HeegaardFloer
open scoped Manifold ContDiff ComplexConjugate Real

noncomputable section

namespace FloerAnalysis

/-- The surface of a diagram as a closed Riemann surface. -/
abbrev PointedDiagram.target (D : PointedDiagram) : MinusParity.Target where
  Surface := D.Surface

namespace MinusParity

/-- A Riemann surface charted over the real plane, with the orientation of its complex
structure. -/
theorem exists_positive_model (C : Target) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (o : Canon.ManifoldOrientation (𝓡 2) F)
      (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface), IsPositive o e := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ C.Surface := SmoothEmbedding.isManifold_real _
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set ψ := L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ ψ.source := L.contDiff.contMDiff.contMDiffOn
  have hψ' : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target :=
    L.symm.contDiff.contMDiff.contMDiffOn
  have h : ∀ x : C.Surface, chartAt ℂ x x ∈ ψ.source := fun _ => mem_univ _
  have : IsManifold (𝓡 2) ∞ (Manifold.ModelChange ψ C.Surface h) :=
    Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' C.Surface h
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation C.Surface
  set o := Manifold.ModelChange.orientation (h := h) (hψ.of_le (by simp)) (hψ'.of_le (by simp)) oS
  let e := (Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) hψ hψ' C.Surface h).symm
  refine ⟨_, inferInstance, inferInstance, ‹_›, o.toOther, e, fun p u v huv => ?_⟩
  have hpres : Canon.IsOrientationPreserving o.toOther oS.toOther e :=
    (o.preserves_toOther_iff oS _).2 (Manifold.ModelChange.preserves_equiv_symm _ _ oS)
  obtain ⟨hd, hiff⟩ := hpres p
  set r := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have hframe : IsPositiveFrame (o.toOther.orient p) (![u, v] ∘ r) := by
    rw [← Module.Ray.someVector_ray (o.toOther.orient p), isPositiveFrame_rayOfNeZero]
    rw [area, AlternatingMap.domDomCongr_apply] at huv
    exact huv
  have := (hiff _).1 hframe
  rw [Manifold.Orientation.toOther_orient, hoS, Basis.isPositiveFrame_orientation,
    Module.Basis.det_reindex, Module.Basis.det_apply, Matrix.det_fin_two] at this
  simp only [Module.Basis.toMatrix_apply, Complex.coe_basisOneI_repr] at this
  set A := differential (𝓡 2) 𝓘(ℝ, ℂ) e p
  have h2 : 0 < (A u).re * (A v).im - (A v).re * (A u).im := this
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  linarith

section Curves

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {C : Target}

/-- The curve of an embedded circle read through a diffeomorphism. -/
def circleCurve (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface) {c : Circle → C.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) : SimpleClosedCurve (𝓡 2) F where
  toFun t := e.symm (c (Circle.exp (2 * π * t)))
  contMDiff_toFun := e.symm.contMDiff.comp ((hc.comp_circleExp (by simp)).1.comp
    (contDiff_const.mul contDiff_id).contMDiff)
  periodic t := by simp [mul_add, Circle.exp_add]
  injective_mod s t h := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.isEmbedding.injective (e.symm.injective h))
    exact ⟨-m, mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by push_cast; linarith)⟩
  immersion t h := by
    have := SmoothEmbedding.isManifold_real C.Surface
    obtain ⟨hs, -, hne, -⟩ := hc.comp_circleExp (n := ∞) (by simp)
    set g : ℝ → ℝ := fun t => 2 * π * t
    have hg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t ((2 * π) • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).const_smul (2 * π)).hasMFDerivAt
    have hd := (((e.symm.mdifferentiable (by simp) _).hasMFDerivAt).comp t
      (((hs.mdifferentiableAt (by simp)).hasMFDerivAt).comp t hg)).mfderiv
    rw [show (fun t : ℝ => e.symm (c (Circle.exp (2 * π * t)))) =
      ⇑e.symm ∘ ((c ∘ Circle.exp) ∘ g) from rfl, hd] at h
    have h1 := ((e.symm.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1
      (h.trans (map_zero _).symm)
    refine hne (g t) (ContinuousLinearMap.ext_ring ?_)
    set L := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (c ∘ Circle.exp) (g t)
    have h2 : (2 * π) • L (1 : ℝ) = 0 := (map_smul L (2 * π) (1 : ℝ)).symm.trans h1
    exact (smul_eq_zero.1 h2).resolve_left (by positivity)

omit [IsManifold (𝓡 2) ∞ F] in
/-- The curve runs over the circle. -/
theorem image_range_circleCurve (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface) {c : Circle → C.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    e '' (circleCurve e hc).range = range c := by
  rw [SimpleClosedCurve.range, ← range_comp,
    show ⇑e ∘ (circleCurve e hc).toFun = c ∘ fun t => Circle.exp (2 * π * t) from
      funext fun t => e.apply_symm_apply _]
  refine Surjective.range_comp (fun u => ?_) c
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  exact ⟨s / (2 * π), congrArg Circle.exp (mul_div_cancel₀ _ (by positivity))⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- The velocity of the curve is carried to a multiple of that of the circle. -/
theorem differential_velocity_circleCurve (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface)
    {c : Circle → C.Surface} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (t : ℝ) :
    differential (𝓡 2) 𝓘(ℝ, ℂ) e ((circleCurve e hc) t) ((circleCurve e hc).velocity t) =
      (2 * π) • HeegaardFloer.velocity c (Circle.exp (2 * π * t)) := by
  have := SmoothEmbedding.isManifold_real C.Surface
  have hs := (hc.comp_circleExp (n := ∞) (by simp)).1
  set g : ℝ → ℝ := fun t => 2 * π * t
  have hg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t ((2 * π) • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).const_smul (2 * π)).hasMFDerivAt
  have hd := (((hs.mdifferentiableAt (by simp)).hasMFDerivAt).comp t hg).mfderiv
  have hcurve : ⇑e ∘ (circleCurve e hc).toFun = (c ∘ Circle.exp) ∘ g :=
    funext fun t => e.apply_symm_apply _
  rw [← hcurve, mfderiv_comp t (e.mdifferentiable (by simp) _)
    ((circleCurve e hc).contMDiff_toFun.mdifferentiableAt (by simp))] at hd
  have hd1 := DFunLike.congr_fun hd (1 : ℝ)
  have hvel := RegionIndex.curveVelocity_comp_exp (hs.of_le (by simp)) (g t)
  rw [curveVelocity] at hvel
  refine hd1.trans ?_
  exact (map_smul (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (c ∘ Circle.exp) (g t)) (2 * π) (1 : ℝ)).trans
    (congrArg _ hvel)

omit [IsManifold (𝓡 2) ∞ F] in
/-- Circles whose velocities span are transverse curves. -/
theorem isTransverse_circleCurve (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ C.Surface)
    {c c' : Circle → C.Surface} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hc' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c')
    (h : ∀ s t, c s = c' t →
      (conj (HeegaardFloer.velocity c s) * HeegaardFloer.velocity c' t).im ≠ 0) :
    (circleCurve e hc).IsTransverse (circleCurve e hc') := by
  intro s t hst
  have hu := differential_velocity_circleCurve e hc s
  have hv := differential_velocity_circleCurve e hc' t
  rw [← hst] at hv
  have hne := h _ _ (e.symm.injective hst)
  set u := (circleCurve e hc).velocity s
  set v := (circleCurve e hc').velocity t
  set A := differential (𝓡 2) 𝓘(ℝ, ℂ) e ((circleCurve e hc) s)
  have hli : LinearIndependent ℝ ![u, v] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h0 := congrArg A hab
    rw [map_add, map_smul, map_smul, hu, hv, map_zero, smul_smul, smul_smul] at h0
    set p := HeegaardFloer.velocity c (Circle.exp (2 * π * s))
    set q := HeegaardFloer.velocity c' (Circle.exp (2 * π * t))
    have h1 := congrArg (fun z => (conj p * z).im) h0
    have h2 := congrArg (fun z => (conj q * z).im) h0
    simp only [Complex.real_smul, mul_add, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      Complex.zero_im] at h1 h2 hne
    have hb : b * (2 * π) * (p.re * q.im + -p.im * q.re) = 0 := by linear_combination h1
    have ha : a * (2 * π) * (p.re * q.im + -p.im * q.re) = 0 := by linear_combination -h2
    have hne' : p.re * q.im + -(p.im * q.re) ≠ 0 := by simpa using hne
    exact ⟨by simpa [Real.pi_ne_zero, hne'] using ha, by simpa [Real.pi_ne_zero, hne'] using hb⟩
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp)
  rwa [Matrix.range_cons_cons_empty] at htop

end Curves

/-- With one basepoint the complement of the circles of a family is connected. -/
theorem isConnected_compl_of_component {S : Type*} [TopologicalSpace S] {k : ℕ}
    [Subsingleton (Fin k)] {w : Fin k → S} (m : Fin k) {U : Set S} (hw : w m ∈ U)
    (h : ∀ p ∈ U, ∃! i, w i ∈ connectedComponentIn U p) : IsConnected U := by
  have hU : U = connectedComponentIn U (w m) := by
    refine Subset.antisymm (fun p hp => ?_) (connectedComponentIn_subset U _)
    obtain ⟨i, hi, -⟩ := h p hp
    rw [Subsingleton.elim i m] at hi
    rw [← connectedComponentIn_eq hi]
    exact mem_connectedComponentIn hp
  rw [hU]
  exact isConnected_connectedComponentIn_iff.2 hw

/-- **The cut systems of a diagram with one basepoint** through a generator. -/
theorem exists_systems (D : PointedDiagram) [Subsingleton (Fin D.k)] (m : Fin D.k)
    (x : D.Generator) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (o : Canon.ManifoldOrientation (𝓡 2) F)
      (e : F ≃ₘ⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ D.target.Surface) (σ : Equiv.Perm (Fin D.d))
      (α β : Fin D.d → SimpleClosedCurve (𝓡 2) F) (Z : Fin D.d → F),
      T2Space F ∧ CompactSpace F ∧ ConnectedSpace F ∧ IsPositive o e ∧
      IsTransversePair α β Z ∧
      (∀ i, range (D.lower i) = e '' (α i).range) ∧
      (∀ i, range (D.upper (σ i)) = e '' (β i).range) ∧
      x.1 = SymmetricProductSpace.mk (⇑e ∘ Z) := by
  obtain ⟨F, _, _, _, o, e, he⟩ := exists_positive_model D.target
  obtain ⟨Y, hY, hYx⟩ := x.2.1
  obtain ⟨Y', hY', hYx'⟩ := x.2.2
  obtain ⟨π₀, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hYx'.trans hYx.symm)
  let σ : Equiv.Perm (Fin D.d) := π₀
  have hτ : ∀ i, Y i ∈ range (D.upper (σ i)) := fun i => by
    rw [hπ]
    exact hY' (π₀ i)
  let α := fun i => circleCurve e (D.lower_isSmoothEmbedding i)
  let β := fun i => circleCurve e (D.upper_isSmoothEmbedding (σ i))
  have hα : ∀ i, e '' (α i).range = range (D.lower i) := fun i => image_range_circleCurve e _
  have hβ : ∀ i, e '' (β i).range = range (D.upper (σ i)) := fun i => image_range_circleCurve e _
  have hcut : ∀ (c : Fin D.d → SimpleClosedCurve (𝓡 2) F) (a : Fin D.d → Circle → D.Surface),
      (∀ i, e '' (c i).range = range (a i)) →
      (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) →
      D.w m ∈ (⋃ i, range (a i))ᶜ →
      (∀ p ∈ (⋃ i, range (a i))ᶜ, ∃! i, D.w i ∈ connectedComponentIn (⋃ i, range (a i))ᶜ p) →
      IsCutSystem c := by
    intro c a hc hd hw hcomp
    refine ⟨fun i j hij => ?_, ?_⟩
    · have : Disjoint (range (a i)) (range (a j)) := hd hij
      rw [← hc i, ← hc j] at this
      exact (Set.disjoint_image_iff e.injective).1 this
    · have hU := isConnected_compl_of_component m hw hcomp
      have heq : (⋃ i, (c i).range)ᶜ = ⇑e.symm '' (⋃ i, range (a i))ᶜ := by
        rw [Set.image_compl_eq (show Bijective ⇑e.symm from e.symm.bijective), image_iUnion]
        refine congrArg _ (iUnion_congr fun i => ?_)
        rw [← hc i, ← image_comp]
        simp
      rw [heq]
      exact hU.image _ e.symm.continuous.continuousOn
  have hws := D.w_notMem m
  simp only [mem_union, not_or] at hws
  have hUσ : (⋃ i, range (D.upper (σ i))) = ⋃ j, range (D.upper j) :=
    σ.surjective.iUnion_comp fun j => range (D.upper j)
  refine ⟨F, _, _, ‹_›, o, e, σ, α, β, ⇑e.symm ∘ Y, e.toHomeomorph.symm.t2Space,
    e.toHomeomorph.symm.compactSpace, e.toHomeomorph.symm.surjective.connectedSpace
      e.toHomeomorph.symm.continuous, he,
    ⟨hcut α _ hα D.lower_disjoint hws.1 D.lower_component, ?_,
      fun i j => isTransverse_circleCurve e _ _ (D.transverse i (σ j)), fun i => ⟨?_, ?_⟩⟩,
    fun i => (hα i).symm, fun i => (hβ i).symm, ?_⟩
  · exact hcut β _ hβ (fun i j hij => D.upper_disjoint (σ.injective.ne hij))
      (by rw [hUσ]; exact hws.2) (by rw [hUσ]; exact D.upper_component)
  · obtain ⟨q, hq, hqe⟩ : Y i ∈ e '' (α i).range := by rw [hα i]; exact hY i
    simpa [← hqe] using hq
  · obtain ⟨q, hq, hqe⟩ : Y i ∈ e '' (β i).range := by rw [hβ i]; exact hτ i
    simpa [← hqe] using hq
  · rw [← hYx]
    exact congrArg _ (funext fun i => (e.apply_symm_apply _).symm)

end MinusParity

end FloerAnalysis

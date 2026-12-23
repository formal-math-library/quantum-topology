/-
Almost complex structures of four-manifolds, deformed to orthogonal ones.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.FinitePairs
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Interpolation
import Canon.Lemmas.FloerAnalysis.SpinCFour.Spinors.Nearest

/-!
# Orthogonal almost complex structures

The orthogonal almost complex structures that are nearest to those of a continuous family are a
continuous family.  A path joins each almost complex structure to the nearest orthogonal one.

## Main results

* `FloerAnalysis.IsAlmostComplexFamilyOn.exists_orthogonal`: a family is replaced by an orthogonal
  one, which is the same wherever it was orthogonal.
* `FloerAnalysis.IsAlmostComplexFamilyOn.exists_homotopy_orthogonal`: a structure is joined to an
  orthogonal one.
* `FloerAnalysis.AlmostComplexPair.exists_homologous_orthogonal`: a pair is homologous to an
  orthogonal one.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Bundle Set Module

noncomputable section

namespace FloerAnalysis

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
  (g : ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : X => TangentSpace (𝓡∂ 4) x))
  {oX : Manifold.Orientation (𝓡∂ 4) X} {U : Set X}

/-- The nearest orthogonal structures of a family are a family. -/
theorem IsAlmostComplexFamilyOn.exists_isNearest
    {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hH : IsAlmostComplexFamilyOn oX U H) :
    ∃ H' : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      IsAlmostComplexFamilyOn oX U H' ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, IsNearest g oX x (H t x) (H' t x) := by
  choose! H' hH' using fun t (ht : t ∈ Icc (0 : ℝ) 1) x (hx : x ∈ U) =>
    IsNearest.exists_of g (hH.2 t ht x hx).1 (hH.2 t ht x hx).2
  refine ⟨H', .of_forall_exists fun x hx => ?_, hH'⟩
  obtain ⟨V, A, hV, hxV, hA⟩ := exists_isQuaternionFrame g oX x
  obtain ⟨c, hc, hcA⟩ := hA.exists_coord
  let m : ℝ × X → Fin 4 → ℍ[ℝ] := fun p l => c ⟨p.2, H p.1 p.2 (A p.2 (quaternionUnit l))⟩
  have hm : ∀ t, ∀ x ∈ V, ∀ l, H t x (A x (quaternionUnit l)) = A x (m (t, x) l) :=
    fun t x hx l => ((hcA x hx).1 _).symm
  have hmc : ContinuousOn (fun p => conjSum (m p)) (Icc 0 1 ×ˢ (U ∩ V)) := by
    refine continuousOn_finsetSum _ fun l _ => .mul ?_ continuousOn_const
    have h1 : ContinuousOn (fun p : ℝ × X =>
        (⟨p.2, A p.2 (quaternionUnit l)⟩ : TangentBundle (𝓡∂ 4) X)) (Icc 0 1 ×ˢ (U ∩ V)) :=
      hA.continuousOn.comp (f := fun p : ℝ × X => (p.2, quaternionUnit l)) (by fun_prop)
        fun p hp => ⟨hp.2.2, mem_univ _⟩
    exact hc.comp (f := fun p : ℝ × X =>
      (⟨p.2, H p.1 p.2 (A p.2 (quaternionUnit l))⟩ : TangentBundle (𝓡∂ 4) X))
      (hH.1.comp (continuousOn_fst.prodMk h1) fun p hp => ⟨hp.1, hp.2.1⟩) fun p hp => hp.2.2
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U ∩ V, conjSum (m (t, x)) ≠ 0 := fun t ht x hx =>
    hA.conjSum_ne_zero hx.2 (hm t x hx.2) (hH.2 t ht x hx.1).1 (hH.2 t ht x hx.1).2
  exact ⟨V, hV, hxV, (hA.isAlmostComplexFamilyOn inter_subset_right
    ((hmc.norm.inv₀ fun p hp => norm_ne_zero_iff.2 (h0 _ hp.1 _ hp.2)).smul hmc)
    (fun t ht x hx => mul_self_of_re_eq_zero
      (hA.re_conjSum hx.2 (hm t x hx.2) (hH.2 t ht x hx.1).1) (h0 t ht x hx))
    fun t ht x hx => (hA.isNearest_iff hx.2 (hm t x hx.2) (hH.2 t ht x hx.1).1
      (hH.2 t ht x hx.1).2).1 (hH' t ht x hx.1)).1⟩

/-- **Orthogonal families.** A family of almost complex structures has an orthogonal family beside
it, which agrees with it wherever it is orthogonal itself. -/
theorem IsAlmostComplexFamilyOn.exists_orthogonal
    {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hH : IsAlmostComplexFamilyOn oX U H) :
    ∃ H' : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      IsAlmostComplexFamilyOn oX U H' ∧ (∀ t ∈ Icc (0 : ℝ) 1, IsOrthogonalOn g U (H' t)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U,
          (∀ v w, g.inner x (H t x v) (H t x w) = g.inner x v w) → H' t x = H t x := by
  obtain ⟨H', h, hH'⟩ := hH.exists_isNearest g
  exact ⟨H', h, fun t ht x hx => (hH' t ht x hx).1.2.2, fun t ht x hx hg =>
    (hH' t ht x hx).eq_self ⟨(hH.2 t ht x hx).1, (hH.2 t ht x hx).2, hg⟩⟩

/-- **A structure is joined to an orthogonal one.** -/
theorem IsAlmostComplexFamilyOn.exists_homotopy_orthogonal
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hJ : IsAlmostComplexFamilyOn oX U fun _ => J) :
    ∃ H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x,
      IsAlmostComplexFamilyOn oX U H ∧ IsOrthogonalOn g U (H 1) ∧ ∀ x ∈ U, H 0 x = J x := by
  have h01 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨K, hK, hJK⟩ := hJ.exists_isNearest g
  obtain ⟨H, hH, h⟩ := hJ.exists_path (hK.reparam (τ := fun _ => 0) continuousOn_const
    fun _ _ _ _ => h01) fun x hx =>
      (hJK 0 h01 x hx).trace_comp_neg (hJ.2 0 h01 x hx).1 (hJ.2 0 h01 x hx).2
  exact ⟨H, hH, fun x hx => by simpa only [(h x hx).2] using (hJK 0 h01 x hx).1.2.2,
    fun x hx => (h x hx).1⟩

/-- **A pair is homologous to an orthogonal one.** -/
theorem AlmostComplexPair.exists_homologous_orthogonal [CompactSpace X] [T2Space X]
    (S : AlmostComplexPair oX) :
    ∃ S' : AlmostComplexPair oX, S.Homologous S' ∧
      IsOrthogonalOn g (S'.punctures : Set X)ᶜ S'.J := by
  classical
  obtain ⟨H, hH, hg, h0⟩ := S.isAlmostComplex.exists_homotopy_orthogonal g
  let J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x := fun x =>
    if x ∈ S.punctures then 0 else H 1 x
  have hJ : ∀ x ∉ S.punctures, J x = H 1 x := fun x hx => if_neg hx
  refine ⟨⟨S.punctures, S.isInterior, J, fun p hp => if_pos hp, ?_⟩,
    homologous_of_finite S.punctures.finite_toSet (union_self _).le hH
      fun x hx => ⟨h0 x hx, (hJ x hx).symm⟩, fun x hx v w => ?_⟩
  · exact (hH.reparam (τ := fun _ => 1) continuousOn_const fun _ _ _ _ =>
      right_mem_Icc.2 zero_le_one).congr fun _ _ x hx => hJ x hx
  · change g.inner x (J x v) (J x w) = _
    rw [hJ x hx]
    exact hg x hx v w

end FloerAnalysis

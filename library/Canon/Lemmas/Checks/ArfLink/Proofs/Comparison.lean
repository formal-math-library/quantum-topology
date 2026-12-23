import Canon.Lemmas.Checks.ArfLink.Proofs.RangeSurface
import Canon.Lemmas.Checks.ArfLink.Proofs.SpaceSurface
import Canon.Lemmas.Checks.ArfLink.PushOff
import Canon.Lemmas.Checks.ArfLink.QuadraticForm
import Canon.Lemmas.Checks.ArfLink.SimpleCurves
import Canon.Lemmas.Checks.ArfLink.SurfaceImage
import Canon.Lemmas.Knot.CrowellMurasugi.SurfaceMatrixSize
import Canon.Lemmas.Knot.SphereSeifertForm.Surface
import Canon.Lemmas.Manifold.SphereInversion

/-!
# The Arf invariant of a link: two definitions

The Arf invariant of a link in `ℝ³` is defined by a Seifert matrix, and that of a link in a
3-manifold by the mod 2 linking numbers of the curves of a Seifert surface with their push-offs.
Both say the same of a link in `ℝ³` and its image in the 3-sphere.

## Main result

* `Checks.ArfLink.isArfInvariant_toSphere_iff`: the two definitions agree.
-/

open SeifertArf Set Metric Knot
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ArfLink

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {a : WithTop (ZMod 2)}

/-- **The quadratic form of a surface of the 3-sphere** that a chart shows in `ℝ³` is that of a
Seifert matrix of the surface of `ℝ³`. -/
theorem exists_equiv_isFormValue {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {f : S → EuclideanSpace ℝ (Fin 3)} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ f)
    (hF : IsSeifertMatrix.IsOrientedSurface L (range f) ν) {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrix.OnSurface (range f) ν A) :
    ∃ E : AlgebraicTopology.singularHomology (ZMod 2) 1 S ≃ₗ[ZMod 2] (Fin r → ZMod 2),
      ∀ (x : AlgebraicTopology.singularHomology (ZMod 2) 1 S) (c : ZMod 2),
        IsFormValue (fun x => Ψ (stereoInv (f x))) x c →
          Matrix.toQuadraticForm' (A.map (Int.cast : ℤ → ZMod 2)) (E x) = c := by
  obtain ⟨E, hE⟩ := exists_quadraticForm hF hA
  let φ : S ≃ₜ range f := hf.isEmbedding.toHomeomorph
  let H : AlgebraicTopology.singularHomology (ZMod 2) 1 S ≃ₗ[ZMod 2]
      AlgebraicTopology.singularHomology (ZMod 2) 1 (range f) :=
    .ofLinearMap (homologyMap (φ : C(S, range f))) (homologyMap (φ.symm : C(range f, S)))
      (by rw [← homologyMap_comp, ← homologyMap_id]; congr 1; ext x; simp)
      (by rw [← homologyMap_comp, ← homologyMap_id]; congr 1; ext x; simp)
  refine ⟨H.trans E, fun x c h => ?_⟩
  obtain ⟨C, D, ⟨hC, hinj, himm⟩, hint, hx, hD, hc⟩ := h
  have h1 : ContDiff ℝ ∞ fun t : ℝ => f (C (Circle.exp t)) :=
    (hf.contMDiff.comp (hC.comp contMDiff_circleExp)).contDiff
  have h2 : LinearMap.range (homologyMap ((φ : C(S, range f)).comp C)) =
      Submodule.span (ZMod 2) {H x} := by
    rw [homologyMap_comp, LinearMap.range_comp, hx, Submodule.map_span, image_singleton]
    rfl
  obtain ⟨ε, h3, h4⟩ := ((eventually_linkingParity_eq Ψ hf hF hC hinj himm hint hD).and
    (hE _ (H x) h1 h2)).exists
  exact h4.trans (h3.symm.trans hc)

/-- The Arf invariant given by a Seifert matrix is that of the quadratic form of a surface in the
3-sphere. -/
theorem isArfInvariant_toSphere (μ : Manifold.Orientation (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hn : 0 < n) (h : Knot.IsArfInvariant L a) :
    SeifertArf.IsArfInvariant
      (M := { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := μ }) L.toSphere
        a := by
  obtain ⟨r, A, ⟨F, ν, hF, hA⟩, rfl⟩ := h
  obtain ⟨_, _, o, hS⟩ := exists_isOrientedSeifertSurface hF
  have hr : range (fun x : F => x.1) = F := Subtype.range_coe
  rw [← hr] at hF hA
  have := hS.1
  have := hS.2.1
  have hb : ((𝓡∂ 2).boundary F).Nonempty := by
    obtain ⟨x, hx, -⟩ := hS.2.2.2.1.ge (L.apply_mem_carrier ⟨0, hn⟩ 0)
    exact ⟨x, hx⟩
  obtain ⟨E, hE⟩ := exists_equiv_isFormValue (.refl (𝓡 3) _ ∞) hS.2.2.1 hF hA
  let _ : Fintype (AlgebraicTopology.singularHomology (ZMod 2) 1 F) := .ofEquiv _ E.symm.toEquiv
  refine ⟨fun k => ⟨.refl _ _⟩, F, inferInstance, ‹_›, ‹_›, o, fun x => stereoInv x.1,
    inferInstance, (Matrix.toQuadraticForm' (A.map (Int.cast : ℤ → ZMod 2))).comp E, ?_,
    fun x => ?_, ?_⟩
  · exact (isOrientedSeifertSurface_comp_iff Manifold.isLocalDiffeomorph_stereoInv
      stereoInv_injective fun _ _ => rfl).2 hS
  · obtain ⟨C, hC, hint, hx⟩ := exists_simpleCurve_span o hb x
    obtain ⟨D, hD⟩ := exists_isNormalPushOff (.refl (𝓡 3) _ ∞) hS.2.2.1 hF hC.1 hint
    have h1 : IsFormValue (fun x : F => stereoInv x.1) x (linkingParity _ D) :=
      ⟨C, D, hC, hint, hx, hD, rfl⟩
    exact (hE x _ h1).symm ▸ h1
  · exact arfInvariant_eq_of_equiv E.toEquiv fun v => rfl

/-- The Arf invariant given by the quadratic form of a surface in the 3-sphere is that of a Seifert
matrix. -/
theorem isArfInvariant_of_toSphere (μ : Manifold.Orientation (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hn : 0 < n)
    (h : SeifertArf.IsArfInvariant
      (M := { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := μ }) L.toSphere
        a) : Knot.IsArfInvariant L a := by
  obtain ⟨-, S, _, _, _, o, e, _, q, hS, hq, rfl⟩ := h
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨spherePole⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨p, hp⟩ : ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, p ∉ range e :=
    (ne_univ_iff_exists_notMem _).1 (isSeifertSurface_range
      (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) hn hS).ne_univ
  obtain ⟨R, k, hdet, hR, hk⟩ := Link.exists_rotated_chart (L := L.toSphere) (q := p) fun h => by
    obtain ⟨x, -, rfl⟩ := hS.2.2.2.1.ge h
    exact hp (mem_range_self x)
  let Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := (Manifold.sphereDiffeomorph (n := 3) R).toEquiv
      contMDiff_toFun := (Manifold.sphereDiffeomorph (n := 3) R).contMDiff.of_le le_top
      contMDiff_invFun := (Manifold.sphereDiffeomorph (n := 3) R).symm.contMDiff.of_le le_top }
  have hj : ∀ x, ∃ y, Ψ (stereoInv y) = e x := fun x => by
    obtain ⟨y, hy⟩ : Ψ.symm (e x) ∈ range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      refine fun h => hp ⟨x, Subtype.ext ?_⟩
      rw [← hR, ← Ψ.apply_symm_apply (e x), mem_singleton_iff.1 h]
      rfl
    exact ⟨y, by rw [hy, Ψ.apply_symm_apply]⟩
  choose f hf using hj
  obtain rfl : (fun x => Ψ (stereoInv (f x))) = e := funext hf
  have hS' : IsOrientedSeifertSurface k o f :=
    (isOrientedSeifertSurface_comp_iff (j := fun y => Ψ (stereoInv y))
      (fun x => (Manifold.isLocalDiffeomorph_stereoInv x).comp (𝓡 3) _ (Ψ.isLocalDiffeomorph _))
      (Ψ.injective.comp stereoInv_injective) fun i t => Subtype.ext (hk i t)).1 hS
  obtain ⟨ν, hF⟩ := exists_isOrientedSurface_range hn hS'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨g, hg⟩ := hF.1
  obtain ⟨A, hA⟩ := hF.exists_onSurface_of_isOfType hg
  obtain ⟨E, hE⟩ := exists_equiv_isFormValue Ψ hS'.2.2.1 hF hA
  have hiso : k.IsotopicB L :=
    Link.isotopic_toSphere_iff.1 (Link.isotopicB_toSphere_of_rotated_chart hdet hk).symm
  obtain ⟨hT, h1, h2, h3, h4, h5⟩ := hF
  exact ⟨_, A, exists_seifertSurface_of_isotopic hiso hT h1 h2 h3 h4 h5 hA,
    (arfInvariant_eq_of_equiv E.toEquiv fun v => hE v _ (hq v)).symm⟩

/-- **The two definitions of the Arf invariant agree.**  A link in `ℝ³` has the Arf invariant `a`
by its Seifert matrices exactly when its image in the 3-sphere has it by the quadratic forms of its
Seifert surfaces. -/
theorem isArfInvariant_toSphere_iff (μ : Manifold.Orientation (𝓡 3)
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hn : 0 < n) :
    SeifertArf.IsArfInvariant
      (M := { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := μ }) L.toSphere
        a ↔ Knot.IsArfInvariant L a :=
  ⟨isArfInvariant_of_toSphere μ hn, isArfInvariant_toSphere μ hn⟩

end Checks.ArfLink

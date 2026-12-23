/-
The canonical correspondence of Euler structures and changes of the model space.
-/
import Canon.EulerStructure.Canonical
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The canonical correspondence in another model

Let a space `M` without boundary be a smooth manifold for two models `I` and `J` with the same
model vector space, the identity being smooth in both directions.  The differential of the
identity carries the relative vector fields for `I` to those for `J`, homologous fields to
homologous ones, and the canonical correspondence to itself.

* `SmoothEulerStructure.mfderiv_id_mfderiv_id`: the two differentials are inverse.
* `SmoothEulerStructure.IsRelativeVectorField.changeModel`,
  `SmoothEulerStructure.Homologous.changeModel`: the transport of fields.
* `TriangulationB.IsOfClass.changeModel`: the transport of `C¹` triangulations.
* `SmoothEulerStructure.IsCanonical.changeModel`: the transport of the correspondence.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ChartedSpace H' M] [IsManifold J 1 M]
  (h : ContMDiff I J 1 (id : M → M)) (h' : ContMDiff J I 1 (id : M → M))

include h h' in
omit [IsManifold I 1 M] [IsManifold J 1 M] in
/-- The differentials of the identity in the two directions are inverse to each other. -/
theorem mfderiv_id_mfderiv_id (x : M) (a : E) :
    (mfderiv I J (id : M → M) x (mfderiv J I (id : M → M) x a) : E) = a := by
  have hc := mfderiv_comp x (h.mdifferentiableAt one_ne_zero (x := id x))
    (h'.mdifferentiableAt one_ne_zero (x := x))
  rw [Function.comp_id, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc a).symm

include h h' in
omit [IsManifold I 1 M] [IsManifold J 1 M] in
/-- The differential of the identity is one to one. -/
theorem mfderiv_id_eq_zero {x : M} {a : E} (ha : (mfderiv I J (id : M → M) x a : E) = 0) :
    a = 0 :=
  (mfderiv_id_mfderiv_id h' h x a).symm.trans
    ((congrArg (mfderiv J I (id : M → M) x) ha).trans (map_zero _))

include h in
/-- The differential of the identity carries a continuous field to a continuous field. -/
theorem continuousOn_changeModel {Y : Type*} [TopologicalSpace Y] {s : Set Y} {p : Y → M}
    {F : ∀ q : Y, TangentSpace I (p q)}
    (hF : ContinuousOn (fun q => (⟨p q, F q⟩ : TangentBundle I M)) s) :
    ContinuousOn (fun q => (⟨p q, mfderiv I J (id : M → M) (p q) (F q)⟩ : TangentBundle J M)) s :=
  (h.continuous_tangentMap le_rfl).comp_continuousOn hF

include h' in
omit [IsManifold I 1 M] [IsManifold J 1 M] in
/-- A derivative for `J`, followed by the differential of the identity, is one for `I`. -/
theorem hasMFDerivWithinAt_changeModel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → M} {s : Set V} {y : V} {L : V →L[ℝ] E} (hL : HasMFDerivWithinAt 𝓘(ℝ, V) J g s y L) :
    HasMFDerivWithinAt 𝓘(ℝ, V) I g s y ((mfderiv J I (id : M → M) (g y)).comp L) :=
  (h'.mdifferentiableAt one_ne_zero (x := g y)).hasMFDerivAt.comp_hasMFDerivWithinAt y hL

include h h' in
/-- A triangulation of class `C¹` for the model `I` is one for the model `J`. -/
theorem _root_.TriangulationB.IsOfClass.changeModel {T : TriangulationB M}
    (hT : T.IsOfClass I 1) : T.IsOfClass J 1 := by
  refine ⟨hT.1, fun s hs => ?_⟩
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 s hs
  exact ⟨g, hg, h.comp_contMDiffOn hgc, fun y hy L hL a ha hsum hLa =>
    hinj y hy _ (hasMFDerivWithinAt_changeModel h' hL) a ha hsum
      ((congrArg (mfderiv J I (id : M → M) (g y)) hLa).trans (map_zero _))⟩

variable [BoundarylessManifold J M]

include h h' in
/-- The differential of the identity carries relative vector fields to relative vector
fields. -/
theorem IsRelativeVectorField.changeModel {v : ∀ x : M, TangentSpace I x}
    (hv : IsRelativeVectorField I v) :
    IsRelativeVectorField J fun x => mfderiv I J (id : M → M) x (v x) := by
  refine ⟨?_, fun x hx => hv.2.1 x (mfderiv_id_eq_zero h h' hx), fun x hx => ?_⟩
  · rw [← continuousOn_univ]
    exact continuousOn_changeModel (p := id) h hv.1.continuousOn
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

include h h' in
/-- The differential of the identity carries homologous fields to homologous fields. -/
theorem Homologous.changeModel {v v' : ∀ x : M, TangentSpace I x} (hvv : Homologous I v v') :
    Homologous J (fun x => mfderiv I J (id : M → M) x (v x))
      fun x => mfderiv I J (id : M → M) x (v' x) := fun x => by
  obtain ⟨F, hF, hF', hF''⟩ := hvv x
  refine ⟨fun t y => mfderiv I J (id : M → M) y (F t y),
    continuousOn_changeModel (p := Prod.snd) h hF,
    fun t ht y hy => ⟨fun h0 => (hF' t ht y hy).1 (mfderiv_id_eq_zero h h' h0), fun hb => ?_⟩,
    fun y hy => ⟨congrArg _ (hF'' y hy).1, congrArg _ (hF'' y hy).2⟩⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  exact hb.elim

variable {T : TriangulationB M} [cw : CWComplex (univ : Set M)]
  [fin : CWComplex.Finite (univ : Set M)] {e' : CWComplex.EulerStructure M}

include h h' in
/-- **The correspondence in another model.**  If `e'` corresponds to the class of the field `v`
for the model `I`, it corresponds for `J` to the class of the image of `v` under the differential
of the identity. -/
theorem IsCanonical.changeModel {v : ∀ x : M, TangentSpace I x} {hv : IsRelativeVectorField I v}
    (hc : IsCanonical I T e' (mk v hv)) :
    IsCanonical J T e' (mk (fun x => mfderiv I J (id : M → M) x (v x))
      (hv.changeModel h h')) := by
  obtain ⟨hT, hcell, hface, ξ, hξ, hbar, B, hB, hζ, w, f, hw, hwv, hfield, hne⟩ := hc
  refine ⟨hT.changeModel h h', hcell, hface, ξ, hξ, hbar, B, hB, hζ,
    fun x => mfderiv I J (id : M → M) x (w x), fun x => mfderiv I J (id : M → M) x (f x),
    hw.changeModel h h', Quotient.sound ((Quotient.exact hwv).changeModel h h'),
    fun s hs g hg y hy hA L hL => ?_, fun x hx hr => hne x hx ?_⟩
  · show mfderiv I J (id : M → M) (T.toHomeomorph y) (f (T.toHomeomorph y)) = _
    rw [hfield s hs g hg y hy hA _ (hasMFDerivWithinAt_changeModel h' hL), ← hg y hy]
    exact mfderiv_id_mfderiv_id h h' (g y) (L (TriangulationB.barycentreField y.1))
  · have hinj : Function.Injective (mfderiv I J (id : M → M) x) := fun a b hab => sub_eq_zero.1
      (mfderiv_id_eq_zero h h' ((map_sub _ a b).trans (sub_eq_zero.2 hab)))
    exact hinj.sameRay_map_iff.1 ((map_neg (mfderiv I J (id : M → M) x) (f x)).symm ▸ hr)

end SmoothEulerStructure

end

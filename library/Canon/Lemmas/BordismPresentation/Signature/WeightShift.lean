/-
The signature weight of a representative of a 2-morphism can be shifted on one component.
-/
import Canon.Bordism.SignatureGluing
import Canon.Lemmas.Bordism.SignatureQuadricModel
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Lemmas.BordismPresentation.Signature.Weight
import Canon.Lemmas.BordismPresentation.Signature.WeightShift.Additivity
import Canon.Lemmas.BordismPresentation.Signature.WeightShift.SumExists
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Manifold.ModelChangeEuclidean

/-!
# Shifting the signature weight

Summing the bounding 4-manifold of a representative of a 2-morphism with the complex projective
plane, with either orientation, at an interior point gives a representative with the same bordism
whose bounding 4-manifold has signature changed by `1` or `-1` on the component of that point and
unchanged on the others.  So every pattern of integer weights is realised.

## Main results

* `BordismB.Bounding.exists_signature_shift`: the sum with a closed manifold, part by part.
* `BordismB.SignatureQuadric.exists_closed_isSignature`: closed connected 4-manifolds of signatures
  `1` and `-1` over the model of bounding 4-manifolds.
* `BordismB.CSig.TwoHom.exists_signature_shift`: the shift of a representative.
* `BordismB.CSig.TwoHom.exists_weight_shift`: the shift, read on the weights.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Module

noncomputable section

namespace BordismB

namespace Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}

/-- **Summing with a closed connected manifold** at an interior point adds its signature to the
parts which contain the point and changes no other. -/
theorem exists_signature_shift
    (hE : finrank ℝ E = 3) (W : Bounding I P o)
    (hW : IsComponentwise fun p => W.collar (Manifold.halfLineMk 0, p)) {w : W.carrier}
    (hw : w ∈ W.core) {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
    [PreconnectedSpace Q] [Nonempty Q] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) Q]
    [IsManifold ((𝓡∂ 1).prod I) ∞ Q] (oQ : Manifold.Orientation ((𝓡∂ 1).prod I) Q)
    (hQ : ∀ q : Q, ((𝓡∂ 1).prod I).IsInteriorPoint q) {σ : ℤ}
    (hσ : Manifold.IsSignature 1 oQ σ) :
    ∃ W' : Bounding I P o,
      (IsComponentwise fun p => W'.collar (Manifold.halfLineMk 0, p)) ∧
      ∀ U : Opens W.carrier, IsClosed (U : Set W.carrier) →
        ∃ U' : Opens W'.carrier, IsClosed (U' : Set W'.carrier) ∧
          (∀ p, W'.collar (Manifold.halfLineMk 0, p) ∈ U' ↔
            W.collar (Manifold.halfLineMk 0, p) ∈ U) ∧
          ∀ s s', Manifold.IsSignature 1 (W.orientation.restrictOpens U) s →
            Manifold.IsSignature 1 (W'.orientation.restrictOpens U') s' →
              (w ∈ U → s' = s + σ) ∧ (w ∉ U → s' = s) := by
  have : BoundarylessManifold I P := ⟨W.isInteriorPoint_boundary⟩
  have : IsManifold ((𝓡∂ 1).prod I) 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold ((𝓡∂ 1).prod I) 1 Q := IsManifold.of_le (n := ∞) (by simp)
  let oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) := stdOrientation
  obtain ⟨i₁, h1, h1i, rfl, hp⟩ := Manifold.exists_ball_of_isInteriorPoint (finrank_model hE)
    W.orientation ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint w).resolve_right hw) oE
  obtain ⟨i₂, h2, h2i, -, hr⟩ := Manifold.exists_ball_of_isInteriorPoint (finrank_model hE)
    (-oQ) (hQ (Classical.arbitrary Q)) oE
  obtain ⟨W', j₁, j₂, hs⟩ := exists_isSum h1 h1i h2 h2i hQ hp hr
  refine ⟨W', hs.isComponentwise hW, fun U hU => ?_⟩
  have hUc : IsClopen (U : Set W.carrier) := ⟨hU, U.2⟩
  refine ⟨⟨_, (hs.isClopen_sumPart hUc).2⟩, (hs.isClopen_sumPart hUc).1,
    fun p => hs.collar_mem_sumPart_iff hUc p, fun s s' h h' => ?_⟩
  exact hs.signature_eq hE hQ hσ hU rfl h h'

end Bounding

namespace SignatureQuadric

/-- Four-space as an open subset of the model of bounding 4-manifolds. -/
def planeModel : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
    (ModelProd (EuclideanHalfSpace 1) ClosedModel) :=
  (EuclideanHalfSpace.expChart (3 + 1)).trans fourModel

/-- **Closed connected 4-manifolds of signatures `1` and `-1`** over the model of bounding
4-manifolds: the complex projective plane and the same with the opposite orientation. -/
theorem exists_closed_isSignature {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : CompactSpace Q)
      (_ : PreconnectedSpace Q) (_ : Nonempty Q)
      (_ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) ClosedModel) Q)
      (_ : IsManifold ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ Q)
      (oQ : Manifold.Orientation ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) Q),
      (∀ q : Q, ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))).IsInteriorPoint q) ∧
        Manifold.IsSignature 1 oQ ε := by
  have hsrc : ∀ v, v ∈ planeModel.source := fun v => ⟨trivial, mem_source_fourModel _⟩
  have hψ : ContMDiffOn (𝓡 4) ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ planeModel
      planeModel.source :=
    contMDiffOn_fourModel.comp ((Manifold.contMDiffOn_expChart (3 + 1) ∞).mono inter_subset_left)
      fun _ hx => hx.2
  have hψ' : ContMDiffOn ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) (𝓡 4) ∞ planeModel.symm
      planeModel.target :=
    (Manifold.contMDiffOn_expChart_symm (3 + 1) ∞).comp
      (contMDiffOn_fourModel_symm.mono inter_subset_left) fun _ hx => hx.2
  have hh : ∀ x : Kirby.ProjectivePlane,
      chartAt (EuclideanSpace ℝ (Fin 4)) x x ∈ planeModel.source := fun x => hsrc _
  have hconn : PreconnectedSpace Kirby.ProjectivePlane := by
    have h : IsConnected ({0}ᶜ : Set (Fin 3 → ℂ)) := isConnected_compl_singleton_of_one_lt_rank
      (Module.one_lt_rank_of_one_lt_finrank (by
        rw [Module.finrank_pi_fintype ℝ]; simp [Complex.finrank_real_complex])) 0
    have : PreconnectedSpace { v : Fin 3 → ℂ // v ≠ 0 } :=
      Subtype.preconnectedSpace h.isPreconnected
    exact Kirby.ProjectivePlane.surjective_mk.denseRange.preconnectedSpace
      Kirby.ProjectivePlane.continuous_mk
  let Q := Manifold.ModelChange planeModel Kirby.ProjectivePlane hh
  have hQm : IsManifold ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) ∞ Q :=
    Manifold.ModelChange.isManifold (𝓡 4) _ hψ hψ' _ _
  let d : Kirby.ProjectivePlane ≃ₘ^∞⟮𝓡 4, (𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))⟯ Q :=
    Manifold.ModelChange.diffeomorph _ _ hψ hψ' _ _
  let oQ := Manifold.ModelChange.orientation (h := hh) (hψ.of_le (by simp))
    (hψ'.of_le (by simp)) Kirby.ProjectivePlane.orientation
  have hQ : Manifold.IsSignature 1 oQ 1 :=
    Kirby.ProjectivePlane.isSignature_orientation.map_diffeomorph d
      (Manifold.ModelChange.preserves_equiv _ _ _) (by simp)
  have hne : Nonempty Kirby.ProjectivePlane := ⟨Kirby.ProjectivePlane.chartInv 0 0⟩
  have hint : ∀ q : Q, ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))).IsInteriorPoint q := fun q => by
    obtain ⟨x, rfl⟩ := d.surjective q
    exact ((d.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  rcases hε with rfl | rfl
  · exact ⟨Q, inferInstance, inferInstance, inferInstance, hconn, hne, inferInstance, hQm, oQ,
      hint, hQ⟩
  · exact ⟨Q, inferInstance, inferInstance, inferInstance, hconn, hne, inferInstance, hQm, -oQ,
      hint, hQ.neg_orientation⟩

end SignatureQuadric

namespace CSig

variable {A B : Obj} {f g : Hom A B}

/-- **The weight shift**: for a point `p` of the closed-up 3-manifold of a representative there
is a representative with the same bordism and the same closed-up 3-manifold whose bounding
4-manifold has, on the parts over the same points, signature changed by `ε = ±1` where the part
contains `p` and unchanged elsewhere. -/
theorem TwoHom.exists_signature_shift (x : TwoHom f g) (p : x.closed.carrier) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier x.closed.orientation)
      (h : IsComponentwise fun q => W.collar (Manifold.halfLineMk 0, q)),
      ∀ U : Opens x.bounding.carrier, IsClosed (U : Set x.bounding.carrier) →
        ∃ U' : Opens W.carrier, IsClosed (U' : Set W.carrier) ∧
          (∀ q, ({ x with bounding := W, componentwise := h } : TwoHom f g).boundaryIncl q ∈ U' ↔
            x.boundaryIncl q ∈ U) ∧
          ∀ s s', Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U) s →
            Manifold.IsSignature 1 (W.orientation.restrictOpens U') s' →
              (x.boundaryIncl p ∈ U → s' = s + ε) ∧ (x.boundaryIncl p ∉ U → s' = s) := by
  obtain ⟨Q, _, _, _, _, _, _, _, oQ, hQ, hσ⟩ := SignatureQuadric.exists_closed_isSignature hε
  obtain ⟨W, hW, hU⟩ := x.bounding.exists_signature_shift (by simp) x.componentwise
    (x.bounding.collar_mem_core one_pos p) oQ hQ hσ
  refine ⟨W, hW, fun U hUc => ?_⟩
  obtain ⟨U', hU', hbd, hs⟩ := hU U hUc
  refine ⟨U', hU', hbd, fun s s' h h' => ?_⟩
  have hline : x.bounding.collar (Manifold.halfLineMk 1, p) ∈ U ↔ x.boundaryIncl p ∈ U := by
    have hc : IsClopen (U : Set x.bounding.carrier) := ⟨hUc, U.2⟩
    have hpre := (isClopen_iff.1 (hc.preimage
      (x.bounding.isOpenEmbedding_collar.continuous.comp
        (continuous_id.prodMk (continuous_const (y := p))))))
    rcases hpre with h | h
    · exact iff_of_false (fun hm => (Set.ext_iff.1 h (Manifold.halfLineMk 1)).1 hm)
        fun hm => (Set.ext_iff.1 h (Manifold.halfLineMk 0)).1 hm
    · exact iff_of_true ((Set.ext_iff.1 h (Manifold.halfLineMk 1)).2 trivial)
        ((Set.ext_iff.1 h (Manifold.halfLineMk 0)).2 trivial)
  exact ⟨fun hm => (hs s s' h h').1 (hline.2 hm), fun hm => (hs s s' h h').2 (hm ∘ hline.1)⟩

open scoped Classical in
/-- **The weight shift, on the weights**: the weight of the parts containing `p` changes by
`ε = ±1` and no other. -/
theorem TwoHom.exists_weight_shift (x : TwoHom f g) (p : x.closed.carrier) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier x.closed.orientation)
      (h : IsComponentwise fun q => W.collar (Manifold.halfLineMk 0, q)),
      ∀ D : Clopens x.closed.carrier,
        ({ x with bounding := W, componentwise := h } : TwoHom f g).weight D =
          x.weight D + if p ∈ D then ε else 0 := by
  obtain ⟨W, h, hW⟩ := x.exists_signature_shift p hε
  refine ⟨W, h, fun D => ?_⟩
  set y : TwoHom f g := { x with bounding := W, componentwise := h }
  have hU := x.bounding.collar_mem_partOver_iff x.componentwise D
  obtain ⟨U', hU', hbd, hs⟩ := hW _ (x.bounding.isClosed_partOver x.componentwise D)
  obtain ⟨s', hs'⟩ := W.exists_isSignature_restrictOpens finrank_closedModel U' hU'
  rw [y.weight_eq hU' (fun q => (hbd q).trans (hU q)) hs']
  obtain ⟨hin, hout⟩ := hs _ _ (x.isSignature_weight D) hs'
  split_ifs with hp
  exacts [hin ((hU p).2 hp), (hout fun hm => hp ((hU p).1 hm)).trans (add_zero _).symm]

end CSig

end BordismB

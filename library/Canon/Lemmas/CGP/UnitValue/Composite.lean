/-
The pants composite of two unit balls beside empty surfaces.
-/
import Canon.CGP.GradedStateSpace
import Canon.Lemmas.CGP.EmptyEndChange
import Canon.Lemmas.CGP.EmptyGluing
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.EmptySumGluing
import Canon.Lemmas.CGP.PantsProductExists
import Canon.Lemmas.CGP.RelabelEmpty
import Canon.Lemmas.CGP.RelabelUnion
import Canon.Lemmas.CGP.UnionGluing

/-!
# The pants composite of two unit balls

If two unit balls glued to pants have a nonzero pairing value, then the composite of the source's
formula for `P^⊔_{(0,0)}`, formed from the unit balls beside empty surfaces, gives a nonzero
vector of `V((∅ ⊔ ∅) ⊔ Ŝ_0)`.  The manifold of the exchanged union of `∅ ⊔ B₁` and `∅ ⊔ B₂` is
that of `B₁ ⊔ B₂`, with its ends read through the evident diffeomorphisms.

## Main results

* `CGP.DecoratedCobordism.isDisjointUnion_relabel_inrEmpty`: a relabelled cobordism as a union
  with one without points.
* `CGP.UnitValue.exists_pantsComposite_isValue`: the composite and its value.
* `CGP.UnitValue.exists_pantsComposite_mk_ne_zero`: the composite and its nonzero vector.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB RibbonGraphB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r]

namespace DecoratedCobordism

variable {A B E₀ S : DecoratedSurface r} [IsEmpty A.surface.carrier]
  [IsEmpty B.surface.carrier] [IsEmpty E₀.surface.carrier]

/-- A decorated cobordism with its incoming end read as a union of surfaces without points and its
outgoing end through the inverse of `S ≅ B ⊔ S` is the disjoint union of every decorated
cobordism from `A` to `B` of weight `0` without points with it. -/
theorem isDisjointUnion_relabel_inrEmpty (W : DecoratedCobordism E₀ S)
    (C : DecoratedCobordism A B) [IsEmpty C.toBordismB.carrier] (hC : C.weight = 0)
    (e : (A.sum E₀).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E₀.surface.carrier)
    (he : (A.sum E₀).surface.orientation.Preserves E₀.surface.orientation e)
    (hm : MarkedPoint.map e '' (A.sum E₀).marks = E₀.marks)
    (hb : ∀ i, e ((A.sum E₀).base i) ∈ range E₀.base)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 e
      (A.sum E₀).cohomologyClass E₀.cohomologyClass) :
    C.IsDisjointUnion W
      ((W.relabelIn e he hm hb hc).relabelOut (B.inrEmpty S).symm
        (preserves_symm _ (B.preserves_inrEmpty S))
        (MarkedPoint.map_symm_image _ (B.map_inrEmpty_marks S))
        (DecoratedSurface.symm_base_mem_range (B.inrEmpty_base_mem_range S))
        (DecoratedSurface.isPullbackOn_symm (B.inrEmpty_base_mem_range S)
          (B.map_inrEmpty_marks S) (B.isPullbackOn_inrEmpty S))) := by
  set W' := W.relabelIn e he hm hb hc
  let ψ : (C.toBordismB.sum W.toBordismB).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      W.toBordismB.carrier :=
    Diffeomorph.emptySum (𝓡∂ (2 + 1)) W.toBordismB.carrier C.toBordismB.carrier ∞
  have : IsEmpty (A.surface.sum E₀.surface).carrier :=
    inferInstanceAs (IsEmpty (A.sum E₀).surface.carrier)
  refine ⟨ψ, ⟨Manifold.Orientation.preserves_emptySum _ _,
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, s | s⟩ -
    · exact isEmptyElim s
    · rfl
  · show W.graph.figure.1 = _ ∪ (W.graph.figure.map id).1
    rw [ManifoldFigure.map_id]
    refine (union_eq_right.2 ?_).symm
    rintro _ ⟨w, -, -⟩
    exact isEmptyElim w.1
  · show W.graph.figure.2 = _ ∪ (W.graph.figure.map id).2
    rw [ManifoldFigure.map_id]
    refine (union_eq_right.2 ?_).symm
    rintro _ ⟨w, -, -⟩
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
  · exact ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
      fun x => isEmptyElim x.1, fun x => isEmptyElim x.1,
      (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  · exact (W.isPullbackOn_id_relabelIn e he hm hb hc).trans
      (W'.isPullbackOn_id_relabelOut _ _ _ _ _)
  · show W.weight = C.weight + W.weight
    rw [hC, zero_add]

variable {O P₁ P₂ S₁ S₂ : DecoratedSurface r} [IsEmpty O.surface.carrier]
  [IsEmpty P₁.surface.carrier] [IsEmpty P₂.surface.carrier]

/-- **Exchanging the middle summands beside surfaces without points.**  If `U` is a disjoint
union of two fillings `M₁` and `M₂`, then there are unions `N₁`, `N₂` and `W` of `M₁`, `M₂` and
`U` with cobordisms without points, and a union `X` of `N₁` and `N₂`, such that the gluing of `X`
with a mapping cylinder of the exchange of the middle summands is `W`. -/
theorem IsDisjointUnion.exists_isGluing_sumMiddleSwap
    [Subsingleton (singularCohomologyB ℝ S₁.surface.carrier ℝ 1)]
    [Subsingleton (singularCohomologyB ℝ S₂.surface.carrier ℝ 1)]
    {M₁ : DecoratedCobordism O S₁} {M₂ : DecoratedCobordism O S₂}
    {U : DecoratedCobordism (O.sum O) (S₁.sum S₂)} (hU : M₁.IsDisjointUnion M₂ U)
    (C₁ : DecoratedCobordism O P₁) [IsEmpty C₁.toBordismB.carrier] (hC₁ : C₁.weight = 0)
    (C₂ : DecoratedCobordism O P₂) [IsEmpty C₂.toBordismB.carrier] (hC₂ : C₂.weight = 0)
    (C₀ : DecoratedCobordism (O.sum O) (P₁.sum P₂)) [IsEmpty C₀.toBordismB.carrier]
    (hC₀ : C₀.weight = 0) :
    ∃ (N₁ : DecoratedCobordism (O.sum O) (P₁.sum S₁))
      (N₂ : DecoratedCobordism (O.sum O) (P₂.sum S₂))
      (X : DecoratedCobordism ((O.sum O).sum (O.sum O))
        ((P₁.sum S₁).sum (P₂.sum S₂)))
      (R : DecoratedCobordism ((P₁.sum S₁).sum (P₂.sum S₂))
        ((P₁.sum P₂).sum (S₁.sum S₂)))
      (W : DecoratedCobordism ((O.sum O).sum (O.sum O)) ((P₁.sum P₂).sum (S₁.sum S₂))),
      C₁.IsDisjointUnion M₁ N₁ ∧ C₂.IsDisjointUnion M₂ N₂ ∧ N₁.IsDisjointUnion N₂ X ∧
        R.IsMappingCylinder (sumMiddleSwap P₁ S₁ P₂ S₂) ∧ C₀.IsDisjointUnion U W ∧
          X.IsGluing R W := by
  obtain ⟨e₁, he₁, hm₁, hb₁, hc₁⟩ :=
    DecoratedSurface.exists_relabelling_of_isEmpty (O.sum O) O
  obtain ⟨e₂, he₂, hm₂, hb₂, hc₂⟩ :=
    DecoratedSurface.exists_relabelling_of_isEmpty (O.sum O) O
  obtain ⟨e₀, he₀, hm₀, hb₀, hc₀⟩ :=
    DecoratedSurface.exists_relabelling_of_isEmpty ((O.sum O).sum (O.sum O)) (O.sum O)
  have h₁ := isDisjointUnion_relabel_inrEmpty M₁ C₁ hC₁ e₁ he₁ hm₁ hb₁ hc₁
  have h₂ := isDisjointUnion_relabel_inrEmpty M₂ C₂ hC₂ e₂ he₂ hm₂ hb₂ hc₂
  have h₀ := isDisjointUnion_relabel_inrEmpty U C₀ hC₀ e₀ he₀ hm₀ hb₀ hc₀
  set φ := sumMiddleSwap P₁ S₁ P₂ S₂
  have hφ := preserves_sumMiddleSwap P₁ S₁ P₂ S₂
  have hφm := DecoratedSurface.map_middleExchange_image_marks (φ := φ)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hφb := DecoratedSurface.middleExchange_base_mem_range (φ := φ)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hφc := DecoratedSurface.isPullbackOn_middleExchange (φ := φ)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  set N₁ := (M₁.relabelIn e₁ he₁ hm₁ hb₁ hc₁).relabelOut (P₁.inrEmpty S₁).symm
    (preserves_symm _ (P₁.preserves_inrEmpty S₁))
    (MarkedPoint.map_symm_image _ (P₁.map_inrEmpty_marks S₁))
    (DecoratedSurface.symm_base_mem_range (P₁.inrEmpty_base_mem_range S₁))
    (DecoratedSurface.isPullbackOn_symm (P₁.inrEmpty_base_mem_range S₁)
      (P₁.map_inrEmpty_marks S₁) (P₁.isPullbackOn_inrEmpty S₁))
  set N₂ := (M₂.relabelIn e₂ he₂ hm₂ hb₂ hc₂).relabelOut (P₂.inrEmpty S₂).symm
    (preserves_symm _ (P₂.preserves_inrEmpty S₂))
    (MarkedPoint.map_symm_image _ (P₂.map_inrEmpty_marks S₂))
    (DecoratedSurface.symm_base_mem_range (P₂.inrEmpty_base_mem_range S₂))
    (DecoratedSurface.isPullbackOn_symm (P₂.inrEmpty_base_mem_range S₂)
      (P₂.map_inrEmpty_marks S₂) (P₂.isPullbackOn_inrEmpty S₂))
  set W := (U.relabelIn e₀ he₀ hm₀ hb₀ hc₀).relabelOut ((P₁.sum P₂).inrEmpty (S₁.sum S₂)).symm
    (preserves_symm _ ((P₁.sum P₂).preserves_inrEmpty (S₁.sum S₂)))
    (MarkedPoint.map_symm_image _ ((P₁.sum P₂).map_inrEmpty_marks (S₁.sum S₂)))
    (DecoratedSurface.symm_base_mem_range ((P₁.sum P₂).inrEmpty_base_mem_range (S₁.sum S₂)))
    (DecoratedSurface.isPullbackOn_symm ((P₁.sum P₂).inrEmpty_base_mem_range (S₁.sum S₂))
      ((P₁.sum P₂).map_inrEmpty_marks (S₁.sum S₂))
      ((P₁.sum P₂).isPullbackOn_inrEmpty (S₁.sum S₂)))
  let X := W.relabelOut φ hφ hφm hφb hφc
  obtain ⟨R, hR, hglue⟩ := exists_isGluing_isMappingCylinder φ hφ hφm hφb hφc
  have := subsingleton_singularCohomology_surface P₁
  have := subsingleton_singularCohomology_surface P₂
  have := subsingleton_singularCohomology_sum_of_subsingleton P₁ S₁
  have := subsingleton_singularCohomology_sum_of_subsingleton P₂ S₂
  have := subsingleton_singularCohomology_sum_of_subsingleton (P₁.sum S₁) (P₂.sum S₂)
  have hXW : X.IsGluing R W := by
    have h := (hglue _ X).2 (Subsingleton.elim _ _)
    refine Eq.mp (congrArg (fun Y => X.IsGluing R Y) ?_) h
    have h1 := Manifold.Orientation.Preserves.diffeomorph_trans (preserves_symm φ hφ) hφ
    have h2 := MarkedPoint.map_trans_image (MarkedPoint.map_symm_image φ hφm) hφm
    have h3 : ∀ i, (φ.symm.trans φ) (((P₁.sum P₂).sum (S₁.sum S₂)).base i) ∈
        range ((P₁.sum P₂).sum (S₁.sum S₂)).base :=
      fun i => ⟨i, (φ.apply_symm_apply _).symm⟩
    have h4 := DecoratedSurface.isPullbackOn_trans
      (DecoratedSurface.isPullbackOn_symm hφb hφm hφc) hφc
    exact (W.relabelOut_relabelOut φ hφ hφm hφb hφc φ.symm _ _ _ _ h1 h2 h3 h4).trans
      (W.relabelOut_eq_self φ.symm_trans_self _ _ _ _)
  refine ⟨N₁, N₂, X, R, W, h₁, h₂, ?_, hR, h₀, hXW⟩
  obtain ⟨ψ, ⟨hψ, -, δ, hδ, hout⟩, hf₁, hf₂, hψ₁, hψ₂, hw⟩ := hU
  have : IsEmpty ((O.sum O).surface.sum (O.sum O).surface).carrier :=
    inferInstanceAs (IsEmpty ((O.sum O).sum (O.sum O)).surface.carrier)
  refine ⟨ψ, ⟨hψ, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨δ, hδ, ?_⟩⟩, hf₁, hf₂, ?_, ?_, hw⟩
  · rintro ⟨t, (p | x) | (p | y)⟩ hp
    · exact isEmptyElim p
    · exact hout (t, Sum.inl x) hp
    · exact isEmptyElim p
    · exact hout (t, Sum.inr y) hp
  all_goals
    have hX := ((U.isPullbackOn_id_relabelIn e₀ he₀ hm₀ hb₀ hc₀).trans
      ((U.relabelIn e₀ he₀ hm₀ hb₀ hc₀).isPullbackOn_id_relabelOut _ _ _ _ _)).trans
      (W.isPullbackOn_id_relabelOut φ hφ hφm hφb hφc)
  · have h : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
        N₁.cohomologyClass M₁.cohomologyClass :=
      relativeCohomology.IsPullbackOn.trans (f := id) (g := id)
        ⟨(M₁.relabelIn e₁ he₁ hm₁ hb₁ hc₁).relabelOutCompl _ _ _,
          (M₁.relabelIn e₁ he₁ hm₁ hb₁ hc₁).mapsTo_relabelOutCompl _ _ _
            (DecoratedSurface.symm_base_mem_range (P₁.inrEmpty_base_mem_range S₁)),
          fun _ => rfl, rfl⟩
        ⟨M₁.relabelInCompl e₁ he₁ hm₁, M₁.mapsTo_relabelInCompl e₁ he₁ hm₁ hb₁,
          fun _ => rfl, rfl⟩
    exact (h.trans hψ₁).trans hX
  · have h : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 id
        N₂.cohomologyClass M₂.cohomologyClass :=
      relativeCohomology.IsPullbackOn.trans (f := id) (g := id)
        ⟨(M₂.relabelIn e₂ he₂ hm₂ hb₂ hc₂).relabelOutCompl _ _ _,
          (M₂.relabelIn e₂ he₂ hm₂ hb₂ hc₂).mapsTo_relabelOutCompl _ _ _
            (DecoratedSurface.symm_base_mem_range (P₂.inrEmpty_base_mem_range S₂)),
          fun _ => rfl, rfl⟩
        ⟨M₂.relabelInCompl e₂ he₂ hm₂, M₂.mapsTo_relabelInCompl e₂ he₂ hm₂ hb₂,
          fun _ => rfl, rfl⟩
    exact (h.trans hψ₂).trans hX

end DecoratedCobordism

namespace UnitValue

open DecoratedCobordism

/-- **The value of the pants composite of two unit balls.**  Let the gluing of a disjoint union of
two unit balls `B₁`, `B₂` and pants, glued with `N`, have the value `v`.  With `M`, `M'` the
unions of identity cylinders of the empty surface with `B₁`, `B₂`, as for the unit map, the
composite `(Id ⊔ P) ∘ R ∘ (M ⊔ M')` exists and has a gluing with the union of a cobordism without points
and `N` which has the value `v`. -/
theorem exists_pantsComposite_isValue (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    {B₁ B₂ : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}
    {U : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((sphere r 0).sum (sphere r 0))}
    (hU : B₁.IsDisjointUnion B₂ U) {h : (0 : ℤ) = 0 + 0}
    {P : DecoratedCobordism ((sphere r 0).sum (sphere r 0)) (sphere r 0)}
    (hP : P.IsPants 0 0 0 h)
    {X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      (sphere r 0)}
    (hX : U.IsGluing P X) {F : DecoratedSurface r} [IsEmpty F.surface.carrier]
    {N : DecoratedCobordism (sphere r 0) F}
    {Z : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)) F}
    (hZ : X.IsGluing N Z) {v : ℂ} (hv : Z.IsValue v) :
    let O := DecoratedSurface.empty r
    ∃ (I₁ I₂ : DecoratedCobordism O O)
      (M M' : DecoratedCobordism (O.sum O) (O.sum (sphere r 0)))
      (Xu : DecoratedCobordism ((O.sum O).sum (O.sum O))
        ((O.sum (sphere r 0)).sum (O.sum (sphere r 0))))
      (R : DecoratedCobordism ((O.sum (sphere r 0)).sum (O.sum (sphere r 0)))
        ((O.sum O).sum ((sphere r 0).sum (sphere r 0))))
      (W : DecoratedCobordism ((O.sum O).sum (O.sum O))
        ((O.sum O).sum ((sphere r 0).sum (sphere r 0))))
      (I : DecoratedCobordism (O.sum O) (O.sum O))
      (Q : DecoratedCobordism ((O.sum O).sum ((sphere r 0).sum (sphere r 0)))
        ((O.sum O).sum (sphere r 0)))
      (Y : DecoratedCobordism ((O.sum O).sum (O.sum O)) ((O.sum O).sum (sphere r 0))),
      (I₁.IsMappingCylinder (Diffeomorph.refl (𝓡 2) O.surface.carrier ∞) ∧
        I₁.IsDisjointUnion B₁ M) ∧
      (I₂.IsMappingCylinder (Diffeomorph.refl (𝓡 2) O.surface.carrier ∞) ∧
        I₂.IsDisjointUnion B₂ M') ∧
      M.IsDisjointUnion M' Xu ∧
        R.IsMappingCylinder (sumMiddleSwap O (sphere r 0) O (sphere r 0)) ∧ Xu.IsGluing R W ∧
        I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (O.sum O).surface.carrier ∞) ∧
        P.IsPants 0 0 0 h ∧ I.IsDisjointUnion P Q ∧ W.IsGluing Q Y ∧
        ∃ (N' : DecoratedCobordism ((O.sum O).sum (sphere r 0)) ((O.sum O).sum F))
          (Z' : DecoratedCobordism ((O.sum O).sum (O.sum O)) ((O.sum O).sum F)),
          (DecoratedCobordism.ofIsEmpty (O.sum O) (O.sum O) 0).IsDisjointUnion N N' ∧
            Y.IsGluing N' Z' ∧ Z'.IsValue v := by
  intro O
  obtain ⟨I₁, hI₁⟩ := exists_isMappingCylinder_refl O
  obtain ⟨I, hI⟩ := exists_isMappingCylinder_refl (O.sum O)
  have := hI₁.isEmpty
  have := hI.isEmpty
  have hI₁0 : I₁.weight = 0 := by obtain ⟨_, _, _, _, h0⟩ := hI₁; exact h0
  have hI0 : I.weight = 0 := by obtain ⟨_, _, _, _, h0⟩ := hI; exact h0
  have : Subsingleton (singularCohomologyB ℝ (sphere r 0).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have := subsingleton_singularCohomology_surface (O.sum O)
  have := subsingleton_singularCohomology_sum_of_subsingleton (sphere r 0) (sphere r 0)
  let C₀ := ofIsEmpty (O.sum O) (O.sum O) 0
  obtain ⟨M, M', Xu, R, W, hM, hM', hXu, hR, hW, hXW⟩ :=
    hU.exists_isGluing_sumMiddleSwap I₁ hI₁0 I₁ hI₁0 C₀ rfl
  let I' : DecoratedCobordism (O.sum O) (O.sum O) := { I with weight := 0 + I.weight }
  have : IsEmpty I'.toBordismB.carrier := inferInstanceAs (IsEmpty I.toBordismB.carrier)
  obtain ⟨Y, N', Z', hY, hN', hgl, hval⟩ :=
    StateSpace.exists_isDisjointUnion_isGluing_isValue_of_isEmpty hr h4 hZ hv (I := I')
      (by show 0 + I.weight = 0; rw [hI0, add_zero])
  obtain ⟨Q, hQ⟩ := exists_isDisjointUnion_of_isEmpty I P
  exact ⟨I₁, I₁, M, M', Xu, R, W, I, Q, Y, ⟨hI₁, hM⟩, ⟨hI₁, hM'⟩, hXu, hR, hXW, hI, hP, hQ,
    (isGluing_ofIsEmpty_left (O.sum O) I 0).disjointUnion hX hW hQ hY, N', Z', hN', hgl, hval⟩

/-- **The pants composite of two unit balls is not zero.**  Let the gluing of a disjoint union of
two unit balls `B₁`, `B₂` and pants, glued with `N`, have a nonzero value.  With `M`, `M'` the
unions of identity cylinders of the empty surface with `B₁`, `B₂`, as for the unit map, the
composite `(Id ⊔ P) ∘ R ∘ (M ⊔ M')` exists and gives a nonzero vector. -/
theorem exists_pantsComposite_mk_ne_zero (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r)
    {B₁ B₂ : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)}
    {U : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      ((sphere r 0).sum (sphere r 0))}
    (hU : B₁.IsDisjointUnion B₂ U) {h : (0 : ℤ) = 0 + 0}
    {P : DecoratedCobordism ((sphere r 0).sum (sphere r 0)) (sphere r 0)}
    (hP : P.IsPants 0 0 0 h)
    {X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
      (sphere r 0)}
    (hX : U.IsGluing P X) {F : DecoratedSurface r} [IsEmpty F.surface.carrier]
    {N : DecoratedCobordism (sphere r 0) F}
    {Z : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r)) F}
    (hZ : X.IsGluing N Z) {v : ℂ} (hv : Z.IsValue v) (hv0 : v ≠ 0) :
    let O := DecoratedSurface.empty r
    ∃ (I₁ I₂ : DecoratedCobordism O O)
      (M M' : DecoratedCobordism (O.sum O) (O.sum (sphere r 0)))
      (Xu : DecoratedCobordism ((O.sum O).sum (O.sum O))
        ((O.sum (sphere r 0)).sum (O.sum (sphere r 0))))
      (R : DecoratedCobordism ((O.sum (sphere r 0)).sum (O.sum (sphere r 0)))
        ((O.sum O).sum ((sphere r 0).sum (sphere r 0))))
      (W : DecoratedCobordism ((O.sum O).sum (O.sum O))
        ((O.sum O).sum ((sphere r 0).sum (sphere r 0))))
      (I : DecoratedCobordism (O.sum O) (O.sum O))
      (Q : DecoratedCobordism ((O.sum O).sum ((sphere r 0).sum (sphere r 0)))
        ((O.sum O).sum (sphere r 0)))
      (Y : DecoratedCobordism ((O.sum O).sum (O.sum O)) ((O.sum O).sum (sphere r 0))),
      (I₁.IsMappingCylinder (Diffeomorph.refl (𝓡 2) O.surface.carrier ∞) ∧
        I₁.IsDisjointUnion B₁ M) ∧
      (I₂.IsMappingCylinder (Diffeomorph.refl (𝓡 2) O.surface.carrier ∞) ∧
        I₂.IsDisjointUnion B₂ M') ∧
      M.IsDisjointUnion M' Xu ∧
        R.IsMappingCylinder (sumMiddleSwap O (sphere r 0) O (sphere r 0)) ∧ Xu.IsGluing R W ∧
        I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (O.sum O).surface.carrier ∞) ∧
        P.IsPants 0 0 0 h ∧ I.IsDisjointUnion P Q ∧ W.IsGluing Q Y ∧ StateSpace.of Y ≠ 0 := by
  intro O
  have : IsEmpty ((O.sum O).sum (O.sum O)).surface.carrier :=
    inferInstanceAs (IsEmpty ((O.sum O).surface.carrier ⊕ (O.sum O).surface.carrier))
  have : IsEmpty ((O.sum O).sum F).surface.carrier :=
    inferInstanceAs (IsEmpty ((O.sum O).surface.carrier ⊕ F.surface.carrier))
  obtain ⟨I₁, I₂, M, M', Xu, R, W, I, Q, Y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, N', Z', -, hgl, hval⟩ :=
    exists_pantsComposite_isValue hr h4 hU hP hX hZ hv
  exact ⟨I₁, I₂, M, M', Xu, R, W, I, Q, Y, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉,
    StateSpace.mk_ne_zero_of_isGluing hgl hval hv0⟩

end UnitValue

end CGP

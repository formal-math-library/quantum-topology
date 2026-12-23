import Canon.Bridge.Proofs.CGP.Exists.PiecesLoose
import Canon.Bridge.Proofs.CGP.Graph.SquareInverse
import Canon.Lemmas.Analysis.Seeley.Rectangle

/-!
# Isotopic embedded diagrams are deformable into each other

Two closed diagrams whose embedded graphs in a vector space are joined by a family of closed
graphs are joined by loose data: the first is normalised, the pieces of the family follow, and the
normalisation of the second is undone. So the diagrams are deformable into each other.

## Main results

* `RibbonGraphB.Exists.isDeformableTo_of_isotopyStep`
* `RibbonGraphB.Exists.isDeformableTo_of_isIsotopic`
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

universe v u v' u'

noncomputable section

namespace RibbonGraphB

namespace Exists

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear identification of space with a vector space embeds it. -/
theorem isEmbeddingOn_linear (L : (ℝ × ℝ × ℝ) ≃L[ℝ] E) :
    IsEmbeddingOn 𝓘(ℝ, E) L univ where
  isOpen := isOpen_univ
  smooth := L.contDiff.contMDiff.contMDiffOn
  injOn := L.injective.injOn
  immersed p _ := by
    rw [mfderiv_eq_fderiv, L.fderiv]
    exact L.injective

/-- A family smooth on the unit interval extends to a smooth family. -/
theorem exists_extension [FiniteDimensional ℝ E] {f : ℝ × ℝ → E}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ Icc (0 : ℝ) 1)) :
    ∃ g : ℝ × ℝ → E, ContDiff ℝ ∞ g ∧ ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, g (t, s) = f (t, s) := by
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f (p.1, (1 + p.2) / 2))
      (univ ×ˢ Icc (-1 : ℝ) 1) :=
    hf.comp (contDiff_fst.prodMk ((contDiff_const.add contDiff_snd).div_const 2)).contDiffOn
      fun p hp => ⟨trivial, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiff_extension_strip _ hc
  refine ⟨fun p => g (p.1, 2 * p.2 - 1),
    hg.comp (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const)),
    fun t s hs => ?_⟩
  show g (t, 2 * s - 1) = f (t, s)
  rw [hgf t _ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
  show f (t, (1 + (2 * s - 1)) / 2) = f (t, s)
  rw [show (1 + (2 * s - 1)) / 2 = s by ring]

/-- A change of the horizontal parameter of the square is undone by another. -/
theorem exists_shear_inverse {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hside : ∀ v, g (0, v) = 0 ∧ g (1, v) = 1)
    (hpos : ∀ p ∈ unitSquare, 0 < fderiv ℝ g p (1, 0)) :
    ∃ h : ℝ × ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ v, h (0, v) = 0 ∧ h (1, v) = 1) ∧
      (∀ p ∈ unitSquare, 0 < fderiv ℝ h p (1, 0)) ∧
      ∀ p ∈ unitSquare, shear g (shear h p) = p := by
  have hb := bijOn_shear hg hside hpos
  obtain ⟨k, hk, hkg⟩ := exists_leftInverse_of_isCompact rfl (contDiff_shear hg)
    (isCompact_Icc.prod isCompact_Icc) hb.injOn fun p hp => injective_fderiv_shear hg (hpos p hp)
  let h : ℝ × ℝ → ℝ := fun p =>
    (k p).1 - (1 - p.1) * (k (0, p.2)).1 - p.1 * ((k (1, p.2)).1 - 1)
  have hh : ContDiff ℝ ∞ h :=
    ((contDiff_fst.comp hk).sub ((contDiff_const.sub contDiff_fst).mul
      (contDiff_fst.comp (hk.comp (contDiff_const.prodMk contDiff_snd))))).sub
      (contDiff_fst.mul ((contDiff_fst.comp (hk.comp (contDiff_const.prodMk contDiff_snd))).sub
        contDiff_const))
  have hcorner : ∀ a : ℝ, (a = 0 ∨ a = 1) → ∀ v ∈ Icc (0 : ℝ) 1, (k (a, v)).1 = a := by
    intro a ha v hv
    have e : shear g (a, v) = (a, v) := Prod.ext (by
      rcases ha with rfl | rfl
      exacts [(hside v).1, (hside v).2]) rfl
    have := hkg (a, v) ⟨by rcases ha with rfl | rfl <;> simp, hv⟩
    rw [e] at this
    rw [this]
  have hinv : ∀ p ∈ unitSquare, shear g (shear h p) = p := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := hb.surjOn hp
    have e : shear h (shear g q) = q := by
      refine Prod.ext ?_ rfl
      show (k (shear g q)).1 - (1 - (shear g q).1) * (k (0, q.2)).1 -
        (shear g q).1 * ((k (1, q.2)).1 - 1) = q.1
      rw [hkg q hq, hcorner 0 (.inl rfl) _ hq.2, hcorner 1 (.inr rfl) _ hq.2]
      ring
    rw [e]
  refine ⟨h, hh, fun v => ⟨by simp [h], by simp [h]⟩, fun p hp => ?_, hinv⟩
  have hq : shear h p ∈ unitSquare := by
    obtain ⟨q, hq, rfl⟩ := hb.surjOn hp
    convert hq using 1
    exact hb.injOn (by
      refine ⟨?_, hq.2⟩
      show (k (shear g q)).1 - (1 - (shear g q).1) * (k (0, q.2)).1 -
        (shear g q).1 * ((k (1, q.2)).1 - 1) ∈ Icc (0 : ℝ) 1
      rw [hkg q hq, hcorner 0 (.inl rfl) _ hq.2, hcorner 1 (.inr rfl) _ hq.2]
      simpa using hq.1) hq (hinv _ hp)
  have hu : UniqueDiffWithinAt ℝ unitSquare p :=
    (uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one) p hp
  have hc : HasFDerivAt (fun p => g (shear h p))
      ((fderiv ℝ g (shear h p)).comp (fderiv ℝ (shear h) p)) p :=
    ((hg.differentiable (by simp) _).hasFDerivAt).comp p
      ((contDiff_shear hh).differentiable (by simp) p).hasFDerivAt
  have he : (fderiv ℝ g (shear h p)).comp (fderiv ℝ (shear h) p) =
      ContinuousLinearMap.fst ℝ ℝ ℝ :=
    (hu.eq hc.hasFDerivWithinAt ((hasFDerivAt_fst (p := p)).hasFDerivWithinAt.congr
      (fun q hq => congrArg Prod.fst (hinv q hq)) (congrArg Prod.fst (hinv p hp))))
  have e1 := DFunLike.congr_fun he ((1 : ℝ), (0 : ℝ))
  rw [ContinuousLinearMap.comp_apply, fderiv_shear_apply hh,
    show ((fderiv ℝ h p (1, 0), (0 : ℝ)) : ℝ × ℝ) = fderiv ℝ h p (1, 0) • (1, 0) by simp,
    map_smul, smul_eq_mul, ContinuousLinearMap.coe_fst'] at e1
  exact pos_of_mul_pos_left (e1 ▸ one_pos) (hpos _ hq).le

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [FiniteDimensional ℝ E]
  {κ : Type u'} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v'}
  {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty}

/-- **Closed diagrams whose embedded graphs are joined by a family of closed graphs are deformable
into each other.** -/
theorem isDeformableTo_of_isotopyStep (R : D.Realisation) (R' : D'.Realisation)
    (Λ : D.graph.Labelling κ Coupon) (Λ' : D'.graph.Labelling κ Coupon)
    (hcol : ∀ r r', Λ'.col r' = Λ.col r → D'.colouring.ribbon r' = D.colouring.ribbon r)
    (hlab : ∀ c c', Λ'.lab c' = Λ.lab c →
      Arrow.mk (D'.colouring.coupon c') = Arrow.mk (D.colouring.coupon c))
    (L : (ℝ × ℝ × ℝ) ≃L[ℝ] E)
    (h : Canon.ClosedEmbeddedRibbonGraph.IsotopyStep
      (R.embedded Λ (isEmbeddingOn_linear L) (subset_univ _) D.not_isFree_empty)
      (R'.embedded Λ' (isEmbeddingOn_linear L) (subset_univ _) D'.not_isFree_empty)) :
    D.IsDeformableTo D' := by
  set T := R.embedded Λ (isEmbeddingOn_linear L) (subset_univ _) D.not_isFree_empty with hT
  set σ := R.strandEquiv Λ (isEmbeddingOn_linear L) (subset_univ _) D.not_isFree_empty with hσ
  set σ' := R'.strandEquiv Λ' (isEmbeddingOn_linear L) (subset_univ _) D'.not_isFree_empty with hσ'
  obtain ⟨loop, edge, coupon, hl, he, hc, hmid, hl0, he0, hc0,
    eL, eE, eC, cl, ce, cc, hl1, he1, hc1⟩ := h
  have hl' := fun i =>
    Canon.ClosedEmbeddedRibbonGraph.contMDiffOn_tangentBundle_iff.1
      ((hl i).contMDiffOn (s := univ))
  have he' := fun i =>
    Canon.ClosedEmbeddedRibbonGraph.contMDiffOn_tangentBundle_iff.1 (he i)
  choose X hX hXe using fun i => exists_extension (he' i).1
  choose V hV hVe using fun i => exists_extension (he' i).2
  let P : T.1.Strand → ℝ × ℝ → E := Sum.elim (fun i p => (loop i p).proj) X
  let Q : T.1.Strand → ℝ × ℝ → E := Sum.elim (fun i p => ((loop i p).2 : E)) V
  have hP : ∀ e, ContDiff ℝ ∞ (P e) := by
    rintro (i | i)
    exacts [contDiffOn_univ.1 (hl' i).1, hX i]
  have hQ : ∀ e, ContDiff ℝ ∞ (Q e) := by
    rintro (i | i)
    exacts [contDiffOn_univ.1 (hl' i).2, hV i]
  have hY : ∀ c, ContDiff ℝ ∞ (coupon c) := fun c => contMDiff_iff_contDiff.1 (hc c)
  have hpieces : ∀ t, T.IsPieces (fun e s => P e (t, s)) (fun e s => Q e (t, s))
      fun c p => coupon c (t, p) := fun t => by
    obtain ⟨S, hS⟩ := hmid t
    exact Canon.ClosedEmbeddedRibbonGraph.isPieces_of_hasPieces hS
      (fun e => ((hP e).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      (fun c => ((hY c).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
      (fun i s => ⟨rfl, rfl⟩) (fun i s hs => ⟨hXe i t s hs, hVe i t s hs⟩) fun c => eqOn_refl _ _
  have hsq : ∀ {p : ℝ × ℝ}, p ∈ unitSquare → p ∈ Icc (0 : ℝ × ℝ) 1 := fun {p} hp =>
    (Icc_prod_eq (0 : ℝ × ℝ) 1).symm.subset hp
  have hatt := fun t => Canon.ClosedEmbeddedRibbonGraph.attached_of_endpoint
    (fun e => (hP e).continuous) (fun c => (hY c).continuous) hpieces
    (fun i s hs => by
      show X i (0, s) = _
      rw [hXe i 0 s hs, he0 i s hs])
    (fun c p hp => hc0 c p (hsq hp)) t
  let S : Fin D.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p =>
    L.symm (P (σ.symm r) (p.1, dirParam (D.graph.dir r) p.2))
  let N : Fin D.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p =>
    cross3 (outward (D.graph.dir r) • deriv (fun s => S r (p.1, s)) p.2)
      (L.symm (Q (σ.symm r) (p.1, dirParam (D.graph.dir r) p.2)))
  let K : Fin D.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun c p => L.symm (coupon c p)
  have hdp : ∀ r, ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, dirParam (D.graph.dir r) p.2) := fun r =>
    contDiff_fst.prodMk ((contDiff_dirParam _).comp contDiff_snd)
  have hSs : ∀ r, ContDiff ℝ ∞ (S r) := fun r => L.symm.contDiff.comp ((hP _).comp (hdp r))
  have hNs : ∀ r, ContDiff ℝ ∞ (N r) := fun r =>
    ContDiff.cross3 ((Diagram.contDiff_deriv_slice (hSs r)).const_smul _)
      (L.symm.contDiff.comp ((hQ _).comp (hdp r)))
  have hKs : ∀ c, ContDiff ℝ ∞ (K c) := fun c => L.symm.contDiff.comp (hY c)
  have hloose : ∀ t, ((sliceData S N K t).shape D.colouring).IsLoose := fun t =>
    R.isLoose_pieceData Λ (isEmbeddingOn_linear L) (subset_univ _) D.not_isFree_empty L
      (fun e => (hP e).comp (contDiff_const.prodMk contDiff_id))
      (fun e => (hQ e).comp (contDiff_const.prodMk contDiff_id))
      (fun c => (hY c).comp (contDiff_const.prodMk contDiff_id)) (hpieces t) (hatt t)
  have mid : LoosePath D.colouring (sliceData S N K 0) (sliceData S N K 1) :=
    ⟨S, N, K, hSs, hNs, hKs, fun t _ => hloose t, EqDom.refl _, EqDom.refl _⟩
  -- the ends of the family
  have hSd : ∀ t r, Differentiable ℝ fun s => S r (t, s) := fun t r =>
    ((hSs r).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hband : ∀ (u : ℝ × ℝ × ℝ) (w : ℝ × ℝ × ℝ),
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) L u w : E) = L w := fun u w => by
    rw [mfderiv_eq_fderiv, L.fderiv]
    rfl
  have hzero : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, S r (0, s) = D.strand r s ∧
      L.symm (Q (σ.symm r) (0, dirParam (D.graph.dir r) s)) = R.side r s := by
    intro r s hs
    obtain ⟨e, rfl⟩ := σ.surjective r
    show L.symm (P (σ.symm (σ e)) _) = _ ∧ L.symm (Q (σ.symm (σ e)) _) = _
    rw [σ.symm_apply_apply]
    have hu := dirParam_mem_Icc (d := D.graph.dir (σ e)) hs
    rcases e with i | i
    · set u := dirParam (D.graph.dir (σ (Sum.inl i))) s
      have e0 : loop i (0, u) = R.band 𝓘(ℝ, E) L (σ (Sum.inl i)) u := hl0 i u
      refine ⟨?_, ?_⟩
      · show L.symm (loop i (0, u)).proj = _
        rw [e0, Diagram.Realisation.band_proj, L.symm_apply_apply, dirParam_dirParam]
      · show L.symm ((loop i (0, u)).2 : E) = _
        rw [e0]
        show L.symm (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) L _ _ : E) = _
        rw [hband, L.symm_apply_apply, dirParam_dirParam]
    · set u := dirParam (D.graph.dir (σ (Sum.inr i))) s
      have e0 : edge i (0, u) = R.band 𝓘(ℝ, E) L (σ (Sum.inr i)) u := he0 i u hu
      refine ⟨?_, ?_⟩
      · show L.symm (X i (0, u)) = _
        rw [hXe i 0 u hu, e0, Diagram.Realisation.band_proj, L.symm_apply_apply, dirParam_dirParam]
      · show L.symm (V i (0, u)) = _
        rw [hVe i 0 u hu, e0]
        show L.symm (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) L _ _ : E) = _
        rw [hband, L.symm_apply_apply, dirParam_dirParam]
  let τ : T.1.Strand ≃ (R'.embedded Λ' (isEmbeddingOn_linear L) (subset_univ _)
      D'.not_isFree_empty).1.Strand := eL.sumCongr eE
  let eR : Fin D.graph.ribbons ≃ Fin D'.graph.ribbons := σ.symm.trans (τ.trans σ')
  have hone : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      S r (1, s) = D'.strand (eR r) (dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s)) ∧
      L.symm (Q (σ.symm r) (1, dirParam (D.graph.dir r) s)) =
        R'.side (eR r) (dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s)) := by
    intro r s hs
    obtain ⟨e, rfl⟩ := σ.surjective r
    have hr : eR (σ e) = σ' (τ e) := congrArg (σ' ∘ τ) (σ.symm_apply_apply e)
    show L.symm (P (σ.symm (σ e)) _) = _ ∧ L.symm (Q (σ.symm (σ e)) _) = _
    rw [σ.symm_apply_apply, hr]
    have hu := dirParam_mem_Icc (d := D.graph.dir (σ e)) hs
    rcases e with i | i
    · set u := dirParam (D.graph.dir (σ (Sum.inl i))) s
      have e1 : loop i (1, u) = R'.band 𝓘(ℝ, E) L (σ' (Sum.inl (eL i))) u := (hl1 i u).symm
      refine ⟨?_, ?_⟩
      · show L.symm (loop i (1, u)).proj = _
        rw [e1, Diagram.Realisation.band_proj, L.symm_apply_apply]
        rfl
      · show L.symm ((loop i (1, u)).2 : E) = _
        rw [e1]
        show L.symm (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) L _ _ : E) = _
        rw [hband, L.symm_apply_apply]
        rfl
    · set u := dirParam (D.graph.dir (σ (Sum.inr i))) s
      have e1 : edge i (1, u) = R'.band 𝓘(ℝ, E) L (σ' (Sum.inr (eE i))) u := (he1 i u hu).symm
      refine ⟨?_, ?_⟩
      · show L.symm (X i (1, u)) = _
        rw [hXe i 1 u hu, e1, Diagram.Realisation.band_proj, L.symm_apply_apply]
        rfl
      · show L.symm (V i (1, u)) = _
        rw [hVe i 1 u hu, e1]
        show L.symm (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) L _ _ : E) = _
        rw [hband, L.symm_apply_apply]
        rfl
  -- the start
  have start : LoosePath D.colouring ⟨D.strand, D.framing, D.plaque⟩ (sliceData S N K 0) := by
    refine (loosePath_adjust (d := ⟨D.strand, D.framing, D.plaque⟩) D.isLoose_shape
      R.isSquareShear.contDiff R.isSquareShear.side R.isSquareShear.pos
      (n' := fun r s => cross3 (D.dirVel r s) (R.side r s)) (W := R.side)
      (fun r => ContDiff.cross3 (((contDiff_infty_iff_deriv.1 (D.strand_contDiff r)).2).const_smul _)
        (R.side_contDiff r))
      (fun r hr s => congrArg₂ cross3 (D.periodic_dirVel hr s) (R.side_periodic r hr s))
      (fun r s hs => ⟨R.side_pos r s hs,
        det3_cross3_pos (linearIndependent_of_det3_pos (R.side_pos r s hs))⟩) ?_).congr_right ?_
    · intro c top b hb x hx hbx
      obtain ⟨j, hj⟩ := D.graph.exists_legEnd_eq hb
      set ℓ : D.graph.Leg := ⟨c, top, j⟩
      obtain ⟨β, hβ, hv⟩ := R.isSquareShear.dirVel_leg ℓ
      obtain ⟨γ, hγ, hs⟩ := R.side_leg ℓ
      rw [hj] at hv hs
      have h3 := (D.isLegAt_leg ℓ).2.2
      have hpt := (D.isLegAt_leg ℓ).1
      rw [hj] at hpt h3
      have hx' : (x, level top) = D.legBase ℓ := (D.plaque_injective c c _ _
        ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩ (D.legBase_mem_unitSquare ℓ)
        (hbx.symm.trans hpt)).2
      show 0 < det3 (fderiv ℝ (D.plaque c) _ _) (fderiv ℝ (D.plaque c) _ _)
        (cross3 (D.dirVel b.1 (level b.2)) (R.side b.1 (level b.2)))
      rw [hx', hv, hs, Diagram.baseSide, Diagram.fderiv_plaque_shear R.isSquareShear.contDiff,
        Diagram.fderiv_plaque_shear R.isSquareShear.contDiff, R.isSquareShear.shear_port]
      set U := fderiv ℝ (D.plaque c) (D.legBase ℓ) (1, 0)
      set W := fderiv ℝ (D.plaque c) (D.legBase ℓ) (0, 1)
      set gu := fderiv ℝ (R.g c) (portAt ℓ) (1, 0) with hgu
      set gv := fderiv ℝ (R.g c) (portAt ℓ) (0, 1)
      have hUW : LinearIndependent ℝ ![U, W] := linearIndependent_of_det3_pos h3
      have e2 : det3 U W (cross3 ((legSign D.graph ℓ * β) • (gv • U + (1 : ℝ) • W))
          (γ • (-legSign D.graph ℓ) • (gu • U + (0 : ℝ) • W))) =
            (legSign D.graph ℓ * legSign D.graph ℓ) * (β * γ * gu) * det3 U W (cross3 U W) := by
        simp only [det3, cross3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul]
        ring
      rw [e2, legSign_mul_self, one_mul]
      exact mul_pos (mul_pos (mul_pos hβ hγ) (R.isSquareShear.pos _ _ (portAt_mem ℓ)))
        (det3_cross3_pos hUW)
    · refine ⟨fun r s hs => (hzero r s hs).1.symm, fun r s hs => ?_, fun c q hq => ?_⟩
      · show cross3 (D.dirVel r s) (R.side r s) =
          cross3 (outward (D.graph.dir r) • deriv (fun s => S r (0, s)) s) _
        rw [(hzero r s hs).2, deriv_eq_of_eqOn_Icc (hSd 0 r)
          ((D.strand_contDiff r).differentiable (by simp)) (fun s hs => (hzero r s hs).1) hs]
        rfl
      · show D.plaque c (shear (R.g c) q) = L.symm (coupon c (0, q))
        rw [hc0 c q (hsq hq),
          show T.1.coupon c q = L (D.plaque c (shear (R.g c) q)) from
            R.coupon_eq (isEmbeddingOn_linear L) (subset_univ _) c hq,
          L.symm_apply_apply]
  -- the end
  let eCp : Fin D.graph.coupons ≃ Fin D'.graph.coupons := eC
  have hKone : ∀ c, ∀ q ∈ unitSquare,
      K c (1, q) = D'.plaque (eCp c) (shear (R'.g (eCp c)) q) := fun c q hq => by
    show L.symm (coupon c (1, q)) = _
    exact (congrArg L.symm ((hc1 c q (hsq hq)).symm.trans
      (R'.coupon_eq (isEmbeddingOn_linear L) (subset_univ _) (eC c) hq))).trans
        (L.symm_apply_apply _)
  have hann : ∀ r, D'.graph.annular (eR r) = D.graph.annular r := fun r => by
    obtain ⟨e, rfl⟩ := σ.surjective r
    show D'.graph.annular (σ' (τ (σ.symm (σ e)))) = D.graph.annular (σ e)
    rw [σ.symm_apply_apply, hσ', R'.annular_strandEquiv, hσ, R.annular_strandEquiv]
    rcases e with i | i <;> rfl
  have hvel : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      outward (D.graph.dir r) • deriv (fun s => S r (1, s)) s =
        D'.dirVel (eR r) (dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s)) := by
    intro r s hs
    have h1 : Differentiable ℝ (D'.strand (eR r)) := (D'.strand_contDiff _).differentiable (by simp)
    have h2 : Differentiable ℝ fun t => D'.strand (eR r) (dirParam (D'.graph.dir (eR r)) t) :=
      h1.comp ((contDiff_dirParam _).differentiable (by simp))
    rw [deriv_eq_of_eqOn_Icc (hSd 1 r)
      (h2.comp ((contDiff_dirParam _).differentiable (by simp)))
      (fun s hs => (hone r s hs).1) hs]
    rw [show deriv ((fun t => D'.strand (eR r) (dirParam (D'.graph.dir (eR r)) t)) ∘
        dirParam (D.graph.dir r)) s = outward (D.graph.dir r) •
          deriv (fun t => D'.strand (eR r) (dirParam (D'.graph.dir (eR r)) t))
            (dirParam (D.graph.dir r) s) from deriv_comp_dirParam h2 _ _,
      deriv_comp_dirParam h1, smul_smul, Diagram.dirVel]
    cases D.graph.dir r <;> simp [outward]
  choose ι hι hιside hιpos hιinv using fun c : Fin D.graph.coupons =>
    exists_shear_inverse (R'.isSquareShear.contDiff (eCp c)) (R'.isSquareShear.side (eCp c))
      (R'.isSquareShear.pos (eCp c))
  let n₁ : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun r s =>
    D'.framing (eR r) (dirParam (D'.graph.dir (eR r)) (dirParam (D.graph.dir r) s))
  have finish := loosePath_adjust (d := sliceData S N K 1) (hloose 1) hι hιside hιpos (n' := n₁)
    (W := fun r s => L.symm (Q (σ.symm r) (1, dirParam (D.graph.dir r) s)))
    (fun r => (D'.framing_contDiff _).comp ((contDiff_dirParam _).comp (contDiff_dirParam _)))
    (fun r hr => periodic_comp_dirParam (periodic_comp_dirParam
      (D'.annular_periodic _ ((hann r).trans hr)).2 _) _)
    (fun r s hs => by
      have hp := dirParam_mem_Icc (d := D'.graph.dir (eR r))
        (dirParam_mem_Icc (d := D.graph.dir r) hs)
      show 0 < det3 (outward (D.graph.dir r) • deriv (fun s => S r (1, s)) s) _
        (cross3 (outward (D.graph.dir r) • deriv (fun s => S r (1, s)) s) _) ∧
        0 < det3 (outward (D.graph.dir r) • deriv (fun s => S r (1, s)) s) _ (n₁ r s)
      rw [hvel r s hs, (hone r s hs).2]
      exact ⟨det3_cross3_pos (linearIndependent_of_det3_pos (R'.side_pos _ _ hp)),
        R'.side_pos _ _ hp⟩)
    (fun c top b hb x hx hbx => by
      have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩
      have hm := (bijOn_shear (R'.isSquareShear.contDiff (eCp c)) (R'.isSquareShear.side (eCp c))
        (R'.isSquareShear.pos (eCp c))).mapsTo hq
      set w := dirParam (D'.graph.dir (eR b.1)) (dirParam (D.graph.dir b.1) (level b.2)) with hw
      have hwm : w ∈ Icc (0 : ℝ) 1 := dirParam_mem_Icc (dirParam_mem_Icc (level_mem_Icc b.2))
      have hbx' : D'.strand (eR b.1) w = D'.plaque (eCp c) (shear (R'.g (eCp c)) (x, level top)) :=
        ((hone b.1 _ (level_mem_Icc b.2)).1.symm.trans hbx).trans (hKone c _ hq)
      obtain ⟨e', top', hmem, hlev, htop⟩ := D'.strand_plaque _ _ _ _ hwm hm hbx'
      have htop' : top = top' := by
        cases top <;> cases top' <;> simp [shear, level] at htop ⊢
      subst htop'
      obtain ⟨j, hj⟩ := D'.graph.exists_legEnd_eq hmem
      set ℓ : D'.graph.Leg := ⟨eCp c, top, j⟩
      have hpt := (D'.isLegAt_leg ℓ).1
      have h3 := (D'.isLegAt_leg ℓ).2.2
      rw [hj, ← hlev] at hpt h3
      have hbase : shear (R'.g (eCp c)) (x, level top) = D'.legBase ℓ :=
        (D'.plaque_injective _ _ _ _ hm (D'.legBase_mem_unitSquare ℓ) (hbx'.symm.trans hpt)).2
      show 0 < det3 (fderiv ℝ (fun q => K c (1, q)) (x, level top) (1, 0))
        (fderiv ℝ (fun q => K c (1, q)) (x, level top) (0, 1)) (n₁ b.1 (level b.2))
      rw [fderiv_eq_of_eqOn_square (f := fun q => K c (1, q))
        (g := fun q => D'.plaque (eCp c) (shear (R'.g (eCp c)) q))
        (((hKs c).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
        (((D'.plaque_contDiff (eCp c)).comp
          (contDiff_shear (R'.isSquareShear.contDiff (eCp c)))).differentiable (by simp))
        (fun q hq => hKone c q hq) hq]
      show 0 < det3 (fderiv ℝ (fun q => D'.plaque (eCp c) (shear (R'.g (eCp c)) q)) _ _)
        (fderiv ℝ (fun q => D'.plaque (eCp c) (shear (R'.g (eCp c)) q)) _ _) (D'.framing _ w)
      rw [Diagram.fderiv_plaque_shear R'.isSquareShear.contDiff,
        Diagram.fderiv_plaque_shear R'.isSquareShear.contDiff, hbase]
      set U := fderiv ℝ (D'.plaque (eCp c)) (D'.legBase ℓ) (1, 0)
      set W := fderiv ℝ (D'.plaque (eCp c)) (D'.legBase ℓ) (0, 1)
      set gu := fderiv ℝ (R'.g (eCp c)) (x, level top) (1, 0)
      have e3 : ∀ (a : ℝ) (z : ℝ × ℝ × ℝ), det3 (gu • U + (0 : ℝ) • W) (a • U + (1 : ℝ) • W) z =
          gu * det3 U W z := fun a z => by
        simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [e3]
      exact mul_pos (R'.isSquareShear.pos _ _ hq) h3)
  refine ((start.trans mid).trans finish).isDeformableTo eR eCp (fun r => ?_)
    (fun c => hlab c _ (cc c)) (fun r s hs => (hone r s hs).1) (fun r s _ => rfl)
    (fun c q hq => ?_)
  · obtain ⟨e, rfl⟩ := σ.surjective r
    refine hcol _ _ ?_
    show Λ'.col (σ' (τ (σ.symm (σ e)))) = Λ.col (σ e)
    rw [σ.symm_apply_apply]
    rcases e with i | i
    exacts [cl i, ce i]
  · show K c (1, shear (ι c) q) = D'.plaque (eCp c) q
    rw [hKone c _ ((bijOn_shear (hι c) (hιside c) (hιpos c)).mapsTo hq), hιinv c q hq]

/-- **Closed diagrams whose embedded graphs are isotopic in a vector space are deformable into
each other.** -/
theorem isDeformableTo_of_isIsotopic (R : D.Realisation) (R' : D'.Realisation)
    (Λ : D.graph.Labelling κ Coupon) (Λ' : D'.graph.Labelling κ Coupon)
    (hcol : ∀ r r', Λ'.col r' = Λ.col r → D'.colouring.ribbon r' = D.colouring.ribbon r)
    (hlab : ∀ c c', Λ'.lab c' = Λ.lab c →
      Arrow.mk (D'.colouring.coupon c') = Arrow.mk (D.colouring.coupon c))
    (L : (ℝ × ℝ × ℝ) ≃L[ℝ] E)
    (h : Canon.ClosedEmbeddedRibbonGraph.IsIsotopic
      (R.embedded Λ (isEmbeddingOn_linear L) (subset_univ _) D.not_isFree_empty)
      (R'.embedded Λ' (isEmbeddingOn_linear L) (subset_univ _) D'.not_isFree_empty)) :
    D.IsDeformableTo D' :=
  isDeformableTo_of_isotopyStep R R' Λ Λ' hcol hlab L
    (Canon.ClosedEmbeddedRibbonGraph.isotopyStep_of_isIsotopic h)

end Exists

end RibbonGraphB

end

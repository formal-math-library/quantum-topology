/-
Pieces in the model tetrahedron carried to each other by diffeomorphisms.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Bouquet
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Piece

/-!
# Moved pieces

A square with four framed legs in the model tetrahedron is moved to another one when a
diffeomorphism with compact support in the open tetrahedron carries it there with all its
vectors.  A motion in which each leg stays in its quarter moves the first piece to the last.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.IsMovedTo`: pieces carried to each other.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.IsMovedTo.symm`, `FieldTheoryResults.Orbifold.Rigidity.IsMovedTo.trans`.
* `FieldTheoryResults.Orbifold.Rigidity.isMovedTo_of_motion`: a motion within the quarters moves pieces.
-/

open Set Filter Function RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The square `β` with the legs `γ`, framed by `f`, is carried to `β'`, `γ'`, `f'`: by a
diffeomorphism with positive Jacobian that is the identity off a compact subset of the open
tetrahedron, with the vectors of the prism and of the legs. -/
def IsMovedTo (β : ℝ × ℝ → ℝ × ℝ × ℝ) (γ f : Fin 4 → ℝ → ℝ × ℝ × ℝ)
    (β' : ℝ × ℝ → ℝ × ℝ × ℝ) (γ' f' : Fin 4 → ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ (F : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧ K ⊆ openTetrahedron ∧ (∀ x ∉ K, F x = x) ∧
    (∀ x, 0 < (fderiv ℝ F x).det) ∧
    (∀ q ∈ unitSquare, F (β q) = β' q ∧ fderiv ℝ F (β q) (front 0) = front 0 ∧
      ∀ z, fderiv ℝ F (β q) (fderiv ℝ β q z) = fderiv ℝ β' q z) ∧
    ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, F (γ j u) = γ' j u ∧
      fderiv ℝ F (γ j u) (deriv (γ j) u) = deriv (γ' j) u ∧
      fderiv ℝ F (γ j u) (f j u) = f' j u

variable {β β' β'' : ℝ × ℝ → ℝ × ℝ × ℝ} {γ f γ' f' γ'' f'' : Fin 4 → ℝ → ℝ × ℝ × ℝ}

/-- A diffeomorphism of space is differentiable. -/
theorem differentiableAt_diffeomorph
    (F : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) (x : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ F x :=
  F.contMDiff.contDiff.differentiable (by simp) x

/-- Pieces are moved back by the inverse. -/
theorem IsMovedTo.symm (h : IsMovedTo β γ f β' γ' f') : IsMovedTo β' γ' f' β γ f := by
  obtain ⟨F, K, hK, hKo, hid, hdet, hb, hl⟩ := h
  have hcomp : ∀ z, (fderiv ℝ F.symm (F z)).comp (fderiv ℝ F z) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := fun z => by
    rw [← fderiv_comp z (differentiableAt_diffeomorph F.symm _) (differentiableAt_diffeomorph F z),
      show F.symm ∘ F = id from funext F.symm_apply_apply, fderiv_id]
  have hback : ∀ {x y v v' : ℝ × ℝ × ℝ}, F x = y → fderiv ℝ F x v = v' →
      fderiv ℝ F.symm y v' = v := fun {x y v v'} hx hv => by
    rw [← hx, ← hv]
    exact DFunLike.congr_fun (hcomp x) v
  have hinv : ∀ {x y : ℝ × ℝ × ℝ}, F x = y → F.symm y = x := fun h => by
    rw [← h, F.symm_apply_apply]
  refine ⟨F.symm, K, hK, hKo, fun z hz => hinv (hid z hz), fun z => ?_, fun q hq => ?_,
    fun j u hu => ?_⟩
  · have h := congrArg ContinuousLinearMap.det (hcomp (F.symm z))
    rw [F.apply_symm_apply] at h
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_comp, LinearMap.det_id] at h
    have := hdet (F.symm z)
    simp only [ContinuousLinearMap.det] at this ⊢
    nlinarith
  · obtain ⟨h1, h2, h3⟩ := hb q hq
    exact ⟨hinv h1, hback h1 h2, fun z => hback h1 (h3 z)⟩
  · obtain ⟨h1, h2, h3⟩ := hl j u hu
    exact ⟨hinv h1, hback h1 h2, hback h1 h3⟩

/-- Two moves are one move. -/
theorem IsMovedTo.trans (h : IsMovedTo β γ f β' γ' f') (h' : IsMovedTo β' γ' f' β'' γ'' f'') :
    IsMovedTo β γ f β'' γ'' f'' := by
  obtain ⟨F, K, hK, hKo, hid, hdet, hb, hl⟩ := h
  obtain ⟨G, L, hL, hLo, gid, gdet, gb, gl⟩ := h'
  have hcd : ∀ a, fderiv ℝ (F.trans G) a = (fderiv ℝ G (F a)).comp (fderiv ℝ F a) := fun a =>
    fderiv_comp a (differentiableAt_diffeomorph G _) (differentiableAt_diffeomorph F a)
  refine ⟨F.trans G, K ∪ L, hK.union hL, union_subset hKo hLo, fun a ha => ?_, fun a => ?_,
    fun q hq => ?_, fun j u hu => ?_⟩
  · show G (F a) = a
    rw [hid a fun h => ha (Or.inl h), gid a fun h => ha (Or.inr h)]
  · rw [hcd]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    exact mul_pos (gdet (F a)) (hdet a)
  · obtain ⟨h1, h2, h3⟩ := hb q hq
    obtain ⟨g1, g2, g3⟩ := gb q hq
    refine ⟨?_, ?_, fun z => ?_⟩
    · show G (F _) = _
      rw [h1, g1]
    · rw [hcd, ContinuousLinearMap.comp_apply, h1, h2, g2]
    · rw [hcd, ContinuousLinearMap.comp_apply, h1, h3 z, g3 z]
  · obtain ⟨h1, h2, h3⟩ := hl j u hu
    obtain ⟨g1, g2, g3⟩ := gl j u hu
    refine ⟨?_, ?_, ?_⟩
    · show G (F _) = _
      rw [h1, g1]
    · rw [hcd, ContinuousLinearMap.comp_apply, h1, h2, g2]
    · rw [hcd, ContinuousLinearMap.comp_apply, h1, h3, g3]

/-- Only the values on the unit interval of legs and framings matter. -/
theorem IsMovedTo.congr_right (h : IsMovedTo β γ f β' γ' f')
    (hγ' : ∀ j, Differentiable ℝ (γ' j)) (hγ'' : ∀ j, Differentiable ℝ (γ'' j))
    (hcurve : ∀ j, EqOn (γ' j) (γ'' j) (Icc 0 1))
    (hframe : ∀ j, EqOn (f' j) (f'' j) (Icc 0 1)) : IsMovedTo β γ f β' γ'' f'' := by
  obtain ⟨F, K, hK, hKo, hid, hdet, hb, hl⟩ := h
  refine ⟨F, K, hK, hKo, hid, hdet, hb, fun j u hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hl j u hu
  refine ⟨h1.trans (hcurve j hu), h2.trans ?_, h3.trans (hframe j hu)⟩
  have hud := uniqueDiffOn_Icc zero_lt_one u hu
  rw [← (hγ' j u).derivWithin hud, ← (hγ'' j u).derivWithin hud]
  exact derivWithin_congr (hcurve j) (hcurve j hu)

/-- **A motion within the quarters moves pieces.**  The legs start straight in the prism of the
moving square, stay in their quarters, do not meet themselves or the square, and rest near the
faces. -/
theorem isMovedTo_of_motion {B : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ} (hB : ContDiff ℝ ∞ B)
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, B (s, q) ∈ openTetrahedron)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun q => B (s, q)) unitSquare)
    (hbij : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      Bijective (fderiv ℝ (prism fun q => B (s, q)) (q.1, q.2, 0)))
    {γ φ : Fin 4 → ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : ∀ j, ContDiff ℝ ∞ (γ j))
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    (hquarter : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      0 < (legCoord j (γ j (s, u))).1 ∧ 0 < (legCoord j (γ j (s, u))).2.1)
    (hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Ico (0 : ℝ) 1, γ j (s, u) ∈ openTetrahedron)
    (hself : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, InjOn (fun u => γ j (s, u)) (Icc 0 1))
    (hind : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (fun v => γ j (s, v)) u, φ j (s, u)])
    (hmeet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      γ j (s, u) = B (s, q) → u = 0 ∧ q = portPoint j)
    {e : ℝ} (he : 0 < e)
    (hgerm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc 0 e,
      γ j (s, u) = prism (fun q => B (s, q)) (portLine j u) ∧ φ j (s, u) = front 0)
    (hrest : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ u ∈ Icc (1 - e) 1, γ j (s, u) = γ j (0, u) ∧
      deriv (fun v => γ j (s, v)) u = deriv (fun v => γ j (0, v)) u ∧ φ j (s, u) = φ j (0, u)) :
    IsMovedTo (fun q => B (0, q)) (fun j u => γ j (0, u)) (fun j u => φ j (0, u))
      (fun q => B (1, q)) (fun j u => γ j (1, u)) fun j u => φ j (1, u) := by
  classical
  set K₀ : Set (ℝ × ℝ × ℝ) := B '' (Icc 0 1 ×ˢ unitSquare) ∪
    ⋃ j, γ j '' (Icc 0 1 ×ˢ Icc 0 (1 - e)) with hK₀def
  have hK₀ : IsCompact K₀ :=
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare)).image
      hB.continuous).union
      (isCompact_iUnion fun j => (isCompact_Icc.prod isCompact_Icc).image (hγ j).continuous)
  have hK₀o : K₀ ⊆ openTetrahedron := by
    rintro _ (⟨⟨s, q⟩, ⟨hs, hq⟩, rfl⟩ | h)
    · exact hmem s hs q hq
    · obtain ⟨j, ⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := mem_iUnion.1 h
      exact hin s hs j u ⟨hu.1, hu.2.trans_lt (by linarith)⟩
  obtain ⟨K, hK, hsub, hKo⟩ := exists_compact_between hK₀ isOpen_openTetrahedron hK₀o
  set b : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun z => prism (fun q => B (z.1, q)) z.2 with hbdef
  have hb : ContDiff ℝ ∞ b :=
    (hB.comp (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst))).add
      (contDiff_snd.snd.snd.smul contDiff_const)
  have hb0 : ∀ s q, b (s, (q : ℝ × ℝ).1, q.2, 0) = B (s, q) := fun s q => by simp [b, prism]
  let sq : Set (ℝ × ℝ × ℝ) := (fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) '' unitSquare
  have hsq : IsCompact sq := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).image
    (by fun_prop)
  have hbd : ∀ s (q : ℝ × ℝ) (a : ℝ × ℝ × ℝ), fderiv ℝ (fun w => b (s, w)) (q.1, q.2, 0) a =
      fderiv ℝ (fun q => B (s, q)) q (a.1, a.2.1) + a.2.2 • front 0 := by
    intro s q a
    have h1 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => (w.1, w.2.1))
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
        (q.1, q.2, 0) := hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ hasFDerivAt_snd)
    have h2 : HasFDerivAt (fun q => B (s, q)) (fderiv ℝ (fun q => B (s, q)) q)
        (((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ).1, ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ).2.1) :=
      ((hB.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q).hasFDerivAt
    have h3 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.2 • front 0)
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (front 0)) (q.1, q.2, 0) :=
      (hasFDerivAt_snd.comp _ hasFDerivAt_snd).smul_const _
    have h4 := (h2.comp (q.1, q.2, (0 : ℝ)) h1).add h3
    change HasFDerivAt (fun w => b (s, w)) _ _ at h4
    rw [h4.fderiv]
    simp
  have hσ : ∀ j, ContDiff ℝ ∞ (portLine j) := fun j => by
    unfold portLine
    fun_prop
  obtain ⟨F, hF, hdet, hFb, hFl⟩ := exists_bouquet_motion hK hK₀ hsub hb (B := sq) hsq
    (by
      rintro s hs _ ⟨q, hq, rfl⟩
      exact hbij s hs q hq)
    (by
      rintro s hs _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ h
      simp only [hb0] at h
      rw [hinj s hs hq hq' h])
    (by
      rintro s hs _ ⟨q, hq, rfl⟩
      exact Or.inl ⟨(s, q), ⟨hs, hq⟩, (hb0 s q).symm⟩)
    hγ hφ hind
    (fun s hs j u hu j' u' hu' h => by
      obtain rfl : j = j' := by
        refine (legPoint_injective (hquarter s hs j u hu).1 (hquarter s hs j u hu).2
          (hquarter s hs j' u' hu').1 (hquarter s hs j' u' hu').2 ?_).1
        rw [legPoint_legCoord, legPoint_legCoord, h]
      exact ⟨rfl, hself s hs j hu hu' h⟩)
    (σ := portLine) (ξ := fun _ _ => (0, 0, 1)) hσ (η := e / 2) (by positivity)
    (fun s hs j u hu => by
      have hue : u ∈ Icc 0 e := ⟨hu.1, by linarith [hu.2]⟩
      obtain ⟨h1, h2⟩ := hgerm s hs j u hue
      refine ⟨h1, ?_, ?_⟩
      · have hud := uniqueDiffOn_Icc he u hue
        have hd1 : DifferentiableAt ℝ (fun v => γ j (s, v)) u :=
          ((hγ j).comp (contDiff_prodMk_right s)).differentiable (by simp) u
        have hd2 : HasDerivAt (fun v => b (s, portLine j v))
            (fderiv ℝ (fun w => b (s, w)) (portLine j u) (deriv (portLine j) u)) u :=
          ((hb.comp (contDiff_prodMk_right s)).differentiable (by simp)
            (portLine j u)).hasFDerivAt.comp_hasDerivAt u
              ((hσ j).differentiable (by simp) u).hasDerivAt
        rw [← hd1.derivWithin hud, ← hd2.hasDerivWithinAt.derivWithin hud]
        exact derivWithin_congr (fun v hv => (hgerm s hs j v hv).1) h1
      · have h := hbd s ((portLine j u).1, (portLine j u).2.1) (0, 0, 1)
        simp only [Prod.mk_zero_zero, map_zero, zero_add, one_smul] at h
        rw [h2]
        exact h.symm)
    (fun s hs j u hu w hw h => by
      obtain ⟨q, hq, rfl⟩ := hw
      rw [hb0] at h
      obtain ⟨rfl, rfl⟩ := hmeet s hs j u hu q hq h
      refine ⟨rfl, ?_⟩
      simp [portLine, portPoint])
    (fun j u hu => by
      rcases le_total u (1 - e) with h | h
      · exact Or.inl fun s hs => Or.inr (mem_iUnion.2 ⟨j, (s, u), ⟨hs, hu.1, h⟩, rfl⟩)
      · exact Or.inr fun s hs => hrest s hs j u ⟨h, hu.2⟩)
  refine ⟨F, K, hK, hKo, hF, hdet, fun q hq => ?_, hFl⟩
  obtain ⟨h1, h2⟩ := hFb (q.1, q.2, 0) (mem_image_of_mem _ hq)
  simp only [hb0] at h1
  refine ⟨h1, ?_, fun z => ?_⟩
  · simpa [hbd, hb0, Prod.mk_zero_zero] using h2 (0, 0, 1)
  · simpa [hbd, hb0] using h2 (z.1, z.2, 0)

end FieldTheoryResults.Orbifold.Rigidity

end

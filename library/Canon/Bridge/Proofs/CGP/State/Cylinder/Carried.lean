/-
Graphs of product cobordisms whose framings only avoid the opposite vectors.
-/
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MappingCylinderUnique

/-!
# Vertical graphs with freely chosen framings

A band that a drawn framing gives is not horizontal: in a product with the interval it may have a
vertical part, and its horizontal part may lie anywhere off the opposite of the vector of the
marked point.  The segment from such a band to the horizontal one never becomes vertical, so the
product structure still carries the graph onto the vertical graph.

## Main results

* `Canon.DecoratedCobordism.isCarriedBy_verticalGraph`: the product structure carries the graph
  onto the vertical one.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r} {M : DecoratedCobordism S T}

/-- A band over the image of a point of a boundary surface, read in a product structure. -/
theorem differential_band_of_face (ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ S.Tube)
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {face : X → M.Carrier} {x : X} (hface : MDifferentiableAt (𝓡 2) (collarModel 2) face x)
    {q : TangentBundle (collarModel 2) M.Carrier} (hq : q.proj = face x) {a : ℝ}
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : (q.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      a • differential (𝓡 2) (collarModel 2) face x v) :
    (differential (collarModel 2) (collarModel 2) ψ q.proj q.2 :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      a • differential (𝓡 2) (collarModel 2) (ψ ∘ face) x v := by
  obtain ⟨z, w⟩ := q
  cases hq
  have h := mfderiv_comp x (ψ.mdifferentiable (by simp) (face x)) hface
  simp only [differential]
  rw [h]
  refine (congrArg (mfderiv (collarModel 2) (collarModel 2) ψ (face x)) hv).trans ?_
  exact map_smul (mfderiv (collarModel 2) (collarModel 2) ψ (face x)) a _

/-- A horizontal copy of a map into the surface has a horizontal differential. -/
theorem differential_prodMk_const {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {g : X → S.surface.carrier} {x : X}
    (hg : MDifferentiableAt (𝓡 2) (𝓡 2) g x) (a : Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 2)) :
    (differential (𝓡 2) (collarModel 2) (fun y => ((g y, a) : S.Tube)) x v :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      ((differential (𝓡 2) (𝓡 2) g x v : EuclideanSpace ℝ (Fin 2)),
        (0 : EuclideanSpace ℝ (Fin 1))) := by
  simp only [differential]
  rw [mfderiv_prodMk (f := g) (g := fun _ => a) hg mdifferentiableAt_const, mfderiv_const]
  rfl

/-- The inverse of a diffeomorphism undoes its differential at a point which is an image. -/
theorem differential_symm_apply {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (f : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y) {x : X} {y : Y}
    (h : y = f x) (v : EuclideanSpace ℝ (Fin 2)) :
    (differential (𝓡 2) (𝓡 2) f.symm y (differential (𝓡 2) (𝓡 2) f x v) :
      EuclideanSpace ℝ (Fin 2)) = v := by
  subst h
  have e := mfderiv_comp x (f.symm.mdifferentiable (by simp) (f x))
    (f.mdifferentiable (by simp) x)
  rw [show (f.symm ∘ f : X → X) = id from funext f.symm_apply_apply, mfderiv_id] at e
  exact (DFunLike.congr_fun e v).symm

/-- A vertical vector and a vector with a horizontal part are independent. -/
theorem linearIndependent_vertical {w : EuclideanSpace ℝ (Fin 1)} (hw : w ≠ 0)
    {w' : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)} (hw' : w'.1 ≠ 0) :
    LinearIndependent ℝ ![((0 : EuclideanSpace ℝ (Fin 2)), w), w'] := by
  refine LinearIndependent.pair_iff.2 fun x y h => ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add, Prod.fst_zero] at h1
  have hy : y = 0 := (smul_eq_zero.1 h1).resolve_right hw'
  subst hy
  simp only [zero_smul, add_zero, Prod.smul_snd, Prod.snd_zero] at h2
  exact ⟨(smul_eq_zero.1 h2).resolve_right hw, rfl⟩

/-- The segment from a positive multiple of a vector to the vector consists of positive multiples
of its first point. -/
theorem segment_eq_smul_of_eq_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {a : ℝ} {v z : V}
    (e : z = a • v) (ha : 0 < a) (u : ℝ) :
    z + u • (v - z) = (((1 - u) * a + u) / a) • (z + (0 : ℝ) • (v - z)) := by
  subst e
  rw [zero_smul, add_zero, smul_smul, div_mul_cancel₀ _ ha.ne']
  module

section Vertical

variable (ψ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ S.Tube)
  (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)

/-- At the two ends of an arc over a marked point the band is a positive multiple of the
horizontal vector of the point. -/
theorem differential_band_end (hf : CarriesDecorations f)
    (hc : M.graph.numCoupons = 0)
    (hin : ∀ x, ψ (M.bordism.inFace x) = (x, 0))
    (hout : ∀ y, ψ (M.bordism.outFace y) = (f.symm y, 1))
    (i : Fin M.graph.numEdges) (b : Fin 2) (p : Fin S.numPoints)
    (hp : (ψ (M.graph.curve (.inr i) ((b : ℕ) : ℝ))).1 = (S.point p).proj) :
    ∃ a : ℝ, 0 < a ∧ (differential (collarModel 2) (collarModel 2) ψ
        (M.graph.curve (.inr i) ((b : ℕ) : ℝ)) (M.graph.band (.inr i) ((b : ℕ) : ℝ)).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      a • (S.strandVector p, (0 : EuclideanSpace ℝ (Fin 1))) := by
  have : IsEmpty (Fin M.graph.numCoupons) := by rw [hc]; exact Fin.isEmpty'
  cases he : M.graph.endpoint (i, b) with
  | inl c => exact isEmptyElim c.1
  | inr e =>
    have h := M.isMarkedEnd i b e he
    rcases hpq : M.endEquiv e with p' | q <;> rw [hpq] at h
    · obtain ⟨⟨-, hat, -, a, ha, hvec⟩, -⟩ := h
      obtain rfl : p = p' := S.injective_point (hp.symm.trans
        (((congrArg (fun z => (ψ z).1) hat)).trans (congrArg Prod.fst (hin _))))
      have hm : MDifferentiableAt (𝓡 2) (collarModel 2) M.bordism.inFace (S.point p).proj := by
        have e' : M.bordism.inFace = ψ.symm ∘ fun x => ((x, 0) : S.Tube) :=
          funext fun x => (ψ.symm_apply_eq.2 (hin x).symm).symm
        rw [e']
        exact (ψ.symm.mdifferentiable (by simp) _).comp _
          (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
      refine ⟨a, ha, (differential_band_of_face ψ hm hat hvec).trans (congrArg (a • ·) ?_)⟩
      rw [show (ψ ∘ M.bordism.inFace : _ → S.Tube) = fun x => (x, 0) from funext hin]
      refine (differential_prodMk_const (g := fun x => x) mdifferentiableAt_id 0 _).trans
        (Prod.ext ?_ rfl)
      show differential (𝓡 2) (𝓡 2) id (S.point p).proj _ = S.strandVector p
      rw [differential, mfderiv_id]
      rfl
    · obtain ⟨⟨-, hat, -, a, ha, hvec⟩, -⟩ := h
      obtain ⟨q', hq', hsign, -, c, hcpos, hcv⟩ := hf.2.1 p
      have hqp : (T.point q).proj = f (S.point p).proj := by
        have e' : (S.point p).proj = f.symm (T.point q).proj :=
          hp.symm.trans ((congrArg (fun z => (ψ z).1) hat).trans (congrArg Prod.fst (hout _)))
        rw [e', Diffeomorph.apply_symm_apply]
      obtain rfl : q = q' := T.injective_point (hqp.trans hq'.symm)
      have hm : MDifferentiableAt (𝓡 2) (collarModel 2) M.bordism.outFace (T.point q).proj := by
        have e' : M.bordism.outFace = ψ.symm ∘ fun y => ((f.symm y, 1) : S.Tube) :=
          funext fun y => (ψ.symm_apply_eq.2 (hout y).symm).symm
        rw [e']
        exact (ψ.symm.mdifferentiable (by simp) _).comp _
          ((f.symm.mdifferentiable (by simp) _).prodMk mdifferentiableAt_const)
      refine ⟨a * c, mul_pos ha hcpos, (differential_band_of_face ψ hm hat hvec).trans ?_⟩
      rw [show (ψ ∘ M.bordism.outFace : _ → S.Tube) = fun y => (f.symm y, 1) from funext hout]
      refine (congrArg (a • ·) ((differential_prodMk_const (f.symm.mdifferentiable (by simp) _)
        1 _).trans ?_)).trans (smul_smul a c _)
      refine Prod.ext ?_ (smul_zero c).symm
      show differential (𝓡 2) (𝓡 2) f.symm (T.point q).proj _ = c • S.strandVector p
      rw [hsign]
      let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        differential (𝓡 2) (𝓡 2) f.symm (T.point q).proj
      let L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        differential (𝓡 2) (𝓡 2) f (S.point p).proj
      let u : EuclideanSpace ℝ (Fin 2) := (S.point p).2
      have hL : L (L' u) = u := differential_symm_apply f hqp u
      have key : ∀ (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)), z = c • L' u →
          L (k • z) = c • (k • u) := by
        intro k z hz
        rw [hz, map_smul, map_smul, hL, smul_comm]
      exact key _ _ hcv

/-- **The product structure carries the graph onto the vertical one** when inside the bordism no
band has a horizontal part opposite to the vector of its point. -/
theorem isCarriedBy_verticalGraph (hf : CarriesDecorations f)
    (hc : M.graph.numCoupons = 0)
    (hin : ∀ x, ψ (M.bordism.inFace x) = (x, 0))
    (hout : ∀ y, ψ (M.bordism.outFace y) = (f.symm y, 1))
    (himg : ψ '' M.graph.image = Prod.fst ⁻¹' S.points)
    (hband : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ p,
      (ψ (M.graph.curve (.inr i) t)).1 = (S.point p).proj → ∀ a : ℝ, 0 ≤ a →
        (differential (collarModel 2) (collarModel 2) ψ (M.graph.curve (.inr i) t)
          (M.graph.band (.inr i) t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)).1 ≠
            -(a • S.strandVector p)) :
    EmbeddedRibbonGraph.IsCarriedBy ψ M.graph S.verticalGraph := by
  obtain ⟨hl, σ, hcol, hvert⟩ :=
    exists_verticalEdges ψ hc hin (fun y => congrArg Prod.snd (hout y)) himg
  have : IsEmpty (Fin M.graph.numCoupons) := by rw [hc]; exact Fin.isEmpty'
  have : IsEmpty (Fin M.graph.numLoops) := by rw [hl]; exact Fin.isEmpty'
  refine ⟨Equiv.equivOfIsEmpty _ _, σ, Equiv.equivOfIsEmpty _ _, isEmptyElim,
    fun i ↦ (hcol i).symm, isEmptyElim, isEmptyElim, isEmptyElim, fun i ↦ ?_⟩
  obtain ⟨ρ, hρ⟩ := hvert i
  have hρI : MapsTo ρ.toFun (Icc 0 1) (Icc 0 1) := fun t ht ↦ ρ.mem_Icc ht
  let A : ℝ × ℝ → TangentBundle (collarModel 2) S.Tube :=
    fun q ↦ tangentMap (collarModel 2) (collarModel 2) ψ (M.graph.edge i q.2)
  let B : ℝ × ℝ → TangentBundle (collarModel 2) S.Tube :=
    fun q ↦ S.strandBand (σ i) (ρ.toFun q.2)
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.2 contDiff_snd
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.2 contDiff_fst
  have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞ A (Icc 0 1 ×ˢ Icc 0 1) :=
    (ψ.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn
      ((M.graph.smooth_edge i).comp hsnd.contMDiffOn fun q hq ↦ hq.2)
  have hB : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (collarModel 2).tangent ∞ B (Icc 0 1 ×ˢ Icc 0 1) :=
    (S.contMDiffOn_strandBand (σ i)).comp
      ((contMDiff_iff_contDiff.2 ρ.smooth).comp hsnd).contMDiffOn fun q hq ↦ hρI hq.2
  have hproj : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (B q).proj = (A q).proj :=
    fun q hq ↦ ((hρ q.2 hq.2).trans rfl).symm
  let h : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) := fun t =>
    differential (collarModel 2) (collarModel 2) ψ (M.graph.curve (.inr i) t)
      (M.graph.band (.inr i) t).2
  set v : EuclideanSpace ℝ (Fin 2) := S.strandVector (σ i)
  have hval : ∀ u t, ((lineBetween (A (u, t)) (B (u, t)) u).2 :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      h t + u • ((v, 0) - h t) := fun u t => rfl
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ a : ℝ, 0 < a ∧ h t = a • (v, 0) := by
    intro t ht
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
      rcases ht with rfl | rfl
      exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
    exact differential_band_end ψ f hf hc hin hout i b (σ i)
      (congrArg Prod.fst (hρ _ (arcEnd_mem_Icc b)))
  have hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (1 - u) • (h t).1 + u • v ≠ 0 := by
    intro u hu t ht e
    rcases hu.2.eq_or_lt with rfl | hu1
    · simp only [sub_self, zero_smul, zero_add, one_smul] at e
      exact S.strandVector_ne_zero _ e
    have e' : (h t).1 = -((u / (1 - u)) • v) := by
      rw [← neg_smul]
      have h1 : (1 - u) • (h t).1 = -(u • v) := eq_neg_of_add_eq_zero_left e
      calc (h t).1 = (1 - u)⁻¹ • (1 - u) • (h t).1 := by
            rw [inv_smul_smul₀ (sub_pos.2 hu1).ne']
        _ = _ := by rw [h1, smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
    rcases ht.1.eq_or_lt with ht0 | ht0
    · obtain ⟨a, ha, ea⟩ := hend t (Or.inl ht0.symm)
      rw [ea, show (a • (v, (0 : EuclideanSpace ℝ (Fin 1)))).1 = a • v from rfl, smul_smul,
        ← add_smul] at e
      exact (smul_eq_zero.1 e).elim
        (fun h0 => (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hu1) ha) hu.1).ne' h0)
        (S.strandVector_ne_zero _)
    rcases ht.2.eq_or_lt with ht1 | ht1
    · obtain ⟨a, ha, ea⟩ := hend t (Or.inr ht1)
      rw [ea, show (a • (v, (0 : EuclideanSpace ℝ (Fin 1)))).1 = a • v from rfl, smul_smul,
        ← add_smul] at e
      exact (smul_eq_zero.1 e).elim
        (fun h0 => (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hu1) ha) hu.1).ne' h0)
        (S.strandVector_ne_zero _)
    exact hband i t ⟨ht0, ht1⟩ (σ i) (congrArg Prod.fst (hρ t ht)) _
      (div_nonneg hu.1 (sub_nonneg.2 hu1.le)) e'
  refine ⟨ρ, fun q ↦ lineBetween (A q) (B q) q.1, fun t ht ↦ hρ t ht, fun q hq ↦
      contMDiffWithinAt_lineBetween (hA q hq) (hB q hq) (hfst.contMDiffAt.contMDiffWithinAt) hq
        hproj, fun u hu t ht ↦ ⟨hρ t ht, ?_⟩, fun t ht ↦ ⟨?_, ?_⟩, fun u hu t ht ↦ ?_⟩
  · obtain ⟨w, hw, ew⟩ := S.mfderivWithin_strandBand (σ i) (hρI ht)
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      ![mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (S.strandBand (σ i) s).proj) (Icc 0 1)
          (ρ.toFun t) (1 : ℝ),
        ((lineBetween (A (u, t)) (B (u, t)) u).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))]
    rw [ew, hval]
    refine linearIndependent_vertical hw (w' := h t + u • ((v, 0) - h t)) ?_
    show (h t).1 + u • (v - (h t).1) ≠ 0
    have := hne u hu t ht
    rwa [show (h t).1 + u • (v - (h t).1) = (1 - u) • (h t).1 + u • v by module]
  · show (lineBetween (A (0, t)) (B (0, t)) 0).2 = _
    rw [lineBetween_zero]
    rfl
  · show (_ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) + (1 : ℝ) • (_ - _) = _
    rw [one_smul, add_sub_cancel]
    rfl
  · obtain ⟨a, ha, ea⟩ := hend t ht
    have hu' : 0 < (1 - u) * a + u := by
      rcases hu.2.lt_or_eq with hlt | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) ha) hu.1
      · simp
    exact ⟨((1 - u) * a + u) / a, div_pos hu' ha, (hval u t).trans
      ((segment_eq_smul_of_eq_smul ea ha u).trans (congrArg _ (hval 0 t).symm))⟩

end Vertical

end Canon.DecoratedCobordism

end

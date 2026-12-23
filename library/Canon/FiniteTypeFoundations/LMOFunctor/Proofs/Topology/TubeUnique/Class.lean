/-
Tubes carried to tubes present one class.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Retube
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.SurgeryPieces
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TangleUnique
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Family
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Exchange

/-!
# Tubes carried to tubes

A homeomorphism of space fixed outside the open cube that carries the unit tubes of one filling to
those of another one, point by point, the closed components renumbered and their discs perhaps
reflected, makes the two tangles present equivalent cobordisms: only the open unit discs and the
unit circles of the tubes of the arcs matter.

## Main results

* `FiniteTypeFoundations.RelativeKirby.IsSoftTubes.cobordism_equivalent`
-/

open Set Filter Topology Metric
open scoped ComplexConjugate

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k : ℕ}

/-- The disc reflected in the real axis if `r` holds. -/
def reflectIf (r : Bool) (w : ℂ) : ℂ := if r then conj w else w

theorem reflectIf_reflectIf (r : Bool) (w : ℂ) : reflectIf r (reflectIf r w) = w := by
  cases r <;> simp [reflectIf]

theorem norm_reflectIf (r : Bool) (w : ℂ) : ‖reflectIf r w‖ = ‖w‖ := by
  cases r <;> simp [reflectIf]

theorem continuous_reflectIf (r : Bool) : Continuous (reflectIf r) := by
  cases r
  · exact continuous_id
  · exact Complex.continuous_conj

/-- The maps of the pieces of a filling identify exactly the boundary points of the tubes of the
circles with those of the solid tori. -/
private theorem seam_iff {J : Fin k → ℝ × ℂ → Space} {Y : Type*} {h : cubeExterior J → Y}
    {ν : Fin k → Circle × closedBall (0 : ℂ) 1 → Y}
    (hmem : ∀ j t θ, J j (t, Circle.exp θ) ∈ cubeExterior J) (hh : Function.Injective h)
    (hν : Function.Injective fun p : Fin k × (Circle × closedBall (0 : ℂ) 1) => ν p.1 p.2)
    (hoff : ∀ q j p, h q = ν j p → ‖(p.2 : ℂ)‖ = 1)
    (htor : ∀ (q : cubeExterior J) (j : Fin k) (t θ : ℝ), (q : Space) = J j (t, Circle.exp θ) →
      h q = ν j (Circle.exp θ,
        ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩))
    (x y : cubeExterior J ⊕ Fin k × (Circle × closedBall (0 : ℂ) 1)) :
    Sum.elim h (fun p => ν p.1 p.2) x = Sum.elim h (fun p => ν p.1 p.2) y ↔
      x = y ∨ ∃ (q : cubeExterior J) (j : Fin k) (t θ : ℝ), (q : Space) = J j (t, Circle.exp θ) ∧
        ({x, y} : Set _) = {Sum.inl q, Sum.inr (j, (Circle.exp θ,
          ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩))} := by
  constructor
  · intro e
    have hmix : ∀ q j p, h q = ν j p → ∃ t θ : ℝ, (q : Space) = J j (t, Circle.exp θ) ∧
        p = (Circle.exp θ,
          ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩) := by
      intro q j p e
      obtain ⟨t, θ, rfl⟩ := exists_angles (hoff q j p e)
      exact ⟨t, θ, congrArg Subtype.val (hh (e.trans (htor ⟨_, hmem j t θ⟩ j t θ rfl).symm)), rfl⟩
    rcases x with q | ⟨j, p⟩ <;> rcases y with q' | ⟨j', p'⟩
    · exact Or.inl (congrArg _ (hh e))
    · obtain ⟨t, θ, hq, rfl⟩ := hmix q j' p' e
      exact Or.inr ⟨q, j', t, θ, hq, rfl⟩
    · obtain ⟨t, θ, hq, rfl⟩ := hmix q' j p e.symm
      exact Or.inr ⟨q', j, t, θ, hq, pair_comm _ _⟩
    · exact Or.inl (congrArg _ (hν (a₁ := (j, p)) (a₂ := (j', p')) e))
  · rintro (rfl | ⟨q, j, t, θ, hq, e⟩)
    · rfl
    rcases pair_eq_pair_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact htor q j t θ hq
    · exact (htor q j t θ hq).symm

variable {S S' : FramedTangleB (g + f) k} {B B' : BottomTopTangle g f}
  {K K' : ArcIndex g f → ℝ × ℂ → Space} {J J' : Fin k → ℝ × ℂ → Space}

/-- **Unit tubes carried to unit tubes give one cobordism.** -/
theorem IsSoftTubes.cobordism_equivalent (h : IsSoftTubes S B K J) (h' : IsSoftTubes S' B' K' J')
    (Θ : Space ≃ₜ Space) (hΘ : ∀ x ∉ openCube, Θ x = x) (τ : Equiv.Perm (Fin k))
    (r : Fin k → Bool)
    (hK : ∀ a t w, t ∈ Icc (0 : ℝ) 1 → ‖w‖ ≤ 1 → Θ (K a (t, w)) = K' a (t, w))
    (hJ : ∀ j t w, ‖w‖ ≤ 1 → Θ (J j (t, w)) = J' (τ j) (t, reflectIf (r j) w))
    {M M' : Cobordism g f} (hM : B.Presents M) (hM' : B'.Presents M') : M.Equivalent M' := by
  obtain ⟨hB, ν, hh, hν, hall, hoff, hpar, htub, htor⟩ := h.filled
  obtain ⟨hB', ν', hh', hν', hall', hoff', hpar', htub', htor'⟩ := h'.filled
  -- the exteriors correspond
  have hcube : Θ '' standardCube = standardCube := by
    ext x
    have hsub : ∀ y ∈ openCube, y ∈ standardCube := fun y hy =>
      ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
    refine ⟨?_, fun hx => ⟨Θ.symm x, ?_, Θ.apply_symm_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      by_cases hy' : y ∈ openCube
      · exact hsub _ ((homeomorph_mem_openCube hΘ).2 hy')
      · rwa [hΘ y hy']
    · by_cases hx' : x ∈ openCube
      · exact hsub _ ((homeomorph_mem_openCube hΘ).1 (by rwa [Θ.apply_symm_apply]))
      · rwa [show Θ.symm x = x from Θ.injective (by rw [Θ.apply_symm_apply, hΘ x hx'])]
  have hext : Θ '' cubeExterior J = cubeExterior J' := by
    rw [cubeExterior, cubeExterior, image_sdiff Θ.injective, hcube, image_iUnion]
    congr 1
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · rintro ⟨j, _, ⟨⟨t, w⟩, hw, rfl⟩, rfl⟩
      exact ⟨τ j, (t, reflectIf (r j) w), (norm_reflectIf _ w).trans_lt hw,
        (hJ j t w (le_of_lt hw)).symm⟩
    · rintro ⟨j, ⟨t, w⟩, hw, rfl⟩
      refine ⟨τ.symm j, _, ⟨(t, reflectIf (r (τ.symm j)) w), (norm_reflectIf _ w).trans_lt hw,
        rfl⟩, ?_⟩
      rw [hJ _ t _ (le_of_lt ((norm_reflectIf _ w).trans_lt hw)), τ.apply_symm_apply,
        reflectIf_reflectIf]
  let Θe : C(cubeExterior J, cubeExterior J') :=
    ⟨fun q => ⟨Θ q, hext.subset (mem_image_of_mem Θ q.2)⟩,
      (Θ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hΘe : Function.Bijective Θe := ⟨fun q q' e =>
    Subtype.ext (Θ.injective (congrArg Subtype.val e)), fun q => by
      obtain ⟨y, hy, e⟩ := hext.superset q.2
      exact ⟨⟨y, hy⟩, Subtype.ext e⟩⟩
  have hunit : ∀ b (u : Circle), ‖reflectIf b (u : ℂ)‖ = 1 := fun b u => by
    rw [norm_reflectIf, Circle.norm_coe]
  let flip : Fin k → C(Circle × closedBall (0 : ℂ) 1, Circle × closedBall (0 : ℂ) 1) := fun j =>
    ⟨fun p => (⟨reflectIf (r j) p.1, mem_sphere_zero_iff_norm.2 (hunit _ _)⟩, p.2),
      (((continuous_reflectIf _).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
        _).prodMk continuous_snd⟩
  have hflipinv : ∀ j p, flip j (flip j p) = p := fun j p =>
    Prod.ext (Subtype.ext (reflectIf_reflectIf (r j) p.1)) rfl
  let ν'' : Fin k → C(Circle × closedBall (0 : ℂ) 1, B'.carrier) := fun j =>
    (ν' (τ j)).comp (flip j)
  have hν'' : Function.Injective
      fun p : Fin k × (Circle × closedBall (0 : ℂ) 1) => ν'' p.1 p.2 := by
    rintro ⟨j, p⟩ ⟨j', p'⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hν' (a₁ := (τ j, flip j p)) (a₂ := (τ j', flip j' p')) e)
    obtain rfl := τ.injective e1
    exact Prod.ext rfl (by rw [← hflipinv j p, e2, hflipinv])
  have htor'' : ∀ (q : cubeExterior J) (j : Fin k) (t θ : ℝ),
      (q : Space) = J j (t, Circle.exp θ) → hB'.comp Θe q = ν'' j (Circle.exp θ,
        ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩) := by
    intro q j t θ hq
    obtain ⟨θ', hθ'⟩ : ∃ θ', Circle.exp θ' =
        (⟨reflectIf (r j) (Circle.exp θ), mem_sphere_zero_iff_norm.2 (hunit _ _)⟩ : Circle) :=
      ⟨_, Circle.exp_arg _⟩
    have hθc : ((Circle.exp θ' : Circle) : ℂ) = reflectIf (r j) (Circle.exp θ) :=
      congrArg Subtype.val hθ'
    rw [ContinuousMap.comp_apply, htor' (Θe q) (τ j) t θ' (by
      show Θ (q : Space) = _
      rw [hq, hJ j t _ (Circle.norm_coe _).le, hθc]), hθ']
    rfl
  have hall'' : (range (hB'.comp Θe) ∪ ⋃ j, range (ν'' j)) = univ := by
    refine eq_univ_of_forall fun y => ?_
    rcases hall'.ge (mem_univ y) with ⟨q, rfl⟩ | hy
    · obtain ⟨q₀, rfl⟩ := hΘe.2 q
      exact Or.inl ⟨q₀, rfl⟩
    · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hy
      refine Or.inr (mem_iUnion.2 ⟨τ.symm j, flip (τ.symm j) p, ?_⟩)
      show ν' (τ (τ.symm j)) (flip _ (flip _ p)) = ν' j p
      rw [hflipinv, τ.apply_symm_apply]
  -- the two fillings of the exterior are homeomorphic
  have hmem : ∀ j t θ, J j (t, Circle.exp θ) ∈ cubeExterior J := fun j t θ => by
    refine ⟨?_, fun hm => ?_⟩
    · obtain ⟨h0, h1, h2⟩ := (h.circle_interior j t _ ((Circle.norm_coe _).trans_le one_le_two)).1
      exact ⟨h0.le, h1.le, h2.le⟩
    · obtain ⟨j', ⟨s, w⟩, hw, e⟩ := mem_iUnion.1 hm
      obtain ⟨-, rfl, -⟩ := h.circle_eq ((show ‖w‖ < 1 from hw).le.trans one_le_two)
        ((Circle.norm_coe _).trans_le one_le_two) e
      exact absurd hw (by simp)
  have : CompactSpace (cubeExterior J) :=
    isCompact_iff_compactSpace.1 h.isCompact_cubeExterior
  have : T2Space B.carrier := B.isTopologicalManifold.2.1
  have : T2Space B'.carrier := B'.isTopologicalManifold.2.1
  have hsurj : ∀ {Y : Type} (u : cubeExterior J → Y)
      (v : Fin k → Circle × closedBall (0 : ℂ) 1 → Y),
      (range u ∪ ⋃ j, range (v j)) = univ →
      Function.Surjective (Sum.elim u fun p : Fin k × _ => v p.1 p.2) := by
    intro Y u v huv y
    rcases huv.ge (mem_univ y) with ⟨q, rfl⟩ | hy
    · exact ⟨.inl q, rfl⟩
    · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hy
      exact ⟨.inr (j, p), rfl⟩
  obtain ⟨F, hF⟩ := exists_homeomorph_of_fibres_eq
    (p := Sum.elim hB fun p : Fin k × _ => ν p.1 p.2)
    (q := Sum.elim (hB'.comp Θe) fun p : Fin k × _ => ν'' p.1 p.2)
    (hB.continuous.sumElim (continuous_prod_of_discrete_left.2 fun j => (ν j).continuous))
    (hsurj _ _ hall)
    ((hB'.comp Θe).continuous.sumElim
      (continuous_prod_of_discrete_left.2 fun j => (ν'' j).continuous))
    (hsurj _ _ hall'') fun x y =>
      (seam_iff hmem hh hν hoff htor x y).trans
        (seam_iff hmem (hh'.comp hΘe.1) hν''
          (fun q j p e => hoff' (Θe q) (τ j) (flip j p) e) htor'' x y).symm
  -- boundary and unit tubes
  have hFp : ∀ q', F (B.param q') = B'.param q' := fun q' => by
    obtain ⟨hc, ho⟩ := mem_modelSurface_zero.1 q'.2
    let q : cubeExterior J := ⟨q', hc, fun hm => by
      obtain ⟨j, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 hm
      exact ho (e ▸ (h.circle_interior j t w ((show ‖w‖ < 1 from hw).le.trans one_le_two)).1)⟩
    rw [← hpar q q' rfl]
    exact (hF (.inl q)).trans (hpar' (Θe q) q' (hΘ _ ho))
  have hFt : ∀ a (p : TubeDomain), ‖(p.2 : ℂ)‖ ≤ 1 → F (B.tube a p) = B'.tube a p := fun a p hp => by
    have hp2 := hp.trans one_le_two
    let q : cubeExterior J := ⟨K a ((p.1 : ℝ), (p.2 : ℂ)), by
      refine ⟨?_, fun hm => ?_⟩
      · rcases p.1.2.1.eq_or_lt with h0 | h0
        · rw [← h0, (h.arc_ends a _ hp2).1]
          exact (mem_modelSurface_zero.1 (endPoint a false _).2).1
        rcases p.1.2.2.eq_or_lt with h1 | h1
        · rw [h1, (h.arc_ends a _ hp2).2]
          exact (mem_modelSurface_zero.1 (endPoint a true _).2).1
        obtain ⟨h0', h1', h2'⟩ := h.arc_interior a _ ⟨h0, h1⟩ _ hp2
        exact ⟨h0'.le, h1'.le, h2'.le⟩
      · obtain ⟨j, ⟨t, w⟩, hw, e⟩ := mem_iUnion.1 hm
        exact h.disjoint a j _ _ t w p.1.2 hp2 ((show ‖w‖ < 1 from hw).le.trans one_le_two) e.symm⟩
    rw [← htub q a p rfl]
    exact (hF (.inl q)).trans (htub' (Θe q) a p (hK a _ _ p.1.2 hp))
  -- the margins are forgotten
  let c : ArcIndex g f → C(TubeDomain, B.carrier) := fun a =>
    (F.symm : C(B'.carrier, B.carrier)).comp (B'.tube a)
  have hc : ∀ a p, ‖(p.2 : ℂ)‖ ≤ 1 → c a p = B.tube a p := fun a p hp => by
    show F.symm (B'.tube a p) = _
    rw [← hFt a p hp, F.symm_apply_apply]
  have hc0 : ∀ q', F.symm (B'.param q') = B.param q' := fun q' => by
    rw [← hFp q', F.symm_apply_apply]
  let T' : BottomTopTangle g f :=
    { toCobordism := B.toCobordism
      tube := c
      isEmbedding_tube := F.symm.isEmbedding.comp B'.isEmbedding_tube
      tube_zero := fun a w => (congrArg F.symm (B'.tube_zero a w)).trans (hc0 _)
      tube_one := fun a w => (congrArg F.symm (B'.tube_one a w)).trans (hc0 _)
      tube_notMem := fun a t w ht0 ht1 hm => by
        refine B'.tube_notMem a t w ht0 ht1 ?_
        rw [← B.range_param] at hm
        rw [← B'.range_param]
        obtain ⟨q', e⟩ := hm
        exact ⟨q', by rw [← hFp q', e]; exact F.apply_symm_apply _⟩ }
  have hret : T'.Presents M := hM.retube c _ _ _ _
    (fun a => image_congr fun p hp => hc a p (le_of_lt hp)) fun a p hp => hc a p hp.le
  exact BottomTopTangle.Presents.cobordism_equivalent
    (hret.of_homeomorph F hFp fun a p => F.apply_symm_apply _) hM'

end FiniteTypeFoundations.RelativeKirby

end

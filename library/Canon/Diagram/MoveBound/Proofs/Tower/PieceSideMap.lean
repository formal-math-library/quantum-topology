/-
The map of one side of a piece into the model in coordinates.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceFrontier
import Canon.Diagram.MoveBound.Proofs.Tower.PieceMap

/-!
# The map of one side

A map of the truncation of a coned piece into the truncated model, together with homotopies on the
boundary tori that end as bijections onto the links, gives a map of the piece into the model in
linear coordinates with boundedly many pieces, homotopic to the homeomorphism of the piece and the
model and a bijection of the tori onto the set where some cusp weighs one half.

## Main results

* `LowDimensionalTopology.Tower.IsConedPiece.exists_sideMap`.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten Set AbstractSimplicialComplex
  Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

universe u

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {C : CuspSystem S k} {q₀ : UpperHalfSpace} {R : ℝ} {n : ℕ}
  {Q : Set (EuclideanSpace ℝ (Fin 3))} {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
  {jQ : C(↥Q, X)} {comp : Fin k → Set (EuclideanSpace ℝ (Fin 3))}
  {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)}
  {vtx : Fin n → EuclideanSpace ℝ (Fin 3)} {a : Fin k → Fin n}
  {bary : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ} {j : (Fin n → ℝ) → X}
  {σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace}
  {z : Finset (Fin n) → Fin n → Fin 4 → ℝ} {Cl : Set (Fin 4 → ℝ)}

/-- **The map of one side.** -/
theorem IsConedPiece.exists_sideMap (hp : IsConedPiece C q₀ R Q T jQ comp K A vtx a bary j σ z)
    [Fintype (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl))]
    (hfam : IsLabelFamily (labels (distanceForm S.Γ q₀) '' Cl)) {M : ℕ}
    (Lm : (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) → ℝ) ≃L[ℝ] (Fin M → ℝ))
    (hlinkY : ∀ v, IsCuspVertex v →
      cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) v (1 / 2) ⊆
        truncatedModel (labels (distanceForm S.Γ q₀) '' Cl))
    (e : Fin k ≃ {v : ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) // IsCuspVertex v})
    (hsub : ∀ i, comp i ⊆ Q) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {N : ℕ}
    {Φ : (Fin n → ℝ) → ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) → ℝ}
    (hΦc : ContinuousOn Φ (truncation K A c))
    (hΦm : MapsTo Φ (truncation K A c) (truncatedModel (labels (distanceForm S.Γ q₀) '' Cl)))
    (hΦN : HasPiecesOn N Φ (truncation K A c))
    (G : Fin k → EuclideanSpace ℝ (Fin 3) × ℝ → Fin M → ℝ)
    (hGc : ∀ i, ContinuousOn (G i) (comp i ×ˢ Icc 0 1))
    (hGm : ∀ i, MapsTo (G i) (comp i ×ˢ Icc 0 1)
      (Lm '' cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) (e i).1 (1 / 2)))
    (hGN : ∀ i, HasPiecesOn N (G i) (comp i ×ˢ Icc 0 1))
    (hG0 : ∀ i, ∀ x ∈ comp i,
      G i (x, 0) = Lm (Φ (c • Pi.single (a i) (1 : ℝ) + (1 - c) • bary x)))
    (hG1 : ∀ i, BijOn (fun x => G i (x, 1)) (comp i)
      (Lm '' cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) (e i).1 (1 / 2)))
    (Ψ : ↥Q ≃ₜ truncatedModel (labels (distanceForm S.Γ q₀) '' Cl))
    (hΨ : ∀ c₁ : C(↥Q, truncatedModel (labels (distanceForm S.Γ q₀) '' Cl)),
      (∀ x : Q, (c₁ x).1 = Φ (bary x.1)) → c₁.Homotopic Ψ) :
    ∃ (F : EuclideanSpace ℝ (Fin 3) → Fin M → ℝ)
      (cF : C(↥Q, ↥(Lm '' truncatedModel (labels (distanceForm S.Γ q₀) '' Cl)))),
      HasPiecesOn (iteratedExp 9 (n + N + T.card + 8)) F Q ∧ (∀ x : Q, F x.1 = (cF x).1) ∧
      cF.Homotopic ((Ψ.trans (Lm.toHomeomorph.image _) :
        ↥Q ≃ₜ ↥(Lm '' truncatedModel (labels (distanceForm S.Γ q₀) '' Cl))) : C(_, _)) ∧
      InjOn F (⋃ i, comp i) ∧
      F '' (⋃ i, comp i) = Lm '' (Subtype.val ''
        {y : truncatedModel (labels (distanceForm S.Γ q₀) '' Cl) |
          ∃ v, IsCuspVertex v ∧ y.1 v = 1 / 2}) ∧
      ∀ i, ∀ x ∈ comp i, F x = G i (x, 1) := by
  set Y := truncatedModel (labels (distanceForm S.Γ q₀) '' Cl)
  obtain ⟨F, hFc, hFm, hFN, hFG, H, hHc, hHm, hH⟩ := hp.exists_pieceMap hc (Y := Lm '' Y)
    (Φ := fun y => Lm (Φ y)) (Lm.continuous.comp_continuousOn hΦc)
    (fun y hy => mem_image_of_mem _ (hΦm hy))
    (((hasPiecesOn_affine Lm.toLinearEquiv.toLinearMap.toAffineMap univ).comp hΦN
      (mapsTo_univ _ _)).mono (one_mul N).le) G hGc
    (fun i => (hGm i).mono_right (image_mono (hlinkY _ (e i).2))) hGN hG0
  let cF : C(↥Q, ↥(Lm '' Y)) :=
    ⟨fun x => ⟨F x.1, hFm x.2⟩,
      (hFc.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _⟩
  have hbase : ∀ x : Q, Φ (bary x.1) ∈ Y := fun x => by
    obtain ⟨w, hw, hwe⟩ := hHm (show ((0 : ℝ), x.1) ∈ Icc (0 : ℝ) 1 ×ˢ Q from
      ⟨left_mem_Icc.2 zero_le_one, x.2⟩)
    exact Lm.injective (hwe.trans (hH _ x.2).1) ▸ hw
  have hc₁c : Continuous fun x : Q => Φ (bary x.1) := by
    have h0 : Continuous fun x : Q => H (0, x.1) := hHc.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) fun x => ⟨left_mem_Icc.2 zero_le_one, x.2⟩
    refine (Lm.symm.continuous.comp h0).congr fun x => ?_
    simp [(hH _ x.2).1]
  let c₁ : C(↥Q, Y) := ⟨fun x => ⟨Φ (bary x.1), hbase x⟩, hc₁c.subtype_mk _⟩
  let img : Y ≃ₜ ↥(Lm '' Y) := Lm.toHomeomorph.image Y
  have himg : ((img : C(Y, ↥(Lm '' Y))).comp c₁).Homotopic cF :=
    ⟨{ toFun := fun p => ⟨H ((p.1 : ℝ), p.2.1), hHm ⟨p.1.2, p.2.2⟩⟩
       continuous_toFun := ((hHc.comp_continuous (by fun_prop)
         fun p => ⟨p.1.2, p.2.2⟩)).subtype_mk _
       map_zero_left := fun x => Subtype.ext ((hH _ x.2).1.trans rfl)
       map_one_left := fun x => Subtype.ext (hH _ x.2).2 }⟩
  have hbij : ∀ i, BijOn (fun x => Lm.symm (F x)) (comp i)
      (cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) (e i).1 (1 / 2)) := fun i => by
    refine ⟨fun x hx => ?_, fun x hx x' hx' he => ?_, fun y hy => ?_⟩
    · obtain ⟨w, hw, hwe⟩ := (hG1 i).mapsTo hx
      show Lm.symm (F x) ∈ _
      rw [hFG i x hx (hsub i hx), ← show Lm w = G i (x, 1) from hwe, Lm.symm_apply_apply]
      exact hw
    · have h := Lm.symm.injective he
      rw [hFG i x hx (hsub i hx), hFG i x' hx' (hsub i hx')] at h
      exact (hG1 i).injOn hx hx' h
    · obtain ⟨x, hx, hxy⟩ := (hG1 i).surjOn (mem_image_of_mem Lm hy)
      refine ⟨x, hx, ?_⟩
      show Lm.symm (F x) = y
      rw [hFG i x hx (hsub i hx), show G i (x, 1) = Lm y from hxy, Lm.symm_apply_apply]
  obtain ⟨hinj, himage⟩ := bijOn_iUnion_links hfam e hbij
  refine ⟨F, cF, hFN.mono (iteratedExp_le_iteratedExp (by norm_num) le_rfl), fun x => rfl, ?_,
    fun x hx x' hx' he => hinj hx hx' (congrArg Lm.symm he), ?_,
    fun i x hx => hFG i x hx (hsub i hx)⟩
  · exact himg.symm.trans ((ContinuousMap.Homotopic.refl _).comp (hΨ c₁ fun x => rfl))
  · rw [← himage, image_image]
    simp

end LowDimensionalTopology.Tower

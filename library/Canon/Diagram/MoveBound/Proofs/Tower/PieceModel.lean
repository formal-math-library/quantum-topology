/-
A hyperbolic piece and its image go boundedly to one model.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LinkChart
import Canon.Diagram.MoveBound.Proofs.Tower.ModelCore
import Canon.Diagram.MoveBound.Proofs.Tower.PieceBoundaryTori
import Canon.Diagram.MoveBound.Proofs.Tower.PieceCarrier
import Canon.Diagram.MoveBound.Proofs.Tower.PieceDeveloped
import Canon.Diagram.MoveBound.Proofs.Tower.PieceModelLemmas
import Canon.Diagram.MoveBound.Proofs.Tower.PieceRims

/-!
# The model of a hyperbolic piece

A hyperbolic piece of space and its image under a homeomorphism go, each by a map with boundedly
many pieces that is homotopic to a homeomorphism and one to one on the frontier, to the truncated
model of the developed complex of the piece, so that on the frontier the two maps differ by the
given map with pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_hyperbolicModel`: the model and the two maps.
-/

open Set Topology TopManifold Diagram Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten
  AbstractSimplicialComplex Complex
open scoped MatrixGroups Pointwise

noncomputable section

namespace LowDimensionalTopology.Tower

universe u

-- The statement alone takes a sixth of the default budget, and the proof most of the rest.
set_option maxHeartbeats 300000 in
open scoped Classical in
/-- The two maps of a piece and its image into the model. -/
theorem exists_model_maps {P : Set (EuclideanSpace ℝ (Fin 3))}
    {S : CompleteStructure ↥(univ \ boundary 3 P : Set P)} {k : ℕ} (C : CuspSystem S k)
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) {q₀ : UpperHalfSpace} {R R' : ℝ}
    {j : C(P, ↥(univ \ boundary 3 P : Set P))} {U : Fin k → Set (EuclideanSpace ℝ (Fin 3))}
    {T T' : Finset (Finset (EuclideanSpace ℝ (Fin 3)))} {n n' : ℕ}
    {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)}
    {vtx : Fin n → EuclideanSpace ℝ (Fin 3)} {a : Fin k → Fin n}
    {bary : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ}
    {jc : (Fin n → ℝ) → ↥(univ \ boundary 3 P : Set P)}
    {σ : Finset (Fin n) → (Fin n → ℝ) → UpperHalfSpace}
    {z : Finset (Fin n) → Fin n → Fin 4 → ℝ}
    (hp : IsConedPiece C q₀ R P T j U K A vtx a bary jc σ z)
    {K' : AbstractSimplicialComplex (Fin n')} {A' : Finset (Fin n')}
    {vtx' : Fin n' → EuclideanSpace ℝ (Fin 3)} {a' : Fin k → Fin n'}
    {bary' : EuclideanSpace ℝ (Fin 3) → Fin n' → ℝ}
    {jc' : (Fin n' → ℝ) → ↥(univ \ boundary 3 P : Set P)}
    {σ' : Finset (Fin n') → (Fin n' → ℝ) → UpperHalfSpace}
    {z' : Finset (Fin n') → Fin n' → Fin 4 → ℝ}
    (hp' : IsConedPiece C q₀ R' (H '' P) T'
      (j.comp ⟨(H.image P).symm, (H.image P).symm.continuous⟩) (fun i => H '' U i) K' A' vtx' a'
      bary' jc' σ' z')
    (hlab₁ : ∀ i, ∃ g₀ ∈ labels (distanceForm S.Γ q₀) (cuspVector (C.g i)),
      dist (g₀.1 q₀) q₀ ≤ R)
    (hlab₂ : ∀ i, ∃ g₀ ∈ labels (distanceForm S.Γ q₀) (cuspVector (C.g i)),
      dist (g₀.1 q₀) q₀ ≤ R')
    {Cl : Set (Fin 4 → ℝ)} {q : Set S.Γ → Fin 4 → ℝ}
    [Fintype (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl))]
    (hdev : IsDeveloped (lorentzRep.comp S.Γ.subtype) (distanceForm S.Γ q₀) timeForm futureCone
      Cl q)
    (hne : Cl.Nonempty)
    (hall : ∀ i, (timeForm (cuspVector (C.g i)))⁻¹ • cuspVector (C.g i) ∈ Cl)
    (hcusp : ∀ x ∈ Cl, x ∉ futureCone →
      ∃ i, ∃ γ : S.Γ, ∃ r : ℝ, x = r • lorentzRep γ.1 (cuspVector (C.g i)))
    {Nc : ℕ} (Fn : Finset S.Γ) (hFn : Fn.card ≤ Nc)
    (hcnt : ∀ γ : S.Γ, dist (γ.1 q₀) q₀ ≤ 4 * R → γ ∈ Fn)
    (hcnt' : ∀ γ : S.Γ, dist (γ.1 q₀) q₀ ≤ 4 * R' → γ ∈ Fn)
    (hj' : (ContinuousMap.id ↥(univ \ boundary 3 P : Set P)).Homotopic
      (j.comp ⟨Subtype.val, continuous_subtype_val⟩))
    (hfrU : frontier P = ⋃ i, U i)
    (hfrH : frontier (H '' P) = ⋃ i, H '' U i) (hUP : ∀ i, U i ⊆ P)
    (Tc : Fin k → Finset (Finset (EuclideanSpace ℝ (Fin 3))))
    (hTcs : ∀ i, Tc i ⊆ T ∧ U i = ⋃ s ∈ Tc i, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (cc : Fin k → ℂ → EuclideanSpace ℝ (Fin 3)) (dd : Fin k → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hcc : ∀ i, IsTorusChart (iteratedExp 8 (T.card + 10)) (U i) (cc i) (dd i))
    (Lt : Fin k → C(ℂ, UpperHalfSpace)) (π : Fin k → ℤ × ℤ → S.Γ)
    (hLt : ∀ i w, S.proj (Lt i w) = j ⟨cc i w, hUP i ((hcc i).apply_mem w)⟩)
    (hLtm : ∀ i w, Lt i w ∈ highPart (C.g i) 1)
    (hπ : ∀ i w (p : ℤ × ℤ), Lt i (w + (p.1 + p.2 * I)) = (π i p).1 (Lt i w))
    (hπu : ∀ i (o : UpperHalfSpace) (γ : S.Γ),
      γ • labels (distanceForm S.Γ o) (cuspVector (C.g i)) =
        labels (distanceForm S.Γ o) (cuspVector (C.g i)) → ∃! p, π i p = γ)
    {N : ℕ} {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : HasPiecesOn N g (frontier P)) (hgH : EqOn g H (frontier P))
    (Ψ : P ≃ₜ truncatedModel (labels (distanceForm S.Γ q₀) '' Cl))
    (hΨfr : Ψ '' (Subtype.val ⁻¹' frontier P) = {y | ∃ v, IsCuspVertex v ∧ y.1 v = 1 / 2})
    (hΨh : ∀ c : C(P, truncatedModel (labels (distanceForm S.Γ q₀) '' Cl)),
      (∃ lift : C(UpperHalfSpace, coneSlice timeForm futureCone),
        (∀ (γ : S.Γ) x, (lift (γ.1 x)).1 =
          actOnSlice (lorentzRep.comp S.Γ.subtype) timeForm γ (lift x).1) ∧
        ∀ x, developedPoint (distanceForm S.Γ q₀) timeForm Cl q (lift x).1 =
          (c (S.proj x).1).1) →
      c.Homotopic Ψ) :
    let M := Fintype.card (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl))
    ∀ (Lm : (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) → ℝ) ≃L[ℝ] (Fin M → ℝ))
      (Tm : Finset (Finset (Fin M → ℝ))),
      Lm '' truncatedModel (labels (distanceForm S.Γ q₀) '' Cl) =
        ⋃ s ∈ Tm, convexHull ℝ (s : Set (Fin M → ℝ)) →
      (∀ v, IsCuspVertex v →
        Lm '' cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) v (1 / 2) =
          ⋃ s ∈ Tm.filter (fun s => ∀ y ∈ s, y (Fintype.equivFin _ v) = 1 / 2),
            convexHull ℝ (s : Set (Fin M → ℝ)) ∧
        ∃ c d, IsTorusChart (iteratedExp 9 (8 * M + 10))
          (Lm '' cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) v (1 / 2)) c d) →
    let Nb := iteratedExp 10 (n + n' + Nc + M + 8) * (T.card + T'.card + 1) +
      iteratedExp 9 (8 * M + 10) + iteratedExp 8 (T.card + 10) + T.card + N
    let B := iteratedExp 9 (n + n' + iteratedExp 16 (Nb + M + 10) + T.card + T'.card + 8)
    ∃ (F F' : EuclideanSpace ℝ (Fin 3) → Fin M → ℝ)
      (cF : C(↥P, ↥(Lm '' truncatedModel (labels (distanceForm S.Γ q₀) '' Cl))))
      (cF' : C(↥(H '' P), ↥(Lm '' truncatedModel (labels (distanceForm S.Γ q₀) '' Cl))))
      (Ψ' : ↥(H '' P) ≃ₜ ↥(Lm '' truncatedModel (labels (distanceForm S.Γ q₀) '' Cl))),
      HasPiecesOn B F P ∧ (∀ x : P, F x.1 = (cF x).1) ∧
      cF.Homotopic (Ψ.trans (Lm.toHomeomorph.image _) : ↥P ≃ₜ
        ↥(Lm '' truncatedModel (labels (distanceForm S.Γ q₀) '' Cl))) ∧
      InjOn F (frontier P) ∧
      F '' frontier P = Subtype.val '' ((Ψ.trans (Lm.toHomeomorph.image _) : ↥P ≃ₜ
        ↥(Lm '' truncatedModel (labels (distanceForm S.Γ q₀) '' Cl))) ''
          (Subtype.val ⁻¹' frontier P)) ∧
      HasPiecesOn B F' (H '' P) ∧ (∀ x : H '' P, F' x.1 = (cF' x).1) ∧ cF'.Homotopic Ψ' ∧
      InjOn F' (frontier (H '' P)) ∧
      F' '' frontier (H '' P) = Subtype.val '' (Ψ' '' (Subtype.val ⁻¹' frontier (H '' P))) ∧
      EqOn (F' ∘ g) F (frontier P) := by
  intro M Lm Tm hTmu hlinks Nb B
  let Himg : C(P, ↥(H '' P)) := ⟨H.image P, (H.image P).continuous⟩
  let Hs : C(↥(H '' P), P) := ⟨(H.image P).symm, (H.image P).symm.continuous⟩
  let jQ' := j.comp Hs
  have hHs : ∀ (y : P), Hs (Himg y) = y := fun y => (H.image P).symm_apply_apply y
  have hccU : ∀ i w, cc i w ∈ U i := fun i w => (hcc i).apply_mem w
  -- the straight maps
  let incl : C(↥(univ \ boundary 3 P : Set P), P) := ⟨Subtype.val, continuous_subtype_val⟩
  have hji' : (ContinuousMap.id ↥(univ \ boundary 3 P : Set P)).Homotopic
      (jQ'.comp (Himg.comp incl)) := by
    rw [show jQ'.comp (Himg.comp incl) = j.comp incl from
      ContinuousMap.ext fun y => congrArg j (hHs _)]
    exact hj'
  obtain ⟨c₁, Φ, hc₁, hΦc, hΦm, hΦN, ⟨lift, hlγ, hlΦ⟩, hlevΦ⟩ :=
    hp.exists_carrier hlab₁ hdev hne hall Fn hFn hcnt incl hj'
  obtain ⟨c₂, Φ', hc₂, hΦc', hΦm', hΦN', ⟨lift', hlγ', hlΦ'⟩, hlevΦ'⟩ :=
    hp'.exists_carrier hlab₂ hdev hne hall Fn hFn hcnt' (Himg.comp incl) hji'
  let φ : Fin k → EuclideanSpace ℝ (Fin 3) →
      ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) → ℝ := fun i y =>
    Φ (c₁ • Pi.single (a i) (1 : ℝ) + (1 - c₁) • bary y)
  let φ' : Fin k → EuclideanSpace ℝ (Fin 3) →
      ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl) → ℝ := fun i y =>
    Φ' (c₂ • Pi.single (a' i) (1 : ℝ) + (1 - c₂) • bary' y)
  let Φb := iteratedExp 10 (n + n' + Nc + M + 8)
  have hbd : Φb * T.card ≤ Nb ∧ Φb * T'.card ≤ Nb ∧ iteratedExp 9 (8 * M + 10) ≤ Nb ∧
      iteratedExp 8 (T.card + 10) ≤ Nb ∧ T.card ≤ Nb ∧ N ≤ Nb ∧
      Φb ≤ iteratedExp 16 (Nb + M + 10) := modelMaps_bound rfl
  have hΦb : iteratedExp 10 (n + Nc + M + 8) ≤ Φb :=
    iteratedExp_mono_right _ (by omega)
  have hΦb' : iteratedExp 10 (n' + Nc + M + 8) ≤ Φb :=
    iteratedExp_mono_right _ (by omega)
  have hφ : ∀ i, ContinuousOn (φ i) (U i) ∧ HasPiecesOn Nb (φ i) (U i) := fun i =>
    hp.levelMap hc₁ hΦc (hΦN.mono hΦb) i (hUP i) hbd.1
  have hφ' : ∀ i, ContinuousOn (φ' i) (H '' U i) ∧ HasPiecesOn Nb (φ' i) (H '' U i) := fun i =>
    hp'.levelMap hc₂ hΦc' (hΦN'.mono hΦb') i (image_mono (hUP i)) hbd.2.1
  have hone : ∀ i, labels (distanceForm S.Γ q₀) (lorentzRep (1 : S.Γ).1 (cuspVector (C.g i))) =
      labels (distanceForm S.Γ q₀) (cuspVector (C.g i)) := fun i => by
    rw [OneMemClass.coe_one, map_one]
    rfl
  have honem : ∀ i w, Lt i w ∈ (1 : S.Γ).1 '' highPart (C.g i) 1 := fun i w =>
    ⟨_, hLtm i w, rfl⟩
  obtain ⟨e, G, G', hG, hG', hGG'⟩ := exists_rims C hdev hcusp hall Lm (N := Nb)
    (fun v hv => by
      obtain ⟨cl, dl', hcl⟩ := (hlinks v hv).2
      exact ⟨cl, dl', hcl.mono hbd.2.2.1⟩)
    U Tc (fun i => (hTcs i).2) (fun i => (Finset.card_le_card (hTcs i).1).trans hbd.2.2.2.2.1) H
    (fun i => (hg.mono_set (hfrU ▸ subset_iUnion U i)).mono hbd.2.2.2.2.2.1)
    (fun i => hgH.mono (hfrU ▸ subset_iUnion U i)) cc dd (fun i => (hcc i).mono hbd.2.2.2.1) Lt π hπ
    hπu φ φ' (fun i => (hφ i).1) (fun i => (hφ' i).1) (fun i => (hφ i).2) (fun i => (hφ' i).2)
    (fun i => by
      have h := hlevΦ i ⟨cc i, (hcc i).continuous⟩ (fun w => hUP i (hccU i w)) (hccU i) (Lt i)
        (hLt i) 1 (honem i)
      rw [hone] at h
      exact h)
    (fun i => by
      have h := hlevΦ' i ⟨H ∘ cc i, H.continuous.comp (hcc i).continuous⟩
        (fun w => ⟨_, hUP i (hccU i w), rfl⟩) (fun w => ⟨_, hccU i w, rfl⟩) (Lt i)
        (fun w => (hLt i w).trans (congrArg j (hHs ⟨cc i w, hUP i (hccU i w)⟩).symm)) 1 (honem i)
      rw [hone] at h
      obtain ⟨L, h1, h2, h3⟩ := h
      exact ⟨L, h1, h2, fun v w γ hvw => h3 v w γ (congrArg H hvw)⟩)
  let N₈ := iteratedExp 16 (Nb + M + 10)
  have hlinkY : ∀ v, IsCuspVertex v →
      cuspLink (chainComplex (labels (distanceForm S.Γ q₀) '' Cl)) v (1 / 2) ⊆
        truncatedModel (labels (distanceForm S.Γ q₀) '' Cl) := fun v hv =>
    subset_of_image_eq_biUnion Lm.injective (Finset.filter_subset _ _) hTmu (hlinks v hv).1
  obtain ⟨F, cF, hFN, hFc, hFΨ, hFi, hFim, hFG⟩ := hp.exists_sideMap hdev.family Lm hlinkY e hUP
    hc₁ hΦc hΦm (hΦN.mono (hΦb.trans hbd.2.2.2.2.2.2)) G (fun i => (hG i).1) (fun i => (hG i).2.1)
    (fun i => (hG i).2.2.1) (fun i => (hG i).2.2.2.1) (fun i => (hG i).2.2.2.2) Ψ
    (fun c hcx' => hΨh c ⟨lift, hlγ, fun y => (hlΦ y).trans (hcx' _).symm⟩)
  let Ψ₁ : ↥(H '' P) ≃ₜ truncatedModel (labels (distanceForm S.Γ q₀) '' Cl) :=
    (H.image P).symm.trans Ψ
  obtain ⟨F', cF', hFN', hFc', hFΨ', hFi', hFim', hFG'⟩ := hp'.exists_sideMap hdev.family Lm
    hlinkY e (fun i => image_mono (hUP i)) hc₂ hΦc' hΦm' (hΦN'.mono (hΦb'.trans hbd.2.2.2.2.2.2)) G'
    (fun i => (hG' i).1) (fun i => (hG' i).2.1) (fun i => (hG' i).2.2.1)
    (fun i => (hG' i).2.2.2.1) (fun i => (hG' i).2.2.2.2) Ψ₁
    (fun c hcx' => by
      have h : (c.comp Himg).Homotopic Ψ :=
        hΨh _ ⟨lift', hlγ', fun y => (hlΦ' y).trans (hcx' _).symm⟩
      have h' := h.comp (ContinuousMap.Homotopic.refl Hs)
      rwa [show (c.comp Himg).comp Hs = c from
        ContinuousMap.ext fun y => congrArg c ((H.image P).apply_symm_apply y)] at h')
  have hFle : iteratedExp 9 (n + N₈ + T.card + 8) ≤
      iteratedExp 9 (n + n' + N₈ + T.card + T'.card + 8) := iteratedExp_mono_right 9 (by omega)
  have hFle' : iteratedExp 9 (n' + N₈ + T'.card + 8) ≤
      iteratedExp 9 (n + n' + N₈ + T.card + T'.card + 8) := iteratedExp_mono_right 9 (by omega)
  refine ⟨F, F', cF, cF', Ψ₁.trans (Lm.toHomeomorph.image _), hFN.mono hFle, hFc, hFΨ, hfrU ▸ hFi,
    ?_, hFN'.mono hFle', hFc', hFΨ', hfrH ▸ hFi', ?_, ?_⟩
  · exact image_eq_image_model Ψ Lm ((congrArg (F '' ·) hfrU).trans hFim) hΨfr
  · exact image_eq_image_model Ψ₁ Lm ((congrArg (F' '' ·) hfrH).trans hFim')
      ((image_symm_trans_frontier H Ψ).trans hΨfr)
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hfrU.subset hy)
    show F' (g y) = F y
    rw [hgH hy, hFG' i _ (mem_image_of_mem H hi), hFG i y hi]
    exact hGG' i y hi


/-- **The model of a hyperbolic piece.** -/
theorem exists_hyperbolicModel (d t N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
    (hP₀ : IsPolyhedronWith t P) (hP₀' : IsPolyhedronWith t (H '' P)) (hc : IsConnected P)
    (hman : IsTopologicalManifold 3 P)
    (htor : ∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle))
    (hS₀ : ∃ S : CompleteStructure ↥(univ \ boundary 3 P : Set P), S.volume < ⊤)
    (hg : HasPiecesOn N g (frontier P)) (hgH : EqOn g H (frontier P)) :
    let B := iteratedExp ((d + 2) ^ 8) (t + N + 10)
    ∃ (n : ℕ) (Y : Set (Fin n → ℝ)) (S : Finset (Finset (Fin n → ℝ)))
      (F F' : EuclideanSpace ℝ (Fin 3) → Fin n → ℝ) (c : C(P, Y)) (c' : C(H '' P, Y))
      (Ψ : P ≃ₜ Y) (Ψ' : H '' P ≃ₜ Y),
      n ≤ B ∧ S.card ≤ B ∧ (∀ s ∈ S, s.card ≤ 4) ∧
      Y = ⋃ s ∈ S, convexHull ℝ (s : Set (Fin n → ℝ)) ∧
      HasPiecesOn B F P ∧ (∀ x : P, F x.1 = (c x).1) ∧ c.Homotopic Ψ ∧
      InjOn F (frontier P) ∧
      F '' frontier P = Subtype.val '' (Ψ '' (Subtype.val ⁻¹' frontier P)) ∧
      HasPiecesOn B F' (H '' P) ∧ (∀ x : H '' P, F' x.1 = (c' x).1) ∧ c'.Homotopic Ψ' ∧
      InjOn F' (frontier (H '' P)) ∧
      F' '' frontier (H '' P) = Subtype.val '' (Ψ' '' (Subtype.val ⁻¹' frontier (H '' P))) ∧
      EqOn (F' ∘ g) F (frontier P) := by
  classical
  intro B
  obtain ⟨S, hS⟩ := hS₀
  set x := t + N + 10
  -- complexes
  have hcx : ∀ {Q : Set (EuclideanSpace ℝ (Fin 3))}, IsPolyhedronWith t Q →
      ∃ T : Finset (Finset (EuclideanSpace ℝ (Fin 3))), T.card ≤ (128 * x + 4) ^ 12 ∧
        (∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
          AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
          ∀ u ⊆ s, u.Nonempty → u ∈ T) ∧
        (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set _) ∩ convexHull ℝ (u : Set _) ⊆
          convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u)) ∧
        Q = (⋃ s ∈ T, convexHull ℝ (s : Set _)) ∧
        ∀ y ∈ frontier Q, ∃ s ∈ T, convexHull ℝ (s : Set _) ⊆ frontier Q ∧
          y ∈ convexHull ℝ (s : Set _) := fun {Q} hQ => by
    obtain ⟨T, h1, h2, h3, h4, h5⟩ := hQ.exists_complex_affine
      (hasPiecesOn_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (0 : ℝ)) Q)
      continuousOn_const
    refine ⟨T, h1.trans (Nat.pow_le_pow_left ?_ _), fun s hs => ⟨(h2 s hs).1, (h2 s hs).2.1,
      (h2 s hs).2.2.1, (h2 s hs).2.2.2.1⟩, h3, h4, h5⟩
    simp only [Module.finrank_self]
    omega
  obtain ⟨T, hTc, hT, hint, hP, hfr⟩ := hcx hP₀
  obtain ⟨T', hTc', hT', hint', hP', hfr'⟩ := hcx hP₀'
  have hcpt : IsCompact P := hP₀.isCompact
  have : CompactSpace P := isCompact_iff_compactSpace.1 hcpt
  -- the frame and the tori
  obtain ⟨k, C, q₀, E, j, xv, xv', b, dl, hor, hemb, hopen, hcore, hbd, -, hj', hxv, hxv', hedge,
    hedge', hbv, hloop, hd, hlab, hshift, hcount⟩ :=
    exists_pushed_frame H hman hc hT hint hP hfr htor hT' hint' hP' hg hgH S hS
  set D := iteratedExp 40 (T.card + T'.card + N + 10)
  obtain ⟨U, Tc, ι, hk, hfrU, hUd, hU, hTcs, hι, hUb⟩ :=
    exists_boundary_tori hman hcpt hT hfr htor E b hbv
  have hchart : ∀ i, ∃ cc dd, IsTorusChart (iteratedExp 8 (T.card + 10)) (U i) cc dd := fun i => by
    obtain ⟨cc, dd, hcd⟩ := exists_torusChart
      (fun s hs => ⟨(hT s ((hTcs i).1 hs)).1, (hT s ((hTcs i).1 hs)).2.1,
        (hT s ((hTcs i).1 hs)).2.2.1, (hTcs i).2.1 s hs⟩)
      (fun s hs u hu => hint s ((hTcs i).1 hs) u ((hTcs i).1 hu)) (hTcs i).2.2 (hU i).2.2.2
    exact ⟨cc, dd, hcd.mono
      (iteratedExp_mono_right _ (Nat.add_le_add_right (Finset.card_le_card (hTcs i).1) _))⟩
  choose cc dd hcc using hchart
  have hccU : ∀ i w, cc i w ∈ U i := fun i w => (hcc i).apply_mem w
  have hUP : ∀ i, U i ⊆ P := fun i => (hU i).2.2.1
  let bP : Fin k → P := fun i => boundaryPartIncl (E i) (b i)
  have hbPU : ∀ i, (bP i).1 ∈ U i := fun i => (hι i (b i)).symm ▸ (ι i (b i)).2
  -- the lifts of the tori
  choose Lt π hLt hLtm hbhigh hπ hπu using fun i => exists_boundary_lift C j hxv hbd b hloop i
    (hcc i) (hUP i) (fun y hy => hUb i y hy) (ι i) (hι i)
  have hregion : ∀ i (y : P), y.1 ∈ U i → j y ∈ S.proj '' highPart (C.g i) 1 := fun i y hy => by
    obtain ⟨w, hw⟩ := (hcc i).range_eq.symm ▸ hy
    exact ⟨Lt i w, hLtm i w, (hLt i w).trans (congrArg j (Subtype.ext hw))⟩
  -- the piece
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  obtain ⟨n, K, A, vtx, a, bary, jc, σ, z, hn, hp⟩ := exists_conedPiece hT hint hP U hUd
    (fun i y hy => by
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 ((hTcs i).2.2 ▸ hy)
      exact ⟨s, (hTcs i).1 hs, (hTcs i).2.2.symm ▸ fun w hw => mem_biUnion hs hw, hys⟩)
    (fun i => (hU i).2.1.isPreconnected) j hregion xv hxv hD0 hedge bP hbv hbPU 1
    (fun i => ⟨_, hbhigh i, rfl⟩) (fun i => by
      rw [Pi.one_apply, show ((1 : S.Γ).1 q₀) = q₀ from rfl, dist_self]
      exact hD0)
  -- the image
  have hHUd : Pairwise fun i i' => Disjoint (H '' U i) (H '' U i') := fun i i' hii =>
    disjoint_image_of_injective H.injective (hUd hii)
  have hfrH : frontier (H '' P) = ⋃ i, H '' U i := by
    rw [← H.image_frontier, hfrU, image_iUnion]
  have hHUc : ∀ i, IsClosed (H '' U i) := fun i => H.isClosedMap _ (hU i).1
  have hcomp' : ∀ i, ∀ y ∈ H '' U i, ∃ s ∈ T',
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ H '' U i ∧
        y ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := fun i y hy => by
    obtain ⟨s, hs, hsfr, hys⟩ := hfr' y (hfrH ▸ mem_iUnion.2 ⟨i, hy⟩)
    exact ⟨s, hs, subset_of_isPreconnected_of_mem hHUc hHUd (convex_convexHull ℝ _).isPreconnected
      (hfrH ▸ hsfr) hys hy, hys⟩
  obtain ⟨n', K', A', vtx', a', bary', jc', σ', z', hn', hp'⟩ :=
    exists_conedImage H C j hUP hHUd (fun i => (hU i).2.1.isPreconnected) hT' hint' hP' hcomp'
      hregion xv xv' hxv' hedge' bP hbPU hbhigh dl hd hshift
  -- the counts
  set Nc := iteratedExp 3 (D + 8 * (n + n' + 2) * D + 10)
  obtain ⟨Fn, hFn, hFnc⟩ := hcount (8 * (n + n' + 2) * D)
  have hmul : ∀ a b E : ℕ, 4 * ((a + 2) * (E : ℝ)) ≤ ((8 * (a + b + 2) * E : ℕ) : ℝ) ∧
      4 * ((b + 2) * (2 * (E : ℝ))) ≤ ((8 * (a + b + 2) * E : ℕ) : ℝ) ∧
      (E : ℝ) ≤ (a + 2) * (E : ℝ) ∧ (E : ℝ) ≤ (b + 2) * (2 * (E : ℝ)) := fun a b E => by
    have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) E)
    have hb := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) E)
    have hE := Nat.cast_nonneg (α := ℝ) E
    refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  have hcnt : ∀ γ : S.Γ, dist (γ.1 q₀) q₀ ≤ 4 * ((n + 2) * (D : ℝ)) → γ ∈ Fn := fun γ h =>
    hFnc γ (h.trans (hmul n n' D).1)
  have hcnt' : ∀ γ : S.Γ, dist (γ.1 q₀) q₀ ≤ 4 * ((n' + 2) * (2 * (D : ℝ))) → γ ∈ Fn := fun γ h =>
    hFnc γ (h.trans (hmul n n' D).2.1)
  have hlab₁ : ∀ i, ∃ g₀ ∈ labels (distanceForm S.Γ q₀) (cuspVector (C.g i)),
      dist (g₀.1 q₀) q₀ ≤ (n + 2) * (D : ℝ) := fun i => by
    obtain ⟨g₀, h1, h2⟩ := hlab i
    exact ⟨g₀, h1, h2.trans (hmul n n' D).2.2.1⟩
  have hlab₂ : ∀ i, ∃ g₀ ∈ labels (distanceForm S.Γ q₀) (cuspVector (C.g i)),
      dist (g₀.1 q₀) q₀ ≤ (n' + 2) * (2 * (D : ℝ)) := fun i => by
    obtain ⟨g₀, h1, h2⟩ := hlab i
    exact ⟨g₀, h1, h2.trans (hmul n n' D).2.2.2⟩
  -- the developed complex
  have hbfr : boundary 3 P = Subtype.val ⁻¹' frontier P := boundary_eq_preimage_frontier hman
  have hintX : (univ \ boundary 3 P : Set P) = Subtype.val ⁻¹' interior P := by
    ext y
    rw [hbfr, mem_sdiff, mem_preimage, mem_preimage, hcpt.isClosed.frontier_eq, mem_sdiff]
    simp [y.2]
  have hXint : Subtype.val '' (univ \ boundary 3 P : Set P) = interior P := by
    rw [hintX, Subtype.image_preimage_coe, inter_eq_right]
    exact interior_subset
  have hint₀ : IsConnected (interior P) := isConnected_interior_of_completeStructure S hXint
  have htri : ∀ i, ∃ s ∈ T, 3 ≤ s.card ∧
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ U i := fun i => by
    obtain ⟨s, hs, h3⟩ := exists_three_le_card (hcc i)
      (fun s hs u hu => hint s ((hTcs i).1 hs) u ((hTcs i).1 hu)) (hTcs i).2.2
    exact ⟨s, (hTcs i).1 hs, h3, (hTcs i).2.2.symm ▸ fun w hw => mem_biUnion hs hw⟩
  obtain ⟨Cl, q, hdev, hne, hall, hcusp, hfin, hcard⟩ := hp.exists_developed hor hlab₁
    (fun s hs => ⟨(hT s hs).1, (hT s hs).2.2⟩) hint hP hfr hfrU (fun i => (hU i).1) hUd htri
    hint₀.isPreconnected hint₀.nonempty hemb (fun W hW hWsub => hopen W hW (hintX ▸ hWsub))
    (fun y hy => hintX ▸ hcore y hy) Fn hFn hcnt
  let : Fintype (ChainOrbit (labels (distanceForm S.Γ q₀) '' Cl)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  have hcc' : S.IsCuspCoordinates C.m C.l C.g C.a C.b :=
    ⟨C.linearIndependent, C.apply_m, C.apply_l, C.eq_of_meet, C.cover⟩
  obtain ⟨Ψ, hΨfr, hΨh⟩ := exists_homeomorph_truncatedModel hman htor hcc' hdev sliceHomeomorph
    sliceHomeomorph_apply_smul (exists_torus_cuspLink hcc' hdev hcusp)
  obtain ⟨Lm, Tm, hTm, -, hTms, -, hTmu, hlinks⟩ := exists_modelComplex_charts hcc' hdev hcusp
  obtain ⟨hM, hTmB, hFB⟩ := hyperbolicModel_bound (x := x) (N := N) (by omega) (by omega) hTc hTc'
    hk hn hn' (hcard.trans le_rfl)
  have hB200 : iteratedExp 200 x ≤ B := iteratedExp_le_iteratedExp
    (le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ d + 2 by omega) 8)) le_rfl
  obtain ⟨F, F', cF, cF', Ψ₁, hFN, hFc, hFΨ, hFi, hFim, hFN', hFc', hFΨ', hFi', hFim', hFg⟩ :=
    exists_model_maps C H hp hp' hlab₁ hlab₂ hdev hne hall hcusp Fn hFn hcnt hcnt' hj' hfrU
      hfrH hUP Tc (fun i => ⟨(hTcs i).1, (hTcs i).2.2⟩) cc dd hcc Lt π hLt hLtm hπ hπu hg hgH Ψ hΨfr
      hΨh Lm Tm hTmu (fun v hv => hlinks v hv)
  exact ⟨_, _, Tm, F, F', cF, cF', _, Ψ₁, hM.trans hB200, (hTm.trans hTmB).trans hB200,
    fun s hs => (hTms s hs).2.1, hTmu, hFN.mono (hFB.trans hB200), hFc, hFΨ, hFi, hFim,
    hFN'.mono (hFB.trans hB200), hFc', hFΨ', hFi', hFim', hFg⟩

end LowDimensionalTopology.Tower

end

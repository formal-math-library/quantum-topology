/-
The two balls of a solid torus cut open along a disc.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Glue
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.CellSurfaces
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.ConeSplit
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.Extend
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# The balls of a cut solid torus

Cutting a piece of space along a disc leaves a piece that maps back two to one over the disc.  If
that piece is a ball and a curve on the frontier off the disc separates the two sheets over it,
the cone on the curve in the straightened ball is a second disc, and the two balls beside it map
one to one onto two balls that make up the piece and meet in the two discs, all straightened with
boundedly many pieces.

## Main results

* `LowDimensionalTopology.Tower.IsStraightened.change_basis`: any simplex serves for straightening.
* `LowDimensionalTopology.Tower.frontier_image_of_injOn`: embeddings of compact sets of space keep frontiers.
* `LowDimensionalTopology.Tower.exists_cells_of_cutBall`: **the balls and the discs**.

This file contains auxiliary lemmas only.
-/

open Set Metric Function Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Any simplex serves for straightening.** -/
theorem IsStraightened.change_basis {ι V E : Type*} [Nonempty ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : ℕ} {b : AffineBasis ι ℝ E} {X B : Set V}
    (h : IsStraightened K b X B) (b' : AffineBasis ι ℝ E) : IsStraightened K b' X B := by
  classical
  obtain ⟨hB, f, fi, hinv, hbij, hrim, hc, hic, hp, hip⟩ := h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let T : E ≃ᵃ[ℝ] E :=
    ((AffineEquiv.vaddConst ℝ (b i₀)).symm.trans
      ((b.basisOf i₀).equiv (b'.basisOf i₀) (Equiv.refl _)).toAffineEquiv).trans
      (AffineEquiv.vaddConst ℝ (b' i₀))
  have hT : ∀ i, T (b i) = b' i := fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · simp [T]
    · simp only [T, AffineEquiv.trans_apply, AffineEquiv.vaddConst_symm_apply,
        LinearEquiv.coe_toAffineEquiv, AffineEquiv.vaddConst_apply]
      rw [← b.basisOf_apply i₀ ⟨i, hi⟩, Module.Basis.equiv_apply, b'.basisOf_apply]
      simp
  have himg : T '' convexHull ℝ (range b) = convexHull ℝ (range b') := by
    rw [show ⇑T = ⇑T.toAffineMap from rfl, AffineMap.image_convexHull, ← range_comp]
    exact congrArg _ (congrArg range (funext hT))
  let H : E ≃ₜ E := (AffineEquiv.toContinuousAffineEquiv T).toHomeomorph
  have hback : MapsTo T.symm (convexHull ℝ (range b')) (convexHull ℝ (range b)) := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := himg.superset hy
    simpa using hx
  refine ⟨hB, T ∘ f, fi ∘ T.symm, ⟨fun x hx => ?_, fun y hy => ?_⟩, ?_, ?_,
    H.continuous.comp_continuousOn hc, hic.comp H.symm.continuous.continuousOn hback,
    ((hasPiecesOn_affine T.toAffineMap univ).comp hp (mapsTo_univ _ _)).mono (by simp),
    (hip.comp (hasPiecesOn_affine T.symm.toAffineMap _) hback).mono (by simp)⟩
  · simp [hinv.left hx]
  · simp [hinv.right (hback hy)]
  · exact himg ▸ (T.injective.injOn.bijOn_image).comp hbij
  · rw [image_comp, hrim, ← himg]
    exact H.image_frontier _

/-- **Embeddings of compact sets of space keep frontiers.** -/
theorem frontier_image_of_injOn {q : Space3 → Space3} {B : Set Space3} (hB : IsCompact B)
    (hc : ContinuousOn q B) (hq : InjOn q B) :
    frontier (q '' B) = q '' frontier B ∧
      ((interior B).Nonempty → (interior (q '' B)).Nonempty) := by
  have hA : IsCompact (q '' B) := hB.image_of_continuousOn hc
  have hopen : ∀ {p : Space3 → Space3} {C O : Set Space3}, ContinuousOn p C → InjOn p C →
      IsOpen O → O ⊆ C → p '' O ⊆ interior (p '' C) := fun hp hpi hO hOC =>
    (Brouwer.isOpen_image_of_injOn hO (hp.mono hOC) (hpi.mono hOC)).subset_interior_iff.2
      (image_mono hOC)
  have h1 := hopen hc hq isOpen_interior interior_subset
  refine ⟨?_, fun h => (h.image q).mono h1⟩
  have hi : LeftInvOn (invFunOn q B) q B := hq.leftInvOn_invFunOn
  have h2 : invFunOn q B '' interior (q '' B) ⊆ interior B := by
    have := hopen (Jordan.continuousOn_invFunOn hB hc hq)
      (invFunOn_injOn_image q B) isOpen_interior interior_subset
    rwa [hi.image_image] at this
  rw [hA.isClosed.frontier_eq, hB.isClosed.frontier_eq]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨b, hb, rfl⟩, hni⟩
    exact ⟨b, ⟨hb, fun h => hni (h1 (mem_image_of_mem q h))⟩, rfl⟩
  · rintro _ ⟨b, ⟨hb, hni⟩, rfl⟩
    exact ⟨mem_image_of_mem q hb, fun h => hni (hi hb ▸ h2 (mem_image_of_mem _ h))⟩

/-- The rim and the rest of a disc under an embedding of it. -/
theorem IsDiscWithRim.image_of_injOn {D Z : Set Space3} (h : IsDiscWithRim D Z)
    {q : Space3 → Space3} (hc : ContinuousOn q D) (hq : InjOn q D) :
    IsDiscWithRim (q '' D) (q '' Z) := by
  obtain ⟨j, hj, hji, rfl, rfl⟩ := h
  exact ⟨q ∘ j, hc.comp hj (mapsTo_image j _), hq.comp hji (mapsTo_image j _),
    image_comp _ _ _, image_comp _ _ _⟩

variable {m : ℕ} {X X₁ D Z E E' : Set Space3} {q : Space3 → Space3}

/-- **The balls and the discs.**  `X₁` is a ball cut from `X` along the disc `D`, `q` maps back
with two sheets `E`, `E'` over the disc, and `Z` is a curve on the frontier off them that bounds no
disc there.  Then `X` is two straightened balls that meet in `D` and in a straightened disc with
rim `q '' Z`, and their sides are connected. -/
theorem exists_cells_of_cutBall
    (hball : ∀ (t : ℕ) (C : Set Space3), IsPolyhedronWith t C → IsConnected C →
      (interior C).Nonempty → Nonempty (frontier C ≃ₜ sphere (0 : Space3) 1) →
      ∃ (h : Space3 ≃ₜ Space3) (c : AffineBasis (Fin 4) ℝ Space3),
        HasPieces (iteratedExp 30 (t + 30)) h ∧
          h '' frontier C = frontier (convexHull ℝ (range c)))
    (hX₁ : IsPolyhedronWith m X₁) (hconn : IsConnected X₁) (hne : (interior X₁).Nonempty)
    (hsph : Nonempty (frontier X₁ ≃ₜ sphere (0 : Space3) 1))
    (hqp : HasPiecesOn m q X₁) (hqc : ContinuousOn q X₁) (himg : q '' X₁ = X)
    (hfr : frontier X₁ = X₁ ∩ q ⁻¹' (frontier X ∪ D)) (hinj : InjOn q (X₁ \ q ⁻¹' D))
    (hD : IsDiscWithRim D (frontier X ∩ D)) (hDp : IsPolyhedronWith m D)
    (hE : IsDiscWithRim E (E ∩ q ⁻¹' frontier X)) (hE' : IsDiscWithRim E' (E' ∩ q ⁻¹' frontier X))
    (hEE : E ∪ E' = X₁ ∩ q ⁻¹' D) (hEinj : InjOn q E)
    (hE'inj : InjOn q E') (hqE : q '' E = D) (hqE' : q '' E' = D)
    (hZp : IsPolyhedronWith m Z) (hZ : Z ⊆ X₁ ∩ q ⁻¹' (frontier X \ D))
    (hJ : Jordan.IsJordanCurve Z)
    (hess : ∀ Y, IsDiscWithRim Y Z → Y ⊆ X₁ → ¬ MapsTo q Y (frontier X)) :
    ∃ (A : Fin 2 → Set Space3) (S : Set Space3) (c : AffineBasis (Fin 4) ℝ Space3)
      (b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)),
      X = A 0 ∪ A 1 ∧ A 0 ∩ A 1 = D ∪ S ∧ Disjoint D S ∧ frontier X ∩ S = q '' Z ∧
      (∀ i, frontier (A i) = frontier X ∩ A i ∪ (D ∪ S)) ∧
      (∀ i, IsStraightened (iteratedExp 130 (m + 30)) c (A i) (frontier (A i))) ∧
      IsStraightened (iteratedExp 130 (m + 30)) b D (frontier X ∩ D) ∧
      IsStraightened (iteratedExp 130 (m + 30)) b S (frontier X ∩ S) ∧
      ∀ i, ((frontier X ∩ A i) \ (D ∪ S)).Nonempty ∧
        IsPreconnected ((frontier X ∩ A i) \ (D ∪ S)) := by
  classical
  set M := iteratedExp 30 (m + 30)
  set n := (6 * M ^ 2 + 128 * m + 2) ^ 12
  obtain ⟨h, c, hh, hhfr⟩ := hball m X₁ hX₁ hconn hne hsph
  set U := frontier X₁ with hUdef
  have hXc : IsCompact X₁ := hX₁.isCompact
  have hUX : U ⊆ X₁ := hXc.isClosed.frontier_subset
  have hhX : h '' X₁ = convexHull ℝ (range c) :=
    eq_convexHull_of_frontier_eq c.ind (hXc.image h.continuous)
      (h.image_interior X₁ ▸ hne.image h) (by rw [← h.image_frontier, hhfr])
  have hZU : Z ⊆ U := fun a ha => hfr.superset ⟨(hZ ha).1, .inl (hZ ha).2.1⟩
  have hEU : E ∪ E' ⊆ U := fun a ha => hfr.superset ⟨(hEE ▸ ha).1, .inr (hEE ▸ ha).2⟩
  have hhZ : IsPolyhedronWith n (h '' Z) :=
    hZp.image (hh.mono_set (subset_univ Z)) h.continuous.continuousOn
  obtain ⟨Y, Y', B, B', S, hY, hY', hS, hYun, hYmeet, hBun, hBmeet, hfB, hfB', hYS, hY'S, hSU,
    hBU, hB'U, hcone, hBint, hB'int⟩ := exists_coneSplit c hhZ
    (hhfr ▸ image_mono hZU) (by
      obtain ⟨γ, hγ, hγi, rfl⟩ := id hJ
      exact ⟨h ∘ γ, h.continuous.comp hγ, h.injective.comp hγi, range_comp h γ⟩)
  -- everything read in the cut piece
  have hsymm : ∀ A : Set Space3, h.symm '' A = h ⁻¹' A := fun A => congrFun h.image_symm A
  have hrimZ : h ⁻¹' (h '' Z) = Z := h.injective.preimage_image _
  have hU' : h ⁻¹' frontier (convexHull ℝ (range c)) = U := by
    rw [← hhfr, h.injective.preimage_image]
  have hX' : h ⁻¹' convexHull ℝ (range c) = X₁ := by rw [← hhX, h.injective.preimage_image]
  have hdisc : ∀ {A : Set Space3}, IsDiscWithRim A (h '' Z) → IsDiscWithRim (h ⁻¹' A) Z :=
    fun hA => by simpa [hsymm, hrimZ] using IsDiscWithRim.image hA h.symm
  have hYd := hdisc hY
  have hY'd := hdisc hY'
  have hSd := hdisc hS
  have hYu : h ⁻¹' Y ∪ h ⁻¹' Y' = U := by rw [← preimage_union, hYun, hU']
  have hYi : h ⁻¹' Y ∩ h ⁻¹' Y' = Z := by rw [← preimage_inter, hYmeet, hrimZ]
  have hoff : ∀ a ∈ Z, q a ∉ D := fun a ha => (hZ ha).2.2
  have hEZ : Disjoint (E ∪ E') Z :=
    disjoint_left.2 fun a ha haZ => hoff a haZ (hEE ▸ ha).2
  have hEconn : ∀ {A R : Set Space3}, IsDiscWithRim A R → IsPreconnected A := fun hA =>
    hA.isConnected_diff.2 ▸ hA.isConnected_diff.1.isPreconnected.closure
  -- the curve separates the two sheets
  have hsep : ∀ {F : Set Space3}, IsDiscWithRim F Z → F ⊆ U → ¬ Disjoint F (E ∪ E') :=
    fun hF hFU hFE => hess _ hF (hFU.trans hUX) fun a ha =>
      ((hfr.subset (hFU ha)).2).resolve_right fun haD =>
        disjoint_left.1 hFE ha (hEE ▸ ⟨hUX (hFU ha), haD⟩)
  obtain ⟨F, F', hFun, hFinj, hFimg, hFsub, hFdisc⟩ : ∃ F F', F ∪ F' = E ∪ E' ∧
      (InjOn q F ∧ InjOn q F') ∧ (q '' F = D ∧ q '' F' = D) ∧ (F ⊆ h ⁻¹' Y ∧ F' ⊆ h ⁻¹' Y') ∧
      ((∃ W, IsDiscWithRim F W) ∧ ∃ W, IsDiscWithRim F' W) := by
    have hone : ∀ {A R : Set Space3}, IsDiscWithRim A R → A ⊆ E ∪ E' →
        A ⊆ h ⁻¹' Y ∨ A ⊆ h ⁻¹' Y' := fun hA hAE =>
      subset_or_subset_of_discs hYd hY'd hYi (hEconn hA)
        (hYu.symm ▸ hAE.trans hEU) (hEZ.mono_left hAE)
    have hnot : ∀ {P Q : Set Space3}, IsDiscWithRim P Z → P ⊆ U → P ∩ Q = Z → E ⊆ Q → E' ⊆ Q →
        False := fun hP hPU hPQ h₁ h₂ => hsep hP hPU (disjoint_left.2 fun a ha haE =>
      disjoint_left.1 hEZ haE (hPQ ▸ ⟨ha, union_subset h₁ h₂ haE⟩))
    rcases hone hE subset_union_left, hone hE' subset_union_right with ⟨h₁ | h₁, h₂ | h₂⟩
    · exact (hnot hY'd (hYu ▸ subset_union_right) ((inter_comm _ _).trans hYi) h₁ h₂).elim
    · exact ⟨E, E', rfl, ⟨hEinj, hE'inj⟩, ⟨hqE, hqE'⟩, ⟨h₁, h₂⟩, ⟨_, hE⟩, _, hE'⟩
    · exact ⟨E', E, union_comm _ _, ⟨hE'inj, hEinj⟩, ⟨hqE', hqE⟩, ⟨h₂, h₁⟩, ⟨_, hE'⟩, _, hE⟩
    · exact (hnot hYd (hYu ▸ subset_union_left) hYi h₁ h₂).elim
  have hFD : F ∪ F' = X₁ ∩ q ⁻¹' D := hFun.trans hEE
  -- one side
  let C : Fin 2 → Set Space3 := ![h ⁻¹' B, h ⁻¹' B']
  let R : Fin 2 → Set Space3 := ![h ⁻¹' Y, h ⁻¹' Y']
  let G : Fin 2 → Set Space3 := ![F, F']
  set T := h ⁻¹' S
  have hGR : ∀ i, G i ⊆ R i := Fin.forall_fin_two.2 hFsub
  have hGinj : ∀ i, InjOn q (G i) := Fin.forall_fin_two.2 hFinj
  have hGD : ∀ i, q '' G i = D := Fin.forall_fin_two.2 hFimg
  have hRd : ∀ i, IsDiscWithRim (R i) Z := Fin.forall_fin_two.2 ⟨hYd, hY'd⟩
  have hCfr : ∀ i, frontier (C i) = R i ∪ T := Fin.forall_fin_two.2
    ⟨by simp only [C, R, T, Matrix.cons_val_zero, ← preimage_union, ← hfB, h.preimage_frontier],
     by simp only [C, R, T, Matrix.cons_val_one, Matrix.cons_val_zero, ← preimage_union, ← hfB',
       h.preimage_frontier]⟩
  have hRT : ∀ i, R i ∩ T = Z := Fin.forall_fin_two.2
    ⟨by simp only [R, T, Matrix.cons_val_zero, ← preimage_inter, hYS, hrimZ],
     by simp only [R, T, Matrix.cons_val_one, Matrix.cons_val_zero, ← preimage_inter, hY'S, hrimZ]⟩
  have hCU : ∀ i, C i ∩ U = R i := Fin.forall_fin_two.2
    ⟨by simp only [C, R, Matrix.cons_val_zero, ← hU', ← preimage_inter, hBU],
     by simp only [C, R, Matrix.cons_val_one, Matrix.cons_val_zero, ← hU', ← preimage_inter, hB'U]⟩
  have hCT : C 0 ∩ C 1 = T := by simp [C, T, ← preimage_inter, hBmeet]
  have hCX : C 0 ∪ C 1 = X₁ := by simp [C, ← preimage_union, hBun, hX']
  have hCsub : ∀ i, C i ⊆ X₁ := Fin.forall_fin_two.2
    ⟨hCX ▸ subset_union_left, hCX ▸ subset_union_right⟩
  have hTC : ∀ i, T ⊆ C i := Fin.forall_fin_two.2
    ⟨hCT ▸ inter_subset_left, hCT ▸ inter_subset_right⟩
  have hTU : T ∩ U = Z := by rw [← hU', ← preimage_inter, hSU, hrimZ]
  have hTD : ∀ a ∈ T, q a ∉ D := fun a ha haD => hoff a
    (hTU.subset ⟨ha, hfr.superset ⟨hCsub 0 (hTC 0 ha), .inr haD⟩⟩) haD
  have hGall : ∀ i, ∀ a ∈ C i, q a ∈ D → a ∈ G i := by
    intro i a ha haD
    have haF : a ∈ F ∪ F' := hFD.superset ⟨hCsub i ha, haD⟩
    have haR : a ∈ R i := (hCU i).subset ⟨ha, hEU (hFun ▸ haF)⟩
    have hno : ¬ (a ∈ h ⁻¹' Y ∧ a ∈ h ⁻¹' Y') := fun hb => hoff a (hYi.subset hb) haD
    fin_cases i
    · exact haF.resolve_right fun h' => hno ⟨haR, hFsub.2 h'⟩
    · exact haF.resolve_left fun h' => hno ⟨hFsub.1 h', haR⟩
  have hCi : ∀ i, InjOn q (C i) := fun i a ha b hb hab => by
    by_cases haD : q a ∈ D
    · exact hGinj i (hGall i a ha haD) (hGall i b hb (hab ▸ haD)) hab
    · exact hinj ⟨hCsub i ha, haD⟩ ⟨hCsub i hb, show q b ∉ D from hab ▸ haD⟩ hab
  have hqfr : ∀ a ∈ X₁, q a ∈ frontier X → a ∈ U := fun a ha h' =>
    hfr.superset ⟨ha, .inl h'⟩
  have hRX : ∀ i, R i ⊆ C i := fun i => (hCU i).symm.subset.trans inter_subset_left
  have hDsub : ∀ i, D ⊆ q '' R i := fun i => (hGD i).symm.subset.trans (image_mono (hGR i))
  have hAfr : ∀ i, frontier (q '' C i) = frontier X ∩ q '' C i ∪ (D ∪ q '' T) := fun i => by
    rw [(frontier_image_of_injOn (hXc.of_isClosed_subset ?_ (hCsub i)) (hqc.mono (hCsub i))
      (hCi i)).1, hCfr i, image_union, ← union_assoc]
    · refine congrArg (· ∪ q '' T) (subset_antisymm ?_ (union_subset ?_ (hDsub i)))
      · rintro _ ⟨a, ha, rfl⟩
        exact (hfr.subset ((hCU i).superset ha).2).2.imp_left fun h' =>
          ⟨h', mem_image_of_mem q (hRX i ha)⟩
      · rintro _ ⟨h', a, ha, rfl⟩
        exact mem_image_of_mem q ((hCU i).subset ⟨ha, hqfr a (hCsub i ha) h'⟩)
    · fin_cases i
      · exact ((hcone B (by simp)).1.isCompact.isClosed).preimage h.continuous
      · exact ((hcone B' (by simp)).1.isCompact.isClosed).preimage h.continuous
  have hmeet : q '' C 0 ∩ q '' C 1 = D ∪ q '' T := by
    refine subset_antisymm ?_ (union_subset (subset_inter ?_ ?_) (subset_inter
      (image_mono (hTC 0)) (image_mono (hTC 1))))
    · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hab⟩
      by_cases haD : q a ∈ D
      · exact .inl haD
      obtain rfl : b = a := hinj ⟨hCsub 1 hb, show q b ∉ D from hab ▸ haD⟩ ⟨hCsub 0 ha, haD⟩ hab
      exact .inr (mem_image_of_mem q (hCT ▸ ⟨ha, hb⟩))
    · exact (hDsub 0).trans (image_mono (hRX 0))
    · exact (hDsub 1).trans (image_mono (hRX 1))
  have hSrim : frontier X ∩ q '' T = q '' Z := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨h', a, ha, rfl⟩
      exact mem_image_of_mem q (hTU.subset ⟨ha, hqfr a (hCsub 0 (hTC 0 ha)) h'⟩)
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨(hZ ha).2.1, mem_image_of_mem q (hSd.rim_subset ha)⟩
  -- bounds
  set N := (256 * n + 1024) ^ 12 with hN
  set N₁ := (6 * M ^ 2 + 128 * N + 2) ^ 12 with hN₁
  set N₂ := (6 * m ^ 2 + 128 * N₁ + 2) ^ 12 with hN₂
  have hx : 0 < m + 30 := by omega
  have hmono : ∀ {j k a : ℕ}, j ≤ k → a ≤ iteratedExp j (m + 30) → a ≤ iteratedExp k (m + 30) :=
    fun hjk ha => ha.trans (iteratedExp_le_iteratedExp hjk le_rfl)
  have hconst : ∀ {d : ℕ} (k : ℕ), d ≤ 2 ^ 30 → 1 ≤ k → d ≤ iteratedExp k (m + 30) :=
    fun k hd hk => hmono hk ((hd.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left 30 m))).trans
      (by rw [iteratedExp_succ, iteratedExp_zero]))
  have hstep : ∀ {k a b e : ℕ}, 1 ≤ k → a ≤ iteratedExp k (m + 30) → b ≤ iteratedExp k (m + 30) →
      e ≤ 256 * a + 128 * b + 6 * a ^ 2 + 1100 → e ^ 12 ≤ iteratedExp (k + 12) (m + 30) := by
    intro k a b e hk ha hb he
    have h1 : 256 * a ≤ iteratedExp (k + 6) (m + 30) :=
      hmono (by omega) (iteratedExp_mul_le hx (hconst k (by norm_num) hk) ha)
    have h2 : 128 * b ≤ iteratedExp (k + 6) (m + 30) :=
      hmono (by omega) (iteratedExp_mul_le hx (hconst k (by norm_num) hk) hb)
    have h3 : 6 * a ^ 2 ≤ iteratedExp (k + 6) (m + 30) :=
      hmono (by omega) (iteratedExp_mul_le hx (hconst (k + 3) (by norm_num) (by omega))
        (iteratedExp_pow_le hx ha (hconst k (by norm_num) hk)))
    have h4 : 1100 ≤ iteratedExp (k + 6) (m + 30) := hconst _ (by norm_num) (by omega)
    have h5 : e ≤ iteratedExp (k + 8) (m + 30) := by
      have : 2 * iteratedExp (k + 6) (m + 30) ≤ iteratedExp (k + 7) (m + 30) :=
        two_mul_iteratedExp_le (k + 6) hx
      have : 2 * iteratedExp (k + 7) (m + 30) ≤ iteratedExp (k + 8) (m + 30) :=
        two_mul_iteratedExp_le (k + 7) hx
      omega
    exact hmono (by omega) (iteratedExp_pow_le hx h5 (hconst _ (by norm_num) (by omega)))
  have hm : m ≤ iteratedExp 30 (m + 30) := le_trans (by omega) (self_le_iteratedExp _ _)
  have hMle : M ≤ iteratedExp 30 (m + 30) := le_rfl
  have hn : n ≤ iteratedExp 42 (m + 30) := hstep (k := 30) (by norm_num) hMle hm (by omega)
  have hNle : N ≤ iteratedExp 54 (m + 30) :=
    hstep (k := 42) (b := n) (by norm_num) hn hn (by omega)
  have hN₁le : N₁ ≤ iteratedExp 66 (m + 30) :=
    hstep (k := 54) (by norm_num) (hmono (by norm_num) hMle) hNle (by omega)
  have hN₂le : N₂ ≤ iteratedExp 78 (m + 30) :=
    hstep (k := 66) (by norm_num) (hmono (by norm_num) hm) hN₁le (by omega)
  have hmN₂ : m ≤ N₂ := le_trans
    (show m ≤ 6 * m ^ 2 + 128 * N₁ + 2 by have := Nat.le_self_pow two_ne_zero m; omega)
    (Nat.le_self_pow (by norm_num) _)
  have hpoly : ∀ {A : Set Space3}, IsPolyhedronWith N A → h ⁻¹' A ⊆ X₁ →
      IsPolyhedronWith N₂ (q '' (h ⁻¹' A)) := fun {A} hA hAX => by
    have hA' : IsPolyhedronWith N₁ (h ⁻¹' A) := hsymm A ▸
      hA.image (hh.symm.mono_set (subset_univ A)) h.symm.continuous.continuousOn
    exact hA'.image (hqp.mono_set hAX) (hqc.mono hAX)
  -- straightenings
  have hsphere : ∀ i, Nonempty (frontier (C i) ≃ₜ sphere (0 : Space3) 1) := fun i => by
    rw [hCfr i]
    exact (hRd i).nonempty_homeomorph_union hSd (hRT i)
  have hCpoly : ∀ i, IsPolyhedronWith N₂ (q '' C i) ∧ _root_.IsConnected (C i) ∧
      (interior (C i)).Nonempty ∧ IsCompact (C i) := by
    have : ∀ {A : Set Space3}, IsPolyhedronWith N A ∧ _root_.IsConnected A →
        (interior A).Nonempty → h ⁻¹' A ⊆ X₁ →
        IsPolyhedronWith N₂ (q '' (h ⁻¹' A)) ∧ _root_.IsConnected (h ⁻¹' A) ∧
          (interior (h ⁻¹' A)).Nonempty ∧ IsCompact (h ⁻¹' A) := fun {A} hA hint hAX => by
      refine ⟨hpoly hA.1 hAX, hsymm A ▸ hA.2.image _ h.symm.continuous.continuousOn, ?_,
        h.isCompact_preimage.2 hA.1.isCompact⟩
      rw [← h.preimage_interior]
      exact hint.preimage h.surjective
    exact Fin.forall_fin_two.2 ⟨this (hcone B (by simp)) hBint (hCsub 0),
      this (hcone B' (by simp)) hB'int (hCsub 1)⟩
  have hbt : iteratedExp 30 (N₂ + 30) ≤ iteratedExp 130 (m + 30) := by
    refine le_trans (iteratedExp_mono_right 30 ?_)
      (le_trans (iteratedExp_add 30 79 (m + 30)).symm.le
        (iteratedExp_le_iteratedExp (by norm_num) le_rfl))
    have : 2 * iteratedExp 78 (m + 30) ≤ iteratedExp 79 (m + 30) := two_mul_iteratedExp_le 78 hx
    have := self_le_iteratedExp 78 (m + 30)
    omega
  have hstr : ∀ i, ∃ c', IsStraightened (iteratedExp 130 (m + 30)) c' (q '' C i)
      (frontier (q '' C i)) := fun i => by
    obtain ⟨hp, hco, hint, hcpt⟩ := hCpoly i
    have hqC := hqc.mono (hCsub i)
    obtain ⟨hf, hint'⟩ := frontier_image_of_injOn hcpt hqC (hCi i)
    have hsub : frontier (C i) ⊆ C i := hcpt.isClosed.frontier_subset
    have hs : Nonempty (frontier (q '' C i) ≃ₜ sphere (0 : Space3) 1) := by
      obtain ⟨e⟩ := hsphere i
      have : CompactSpace (frontier (C i)) :=
        isCompact_iff_compactSpace.1 (hcpt.of_isClosed_subset isClosed_frontier hsub)
      rw [hf]
      refine ⟨((Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn q _
        ((hCi i).mono hsub)) ?_).symm).trans e⟩
      exact ((hqC.mono hsub).comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
    obtain ⟨g, c', hg, hgfr⟩ :=
      hball N₂ _ hp (hco.image q hqC) (hint' hint) hs
    exact ⟨c', isStraightened_of_homeomorph g (hg.mono hbt) c' hp.isCompact (hint' hint) hgfr⟩
  have hdisc' : ∀ {P W : Set Space3}, IsPolyhedronWith N₂ P → IsDiscWithRim P W →
      ∃ b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ),
        IsStraightened (iteratedExp 130 (m + 30)) b P W := fun {P W} hP hPd => by
    obtain ⟨e, he⟩ := hPd.exists_homeomorph
    obtain ⟨b, hb⟩ := hP.exists_isStraightened_disc e
    have hbase : 128 * N₂ + 4 ≤ iteratedExp 81 (m + 30) :=
      iteratedExp_linear_le hx (hconst 78 (by norm_num) (by norm_num)) hN₂le
        (hconst 78 (by norm_num) (by norm_num))
    have h1 : (128 * N₂ + 4) ^ 12 ≤ iteratedExp 84 (m + 30) :=
      iteratedExp_pow_le hx hbase (hconst 81 (by norm_num) (by norm_num))
    have h2 : 16 ^ (128 * N₂ + 4) ^ 12 ≤ iteratedExp 87 (m + 30) :=
      iteratedExp_pow_le hx (hconst 84 (by norm_num) (by norm_num)) h1
    have h3 : 23 * 16 ^ (128 * N₂ + 4) ^ 12 ≤ iteratedExp 89 (m + 30) :=
      iteratedExp_mul_le hx (hconst 87 (by norm_num) (by norm_num)) h2
    exact ⟨b, he ▸ hb.mono (hmono (by norm_num)
      (iteratedExp_pow_le hx (hconst 89 (by norm_num) (by norm_num)) h3))⟩
  have hTpoly : IsPolyhedronWith N₂ (q '' T) :=
    hpoly (hcone S (by simp)).1 ((hTC 0).trans (hCsub 0))
  have hTdisc : IsDiscWithRim (q '' T) (frontier X ∩ q '' T) :=
    hSrim.symm ▸ hSd.image_of_injOn (hqc.mono ((hTC 0).trans (hCsub 0))) ((hCi 0).mono (hTC 0))
  obtain ⟨b, hb⟩ := hdisc' (hDp.mono hmN₂) hD
  obtain ⟨b', hb'⟩ := hdisc' hTpoly hTdisc
  obtain ⟨c₀, hc₀⟩ := hstr 0
  refine ⟨fun i => q '' C i, q '' T, c₀, b, ?_, hmeet, ?_, hSrim, hAfr, fun i => ?_, hb,
    hb'.change_basis b, fun i => ?_⟩
  · show X = q '' C 0 ∪ q '' C 1
    rw [← image_union, hCX, himg]
  · exact disjoint_left.2 fun y hyD ⟨a, ha, hay⟩ => hTD a ha (hay ▸ hyD)
  · obtain ⟨c', hc'⟩ := hstr i
    exact hc'.change_basis c₀
  · -- the side
    obtain ⟨W, hW⟩ : ∃ W, IsDiscWithRim (G i) W :=
      (Fin.forall_fin_two (p := fun i => ∃ W, IsDiscWithRim (G i) W)).2 hFdisc i
    have hGT : Disjoint (G i) T := disjoint_left.2 fun a ha haT =>
      hTD a haT ((hGD i).subset (mem_image_of_mem q ha))
    have hGC : G i ⊆ frontier (C i) := (hCfr i).symm ▸ (hGR i).trans subset_union_left
    have hTC' : T ⊆ frontier (C i) := (hCfr i).symm ▸ subset_union_right
    have himg' : (frontier X ∩ q '' C i) \ (D ∪ q '' T) =
        q '' (frontier (C i) \ (G i ∪ T)) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨h', a, ha, rfl⟩, hn⟩
        rw [mem_union, not_or] at hn
        refine ⟨a, ⟨(hCfr i).superset (.inl ((hCU i).subset ⟨ha, hqfr a (hCsub i ha) h'⟩)), ?_⟩,
          rfl⟩
        rintro (h'' | h'')
        exacts [hn.1 ((hGD i).subset (mem_image_of_mem q h'')), hn.2 (mem_image_of_mem q h'')]
      · rintro _ ⟨a, ⟨ha, hn⟩, rfl⟩
        rw [mem_union, not_or] at hn
        have haR : a ∈ R i := ((hCfr i).subset ha).resolve_right hn.2
        have haD : q a ∉ D := fun h' => hn.1 (hGall i a (hRX i haR) h')
        refine ⟨⟨(hfr.subset ((hCU i).superset haR).2).2.resolve_right haD,
          mem_image_of_mem q (hRX i haR)⟩, ?_⟩
        rintro (h' | ⟨b, hb, hba⟩)
        · exact haD h'
        · exact hn.2 ((hCi i) (hTC i hb) (hRX i haR) hba ▸ hb)
    have hsub : frontier (C i) \ (G i ∪ T) ⊆ C i :=
      sdiff_subset.trans (hCpoly i).2.2.2.isClosed.frontier_subset
    refine ⟨himg' ▸ Nonempty.image q ?_, himg' ▸ (isPreconnected_sdiff_discs hW hSd (hsphere i)
      (union_subset hGC hTC') hGT).image q (hqc.mono (hsub.trans (hCsub i)))⟩
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
    obtain ⟨e⟩ := hsphere i
    have hcon : IsPreconnected (frontier (C i)) := by
      have := (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : Space3) zero_le_one).isPreconnected
      rw [isPreconnected_iff_preconnectedSpace] at this ⊢
      exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hcon _ _ hW.isCompact.isClosed
        hSd.isCompact.isClosed hempty (by rw [hGT.inter_eq, inter_empty]) with h' | h'
    · obtain ⟨z, hz⟩ : Z.Nonempty := by
        obtain ⟨γ, -, -, rfl⟩ := id hJ
        exact range_nonempty γ
      exact disjoint_left.1 hGT (h' (hTC' (hSd.rim_subset hz))) (hSd.rim_subset hz)
    · obtain ⟨z, hz⟩ := hW.isConnected_diff.1.nonempty
      exact disjoint_left.1 hGT hz.1 (h' (hGC hz.1))

end LowDimensionalTopology.Tower

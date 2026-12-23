import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CompositeInertia
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.LiftLinking
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnitTerms
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Congruence
import Canon.Lemmas.FiniteTypeFoundations.QTangle.StackLift

/-!
# The value of a composite

A diagram that is a diagram of the upper presentation above a row of clasps above a diagram of the
lower one has the value of the composition of the two values through `T_g`, with the matrix that
the chords between its circles read. Only the gluing algebra is done here: that this diagram
presents the composite is another matter.

## Main results

* `isJoining_composePieces`: composed pieces join.
* `CompositeKernel.isSurgeryValue_composite`: the theorem.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Matrix StrandChord

/-- Composed lists of pieces join intervals to intervals. -/
theorem isJoining_composePieces {S T U : Type} {c : S → List T} {d : T → List U}
    (hc : IsCutting c) (hd : IsCutting d) :
    IsJoining (skeletonKinds fun _ : U => false) (skeletonKinds fun _ : S => false)
      (composePieces c d) := by
  refine ⟨⟨fun x => List.nodup_flatMap.mpr ⟨fun y _ => hd.nodup y,
    (hc.nodup x).imp fun hab => hd.disjoint _ _ hab⟩, fun x y hne z hz hz' => ?_, fun z => ?_⟩,
    fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩
  · obtain ⟨a, ha, hza⟩ := List.mem_flatMap.mp hz
    obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hz'
    by_cases hab : a = b
    · exact hc.disjoint _ _ hne ha (hab ▸ hb)
    · exact hd.disjoint _ _ hab hza hzb
  · obtain ⟨t, ht⟩ := hd.2.2 z
    obtain ⟨x, hx⟩ := hc.2.2 t
    exact ⟨x, List.mem_flatMap.mpr ⟨t, hx, ht⟩⟩

namespace CompositeKernel

variable {g f h k l n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
  {Φ : CompletedChordAlgebra ℚ (Fin 3)}
  {D : QTangleDecomposition (ArcIndex h f ⊕ Fin n)} {D₂ : QTangleDecomposition W}
  {DN : QTangleDecomposition (ArcIndex h g ⊕ Fin l)} {DT : QTangleDecomposition (ArcIndex g g)}
  {DM : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
  {c : ArcIndex h f ⊕ Fin n → List ((ArcIndex h g ⊕ Fin l) ⊕ W)}
  {c₂ : W → List (ArcIndex g g ⊕ (ArcIndex g f ⊕ Fin k))}
  {GN : GradedCompletion.space
    (TangleSpace.degreePart ℚ (fun _ : ArcIndex h g ⊕ Fin l => SiteKind.asterisk))}
  {GT : GradedCompletion.space
    (TangleSpace.degreePart ℚ (fun _ : ArcIndex g g => SiteKind.asterisk))}
  {GM : GradedCompletion.space
    (TangleSpace.degreePart ℚ (fun _ : ArcIndex g f ⊕ Fin k => SiteKind.asterisk))}
  {LkM : Matrix (Fin k) (Fin k) ℤ} {LkN : Matrix (Fin l) (Fin l) ℤ}
  {Lk : Matrix (Fin n) (Fin n) ℤ}
  {BK : Matrix (Fin k) (Fin g) ℚ} {UM : Matrix (Fin g) (Fin g) ℚ}
  {BJ : Matrix (Fin l) (Fin g) ℚ} {UN : Matrix (Fin g) (Fin g) ℚ}

/-- **The value of a composite** is the composition of the values of the parts through `T_g`. -/
theorem isSurgeryValue_composite
    (hQ : IsGaussianAlong TKernel.claspMatrix (claspSeries Φ))
    (hs : D.IsStack DN D₂ c) (hs₂ : D₂.IsStack DT DM c₂)
    (e : Fin n ≃ (Fin 2 × Fin g) ⊕ (Fin k ⊕ Fin l))
    (hpieces : ∀ x, composePieces c (keepLeftPieces (ArcIndex h g ⊕ Fin l) c₂)
      (Sum.map id e.symm x) = pieces x)
    (hGN : IsSymmetrizedLift DN.closed (DN.integralNu Φ Sum.isRight) GN)
    (hGT : IsSymmetrizedLift DT.closed (DT.integralNu Φ fun _ => true) GT)
    (hGM : IsSymmetrizedLift DM.closed (DM.integralNu Φ Sum.isRight) GM)
    (hT : JacobiSeries.recolour ℚ Sum.inr (ofOpenSeries (ArcIndex g g) GT) = claspRow Φ g)
    (hM : IsGaussianAlong (fromBlocks (LkM.map (↑)) BK BKᵀ UM)
      (JacobiSeries.recolour ℚ lowerColours (ofOpenSeries _ GM)))
    (hN : IsGaussianAlong (fromBlocks (LkN.map (↑)) BJ BJᵀ UN)
      (JacobiSeries.recolour ℚ upperColours (ofOpenSeries _ GN)))
    (hMdet : (LkM.map ((↑) : ℤ → ℚ)).det ≠ 0) (hNdet : (LkN.map ((↑) : ℤ → ℚ)).det ≠ 0)
    (hUM : UM - BKᵀ * (LkM.map ((↑) : ℤ → ℚ))⁻¹ * BK = 0)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (hchord : ∀ a b, TangleSpace.chordCount ℚ (skeletonKinds D.closed) (Sum.inr a) (Sum.inr b)
      ((D.integralNu Φ Sum.isRight).1 1) = (if a = b then (1 / 2 : ℚ) else 1) * Lk a b)
    {u u' : TsA ℚ g f} (t : TsA ℚ g g) {v v' : TsA ℚ h g} (ht : t.1 = tGenus Φ g)
    (hu : u.1 = gaussianIntegralAlong (LkM.map ((↑) : ℤ → ℚ)) (ofOpenSeries _ GM))
    (hv : v.1 = gaussianIntegralAlong (LkN.map ((↑) : ℤ → ℚ)) (ofOpenSeries _ GN))
    (hu' : u'.1 = JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ LkM) * u.1)
    (hv' : v'.1 = JacobiSeries.recolour ℚ Empty.elim (signatureFactor Φ LkN) * v.1) :
    IsSurgeryValue Φ D Lk (TsA.comp (TsA.comp u' t) v').1 := by
  classical
  set nT : ArcIndex g g → ℕ := fun y => DT.numMinima y + 1
  set nM : ArcIndex g f ⊕ Fin k → ℕ := fun y => DM.numMinima y + if Sum.isRight y then 1 else 0
  set nN : ArcIndex h g ⊕ Fin l → ℕ := fun y => DN.numMinima y + if Sum.isRight y then 1 else 0
  set n₂ : W → ℕ := fun w => ((c₂ w).map (Sum.elim nT nM)).sum
  have hGT' : IsSymmetrizedLift DT.closed
      (completedChordsToJacobi ℚ DT.closed (DT.withNu Φ nT)) GT := hGT
  have hG₂ := hs₂.isSymmetrizedLift Φ nT nM n₂ (fun _ => rfl) hGT' hGM
  have hexp : ∀ x, D.numMinima x + (if Sum.isRight x then 1 else 0) =
      ((c x).map (Sum.elim nN n₂)).sum := by
    intro x
    have hflat : ∀ (a : ArcIndex h g ⊕ Fin l → ℕ) (b : ArcIndex g g → ℕ)
        (b' : ArcIndex g f ⊕ Fin k → ℕ),
        ((c x).map (Sum.elim a fun w => ((c₂ w).map (Sum.elim b b')).sum)).sum =
          ((composePieces c (keepLeftPieces (ArcIndex h g ⊕ Fin l) c₂) x).map
            (Sum.elim a (Sum.elim b b'))).sum := fun a b b' => by
      rw [composePieces, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
      rcases y with y | w <;> simp [keepLeftPieces, List.map_map, Function.comp_def]
    rw [hs.numMinima_eq, funext hs₂.numMinima_eq, hflat, hflat,
      show x = Sum.map id e.symm (Sum.map id e x) by rcases x with x | x <;> simp, hpieces]
    rcases x with a | m
    · rcases a with a | a <;> simp [pieces, keptPiece, nN, nM]
    · rcases he : e m with p | (a | b)
      · by_cases hp : p.1 = 0 <;>
          simp [pieces, keptPiece, middlePiece, outerEnd, claspEnd, he, hp, nN, nM, nT] <;> omega
      · simp [pieces, keptPiece, he, nM]
      · simp [pieces, keptPiece, he, nN]
  have hGD := hs.isSymmetrizedLift Φ nN n₂ _ hexp hGN hG₂
  rw [sideSeries_joinPlainSeries hs₂.isJoiningIntervals] at hGD
  let cc := composePieces c (keepLeftPieces (ArcIndex h g ⊕ Fin l) c₂)
  have he : Function.Injective (Sum.map (id : ArcIndex h f → ArcIndex h f) e.symm) :=
    Sum.map_injective.mpr ⟨Function.injective_id, e.symm.injective⟩
  have hjc : IsJoining (skeletonKinds fun _ : Parts g f h (Fin k) (Fin l) => false)
      (skeletonKinds fun _ : ArcIndex h f ⊕ Fin n => false) cc :=
    isJoining_composePieces hs.joining.toIsCutting
      (isJoining_keepLeftPieces hs₂.isJoiningIntervals).toIsCutting
  have hcp : IsJoining (skeletonKinds fun _ : Parts g f h (Fin k) (Fin l) => false)
      (skeletonKinds fun _ : Components g f h (Fin k) (Fin l) => false) pieces := by
    refine ⟨⟨fun x => hpieces x ▸ hjc.toIsCutting.nodup _, fun x y hne z hz hz' => ?_, fun z => ?_⟩,
      fun _ => Or.inr ⟨fun _ _ => rfl, Or.inl rfl⟩⟩
    · rw [← hpieces] at hz hz'
      exact hjc.toIsCutting.disjoint _ _ (he.ne hne) hz hz'
    · obtain ⟨x, hx⟩ := hjc.1.2.2 z
      refine ⟨Sum.map id e x, ?_⟩
      rwa [← hpieces, show Sum.map id e.symm (Sum.map id e x) = x by rcases x with x | x <;> simp]
  have hcc : cc = composePieces (embedPieces (Sum.map (id : ArcIndex h f → ArcIndex h f) e.symm))
      pieces := funext fun x => by
    obtain ⟨y, rfl⟩ : ∃ y, Sum.map id e.symm y = x :=
      ⟨Sum.map id e x, by rcases x with x | x <;> simp⟩
    simp only [cc, hpieces]
    rw [composePieces, embedPieces_apply he, List.flatMap_singleton]
  set GD := joinPlainSeries hs.isJoiningIntervals
    (joinPlainSeries (isJoining_keepLeftPieces hs₂.isJoiningIntervals)
      (sideSeries GN (sideSeries GT GM))) with hGDdef
  set GM' := JacobiSeries.recolour ℚ lowerColours (ofOpenSeries _ GM)
  set GN' := JacobiSeries.recolour ℚ upperColours (ofOpenSeries _ GN)
  let κ : Empty ⊕ (Fin f ⊕ Fin h) → ArcIndex h f := Sum.elim Empty.elim Sum.swap
  have hopen : ofOpenSeries (ArcIndex h f ⊕ Fin n) GD = JacobiSeries.recolour ℚ (Sum.map κ e.symm)
      (CompositeIntegral.integrand (TKernel.genusGlued Φ g) GM' GN') := by
    have hj : GD = joinPlainSeries
        (isJoining_embedPieces (Sum.map (id : ArcIndex h f → ArcIndex h f) e.symm))
        (joinPlainSeries hcp (sideSeries GN (sideSeries GT GM))) := by
      rw [joinPlainSeries_joinPlainSeries _ _ (hcc ▸ hjc), hGDdef,
        joinPlainSeries_joinPlainSeries _ _ hjc]
      congr 1
    rw [hj, ofOpenSeries_joinPlainSeries_embedPieces he,
      ofOpenSeries_eq_integrand hcp Φ GN GT GM hT,
      JacobiSeries.recolour_recolour_apply, outColours, Sum.map_comp_map]
    rfl
  set u₀ := gaussianIntegralAlong (LkM.map ((↑) : ℤ → ℚ))
    (JacobiSeries.recolour ℚ CompositeIntegral.linkColours GM')
  have hlink := CompositeIntegral.isGaussianAlong_linkColours hM
  have hMlink : IsGaussianAlong (LkM.map ((↑) : ℤ → ℚ)) (ofOpenSeries _ GM) := by
    have h' := IsGaussianAlong.recolour (L := LkM.map ((↑) : ℤ → ℚ))
      (Sum.swap : Fin f ⊕ Fin g → ArcIndex g f) (Equiv.refl (Fin k))
      (by rw [Equiv.coe_refl, submatrix_id_id]; exact hlink)
    simp only [GM', JacobiSeries.recolour_recolour_apply] at h'
    rwa [show Sum.map Sum.swap (Equiv.refl (Fin k)) ∘ CompositeIntegral.linkColours ∘ lowerColours
        = id from funext fun x => by rcases x with (i | i) | a <;> rfl,
      JacobiSeries.recolour_id_apply] at h'
  have hu₀ : JacobiSeries.recolour ℚ Sum.swap u.1 = u₀ := by
    have h' := gaussianIntegralAlong_recolour (L := LkM.map ((↑) : ℤ → ℚ))
      (Sum.swap : ArcIndex g f → Fin f ⊕ Fin g) (Equiv.refl (Fin k))
      (by rw [Equiv.coe_refl, submatrix_id_id]; exact hMlink)
    rw [Equiv.coe_refl, submatrix_id_id] at h'
    rw [hu, ← h']
    refine congrArg (gaussianIntegralAlong _) ?_
    rw [JacobiSeries.recolour_recolour_apply]
    refine congrArg (fun w => JacobiSeries.recolour ℚ w _) (funext fun x => ?_)
    rcases x with (i | i) | a <;> rfl
  have hv₀ : v.1 = gaussianIntegralAlong (LkN.map ((↑) : ℤ → ℚ))
      (JacobiSeries.recolour ℚ CompositeIntegral.linkColours GN') := by
    rw [hv, JacobiSeries.recolour_recolour_apply,
      show CompositeIntegral.linkColours ∘ upperColours = id from
        funext fun x => by rcases x with (i | i) | b <;> rfl, JacobiSeries.recolour_id_apply]
  obtain ⟨hG, hdet, hval⟩ :=
    gaussianIntegralAlong_integrand hQ hM hN hMdet hNdet hUM u t v ht hu₀ hv₀
  have hzero : (D.integralNu Φ Sum.isRight).1 0 = chordsToJacobi ℚ D.closed 1 := by
    rw [QTangleDecomposition.integralNu, completedChordsToJacobi_apply,
      LMOExamples.component_zero_withNu _ _ h0]
  have hGauss : IsGaussianAlong ((linkMatrix (LkM.map (↑)) BK UM (LkN.map (↑)) BJ UN).submatrix e e)
      (ofOpenSeries (ArcIndex h f ⊕ Fin n) GD) := by
    rw [hopen]
    exact IsGaussianAlong.recolour κ e.symm
      (by rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]; exact hG)
  have hLk : Lk.map ((↑) : ℤ → ℚ) =
      (linkMatrix (LkM.map (↑)) BK UM (LkN.map (↑)) BJ UN).submatrix e e := by
    ext a b
    have hab := (chordCount_eq_of_isGaussianAlong hGD hzero hGauss a b).symm.trans (hchord a b)
    exact (mul_left_cancel₀ (by split_ifs <;> norm_num) hab).symm
  have hsub : (Lk.map ((↑) : ℤ → ℚ)).submatrix e.symm e.symm =
      linkMatrix (LkM.map (↑)) BK UM (LkN.map (↑)) BJ UN := by
    rw [hLk, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  refine ⟨?_, GD, hGD, ?_, ?_⟩
  · rw [hLk, det_submatrix_equiv_self]
    exact hdet
  · rw [hopen]
    exact IsGaussianAlong.recolour κ e.symm (by rw [hsub]; exact hG)
  · have hint := gaussianIntegralAlong_recolour (L := Lk.map ((↑) : ℤ → ℚ)) κ e.symm
      (by rw [hsub]; exact hG)
    rw [hsub, ← hopen] at hint
    have hNsymm : LkN.IsSymm ∧ UN.IsSymm := by
      obtain ⟨h11, -, -, h22⟩ := isSymm_fromBlocks_iff.mp hN.1
      exact ⟨IsSymm.ext fun i j => by simpa using h11.apply i j, h22⟩
    have hMsymm : LkM.IsSymm :=
      IsSymm.ext fun i j => by simpa using (isSymm_fromBlocks_iff.mp hM.1).1.apply i j
    rw [hint, signatureFactor_composite Lk e hLk hMsymm hNsymm.1 hNsymm.2 hMdet hNdet hUM,
      map_mul, mul_assoc, hval, TsA.comp_mul_right (signatureFactor Φ LkN) _ hv',
      TsA.comp_mul_left (signatureFactor Φ LkM) v (TsA.comp_mul_left (signatureFactor Φ LkM) t hu'),
      map_mul]
    ring

end CompositeKernel

end FiniteTypeFoundations

end

import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianProduct
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingProduct
import Canon.Lemmas.FiniteTypeFoundations.QTangle.StackLift
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.StrandChord.PullComp

/-!
# The LMO invariant of diagrams side by side

When the integral of a diagram is the product of the integrals of two diagrams moved to separate
components, its values of the Kontsevich–LMO invariant are the products of theirs, and with the
series `T_g` this gives tensor products of normalised values.

## Main results

* `FiniteTypeFoundations.isSymmetrizedLift_renamed_sideSeries`: lifts on renamed components.
* `FiniteTypeFoundations.IsSurgeryValue.tensor`: values of diagrams side by side.
* `FiniteTypeFoundations.tGenus_add`, `FiniteTypeFoundations.IsLMOValue.tensor`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z]

/-- Moving the components among larger ones, read among open diagrams, renames the colours. -/
theorem ofOpenSpace_joinPlain_embedPieces {e : Y → X} (he : Function.Injective e)
    (x : TangleSpace ℚ (fun _ : Y => SiteKind.asterisk)) :
    ofOpenSpace X (joinPlain (isJoining_embedPieces e) x) =
      DiagramSpace.recolour ℚ e (ofOpenSpace Y x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    have h : joinPlain (isJoining_embedPieces e) (TangleSpace.of ℚ _ D) =
        TangleSpace.of ℚ (fun _ : X => SiteKind.asterisk)
          (D.join (embedPieces e) (isJoining_embedPieces e).toIsCutting) :=
      intervalEquiv.injective
        ((intervalEquiv_joinPlain _ _).trans (intervalEquiv_join_embedPieces he D).symm)
    rw [h, ofOpenSpace_of, ofOpenSpace_of, DiagramSpace.recolour_of]
    refine congrArg (DiagramSpace.of ℚ D.graph) (funext fun l => ?_)
    exact TangleDiagram.site_eq_of_mem _ (List.mem_flatMap.mpr
      ⟨D.site l, by
        change D.site l ∈ embedPieces e (e (D.site l))
        rw [embedPieces_apply he]
        exact List.mem_singleton_self _, D.mem_legs_site l⟩)

/-- Moving the components of a series renames the colours. -/
theorem ofOpenSeries_joinPlainSeries_embedPieces {e : Y → X} (he : Function.Injective e)
    (G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk))) :
    ofOpenSeries X (joinPlainSeries (isJoining_embedPieces e) G) =
      JacobiSeries.recolour ℚ e (ofOpenSeries Y G) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofOpenSeries, JacobiSeries.recolour, GradedCompletion.component_map,
    component_ofOpenSeries]
  exact ofOpenSpace_joinPlain_embedPieces he (G.1 d)

/-- **Lifts of two series lift their product on renamed disjoint components.** -/
theorem isSymmetrizedLift_renamed_sideSeries (e : Y ⊕ Z ≃ X) {closedY : Y → Bool}
    {closedZ : Z → Bool} {closedX : X → Bool}
    (hcl : ∀ w, closedX (e w) = Sum.elim closedY closedZ w)
    {a : CompletedChordAlgebra ℚ Y} {b : CompletedChordAlgebra ℚ Z}
    {G : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Y => SiteKind.asterisk))}
    {H : GradedCompletion.space (TangleSpace.degreePart ℚ (fun _ : Z => SiteKind.asterisk))}
    (hG : IsSymmetrizedLift closedY (completedChordsToJacobi ℚ closedY a) G)
    (hH : IsSymmetrizedLift closedZ (completedChordsToJacobi ℚ closedZ b) H) :
    IsSymmetrizedLift closedX
      (completedChordsToJacobi ℚ closedX
        (CompletedChordAlgebra.pull ℚ (fun x => (e.symm x).getLeft?) a *
          CompletedChordAlgebra.pull ℚ (fun x => (e.symm x).getRight?) b))
      (joinPlainSeries (isJoining_embedPieces e) (sideSeries G H)) := by
  have hjoin : IsJoining (skeletonKinds (Sum.elim closedY closedZ)) (skeletonKinds closedX)
      (embedPieces e) := by
    refine ⟨(isJoining_embedPieces e).toIsCutting, fun x => ?_⟩
    obtain ⟨w, rfl⟩ := e.surjective x
    rw [embedPieces_apply e.injective]
    cases hw : Sum.elim closedY closedZ w with
    | true => exact Or.inl ⟨w, rfl, by simp [skeletonKinds, hw], by simp [skeletonKinds, hcl, hw]⟩
    | false =>
      exact Or.inr ⟨fun t ht => by simp [skeletonKinds, List.mem_singleton.mp ht, hw],
        Or.inl (by simp [skeletonKinds, hcl, hw])⟩
  intro d
  have hside := isSymmetrizedLift_sideSeries closedY closedZ hG hH d
  have hl : (fun x => (some (e.symm x)).bind (Sum.elim some fun _ => none)) =
      fun x => (e.symm x).getLeft? :=
    funext fun x => by cases e.symm x <;> rfl
  have hr : (fun x => (some (e.symm x)).bind (Sum.elim (fun _ => none) some)) =
      fun x => (e.symm x).getRight? :=
    funext fun x => by cases e.symm x <;> rfl
  change symmetrizeClose closedX (joinPlain _ ((sideSeries G H).1 d)) = _
  rw [symmetrizeClose_joinPlain _ _ _ hjoin, hside, ← hl, ← hr,
    ← CompletedChordAlgebra.pull_pull ℚ (Sum.elim some fun _ => none) (fun x => some (e.symm x)),
    ← CompletedChordAlgebra.pull_pull ℚ (Sum.elim (fun _ => none) some) (fun x => some (e.symm x)),
    ← map_mul (CompletedChordAlgebra.pull ℚ fun x => some (e.symm x)),
    completedChordsToJacobi_apply, completedChordsToJacobi_apply,
    CompletedChordAlgebra.component_pull, ← closeStrands_chordsToJacobi closedX,
    ← closeStrands_chordsToJacobi (Sum.elim closedY closedZ),
    chordsToJacobi_pull_embed e.injective (fun x y => by simp [Equiv.eq_symm_apply, eq_comm]),
    closeStrands_joinSpace _ _ (isJoining_embedPieces e) hjoin]

variable {g f k g' f' k' : ℕ}

/-- The components of two presentations side by side: those of the first keep their numbers. -/
def sideComponents (g f k g' f' k' : ℕ) :
    (ArcIndex g f ⊕ Fin k) ⊕ (ArcIndex g' f' ⊕ Fin k') ≃
      ArcIndex (g + g') (f + f') ⊕ Fin (k + k') :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr
    ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv))
    finSumFinEquiv)

/-- The signature factor of a block diagonal matrix is the product of the two factors. -/
theorem signatureFactor_fromBlocks (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (M : Matrix (Fin k) (Fin k) ℤ) (M' : Matrix (Fin k') (Fin k') ℤ) :
    signatureFactor Φ ((Matrix.fromBlocks M 0 0 M').reindex finSumFinEquiv finSumFinEquiv) =
      signatureFactor Φ M * signatureFactor Φ M' := by
  have h : ((Matrix.fromBlocks M 0 0 M').reindex finSumFinEquiv finSumFinEquiv).map
      ((↑) : ℤ → ℝ) = (Matrix.fromBlocks (M.map (↑)) 0 0 (M'.map ((↑) : ℤ → ℝ))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map]
    simp
  rw [signatureFactor, h, Matrix.posInertia_submatrix_equiv, Matrix.negInertia_submatrix_equiv,
    Matrix.posInertia_fromBlocks_zero, Matrix.negInertia_fromBlocks_zero, pow_add, pow_add,
    signatureFactor, signatureFactor, mul_mul_mul_comm]

/-- **Values of diagrams side by side.** If the integral of `D` is that of `A` beside that of `B`,
the products of the values of `A` and of `B` are values of `D`, with the block diagonal matrix. -/
theorem IsSurgeryValue.tensor {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    {A : QTangleDecomposition (ArcIndex g f ⊕ Fin k)} {B : QTangleDecomposition (ArcIndex g' f' ⊕ Fin k')}
    {D : QTangleDecomposition (ArcIndex (g + g') (f + f') ⊕ Fin (k + k'))}
    {M : Matrix (Fin k) (Fin k) ℤ} {M' : Matrix (Fin k') (Fin k') ℤ}
    {z : JacobiSeries ℚ (ArcIndex g f)} {z' : JacobiSeries ℚ (ArcIndex g' f')}
    (hA : IsSurgeryValue Φ A M z) (hB : IsSurgeryValue Φ B M' z')
    (hcl : ∀ w, D.closed (sideComponents g f k g' f' k' w) = Sum.elim A.closed B.closed w)
    (hval : D.integralNu Φ Sum.isRight = completedChordsToJacobi ℚ D.closed
      (CompletedChordAlgebra.pull ℚ (fun x => ((sideComponents g f k g' f' k').symm x).getLeft?)
          (A.withNu Φ fun y => A.numMinima y + if y.isRight then 1 else 0) *
        CompletedChordAlgebra.pull ℚ (fun x => ((sideComponents g f k g' f' k').symm x).getRight?)
          (B.withNu Φ fun y => B.numMinima y + if y.isRight then 1 else 0))) :
    IsSurgeryValue Φ D ((Matrix.fromBlocks M 0 0 M').reindex finSumFinEquiv finSumFinEquiv)
      (JacobiSeries.recolour ℚ (Sum.map (Fin.castAdd g') (Fin.castAdd f')) z *
        JacobiSeries.recolour ℚ (Sum.map (Fin.natAdd g) (Fin.natAdd f)) z') := by
  obtain ⟨hdet, G, hG, hGauss, rfl⟩ := hA
  obtain ⟨hdet', H, hH, hGauss', rfl⟩ := hB
  set u : ArcIndex g f → ArcIndex (g + g') (f + f') :=
    Sum.map (Fin.castAdd g') (Fin.castAdd f') with hu
  set u' : ArcIndex g' f' → ArcIndex (g + g') (f + f') :=
    Sum.map (Fin.natAdd g) (Fin.natAdd f) with hu'
  set L : Matrix (Fin (k + k')) (Fin (k + k')) ℚ :=
    ((Matrix.fromBlocks M 0 0 M').reindex finSumFinEquiv finSumFinEquiv).map (↑) with hL
  set K := joinPlainSeries (isJoining_embedPieces (sideComponents g f k g' f' k'))
    (sideSeries G H) with hK
  have hsub : L.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (M.map (↑)) 0 0 (M'.map ((↑) : ℤ → ℚ)) := by
    rw [hL, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
      Matrix.submatrix_submatrix]
    simp
  have hK' : ofOpenSeries _ K = JacobiSeries.recolour ℚ (Sum.map id finSumFinEquiv)
      (JacobiSeries.recolour ℚ (Sum.map u Sum.inl) (ofOpenSeries _ G) *
        JacobiSeries.recolour ℚ (Sum.map u' Sum.inr) (ofOpenSeries _ H)) := by
    rw [hK, ofOpenSeries_joinPlainSeries_embedPieces (sideComponents g f k g' f' k').injective,
      ofOpenSeries_sideSeries, map_mul, map_mul, JacobiSeries.recolour_recolour_apply,
      JacobiSeries.recolour_recolour_apply, JacobiSeries.recolour_recolour_apply,
      JacobiSeries.recolour_recolour_apply]
    congr 2 <;>
      (refine congrArg (JacobiSeries.recolour ℚ) (funext fun y => ?_);
        rcases y with (i | i) | i <;> rfl)
  have hprod := hGauss.mul u u' hGauss'
  have hdetL : L.det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv L, hsub, Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero hdet hdet'
  rw [← hsub] at hprod
  refine ⟨hdetL, K, ?_, hK' ▸ hprod.recolour id finSumFinEquiv, ?_⟩
  · rw [hval]
    exact isSymmetrizedLift_renamed_sideSeries _ hcl hG hH
  · rw [hK', gaussianIntegralAlong_recolour id finSumFinEquiv hprod, JacobiSeries.recolour_id_apply,
      hsub, gaussianIntegralAlong_mul u u' hGauss hGauss' hdet hdet', signatureFactor_fromBlocks,
      map_mul, map_mul, map_mul, JacobiSeries.recolour_recolour_apply,
      JacobiSeries.recolour_recolour_apply,
      show u ∘ Empty.elim = Empty.elim from funext fun x => x.elim,
      show u' ∘ Empty.elim = Empty.elim from funext fun x => x.elim, mul_mul_mul_comm]

/-- **The series `T` of a sum is the product of the two**, on separate colours. -/
theorem tGenus_add (Φ : CompletedChordAlgebra ℚ (Fin 3)) (g g' : ℕ) :
    tGenus Φ (g + g') =
      JacobiSeries.recolour ℚ (Sum.map (Fin.castAdd g') (Fin.castAdd g')) (tGenus Φ g) *
        JacobiSeries.recolour ℚ (Sum.map (Fin.natAdd g) (Fin.natAdd g)) (tGenus Φ g') := by
  simp only [tGenus, map_prod, JacobiSeries.recolour_recolour_apply, Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;>
    exact congrArg (fun u => JacobiSeries.recolour ℚ u (tSeries Φ))
      (funext fun z => by rcases z with z | z <;> rfl)

/-- **Normalised values of a tensor product** are the tensor products of the values, as soon as
unnormalised values multiply. -/
theorem IsLMOValue.tensor {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    {w v w' v' w'' v'' : NonAssocWord Unit}
    {c : CobordismClass g f} {c' : CobordismClass g' f'}
    {c'' : CobordismClass (g + g') (f + f')} {z : TsA ℚ g f} {z' : TsA ℚ g' f'}
    (h : IsLMOValue Φ w v c z) (h' : IsLMOValue Φ w' v' c' z')
    (hw : w''.length = g + g') (hv : v''.length = f + f')
    (hL : ∃ N : Cobordism (g + g') (f + f'), Quot.mk _ N = c'' ∧ N.IsLagrangian)
    (hU : ∀ (M : Cobordism g f) (M' : Cobordism g' f') (x : TsA ℚ g f) (x' : TsA ℚ g' f'),
      Quot.mk _ M = c → Quot.mk _ M' = c' → IsUnnormalizedLMOValue Φ w v M x.1 →
      IsUnnormalizedLMOValue Φ w' v' M' x'.1 →
      ∃ M'', Quot.mk _ M'' = c'' ∧ IsUnnormalizedLMOValue Φ w'' v'' M'' (TsA.tensor x x').1) :
    IsLMOValue Φ w'' v'' c'' (TsA.tensor z z') := by
  obtain ⟨⟨hA, hG, -⟩, M, x, t, hc, hx, ht, rfl⟩ := h
  obtain ⟨-, M', x', t', hc', hx', ht', rfl⟩ := h'
  obtain ⟨M'', hc'', hu⟩ := hU M M' x x' hc hc' hx hx'
  refine ⟨⟨hA, hG, hw, hv, hL⟩, M'', TsA.tensor x x', TsA.tensor t t', hc'', hu, ?_, (TsA.tensor_comp x x' t t').symm⟩
  rw [tGenus_add, ← ht, ← ht']
  rfl

end FiniteTypeFoundations

end

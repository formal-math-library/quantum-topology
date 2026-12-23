/-
The linking matrix under surgery along Y-graphs.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingTransport
import Canon.Lemmas.FiniteTypeFoundations.Topology.YkSurgeryKernel

/-!
# The linking matrix and surgery along Y-graphs

The linking matrix of a Lagrangian class says which combinations of the classes of the two
surfaces die in the cobordism, and surgery along Y-graphs keeps the classes of the boundary
which die.  So it keeps the linking matrix.

## Main results

* `FiniteTypeFoundations.LagrangianClass.exists_hasLinking`: every class has a linking matrix.
* `FiniteTypeFoundations.hasLinking_of_mem_yGraphClass`: surgery along Y-graphs keeps it.
-/

open AlgebraicTopology SingularHomology

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- A Lagrangian cobordism has a linking matrix. -/
theorem Cobordism.IsLagrangian.exists_isLinkingMatrix {M : Cobordism g f} (hM : M.IsLagrangian) :
    ∃ L, M.IsLinkingMatrix L := by
  obtain ⟨T, hT, hTM⟩ := hM.exists_presents_isHomologyCube
  obtain ⟨L, hL, -⟩ := T.existsUnique_isLinkingMatrix hT
  exact ⟨L, T, hT, hTM, hL⟩

/-- Every Lagrangian class has a linking matrix. -/
theorem LagrangianClass.exists_hasLinking (c : LagrangianClass g f) : ∃ L, c.HasLinking L := by
  obtain ⟨M, hMc, hM⟩ := c.2
  exact hM.exists_isLinkingMatrix.imp fun _ h => ⟨M, hMc, h⟩

/-- A surgery along a Y-graph is a `Y_1`-surgery. -/
theorem Cobordism.IsYGraphSurgery.isYkSurgery_one {M N : Cobordism g f}
    (h : M.IsYGraphSurgery N) : M.IsYkSurgery 1 N := by
  obtain ⟨P, G, ⟨hn, hl, hd, hc⟩, U, κ, hκ, hM⟩ := h
  exact ⟨P, G, hc, (Clasper.GraphClasper.isAllowable_iff_of_isConnected hc).2
    ⟨hd, by omega⟩, hn, U, κ, hκ, hM⟩

/-- The class in the model surface of the loop which stands for the longitude of a component. -/
def modelLongitude : ArcIndex g f → integralH1 (modelSurface g f)
  | .inl i => integralH1.map (modelTop g f) (loopClassInt (alphaLoop i))
  | .inr i => integralH1.map (modelBottom g f) (loopClassInt (betaLoop i))

/-- The class in the model surface of the loop which stands for the meridian of a component. -/
def modelMeridian : ArcIndex g f → integralH1 (modelSurface g f)
  | .inl i => integralH1.map (modelTop g f) (loopClassInt (betaLoop i))
  | .inr i => integralH1.map (modelBottom g f) (loopClassInt (alphaLoop i))

theorem map_param_modelLongitude (M : Cobordism g f) (a : ArcIndex g f) :
    integralH1.map M.param (modelLongitude a) = M.longitudeClass a := by
  cases a <;> exact (integralH1.map_comp_apply M.param _ _).symm

theorem map_param_modelMeridian (M : Cobordism g f) (a : ArcIndex g f) :
    integralH1.map M.param (modelMeridian a) = M.meridianClass a := by
  cases a <;> exact (integralH1.map_comp_apply M.param _ _).symm

/-- Cobordisms in which the same classes of the boundary die have the same linking matrix, when
they have one. -/
theorem Cobordism.IsLinkingMatrix.eq_of_forall_param_eq_zero {M N : Cobordism g f}
    {L L' : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (hL : M.IsLinkingMatrix L)
    (hL' : N.IsLinkingMatrix L')
    (h : ∀ c, integralH1.map M.param c = 0 → integralH1.map N.param c = 0) : L = L' := by
  obtain ⟨T, hT, hTM, hTL⟩ := hL
  obtain ⟨T', hT', hTN, hTL'⟩ := hL'
  ext a b
  refine sub_eq_zero.1 (hTN.meridianClass_independent hT' (fun c => L c b - L' c b) ?_ a)
  have hM : integralH1.map M.param (modelLongitude b - ∑ c, L c b • modelMeridian c) = 0 := by
    rw [map_sub, map_sum, map_param_modelLongitude, hTL.classes hTM b]
    exact sub_eq_zero.2
      (Finset.sum_congr rfl fun c _ => by
        rw [map_zsmul, map_param_modelMeridian]
        rfl)
  have hN₀ := h _ hM
  rw [map_sub, map_sum, map_param_modelLongitude, hTL'.classes hTN b] at hN₀
  have hN := sub_eq_zero.1 hN₀
  rw [Finset.sum_congr rfl fun c _ => sub_zsmul _ (L c b) (L' c b), Finset.sum_add_distrib,
    Finset.sum_neg_distrib, add_neg_eq_zero]
  refine Eq.trans ?_ hN.symm
  exact Finset.sum_congr rfl fun c _ => by
    rw [map_zsmul, map_param_modelMeridian]
    rfl

/-- **Surgery along Y-graphs keeps the linking matrix.** -/
theorem hasLinking_of_mem_yGraphClass {a b : LagrangianClass g f}
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (ha : a.HasLinking L) (hb : b ∈ yGraphClass a) :
    b.HasLinking L := by
  obtain ⟨M, hMa, hL⟩ := ha
  obtain ⟨L', N, hNb, hL'⟩ := b.exists_hasLinking
  have hY : YkEquivalent 1 a.1 b.1 :=
    hb.mono fun _ _ ⟨A, B, hA, hB, hAB⟩ => ⟨A, B, hA, hB, hAB.isYkSurgery_one⟩
  rw [← hMa, ← hNb] at hY
  obtain rfl := Cobordism.IsLinkingMatrix.eq_of_forall_param_eq_zero hL hL' fun c =>
    (hY.param_eq_zero_iff c).1
  exact ⟨N, hNb, hL'⟩

end FiniteTypeFoundations

end

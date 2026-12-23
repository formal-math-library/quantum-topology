/-
The homology of free towers.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerPieces
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.OffPoint
import Canon.Lemmas.FloerAnalysis.INV.FingerHomology
import Canon.Lemmas.FloerAnalysis.INV.FreeNice
import Canon.Lemmas.FloerAnalysis.INV.MoveLift
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PartTwo
import Canon.Lemmas.FloerAnalysis.Stab.Admissible
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation

/-!
# The homology of free towers

A free stabilisation of a diagram joined to a nice one is joined to the free stabilisation of the
nice one at a point next to one of its basepoints.  That is nice again, and for paths that count
discs as in nice diagrams its hat homology is that of the nice diagram twice.  A nice diagram with
one circle of each kind is first stabilised in the region of a basepoint.

## Main results

* `FloerAnalysis.INV.towerCount`: the tower theorem.
-/

open Set Function Metric Topology Filter HeegaardFloer
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FloerAnalysis.INV

open BP (IsFreeDisc CountsAsNice)

variable {D D' : PointedDiagram}

/-- A diagram diffeomorphic to an admissible one is admissible. -/
theorem isAdmissible_of_areDiffeomorphic {z : Set D.Surface} {z' : Set D'.Surface}
    (h : D.AreDiffeomorphic z D' z') (hD : D.IsAdmissible) : D'.IsAdmissible := by
  obtain ⟨e, ⟨-, hl, hu, hw⟩, -⟩ := h
  have hset : ∀ {n m : ℕ} {γ : Fin n → Circle → D.Surface} {γ' : Fin m → Circle → D'.Surface},
      range (fun i => range (e ∘ γ i)) = range (range ∘ γ') →
      Manifold3.circleSet (fun i => e ∘ γ i) = Manifold3.circleSet γ' := fun h => by
    simp only [Manifold3.circleSet, ← sUnion_range]
    exact congrArg sUnion h
  have := hD.image e.toHomeomorph.isEmbedding
  simp only [Diffeomorph.coe_toHomeomorph, image_univ, hw,
    (show Surjective e from e.surjective).range_eq] at this
  unfold PointedDiagram.IsAdmissible Manifold3.IsAdmissibleDiagram at *
  rwa [hset hl, hset hu] at this

/-- **A nice diagram is joined to a nice one with one circle more of each kind**, stabilised next
to a basepoint. -/
theorem exists_joined_nice_stabilised (hD : D.IsAdmissible)
    (hnice : Manifold3.IsNiceDiagram univ D.lower D.upper (range D.w)) :
    ∃ D' : PointedDiagram, D.AreJoinedByAdmissibleMoves ∅ D' ∅ ∧
      Manifold3.IsNiceDiagram univ D'.lower D'.upper (range D'.w) ∧ D'.d = D.d + 1 := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  let m : Fin D.k := ⟨0, DomainDetermines.one_le_k D⟩
  set U : Set D.Surface := univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)
  have hU : IsOpen U := isOpen_univ.sdiff ((isClosed_iUnion_of_finite fun i =>
    (D.isClosed_circles i).1).union (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2))
  set C := connectedComponentIn U (D.w m)
  have hmC : D.w m ∈ C := mem_connectedComponentIn ⟨mem_univ _, D.w_notMem m⟩
  obtain ⟨s, hs, hsC⟩ := (dense_compl_marks D).exists_mem_open hU.connectedComponentIn ⟨_, hmC⟩
  obtain ⟨c, hcs, hct, hcO⟩ := Stab.exists_coordinates
    (hU.connectedComponentIn.inter (isClosed_marks D).isOpen_compl) ⟨hsC, hs⟩
  have hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) :=
    disjoint_left.2 fun x hx => (hcO hx).2
  have hst : D.IsStabilisationAt ∅ (Stab.modelDiagram D c hct hdis) ∅ (c.point 0) := by
    have h := Stab.isStabilisation_modelDiagram D c hct hdis (z := ∅) (disjoint_empty _)
    convert h using 1
    exact (image_empty _).symm
  have hstab : D.IsStabilisation ∅ (Stab.modelDiagram D c hct hdis) ∅ := ⟨c.point 0, hst⟩
  refine ⟨Stab.modelDiagram D c hct hdis, MOV.areJoined_of_isMove hD
    (hstab.isAdmissible hD) (Or.inr (Or.inr (Or.inr (Or.inl hstab)))),
    isNiceDiagram_of_isStabilisationAt hst (m := m) ?_ hnice, rfl⟩
  rw [hcs, ← connectedComponentIn_eq hsC]
  exact hmC

/-- The homology of a free stabilisation next to a basepoint of a nice diagram. -/
theorem holdsForGenericPath_homology_freePair {E : PointedDiagram} (hd : 2 ≤ E.d)
    (hnice : Manifold3.IsNiceDiagram univ E.lower E.upper (range E.w)) {q : E.Surface} {ψ O}
    (h : IsFreeDisc E ∅ q ψ O) {m : Fin E.k}
    (hfree : Disjoint (ψ '' closedBall (0 : ℂ) 2) (Manifold3.circleSet E.lower))
    (hm : E.w m ∈ connectedComponentIn
      (univ \ (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper)) (ψ 0))
    (hC : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram univ D.lower D.upper (range D.w) →
        A.HoldsForGenericPath (CountsAsNice D))
    (B : AnalyticData E) (B' : AnalyticData h.stabilised) {W : Type} [AddCommGroup W]
    [Module (ZMod 2) W]
    (hB : B.HoldsForGenericPath fun J =>
      Nonempty (hatFloerHomology (range ∘ E.lower) (range ∘ E.upper) E.w J ≃ₗ[ZMod 2] W)) :
    Manifold3.IsNiceDiagram univ h.stabilised.lower h.stabilised.upper (range h.stabilised.w) ∧
      B'.HoldsForGenericPath fun J =>
        Nonempty (hatFloerHomology (range ∘ h.stabilised.lower) (range ∘ h.stabilised.upper)
          h.stabilised.w J ≃ₗ[ZMod 2] W ⊗[ZMod 2] ((Fin 1 → Bool) → ZMod 2)) := by
  have hnice' := isNiceDiagram_freePair h.isFingerDisc hfree hm hnice
  have hj := mem_component_of_outside h.isFingerDisc hfree hm (x := ψ (-(9 / 5))) ?_ ?_
  rotate_left
  · exact ((convex_closedBall (0 : ℂ) 2).isPreconnected.image ψ
      (h.isDisc.contMDiffOn.continuousOn.mono h.subset)).subset_connectedComponentIn
        (mem_image_of_mem ψ (mem_closedBall_self zero_le_two))
        (disc_subset_off h.isFingerDisc hfree) (mem_image_of_mem ψ (by simp; norm_num))
  · rintro ⟨u, hu, he⟩
    obtain rfl := h.isDisc.injOn (h.subset (closedBall_subset_closedBall (by norm_num) hu))
      (h.subset (by simp; norm_num)) he
    norm_num at hu
  rw [← compl_eq_univ_sdiff] at hj
  obtain ⟨x₀, y₀, hmodel, hbigon⟩ := h.isFingerDisc.exists_isFingerModel hj
    (eulerMeasure_fingerTip h.isFingerDisc hfree)
  refine ⟨hnice', ?_⟩
  obtain ⟨J, hJ, ⟨e⟩⟩ := exists_and B.toNearlySymmetricData (hC E B hnice) hB
  obtain ⟨G, hG, hdense, hGP⟩ := hC h.stabilised B' hnice'
  refine ⟨G, hG, hdense, fun J' hJ' => ?_⟩
  obtain ⟨f⟩ := nonempty_homology_fingerModel hmodel hd (BP.hasIndexFormula E)
    (BP.hasIndexFormula _) hnice hbigon hJ (hGP J' hJ')
  exact ⟨f.trans (TensorProduct.congr e (LinearEquiv.refl _ _))⟩

/-- Tensored once more with a space of dimension two the exponent grows by one. -/
theorem nonempty_tensor_pow {n n' : ℕ} (h : n' = n + 1) (V : Type) [AddCommGroup V]
    [Module (ZMod 2) V] :
    Nonempty ((V ⊗[ZMod 2] ((Fin n → Bool) → ZMod 2)) ⊗[ZMod 2] ((Fin 1 → Bool) → ZMod 2)
      ≃ₗ[ZMod 2] V ⊗[ZMod 2] ((Fin n' → Bool) → ZMod 2)) := by
  refine ⟨(TensorProduct.assoc _ _ _ _).trans (TensorProduct.congr (LinearEquiv.refl _ _)
    (LinearEquiv.ofFinrankEq _ _ ?_))⟩
  simp [Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card, h, pow_succ]

/-- **The tower theorem**: over a diagram joined to a nice one every free tower is admissible and
has the homology of the base tensored with a factor of dimension two for each step. -/
theorem towerCount (I : BP.MoveInputs) (hC : ∀ (D : PointedDiagram) (A : AnalyticData D),
    Manifold3.IsNiceDiagram univ D.lower D.upper (range D.w) →
      A.HoldsForGenericPath (CountsAsNice D)) : TowerCount := by
  intro D G F hF hj hnice B V _ _ hV
  suffices ∀ E, IsFreeTower D E → D.k ≤ E.k ∧ ∃ (G' : PointedDiagram) (B' : AnalyticData G'),
      E.AreJoinedByAdmissibleMoves ∅ G' ∅ ∧
      Manifold3.IsNiceDiagram univ G'.lower G'.upper (range G'.w) ∧ 2 ≤ G'.d ∧
      B'.HoldsForGenericPath fun J =>
        Nonempty (hatFloerHomology (range ∘ G'.lower) (range ∘ G'.upper) G'.w J ≃ₗ[ZMod 2]
          V ⊗[ZMod 2] ((Fin (E.k - D.k) → Bool) → ZMod 2)) by
    obtain ⟨-, G', B', hj', -, -, hB'⟩ := this F hF
    exact ⟨hj'.1, fun A => holdsForGenericPath_homology_of_joined I hj' A B' hB'⟩
  intro E hE
  induction hE with
  | refl =>
    obtain ⟨G₁, hj₁, hn₁, hd₁⟩ := exists_joined_nice_stabilised (MOV.areJoined_symm hj).1 hnice
    obtain ⟨G₂, hj₂, hn₂, hd₂⟩ := exists_joined_nice_stabilised (MOV.areJoined_symm hj₁).1 hn₁
    obtain ⟨B₂⟩ := Diag.nonempty_analyticData G₂
    have hG := MOV.areJoined_trans hj₁ hj₂
    obtain ⟨S, hS, hSd, hSP⟩ := holdsForGenericPath_homology_of_joined I
      (MOV.areJoined_symm hG) B₂ B hV
    have := G.d_pos
    have : IsEmpty (Fin (D.k - D.k)) := by rw [Nat.sub_self]; infer_instance
    let e₀ : V ≃ₗ[ZMod 2] V ⊗[ZMod 2] ((Fin (D.k - D.k) → Bool) → ZMod 2) :=
      (TensorProduct.rid (ZMod 2) V).symm.trans (TensorProduct.congr (LinearEquiv.refl _ _)
        (LinearEquiv.funUnique (Fin (D.k - D.k) → Bool) (ZMod 2) (ZMod 2)).symm)
    exact ⟨le_rfl, G₂, B₂, MOV.areJoined_trans hj hG, hn₂, by omega, S, hS, hSd,
      fun J hJ => (hSP J hJ).map fun e => e.trans e₀⟩
  | @tail E E' hE hstep ih =>
    obtain ⟨hk, G', B', hj', hn', hd', hB'⟩ := ih
    obtain ⟨p, ψ, O, h, hdiff⟩ := hstep
    have hk' : E'.k = E.k + 1 := by
      obtain ⟨e, ⟨-, -, -, hw⟩, -⟩ := hdiff
      have h1 := congrArg Set.ncard hw
      rw [ncard_image_of_injective _ (show Injective e from e.injective),
        ncard_range_of_injective h.stabilised.w_injective,
        ncard_range_of_injective E'.w_injective, Nat.card_fin, Nat.card_fin] at h1
      exact h1.symm
    obtain ⟨m, hm⟩ := exists_freeJoined_of_areJoined hj' (notMem_marks_of_isFreeDisc h)
    have : LocallyConnectedSpace G'.Surface := ChartedSpace.locallyConnectedSpace ℂ G'.Surface
    set U : Set G'.Surface :=
      univ \ (Manifold3.circleSet G'.lower ∪ Manifold3.circleSet G'.upper)
    have hU : IsOpen U := isOpen_univ.sdiff ((isClosed_iUnion_of_finite fun i =>
      (G'.isClosed_circles i).1).union
        (isClosed_iUnion_of_finite fun i => (G'.isClosed_circles i).2))
    set C := connectedComponentIn U (G'.w m)
    have hmC : G'.w m ∈ C := mem_connectedComponentIn ⟨mem_univ _, G'.w_notMem m⟩
    obtain ⟨q, hqC, hq, hpq⟩ := hm C (hU.connectedComponentIn.mem_nhds hmC)
    obtain ⟨φ, U', g, hgC⟩ := exists_freeDisc hq (hU.connectedComponentIn.mem_nhds hqC)
    have hfree : Disjoint (φ '' closedBall (0 : ℂ) 2) (Manifold3.circleSet G'.lower) :=
      disjoint_left.2 fun x hx hxl =>
        (connectedComponentIn_subset _ _ (hgC hx)).2 (Or.inl hxl)
    have hmφ : G'.w m ∈ connectedComponentIn U (φ 0) := by
      rw [← connectedComponentIn_eq (hgC (mem_image_of_mem φ (mem_closedBall_self zero_le_two)))]
      exact hmC
    obtain ⟨B''⟩ := Diag.nonempty_analyticData g.stabilised
    obtain ⟨hn'', hhom⟩ :=
      holdsForGenericPath_homology_freePair hd' hn' g hfree hmφ hC B' B'' hB'
    have hst := isAdmissible_stabilised h hj'.1
    have hE' := isAdmissible_of_areDiffeomorphic hdiff hst
    obtain ⟨e⟩ := nonempty_tensor_pow (n := E.k - D.k) (n' := E'.k - D.k) (by omega) V
    obtain ⟨S, hS, hSd, hSP⟩ := hhom
    exact ⟨by omega, g.stabilised, B'', MOV.areJoined_trans
      (MOV.areJoined_symm (MOV.areJoined_of_isMove hst hE' (Or.inl hdiff))) (hpq h g), hn'',
      show 2 ≤ G'.d + 1 by omega, S, hS, hSd, fun J hJ => (hSP J hJ).map fun f => f.trans e⟩

end FloerAnalysis.INV

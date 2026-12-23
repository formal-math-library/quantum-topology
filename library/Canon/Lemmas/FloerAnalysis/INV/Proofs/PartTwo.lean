/-
The hat homology of diagrams with several basepoints of a rational homology sphere.
-/
import Canon.Lemmas.FloerAnalysis.INV.Families
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PartOne
import Canon.Lemmas.FloerAnalysis.INV.TorusHomology
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramPeriodic

/-!
# Several basepoints

For a rational homology sphere the hat homology of an admissible diagram with `k` basepoints is
that of the diagrams with one basepoint tensored with the homology of the torus of dimension
`k - 1`.  A diagram with several basepoints is equivalent to a tower of free stabilisations over
one with one basepoint, or, in genus zero, over a sphere with one circle of each kind; the tower
multiplies the homology by a factor of dimension two at every step.

## Main results

* `FloerAnalysis.INV.isHomologyOfDiagrams_tensor`: positive genus.
* `FloerAnalysis.INV.isHomologyOfDiagrams_tensor_genusZero`: genus zero.
* `FloerAnalysis.INV.holdsForGenericPath_severalPointed`: every diagram.
-/

open Set Topology HeegaardFloer
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

namespace FloerAnalysis.INV

/-- The tower theorem: over a diagram joined to a nice one every free tower is admissible and has
the homology of the base tensored with a factor of dimension two for each step. -/
def TowerCount : Prop :=
  ∀ {D G F : PointedDiagram}, IsFreeTower D F → D.AreJoinedByAdmissibleMoves ∅ G ∅ →
    Manifold3.IsNiceDiagram univ G.lower G.upper (range G.w) →
    ∀ (B : AnalyticData G) {V : Type} [AddCommGroup V] [Module (ZMod 2) V],
      B.HoldsForGenericPath (fun J =>
        Nonempty (hatFloerHomology (range ∘ G.lower) (range ∘ G.upper) G.w J ≃ₗ[ZMod 2] V)) →
      F.IsAdmissible ∧ ∀ A : AnalyticData F, A.HoldsForGenericPath fun J =>
        Nonempty (hatFloerHomology (range ∘ F.lower) (range ∘ F.upper) F.w J ≃ₗ[ZMod 2]
          V ⊗[ZMod 2] ((Fin (F.k - D.k) → Bool) → ZMod 2))

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- Towers over diagrams with one basepoint represent the diagrams of positive genus. -/
def TowerReduction (o : Manifold.Orientation (𝓡 3) M) : Prop :=
  ∀ D : PointedDiagram, D.IsAdmissible → 0 < D.genus → D.IsDiagramOf o →
    ∃ D₁ : PointedDiagram, D₁.k = 1 ∧ D₁.IsDiagramOf o ∧ (D₁.IsAdmissible →
      ∃ F : PointedDiagram, IsFreeTower D₁ F ∧ F.k = D.k ∧
        BP.AreEquivalentForAllData ⟨D, ∅⟩ ⟨F, ∅⟩)

/-- Towers over a sphere with a circle of each kind represent the diagrams of genus zero. -/
def TowerReductionGenusZero : Prop :=
  ∀ D : PointedDiagram, D.IsAdmissible → D.genus = 0 →
    ∃ D₁ F : PointedDiagram, D₁.k = 2 ∧ D₁.IsAdmissible ∧
      Manifold3.IsNiceDiagram univ D₁.lower D₁.upper (range D₁.w) ∧
      (∀ B : AnalyticData D₁, B.HoldsForGenericPath fun J => Nonempty
        (hatFloerHomology (range ∘ D₁.lower) (range ∘ D₁.upper) D₁.w J ≃ₗ[ZMod 2]
          ((Fin 1 → Bool) → ZMod 2))) ∧
      IsFreeTower D₁ F ∧ F.k = D.k ∧ BP.AreEquivalentForAllData ⟨D, ∅⟩ ⟨F, ∅⟩

variable {o : Manifold.Orientation (𝓡 3) M} {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The homology passes from the tower to the diagram. -/
theorem holdsForGenericPath_of_tower (hT : TowerCount) {D D₁ G F : PointedDiagram}
    (hF : IsFreeTower D₁ F) (hj : D₁.AreJoinedByAdmissibleMoves ∅ G ∅)
    (hG : Manifold3.IsNiceDiagram univ G.lower G.upper (range G.w)) (B : AnalyticData G)
    {W U : Type} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup U] [Module (ZMod 2) U]
    (hB : B.HoldsForGenericPath fun J =>
      Nonempty (hatFloerHomology (range ∘ G.lower) (range ∘ G.upper) G.w J ≃ₗ[ZMod 2] W))
    (e : W ⊗[ZMod 2] ((Fin (F.k - D₁.k) → Bool) → ZMod 2) ≃ₗ[ZMod 2] U)
    (he : BP.AreEquivalentForAllData ⟨D, ∅⟩ ⟨F, ∅⟩) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ≃ₗ[ZMod 2] U) := by
  obtain ⟨-, hF'⟩ := hT hF hj hG B hB
  obtain ⟨A'⟩ := Diag.nonempty_analyticData F
  obtain ⟨G', hG', hd, h⟩ :=
    holdsForGenericPath_homology_of_equivalent (he A A') (hF' A')
  exact ⟨G', hG', hd, fun J hJ => (h J hJ).map fun f => f.trans e⟩

/-- **Several basepoints, positive genus.** -/
theorem isHomologyOfDiagrams_tensor (hT : TowerCount) (hR : TowerReduction o)
    (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    {G : PointedDiagram} (hGk : G.k = 1) (hGA : G.IsAdmissible) (hGD : G.IsDiagramOf o)
    (hG : Manifold3.IsNiceDiagram univ G.lower G.upper (range G.w))
    (hV : ∀ g, IsHomologyOfDiagrams o g 1 V) {g k : ℕ} (hg : 0 < g) :
    IsHomologyOfDiagrams o g k (V ⊗[ZMod 2] ((Fin (k - 1) → Bool) → ZMod 2)) := by
  rintro D rfl rfl hD hA A
  obtain ⟨D₁, h1, hD₁, hF⟩ := hR D hA hg hD
  have hA₁ := hD₁.isAdmissible_of_forall_isNull h1 hM
  obtain ⟨F, hF, hk, he⟩ := hF hA₁
  obtain ⟨B⟩ := Diag.nonempty_analyticData G
  exact holdsForGenericPath_of_tower hT hF (hjoin D₁ G h1 hGk hD₁ hGD hA₁ hGA) hG B
    (hV G.genus G rfl hGk hGD hGA B)
    (TensorProduct.congr (LinearEquiv.refl _ _)
      (LinearEquiv.funCongrLeft _ _
        ((finCongr (show D.k - 1 = F.k - D₁.k by rw [hk, h1])).arrowCongr
          (Equiv.refl Bool)))) he A

/-- **Several basepoints, genus zero.** -/
theorem isHomologyOfDiagrams_tensor_genusZero (hT : TowerCount) (hR : TowerReductionGenusZero)
    (e₀ : ZMod 2 ≃ₗ[ZMod 2] V) {k : ℕ} (hk2 : 2 ≤ k) :
    IsHomologyOfDiagrams o 0 k (V ⊗[ZMod 2] ((Fin (k - 1) → Bool) → ZMod 2)) := by
  rintro D hg rfl - hA A
  obtain ⟨D₁, F, h1, hA₁, hnice, hB, hF, hk, he⟩ := hR D hA hg
  obtain ⟨B⟩ := Diag.nonempty_analyticData D₁
  refine holdsForGenericPath_of_tower hT hF ⟨hA₁, .refl⟩ hnice B (hB B) ?_ he A
  refine ((LinearEquiv.ofFinrankEq _ _ ?_).trans (TensorProduct.lid (ZMod 2) _).symm).trans
    (TensorProduct.congr e₀ (LinearEquiv.refl _ _))
  simp only [Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, hk, h1, pow_one]
  rw [mul_comm, ← pow_succ]
  congr 1
  omega

variable [ConnectedSpace M] [CompactSpace M] {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M} {S : Type*} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → M}
  {a b : Fin (g + k - 1) → Circle → S} {w' : Fin k → S}

omit [Nonempty S] [ConnectedSpace M] [CompactSpace M] in
/-- A manifold with a diagram of genus zero has one without circles and with one basepoint. -/
theorem exists_complexDiagram_noCircles
    {α β : Fin (0 + k - 1) → Circle → M}
    (h : IsComplexHeegaardDiagram o 0 k H₁ H₂ α β w ι) :
    ∃ (α₁ β₁ : Fin (0 + 1 - 1) → Circle → M) (w₁ : Fin 1 → M),
      IsComplexHeegaardDiagram o 0 1 H₁ H₂ α₁ β₁ w₁ ι := by
  have : IsEmpty (Fin (0 + 1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
  have hp := h.isPointed
  set c : Fin (0 + 1 - 1) → Circle → M := isEmptyElim with hc
  set v : M := w ⟨0, hp.basepoint_pos⟩
  have hset : Manifold3.circleSet c = ∅ := iUnion_of_empty _
  have hmem : v ∈ H₁ ∩ H₂ := (hp.basepoint_mem _).1
  have hcomp : ∀ x ∈ (H₁ ∩ H₂) \ Manifold3.circleSet c,
      ∃! i, (fun _ : Fin 1 => v) i ∈ connectedComponentIn ((H₁ ∩ H₂) \ Manifold3.circleSet c) x := by
    intro x hx
    rw [hset, sdiff_empty] at hx ⊢
    exact ⟨0, hp.isHeegaardSplitting.isConnected_inter.isPreconnected.subset_connectedComponentIn hx
      subset_rfl hmem, fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨c, c, fun _ => v,
    { isPointed :=
        { isHeegaardSplitting := hp.isHeegaardSplitting
          lower_isEmbedding := isEmptyElim
          upper_isEmbedding := isEmptyElim
          lower_subset := isEmptyElim
          upper_subset := isEmptyElim
          lower_disjoint := fun i => isEmptyElim i
          upper_disjoint := fun i => isEmptyElim i
          lower_bounds := isEmptyElim
          upper_bounds := isEmptyElim
          transverse := fun p hp' => absurd hp'.1 (by rw [hset]; exact notMem_empty p)
          basepoint_pos := one_pos
          basepoint_injective := fun i j _ => Subsingleton.elim i j
          basepoint_mem := fun _ => ⟨hmem, by simp [hset]⟩
          lower_component := hcomp
          upper_component := hcomp }
      complexStructure := h.complexStructure
      lower_isSmoothEmbedding := isEmptyElim
      upper_isSmoothEmbedding := isEmptyElim
      exists_crossing := fun i => isEmptyElim i }⟩

/-- **Every diagram of a rational homology sphere**, with any number of basepoints. -/
theorem holdsForGenericPath_severalPointed (I : BP.MoveInputs) (hT : TowerCount)
    (hR : TowerReduction o) (hR₀ : TowerReductionGenusZero)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hnice : ∃ G : PointedDiagram, G.k = 1 ∧ G.IsAdmissible ∧ G.IsDiagramOf o ∧
      Manifold3.IsNiceDiagram univ G.lower G.upper (range G.w))
    (hV : ∀ g, IsHomologyOfDiagrams o g 1 V)
    (hM : AlgebraicTopology.HasHomologyOfSphere ℚ 3 M)
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hadm : 1 < k → Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w))
    (hw : ∀ i, ι (w' i) = w i) (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) :
    (∃ (B : Set S) (V' : Set (SymmetricProductSpace S (g + k - 1)))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B V' η J₀) ∧
      MeetsEveryRegion (range ∘ a) (range ∘ b) B ∧
      Disjoint (closure V') (torus (range ∘ a) ∪ torus (range ∘ b))) ∧
    ∀ (B : Set S) (V' : Set (SymmetricProductSpace S (g + k - 1)))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      ∀ hT' : (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B V' η J₀),
      MeetsEveryRegion (range ∘ a) (range ∘ b) B →
      Disjoint (closure V') (torus (range ∘ a) ∪ torus (range ∘ b)) →
      HoldsForGenericPath hT' fun J =>
        Nonempty (hatFloerHomology (range ∘ a) (range ∘ b) w' J ≃ₗ[ZMod 2]
          V ⊗[ZMod 2] ⨁ n : ℕ,
            ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
              (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin (k - 1) → Circle))) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hb := bettiNumber_one_eq_zero_of_hasHomologyOfSphere hM
  refine ⟨exists_nearlySymmetric_data h hab, fun B V' η hT' hmeet hdisj => ?_⟩
  obtain ⟨eT⟩ := nonempty_linearEquiv_torusHomology (k - 1)
  set e := TensorProduct.congr (LinearEquiv.refl (ZMod 2) V) eT.symm
  rcases (show k = 1 ∨ 2 ≤ k by have := h.isPointed.basepoint_pos; omega) with rfl | hk
  · obtain ⟨G', hG', hd, hJ⟩ := (holdsForGenericPath_onePointed I hV h
      (fun h0 => absurd hb h0.ne') hw hab).2 B V' η hT' hmeet hdisj
    have : Unique (Fin (1 - 1) → Bool) := inferInstanceAs (Unique (Fin 0 → Bool))
    have e₁ : V ≃ₗ[ZMod 2] V ⊗[ZMod 2] ((Fin (1 - 1) → Bool) → ZMod 2) :=
      (TensorProduct.rid (ZMod 2) V).symm.trans (TensorProduct.congr (LinearEquiv.refl _ _)
        (LinearEquiv.funUnique (Fin (1 - 1) → Bool) (ZMod 2) (ZMod 2)).symm)
    exact ⟨G', hG', hd, fun J hJ' => (hJ J hJ').map fun f => f.trans (e₁.trans e)⟩
  · obtain ⟨G, hGk, hGA, hGD, hG⟩ := hnice
    have hW : IsHomologyOfDiagrams o g k (V ⊗[ZMod 2] ((Fin (k - 1) → Bool) → ZMod 2)) := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · obtain ⟨α₁, β₁, w₁, h₁⟩ := exists_complexDiagram_noCircles h
        obtain ⟨e₀⟩ := nonempty_linearEquiv_of_genusZero I hV h₁
        exact isHomologyOfDiagrams_tensor_genusZero hT hR₀ e₀ hk
      · exact isHomologyOfDiagrams_tensor hT hR (isNull_of_bettiNumber_one_eq_zero hb) hjoin hGk
          hGA hGD hG hV hg
    obtain ⟨G', hG', hd, hJ⟩ :=
      holdsForGenericPath_complexDiagram hW h (by omega) (hadm hk) hw hab hT' hmeet hdisj
    exact ⟨G', hG', hd, fun J hJ' => (hJ J hJ').map fun f => f.trans e⟩

end FloerAnalysis.INV

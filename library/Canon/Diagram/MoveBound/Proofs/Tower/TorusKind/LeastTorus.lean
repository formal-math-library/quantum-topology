/-
Least coordinates of a class of tori in a toral piece in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.CornerValues
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Flat
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.FlatTorus
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.LatticeGroup
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Truncation
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ConedExact
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.CoordinateState
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.LeastUnsplit
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.ReturnInput
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.SurfaceClasses
import Canon.Lemmas.LowDimensionalTopology.Tower.Carried.TorusCount
import Canon.Lemmas.NormalSurfaces.Closing.TwoSided

/-!
# Tori of least coordinates and of their parts

In a toral piece in space take connected least coordinates among the states of the coned gluing
carried by groups of a class, all of rank two.  They have Euler characteristic zero, so their flat
surface is an inner torus, parallel to no torus of the boundary when the carrying group is not
peripheral.  A connected part of a least split is an inner torus too.  If its group is of the
class it gives a lighter state.  If it is peripheral, the torus is parallel to the boundary and
the product side gives values at the corners, which no least split has.  So when each part of a
chosen kind has one of these groups the coordinates are indecomposable.

## Main results

* `LowDimensionalTopology.Tower.exists_torusImage`: **flat coordinates of a torus in the piece**.
* `LowDimensionalTopology.Tower.not_isParallelBy_of_isLeastAmong`: the torus of least coordinates.
* `LowDimensionalTopology.Tower.isIndecomposableSolution_of_class`: **least coordinates of a class of tori
  are indecomposable**.
-/

open Set Equiv NormalSurface TetrahedralGluing FlagSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.TorusUniqueness LowDimensionalTopology.Tower.Carried
open Port (IsPLManifoldSet)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} (hK : K.faces.Finite)
  (hX : IsPLManifoldSet 3 K.space) [PathConnectedSpace K.space] (x₀ : K.space)
  {P L : ℕ} {c : E3 × ℝ → E3} {ci : E3 → E3 × ℝ}
  (hc : ContinuousOn c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
  (hcX : MapsTo c (frontier K.space ×ˢ Icc (0 : ℝ) 1) K.space)
  (hinv : LeftInvOn ci c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
  (hc0 : ∀ y ∈ frontier K.space, c (y, 0) = y)
  (htop : frontier (K.space \ c '' (frontier K.space ×ˢ Ico (0 : ℝ) 1)) =
    c '' (frontier K.space ×ˢ {1}))
  (hP : HasPiecesOn P c (frontier K.space ×ˢ Icc (0 : ℝ) 1))
  (hL : HasPiecesOn L ci (c '' (frontier K.space ×ˢ Icc (0 : ℝ) 1)))

include hc hcX hinv hc0 htop hP hL

open scoped Classical in
/-- **Flat coordinates of a torus in the piece**: an inner torus, a bounded polyhedron in the
interior, with the translations keeping a class as its group, and when it is parallel to the
boundary values at the corners. -/
theorem exists_torusImage {y : Fin (conedTets hK).card × Fin 10 → ℕ}
    (hy : IsFlatCoordinates (conedGluing hK hX) y)
    (hcon : (conedGluing hK hX).IsConnectedCoordinates y)
    (hD : FlagMove.Develops (endPerm y) (sidePerm y) ((conedGluing hK hX).sheetPerm hy.matching)
      fun φ => conedTranslation hK hX x₀ (φ.tetrahedron, φ.face))
    (hχ : (conedGluing hK hX).HasEulerCharacteristic y 0)
    (hman : Canon.IsTopologicalManifoldWithBoundary 3 K.space) {w : ℕ}
    (hw : ∀ t (k : Fin 7), y (t, k.castLE (by norm_num)) ≤ w) :
    Nonempty (flatSurface y (conedGluing hK hX) ≃ₜ Circle × Circle) ∧
      ∃ F : Set K.space, IsInnerTorus F ∧ Subtype.val '' F ⊆ interior K.space ∧
        IsPolyhedronWith ((conedTets hK).card * (7 * w *
          (6 * ((P * L + 1 + P) * ((complexVertices hK).card + 2)) ^ 2 + 128 * 200 ^ 12 + 2)
            ^ 12)) (Subtype.val '' F) ∧
        (∀ ψ (M : Subgroup (FundamentalGroup K.space x₀)), (∀ a, a ∈ M ↔
            wallSetoid hy.matching (isEdgePlaced_conedTranslation hK hX x₀).mul_partner ψ
              (translate a ψ)) →
          ∃ (p : F) (r : Path (p : K.space) x₀), M = (FundamentalGroup.map (⟨Subtype.val,
            continuous_subtype_val⟩ : C(F, K.space)) p).range.map
              (FundamentalGroup.fundamentalGroupMulEquivOfPath r).toMonoidHom) ∧
        ∀ a ∈ Canon.manifoldBoundary 3 K.space, ∀ W,
          IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 K.space) a) W →
          ∀ ψ₀, ∃ u : Fin (conedTets hK).card × FundamentalGroup K.space x₀ → Fin 4 → ZMod 2,
            let hκ := (isEdgePlaced_conedTranslation hK hX x₀).mul_partner
            (∀ f i, i ≠ f.2 → u ((liftGluing _ _ hκ).partner f).1
              ((liftGluing _ _ hκ).vertexMap f i) = u f.1 i) ∧
            (∀ (o : OrientedEdge _) c hca hcb, u o.1.1 o.1.2.1 + u o.1.1 o.1.2.2 =
              (Nat.count (componentPlaces hκ hy.matching ψ₀ o c hca hcb)
                (edgeCount (liftCoordinates _ y) o) : ZMod 2)) ∧
            (∀ (o : OrientedEdge _) c hca hcb i, i < edgeCount (liftCoordinates _ y) o →
              ¬ componentPlaces hκ hy.matching ψ₀ o c hca hcb i → u o.1.1 o.1.2.1 +
                (Nat.count (componentPlaces hκ hy.matching ψ₀ o c hca hcb) i : ZMod 2) = 0) ∧
            ∀ t, wallSetoid hy.matching hκ ψ₀ (translate t ψ₀) →
              ∀ T i, u (T.1, t * T.2) i = u T i := by
  obtain ⟨b₀, -, hb₀, hcorner⟩ := exists_apexWeight_lt_of_cornerLevel hK hX y
  obtain ⟨b, hbb, -, hb1, hS, e, hfr, hH, hint, hpoly⟩ :=
    exists_flatImage hK hX hc hcX hinv hc0 htop hP hL hy hw hb₀
  obtain ⟨htor, hF, hgroup⟩ :=
    exists_flatTorus hK hX hy hS e x₀ hcon hD (isEdgePlaced_conedTranslation hK hX x₀).mul_partner
      hχ hb1 hfr hH
  obtain ⟨ν, hν⟩ : (conedGluing hK hX).IsCoorientable y :=
    isCoorientable_of_exact hy.compatible
      (Finset.sum_eq_zero fun t _ => by simp [hy.octagon t])
      (isExactCocycle_conedGluing hK hX finrank_euclideanSpace_fin (isEdgeCocycle_edgeParity
        (((conedGluing hK hX).solvesAll_matchingEquations_iff y).2 hy.matching)))
  exact ⟨htor, _, hF, hint, hpoly, hgroup, fun a _ W hpar ψ₀ =>
    exists_cornerValues_coned hK hX x₀ hman hy hν hb1
      (fun t q hq => (hcorner t q hq).trans_le hbb) e hfr hpar _ ψ₀⟩

variable {x : Fin (conedTets hK).card × Fin 10 → ℕ}
  {𝒦 : Set (Subgroup (FundamentalGroup K.space x₀))}
  (hx : IsLeastAmong (conedGluing hK hX) (conedTranslation hK hX x₀)
    (IsCarriedState (conedTranslation hK hX x₀) 𝒦) x)
  (hcon : (conedGluing hK hX).IsConnectedCoordinates x)
  (hG : ∀ a : FundamentalGroup K.space x₀, a * a = 1 → a = 1)
  {Λ : Subgroup (FundamentalGroup K.space x₀)}
  (hΛ : Nonempty (Λ ≃* Multiplicative (ℤ × ℤ)))
  (hcar : IsCarried (endPerm x) (sidePerm x) ((conedGluing hK hX).sheetPerm hx.matching)
    (fun φ => conedTranslation hK hX x₀ (φ.tetrahedron, φ.face)) Λ)

include hx hcon hG hΛ hcar

omit hc hcX hinv hc0 htop hP hL in
/-- The least coordinates are flat, of Euler characteristic zero. -/
theorem isFlatCoordinates_of_isLeastAmong :
    IsFlatCoordinates (conedGluing hK hX) x ∧
      (conedGluing hK hX).HasEulerCharacteristic x 0 := by
  refine ⟨⟨hx.matching, hx.compatible, hx.octagonFree⟩, ?_⟩
  obtain ⟨χ, hχ⟩ := (conedGluing hK hX).exists_hasEulerCharacteristic hx.matching
  rw [HasEulerCharacteristic.eq_eulerChar (conedGluing hK hX) hx.matching hx.compatible
    (fun t k hk => (hx.octagonFree t k hk).trans_le zero_le_one)
    (hasNoReversedEdge_conedGluing hK hX) hχ,
    hx.eulerChar_eq_zero (isEdgePlaced_conedTranslation hK hX x₀) hG hcon hΛ hcar] at hχ
  exact hχ

omit hc hcX hinv hc0 htop hP hL in
/-- **The torus of the least coordinates is parallel to no boundary torus** when the carrying
group is not peripheral. -/
theorem not_isParallelBy_of_isLeastAmong (hnp : ¬ IsPeripheral x₀ Λ) {F : Set K.space}
    (hgroup : ∀ ψ (M : Subgroup (FundamentalGroup K.space x₀)), (∀ a, a ∈ M ↔
        wallSetoid hx.matching (isEdgePlaced_conedTranslation hK hX x₀).mul_partner ψ
          (translate a ψ)) →
      ∃ (p : F) (r : Path (p : K.space) x₀), M = (FundamentalGroup.map (⟨Subtype.val,
        continuous_subtype_val⟩ : C(F, K.space)) p).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath r).toMonoidHom)
    (htor : Nonempty (flatSurface x (conedGluing hK hX) ≃ₜ Circle × Circle))
    (hV : flatSurface x (conedGluing hK hX) ⊆ apexFree hK hX) :
    ∀ a W, ¬ IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 K.space) a) W := by
  have hκ := isEdgePlaced_conedTranslation hK hX x₀
  obtain ⟨hflat, -⟩ := isFlatCoordinates_of_isLeastAmong hK hX x₀ hx hcon hG hΛ hcar
  obtain ⟨φ⟩ := nonempty_cellFlag hx.compatible fun e => by
    obtain ⟨i, hi⟩ := hcon.1
    simp [e] at hi
  obtain ⟨M, hM, hMiff⟩ := exists_classGroup hflat hV
    (followsInTetrahedra_conedPlace hK hX x₀) (differsByTranslations_conedPlace hK hX x₀)
    hκ.mul_partner hcon hx.develops htor (liftFlag φ 1)
  obtain ⟨p, r, hr⟩ := hgroup _ M hMiff
  obtain ⟨k, a, b, -, -, ha, hb, -, hind, hkeep, -⟩ :=
    hx.exists_lattice hκ hG hcon hΛ hcar (φ, 1)
  obtain ⟨θ⟩ := hΛ
  refine not_isParallelBy_of_pow_mem r
    (not_isPeripheral_of_lattice θ hnp (k := k) ha hb hind fun i j => (hMiff _).2 ?_)
    fun g hg => ⟨1, one_ne_zero, by rw [pow_one, ← hr]; exact hg⟩
  exact (Carried.liftSetoid_iff hκ.mul_partner hx.matching φ φ 1 _).1 (hkeep i j)

/-- **Least coordinates of a class of tori are indecomposable** when each connected part of a
chosen kind in a split has a group of the class or a peripheral one. -/
theorem isIndecomposableSolution_of_class (hΛ𝒦 : Λ ∈ 𝒦) (hT : IsToralPiece K.space)
    (P' : (Fin (conedTets hK).card × Fin 10 → ℕ) → Prop)
    (hpick : ∀ y, y ≤ x → (∀ f b, arcSum y f b = arcSum y ((conedGluing hK hX).partner f)
      ((conedGluing hK hX).vertexMap f b)) → P' y ∨ P' (x - y))
    (hpart : ∀ z, z ≤ x → ∀ R, IsPieceSet (conedGluing hK hX) z R → P' z →
      P' (NormalSurfaces.piecePart z R) ∨ P' (NormalSurfaces.piecePart z Rᶜ))
    (hclass : ∀ z, z ≤ x → ∀ hz : IsFlatCoordinates (conedGluing hK hX) z,
      (conedGluing hK hX).IsConnectedCoordinates z → P' z →
      FlagMove.Develops (endPerm z) (sidePerm z) ((conedGluing hK hX).sheetPerm hz.matching)
        (fun φ => conedTranslation hK hX x₀ (φ.tetrahedron, φ.face)) →
      (conedGluing hK hX).HasEulerCharacteristic z 0 →
      ∀ ψ (M : Subgroup (FundamentalGroup K.space x₀)),
        Nonempty (M ≃* Multiplicative (ℤ × ℤ)) → (∀ a, a ∈ M ↔
          wallSetoid hz.matching (isEdgePlaced_conedTranslation hK hX x₀).mul_partner ψ
            (translate a ψ)) → M ∈ 𝒦 ∨ IsPeripheral x₀ M) :
    IsIndecomposableSolution (conedGluing hK hX).matchingEquations x := by
  classical
  have hκ := isEdgePlaced_conedTranslation hK hX x₀
  have hexact : ∀ c : Fin (conedTets hK).card × FundamentalGroup K.space x₀ → Fin 4 → Fin 4 →
      ZMod 2, IsEdgeCocycle (liftGluing (conedGluing hK hX) _ hκ.mul_partner) c →
        IsExactCocycle (liftGluing (conedGluing hK hX) _ hκ.mul_partner) c :=
    fun c hc => isExactCocycle_liftGluing_coned hK hX x₀ hc
  have hint : ∀ c : Fin (conedTets hK).card → Fin 4 → Fin 4 → ℤ,
      IsEdgeCocycle (conedGluing hK hX) c → IsExactCocycle (conedGluing hK hX) c :=
    fun c hc => isExactCocycle_conedGluing hK hX finrank_euclideanSpace_fin hc
  have hstable := isRegluingStable_isCarriedState hκ hΛ𝒦 hcar
  refine hx.isIndecomposableSolution_of_split hκ (hasNoReversedEdge_conedGluing hK hX) hstable hcon
    hG hexact hint P' hpick hpart fun N z hz hzx hz0 hne hzcon hPz hgz hleast => ?_
  obtain ⟨hflat, hχ⟩ := isFlatCoordinates_of_isLeastAmong hK hX x₀ hx hcon hG hΛ hcar
  -- both parts develop
  have hparts := hx.develops_summands hκ hstable hcon hG hexact hint hz hzx hz0 hne hgz hleast
  obtain ⟨_, hDz, hinfz⟩ := hparts z (Or.inl rfl)
  obtain ⟨hχz, -⟩ := eulerChar_summand_eq_zero (hasNoReversedEdge_conedGluing hK hX) hκ
    hx.compatible (fun t k hk => (hx.octagonFree t k hk).trans_le zero_le_one) hx.matching
    (hx.eulerChar_eq_zero hκ hG hcon hΛ hcar) hzx
    (fun y hy => let ⟨h, _, h'⟩ := hparts y hy; ⟨h, h'⟩) z (Or.inl rfl)
  have hzflat : IsFlatCoordinates (conedGluing hK hX) z :=
    ⟨hgz, hx.compatible.mono hzx,
      fun t k hk => Nat.le_zero.1 ((hzx (t, k)).trans (hx.octagonFree t k hk).le)⟩
  have hV : ∀ {y}, IsFlatCoordinates (conedGluing hK hX) y →
      flatSurface y (conedGluing hK hX) ⊆ apexFree hK hX := fun hy q hq => by
    obtain ⟨b, -, hb1, hb⟩ := exists_apexWeight_lt_of_flatSurface hK hX hy
    exact ((hb q hq).trans hb1).ne
  -- the commuting translations of the whole
  obtain ⟨htor, -⟩ := exists_torusImage hK hX x₀ hc hcX hinv hc0 htop hP hL hflat hcon hx.develops
    hχ hT.isOrientableManifold.1 (w := ∑ i, x i) fun t k =>
      Finset.single_le_sum (f := x) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
  have hcomm := fun ψ a b ha hb => commute_of_wallSetoid_translate hflat (hV hflat)
    (followsInTetrahedra_conedPlace hK hX x₀) (differsByTranslations_conedPlace hK hX x₀)
    hκ.mul_partner htor ψ a b ha hb
  -- the torus of the part
  obtain ⟨hztor, F, hF, -, -, hgroup, hcorner⟩ := exists_torusImage hK hX x₀ hc hcX hinv hc0 htop
    hP hL hzflat hzcon hDz hχz hT.isOrientableManifold.1 (w := ∑ i, z i) fun t k =>
      Finset.single_le_sum (f := z) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
  obtain ⟨φ⟩ := nonempty_cellFlag hzflat.compatible hz0
  obtain ⟨M, hM, hMiff⟩ := exists_classGroup hzflat (hV hzflat)
    (followsInTetrahedra_conedPlace hK hX x₀) (differsByTranslations_conedPlace hK hX x₀)
    hκ.mul_partner hzcon hDz hztor (liftFlag φ 1)
  rcases (hclass z hzx hzflat hzcon hPz hDz hχz _ M hM hMiff).symm with hMp | hMK
  · -- parallel: values at the corners
    obtain ⟨p, r, hr⟩ := hgroup _ M hMiff
    have hrange : IsPeripheral (p : K.space) (FundamentalGroup.map (⟨Subtype.val,
        continuous_subtype_val⟩ : C(F, K.space)) p).range := by
      have h := (hr ▸ hMp).map_path r.symm
      rwa [Subgroup.map_map, show ((FundamentalGroup.fundamentalGroupMulEquivOfPath r.symm
          ).toMonoidHom.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath r).toMonoidHom) =
          MonoidHom.id _ from MonoidHom.ext fun a =>
            FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply r a,
        Subgroup.map_id] at h
    obtain ⟨a, ha, W, hpar⟩ := hrange.exists_isParallelBy hT hF
    obtain ⟨u, hglue, hedge, hout, hkeep⟩ := hcorner a ha W hpar (liftFlag φ 1)
    exact hx.false_of_corners hκ hstable hcon hG hexact hint hz hzx hz0 hne hgz hleast hcomm
      (liftFlag φ 1) u hglue hedge hout hkeep
  · -- of the class: a lighter state
    obtain ⟨u, hglue, hdiff⟩ := isExactCocycle_conedGluing hK hX finrank_euclideanSpace_fin
      (isEdgeCocycle_edgeParity
        (((conedGluing hK hX).solvesAll_matchingEquations_iff z).2 hgz))
    have hu : IsVertexColour (conedGluing hK hX) z u := ⟨hglue, fun ⟨(t, i, j), hij⟩ => by
      have h := hdiff t i j
      rw [edgeParity, dif_neg hij, CharTwo.sub_eq_add, add_comm] at h
      exact h.symm⟩
    obtain ⟨m, Q, hQ, hQs, hQw, hQC⟩ :=
      exists_state_of_coordinates hκ hint hgz hu ⟨φ⟩ hDz (hinfz)
    have hle := hx.le_weight Q hQ hQs (hQC _ M hMK (isCarried_of_wallKeeping hgz
      hκ.mul_partner (hzcon.isConnected hzflat.compatible
        (fun t k hk => (hzflat.octagon t k hk).trans_le zero_le_one) hgz)
      (ψ := liftFlag φ 1) fun a => (hMiff a).2))
    have hrest : z + (x - z) = x := funext fun i => Nat.add_sub_cancel' (hzx i)
    have hsum := card_cellFlag_add z (x - z)
    rw [hrest] at hsum
    have hpos : 0 < Nat.card (CellFlag (x - z)) := Nat.card_pos_iff.2
      ⟨nonempty_cellFlag (hx.compatible.mono fun i => Nat.sub_le (x i) (z i))
        fun e => hne (by rw [e, add_zero] at hrest; exact hrest), inferInstance⟩
    omega

end LowDimensionalTopology.Tower

end

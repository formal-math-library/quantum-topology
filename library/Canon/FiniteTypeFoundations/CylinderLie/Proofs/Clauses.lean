/-
The clauses on the Lie algebra of homology cylinders from the invariant and the clasper calculus.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Assembly
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Transport
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.InternalDegree
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.MatchingBracket

/-!
# The Lie algebra of homology cylinders from its inputs

The clauses of the theorem follow from the existence of the values of the invariant, their shape
and behaviour under stacking and surgery, the Y-filtration, and a surgery map.

## Main results

* `CylinderLie.component_transport_of_rel`: a cylinder of `C[k]` starts in degree `k`.
* `CylinderLie.connected_component_of_group_like`: and that term is connected.
* `CylinderLie.exists_rationalGr_equiv_connected_of_inputs`: the theorem from the inputs.
-/

noncomputable section

namespace FiniteTypeFoundations

open SymplecticJacobi

variable {g : ℕ}

namespace JacobiSeries

variable {C : Type}

/-- The exponential of a series that starts in internal degree `j ≥ 1` has its term there. -/
theorem iDegreePart_exp {j : ℕ} (hj : 1 ≤ j) {y : JacobiSeries ℚ C}
    (hy : y ∈ iFilter ℚ C j) :
    iDegreePart ℚ C j (GradedCompletion.exp y) = iDegreePart ℚ C j y := by
  have hbot : ∀ z : JacobiSeries ℚ C, z ∈ iFilter ℚ C 0 := fun z => by simp [iFilter]
  have hcomp : ∀ (m : ℕ) {z : JacobiSeries ℚ C}, z ∈ iFilter ℚ C m → ∀ i < m, ∀ d,
      DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable i)
        (GradedCompletion.component _ d z) = 0 := fun m z hz i hi d => by
    rw [← mem_iFilter_iff.mp hz d, DiagramSpace.keep_keepGe hi]
  have h0 : GradedCompletion.component _ 0 y = 0 := by
    rw [← mem_iFilter_iff.mp hy 0, DiagramSpace.keepGe_eq_zero (by omega)
      (GradedCompletion.component_mem 0 y)]
  refine GradedCompletion.ext fun d => ?_
  rw [iDegreePart, GradedCompletion.component_mapL, GradedCompletion.component_mapL,
    GradedCompletion.component_exp, map_sum]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Finset.sum_range_one, h0, map_zero, map_smul, pow_zero, GradedCompletion.component_one,
      if_pos rfl, DiagramSpace.one_def, DiagramSpace.keep_of, if_neg, smul_zero]
    simp only [Nat.card_of_isEmpty]
    omega
  rw [Finset.sum_eq_single 1]
  · rw [pow_one, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul]
  · intro n _ hn
    rcases n with _ | _ | n
    · rw [pow_zero, GradedCompletion.component_one, if_neg (by omega), smul_zero, map_zero]
    · exact absurd rfl hn
    · have hp : y ^ (n + 1 + 1) ∈ iFilter ℚ C (j + (j + 0)) := by
        rw [show y ^ (n + 1 + 1) = y * (y * y ^ n) by ring]
        exact iFilter_mul hy (iFilter_mul hy (hbot _))
      rw [map_smul, hcomp _ hp j (by omega) d, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- A series of i-filter `k` has no term of lower internal degree. -/
theorem iDegreePart_eq_zero {k j : ℕ} (hj : j < k) {z : JacobiSeries ℚ C}
    (hz : z ∈ iFilter ℚ C k) : iDegreePart ℚ C j z = 0 := by
  simp only [iFilter, Submodule.mem_iInf, LinearMap.mem_ker] at hz
  exact hz j (Finset.mem_range.mpr hj)

/-- The projections to an internal degree and to the diagrams without struts commute. -/
theorem yPart_iDegreePart (j : ℕ) (z : JacobiSeries ℚ C) :
    yPart ℚ C (iDegreePart ℚ C j z) = iDegreePart ℚ C j (yPart ℚ C z) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [yPart, iDegreePart, GradedCompletion.component_mapL]
  refine LinearMap.congr_fun
    (f := (DiagramSpace.keepY C).comp (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)))
    (g := (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)).comp (DiagramSpace.keepY C))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) _
  simp only [LinearMap.comp_apply, DiagramSpace.keep_of]
  split_ifs <;> simp_all [DiagramSpace.keep_of]

/-- So do those to an internal degree and to the connected diagrams. -/
theorem connectedPart_iDegreePart (j : ℕ) (z : JacobiSeries ℚ C) :
    connectedPart ℚ C (iDegreePart ℚ C j z) = iDegreePart ℚ C j (connectedPart ℚ C z) := by
  refine GradedCompletion.ext fun d => ?_
  simp only [connectedPart, iDegreePart, GradedCompletion.component_mapL]
  refine LinearMap.congr_fun
    (f := (DiagramSpace.keep ℚ DiagramSpace.connected_stable).comp
      (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)))
    (g := (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)).comp
      (DiagramSpace.keep ℚ DiagramSpace.connected_stable))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) _
  simp only [LinearMap.comp_apply, DiagramSpace.keep_of]
  split_ifs <;> simp_all [DiagramSpace.keep_of]

end JacobiSeries

namespace CylinderLie

variable (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)

/-- The transport of the identity is the empty diagram. -/
theorem component_transport_id (j : ℕ) :
    (Series.chiInverseSPhi ω rationalMeridian rationalParallel (TsA.id ℚ g).1).component j =
      if j = 0 then Space.emptyDiagram (RationalHomology g) else 0 := by
  have hone : Space.chiInverseSPhi ω rationalMeridian rationalParallel 1 =
      Space.emptyDiagram (RationalHomology g) := by
    classical
    rw [DiagramSpace.one_def, Space.chiInverseSPhi_eq_colourMap, DiagramSpace.keep_of,
      if_pos (show DiagramSpace.IsSubstantial Set.univ _ _ from fun l => l.elim0),
      DiagramSpace.signed_of, map_smul, DiagramSpace.glueExp_of, DiagramSpace.glueExpAt_apply,
      map_smul, map_sum, Fintype.sum_subsingleton _ ⟨id, fun l => l.elim0⟩, map_smul,
      contract_id, DiagramSpace.ofSpace_relabelLegs,
      Space.colourMap_ofSpace, Jacobi.Diagram.cls_fin, strutFree_of, 
      if_pos (show Jacobi.Diagram.LegsOnVertices _ from fun l : Fin 0 => l.elim0),
      Space.ofSpace_of]
    have hm : Jacobi.GaussianParts.movedPairs (id : Fin 0 → Fin 0) = ∅ := by
      simp [Jacobi.GaussianParts.movedPairs]
    rw [Jacobi.GaussianParts.pairWeight, hm, Finset.prod_empty, one_smul]
    simp [Space.emptyDiagram, Jacobi.Diagram.nil]
    congr 1
    funext l
    exact l.elim0
  rw [Series.component_chiInverseSPhi ω _ _ _ j (Nat.lt_succ_self (2 * j)),
    ← Space.chiInverseSPhi_keepY, JacobiSeries.truncation, map_sum, Finset.sum_congr rfl
      fun d _ => TsA.keepY_component_id g d, Finset.sum_ite_eq', if_pos (by simp), hone,
    Space.emptyDiagram, Space.degreeProj_ofFin]
  simp [eq_comm]

/-- **A cylinder whose value differs from that of the product in filter `k`** has the transport
of the product below that degree. -/
theorem component_transport_of_rel {k : ℕ} {z : TsA ℚ g g}
    (hz : z.1 - (TsA.id ℚ g).1 ∈ JacobiSeries.iFilter ℚ _ k) {j : ℕ} (hj : j < k) :
    (Series.chiInverseSPhi ω rationalMeridian rationalParallel z.1).component j =
      if j = 0 then Space.emptyDiagram (RationalHomology g) else 0 := by
  rw [component_transport_congr ω j z (TsA.id ℚ g), component_transport_id]
  rw [← sub_eq_zero, ← map_sub, ← map_sub, JacobiSeries.iDegreePart_eq_zero hj hz, map_zero]

/-- **The lowest term of a group-like value is connected.** -/
theorem connected_component_of_group_like {k : ℕ} (hk : 1 ≤ k)
    {z : TsA ℚ g g}
    {y : JacobiSeries ℚ (Fin g ⊕ Fin g)}
    (hy : JacobiSeries.connectedPart ℚ _ y = y)
    (hy1 : y ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin g) 1)
    (hexp : JacobiSeries.yPart ℚ _ z.1 = GradedCompletion.exp y)
    (hz : z.1 - (TsA.id ℚ g).1 ∈ JacobiSeries.iFilter ℚ _ k) :
    (Series.chiInverseSPhi ω rationalMeridian rationalParallel z.1).component k ∈ Space.connectedPart (RationalHomology g) k := by
  have hlow : ∀ j, 1 ≤ j → j < k →
      JacobiSeries.iDegreePart ℚ _ j (JacobiSeries.yPart ℚ _ z.1) = 0 := fun j h1 hjk => by
    have hid : JacobiSeries.iDegreePart ℚ (Fin g ⊕ Fin g) j
        (JacobiSeries.yPart ℚ _ (TsA.id ℚ g).1) = 0 := by
      refine GradedCompletion.ext fun d => ?_
      rw [JacobiSeries.iDegreePart, GradedCompletion.component_mapL, JacobiSeries.yPart,
        GradedCompletion.component_mapL, TsA.keepY_component_id, map_zero]
      split_ifs
      · rw [DiagramSpace.one_def, DiagramSpace.keep_of, if_neg]
        simp only [Nat.card_of_isEmpty]
        omega
      · exact map_zero _
    rw [← hid, ← sub_eq_zero, ← map_sub, ← map_sub, ← JacobiSeries.yPart_iDegreePart,
      JacobiSeries.iDegreePart_eq_zero hjk hz, map_zero]
  have hyk : y ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin g) k := by
    suffices h : ∀ j, 1 ≤ j → j ≤ k → y ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin g) j from
      h k hk le_rfl
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => hy1
    | succ j hj ih =>
      intro hjk
      have hyj := ih (by omega)
      simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker] at hyj ⊢
      intro m hm
      rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).lt_or_eq with h | rfl
      · exact hyj m (Finset.mem_range.mpr h)
      · rw [← JacobiSeries.iDegreePart_exp hj (ih (by omega)), ← hexp]
        exact hlow m hj (by omega)
  have hd : JacobiSeries.yPart ℚ _ (JacobiSeries.iDegreePart ℚ _ k z.1) =
      JacobiSeries.connectedPart ℚ _
        (JacobiSeries.yPart ℚ _ (JacobiSeries.iDegreePart ℚ _ k z.1)) := by
    rw [JacobiSeries.yPart_iDegreePart, hexp, JacobiSeries.iDegreePart_exp hk hyk,
      JacobiSeries.connectedPart_iDegreePart, hy]
  have hmem := (bijOn_transport_connected ω k).mapsTo
    (show JacobiSeries.connectedPart ℚ _ (JacobiSeries.yPart ℚ _
      (JacobiSeries.iDegreePart ℚ _ k z.1)) ∈ connectedStrutless g k from ⟨z.1, rfl⟩)
  rw [← hd, Series.chiInverseSPhi_yPart] at hmem
  rw [show (Series.chiInverseSPhi ω rationalMeridian rationalParallel z.1).component k = (Series.chiInverseSPhi ω rationalMeridian
    rationalParallel (JacobiSeries.iDegreePart ℚ _ k z.1)).component k from ?_]
  · exact hmem
  rw [Series.component_chiInverseSPhi ω _ _ _ k (Nat.lt_succ_self (2 * k)),
    Series.component_chiInverseSPhi ω _ _ _ k (Nat.lt_succ_self (2 * k)),
    Space.degreeProj_chiInverseSPhi, Space.degreeProj_chiInverseSPhi]
  refine congrArg _ ?_
  simp only [JacobiSeries.truncation, map_sum, JacobiSeries.iDegreePart,
    GradedCompletion.component_mapL]
  refine Finset.sum_congr rfl fun d _ => LinearMap.congr_fun
    (f := DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k))
    (g := (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)).comp
      (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) _
  simp only [LinearMap.comp_apply, DiagramSpace.keep_of]
  split_ifs <;> simp_all [DiagramSpace.keep_of]

/-- **The Lie algebra of homology cylinders from the inputs**: one value for each cylinder, of
the shape of group-like series, multiplicative, congruent for congruent cylinders, the
Y-filtration and a surgery map. -/
theorem exists_rationalGr_equiv_connected_of_inputs
    (Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3))
    (hone : ∀ x : Cylinder g, x ∈ yTerm g 1)
    (hval : ∀ x : Cylinder g,
      ∃! z, IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 z)
    (hid : IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) (1 : Cylinder g).1
      (TsA.id ℚ g))
    (hcomp : ∀ (x y : Cylinder g) u v,
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 u →
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) y.1 v →
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) (x * y).1 (TsA.comp u v))
    (hshape : ∀ (x : Cylinder g) z,
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 z →
      z.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ z.1 ∧
      ∃ y, JacobiSeries.connectedPart ℚ _ y = y ∧
        y ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin g) 1 ∧
        JacobiSeries.yPart ℚ _ z.1 = GradedCompletion.exp y)
    (hsub : ∀ (k : ℕ+) (x : Cylinder g) u v, YEquivalent k x 1 →
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 u →
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) (1 : Cylinder g).1 v →
      u.1 - v.1 ∈ JacobiSeries.iFilter ℚ _ k)
    (hT : ∃ T : CongruenceFiltration (Cylinder g), IsYFiltration T)
    (hsurg : ∀ T : CongruenceFiltration (Cylinder g), IsYFiltration T →
      ∀ ω, IsIntersectionForm ω → ∀ Z : Cylinder g → Series (RationalHomology g),
      (∀ x, ∃ u, IsYValue Φ x u ∧
        Z x = Series.chiInverseSPhi ω rationalMeridian rationalParallel u) → ∀ k : ℕ+,
      ∃ S : connectedStrutless g k →ₗ[ℚ] RationalAssociatedGraded T,
        LinearMap.range S = Submodule.span ℚ {u | ∃ x hx, u = rationalPieceClass T k x hx} ∧
        ∀ (e : RationalAssociatedGraded T →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g)),
          (∀ x hx, e (rationalPieceClass T k x hx) = (Z x).component k) → ∀ d, e (S d) =
            (Series.chiInverseSPhi ω rationalMeridian rationalParallel d.1).component k) :
    (∀ x : Cylinder g, x ∈ yTerm g 1) ∧
    ∃ (T : CongruenceFiltration (Cylinder g))
      (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)
      (Z : Cylinder g → Series (RationalHomology g)),
      ∃ hT : IsYFiltration T, IsIntersectionForm ω ∧ (∀ ω', IsIntersectionForm ω' → ω' = ω) ∧
      (∀ (x : Cylinder g) (s : Series (RationalHomology g)),
        (∃ u, IsYValue Φ x u ∧
          s = Series.chiInverseSPhi ω rationalMeridian rationalParallel u) ↔ s = Z x) ∧
      (∀ (a m b m' : ℕ) (D : Jacobi.Diagram (Fin a) (Fin m)) (c : Fin m → RationalHomology g)
          (E : Jacobi.Diagram (Fin b) (Fin m')) (d : Fin m' → RationalHomology g),
        Space.bracket ω (Space.ofFin D c) (Space.ofFin E d) =
          ∑ n ∈ Finset.range (m + 1) with Odd n,
            ((2 : ℚ) / 2 ^ n) • Space.matchingSum ω n D c E d) ∧
      (∀ (a b : ℕ) (D : Jacobi.Diagram (Fin a) (Fin (a + 2)))
          (c : Fin (a + 2) → RationalHomology g) (E : Jacobi.Diagram (Fin b) (Fin (b + 2)))
          (d : Fin (b + 2) → RationalHomology g), D.Connected → E.Connected →
        Space.bracket ω (Space.ofFin D c) (Space.ofFin E d) - Space.matchingSum ω 1 D c E d ∈
          Space.loopPart (RationalHomology g) (a + b)) ∧
      (∀ (k : ℕ+) (x : Cylinder g), x ∈ yTerm g k →
        (((Z x).component 0 = Space.emptyDiagram (RationalHomology g)) ∧
          ∀ j : ℕ, 1 ≤ j → j < (k : ℕ) → (Z x).component j = 0) ∧
        (Z x).component k ∈ Space.connectedPart (RationalHomology g) k ∧
        ∀ y ∈ yTerm g k, YEquivalent ((k : ℕ) + 1) x y →
          (Z x).component k = (Z y).component k) ∧
      ∃ e : RationalGr hT ≃ₗ[ℚ] Space.connected (RationalHomology g),
        (∀ (k : ℕ+) (x : Cylinder g) (hx : x ∈ yTerm g k),
          (e (rationalClass hT k x hx) : SymplecticJacobi.Space (RationalHomology g)) =
            (Z x).component k) ∧
        ∀ a b : RationalGr hT,
          (e (rationalBracket hT a b) : SymplecticJacobi.Space (RationalHomology g)) =
            Space.bracket ω (e a : SymplecticJacobi.Space (RationalHomology g))
              (e b : SymplecticJacobi.Space (RationalHomology g)) := by
  obtain ⟨T, hT⟩ := hT
  obtain ⟨ω, hω, huniq⟩ := existsUnique_isIntersectionForm g
  choose z hz hzu using hval
  set Z : Cylinder g → Series (RationalHomology g) := fun x =>
    Series.chiInverseSPhi ω rationalMeridian rationalParallel (z x).1 with hZ
  have hrel : ∀ (k : ℕ+) x y, T.rel k x y ↔ YEquivalent k x y := hT.2
  have hdiff : ∀ (k : ℕ+) x, x ∈ yTerm g k →
      (z x).1 - (TsA.id ℚ g).1 ∈ JacobiSeries.iFilter ℚ _ k :=
    fun k x hx => hsub k x _ _ hx (hz x) hid
  have hzero : ∀ (k : ℕ+) x, x ∈ yTerm g k →
      (Z x).component 0 = Space.emptyDiagram (RationalHomology g) ∧
        ∀ j : ℕ, 1 ≤ j → j < (k : ℕ) → (Z x).component j = 0 := fun k x hx =>
    ⟨(component_transport_of_rel ω (hdiff k x hx) k.pos).trans (if_pos rfl), fun j hj hjk =>
      (component_transport_of_rel ω (hdiff k x hx) hjk).trans (if_neg (by omega))⟩
  have hconn : ∀ (k : ℕ+) x, x ∈ yTerm g k →
      (Z x).component k ∈ Space.connectedPart (RationalHomology g) k := fun k x hx => by
    obtain ⟨-, y, hy, hy1, hexp⟩ := hshape x _ (hz x)
    exact connected_component_of_group_like ω k.pos hy hy1 hexp (hdiff k x hx)
  have hmul : ∀ x y n, (Z (x * y)).component n = ∑ i ∈ Finset.range (n + 1),
      Space.star ω ((Z x).component i) ((Z y).component (n - i)) := fun x y n => by
    rw [hZ]
    simp only [← hzu (x * y) _ (hcomp x y _ _ (hz x) (hz y))]
    exact component_transport_comp hω n _ _ (hshape x _ (hz x)).1 (hshape y _ (hz y)).1
  have hzero' : ∀ (k : ℕ+) x, T.rel k x 1 → _ := fun k x hx => hzero k x ((hrel k x 1).1 hx)
  choose S hS hSval using hsurg T hT ω hω Z
    (fun x => (exists_isYValue_iff ω Φ x _).2 ⟨z x, hz x, rfl⟩)
  refine ⟨hone, T, ω, Z, hT, hω, huniq, fun x s => (exists_isYValue_iff ω Φ x s).trans ⟨?_, fun h => ⟨z x, hz x, h⟩⟩,
    fun a m b m' D c E d => Space.bracket_ofFin_eq_sum_matchingSum ω hω.1 D c E d,
    fun a b D c E d hD hE => Space.bracket_sub_matchingSum_one_mem_loopPart ω hω.1 D c E d hD hE,
    fun k x hx => ⟨hzero k x hx, hconn k x hx, fun y hy h => ?_⟩, ?_⟩
  · rintro ⟨z', hz', rfl⟩
    rw [hzu x z' hz']
  · refine component_eq_of_rel hzero' hmul k (T.rel_antitone k.pos ((hrel k y 1).2 hy)) ?_ _
      le_rfl
    exact (hrel ⟨(k : ℕ) + 1, Nat.succ_pos _⟩ x y).2 h
  · have hbij : ∀ j : ℕ+, Set.BijOn
        (fun d : connectedStrutless g j =>
          (Series.chiInverseSPhi ω rationalMeridian rationalParallel d.1).component (j : ℕ))
        Set.univ (Space.connectedPart (RationalHomology g) j :
          Set (SymplecticJacobi.Space (RationalHomology g))) := fun j => by
      have h := bijOn_transport_connected ω (j : ℕ)
      refine ⟨fun d _ => h.mapsTo d.2, fun d _ d' _ e => Subtype.ext (h.injOn d.2 d'.2 e),
        fun s hs => ?_⟩
      obtain ⟨d, hd, e⟩ := h.surjOn hs
      exact ⟨⟨d, hd⟩, Set.mem_univ _, e⟩
    obtain ⟨e, he, hbr⟩ := exists_equiv_of_pieces
      (N := fun j : ℕ+ => connectedStrutless g (j : ℕ)) T ω Z
      (fun j u hu => hconn j u ((hrel j u 1).1 hu)) hzero' hmul _ hbij S hS hSval
    obtain ⟨e₀, he₀, hbr₀⟩ : ∃ e₀ : RationalGr hT ≃ₗ[ℚ] RationalAssociatedGraded T,
        (∀ j u hu, e₀ (rationalClass hT j u hu) =
          rationalPieceClass T j u ((hrel j u 1).2 hu)) ∧
        ∀ a b, e₀ (rationalBracket hT a b) = associatedBracket T (e₀ a) (e₀ b) :=
      RationalPiece.exists_bracketEquiv hrel
    refine ⟨e₀.trans e, fun j u hu => ?_, fun a b => ?_⟩
    · rw [LinearEquiv.trans_apply, he₀]
      exact he j u ((hrel j u 1).2 hu)
    · rw [LinearEquiv.trans_apply, hbr₀]
      exact hbr _ _

end CylinderLie

end FiniteTypeFoundations

end

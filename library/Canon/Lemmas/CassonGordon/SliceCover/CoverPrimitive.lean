/-
The primitive signature bound for a cyclic cover of the double cover along a conical plane.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.CollarEnd
import Canon.Lemmas.CassonGordon.SliceCover.CoverPrimitiveCovering
import Canon.Lemmas.CassonGordon.SliceCover.CoverPrimitiveEnd
import Canon.Lemmas.CassonGordon.SliceCover.CoverPrimitivePieces
import Canon.Lemmas.CassonGordon.SliceCover.CoverPrimitivePlanes

/-!
# The primitive bound for the cover of the slice cover

Let `Z` be a closed flat plane of `ℝ⁴` that is a cone outside the unit ball, `U` the completed
double covering along it and `Uh` a connected cyclic covering of degree `P ^ (a + 1)` of `U` with
an end whose base has, as a translate, the image of a connected compact space on which a
non-trivial element of the group lifts to a map homotopic to the identity.  In every closed
oriented `4`-manifold with action of the group into which `Uh` embeds equivariantly as an open
set, the signature on the primitive classes of `Uh` is at most `φ(P ^ (a + 1))` in absolute value.

## Main results

* `CassonGordon.natAbs_signatureOn_primitive_le_of_cover`.
-/

open Set Metric TopManifold Topology SingularHomology CategoryTheory AlgebraicTopology Module

noncomputable section

namespace CassonGordon

/-- A homeomorphism is bijective on cohomology. -/
theorem bijective_map_homeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (φ : A ≃ₜ B) (k : ℕ) :
    Function.Bijective (singularCohomologyB.map ℚ ℚ k (φ : C(A, B))) :=
  (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ k φ.toHomotopyEquiv).bijective

variable {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
  (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  (hcone : ∀ x (c : ℝ), 1 ≤ ‖x‖ → 0 < c → 1 ≤ ‖c • x‖ → (c • x ∈ range f ↔ x ∈ range f))
  {Edbl : Type} [TopologicalSpace Edbl] [PathConnectedSpace Edbl] {p : Edbl → ↥(range f)ᶜ}
  (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)
  {T : Edbl ≃ₜ Edbl} (hT : ∀ a, T (T a) = a) (hfree : ∀ a, T a ≠ a) (hpT : ∀ a, p (T a) = p a)
  (hfib : ∀ a b, p a = p b → b = a ∨ b = T a)
  {G : Type} [CommGroup G] [Fintype G] {P a : ℕ} (hP : P.Prime)
  (hcard : Fintype.card G = P ^ (a + 1))
  {Uh : Type} [TopologicalSpace Uh] [T2Space Uh] [PathConnectedSpace Uh] [MulAction G Uh]
  {q : C(Uh, Completion p)} (hq : IsQuotientCoveringMap q G)
  -- the end
  {L S : Type} [TopologicalSpace L] [T2Space L] [MulAction G L] [ContinuousConstSMul G L]
  [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {s : C(S, L)} (hs : IsLocalHomeomorph s) {ρ : S ≃ₜ S}
  (hρid : ContinuousMap.Homotopic (ρ : C(S, S)) (ContinuousMap.id S))
  {k₀ : G} (hk₀ : k₀ ≠ 1) (hρs : ∀ y, s (ρ y) = k₀ • s y)
  (hsfib : ∀ x y, s x = s y → ∃ j : ℤ, (ρ ^ j) x = y)
  (hscov : ∀ x : L, ∃ (h : G) (y : S), h • s y = x)
  {e : C(L × ℝ, Uh)} (he : IsOpenEmbedding e) (heg : ∀ (h : G) x t, e (h • x, t) = h • e (x, t))
  (hclosed : ∀ t, IsClosed (e '' (univ ×ˢ Ici t)))
  (hcores : ∀ t, IsCompact (e '' (univ ×ˢ Ioi t))ᶜ)
  -- the closed manifold
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {O : singularChain X 4 → X → Prop} (hO : IsOrientation O)
  (hgO : ∀ h : G, MapsOrientation ((Homeomorph.smul h : X ≃ₜ X) : C(X, X)) O O)
  {j : C(Uh, X)} (hj : IsOpenEmbedding j) (hje : ∀ (h : G) x, j (h • x) = h • j x)

include hf hflat hcone hp h2 hT hfree hpT hfib hP hcard hq hO hgO hj hje in
/-- **An isotropic subspace.**  If the end of the embedded cover has defect `η`, the primitive
classes supported in it have an invariant isotropic subspace above their radical of twice whose
dimension the dimensions of both exceed by at most `φ(P ^ (a + 1)) + η`. -/
theorem exists_isotropic_of_cover (g : G) (hg : orderOf g = P ^ (a + 1)) {η : ℕ}
    (hend : HasPrimitiveEnd (Homeomorph.smul g⁻¹ : X ≃ₜ X) (P ^ (a + 1)) η (range j)) :
    ∃ I ≤ classesIn (range j) 2 ⊓ primitivePart (P ^ (a + 1)) (cohomologyRep G X 2 g),
      (∀ x ∈ I, cohomologyRep G X 2 g x ∈ I) ∧
      I ≤ (Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)).orthogonal I ∧
      classesIn (range j) 2 ⊓ primitivePart (P ^ (a + 1)) (cohomologyRep G X 2 g) ⊓
          (Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)).orthogonal
            (classesIn (range j) 2 ⊓ primitivePart (P ^ (a + 1)) (cohomologyRep G X 2 g)) =
        classesIn (range j) 2 ⊓ primitivePart (P ^ (a + 1)) (cohomologyRep G X 2 g) ⊓
          LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion (range j))) ∧
      classesIn (range j) 2 ⊓ primitivePart (P ^ (a + 1)) (cohomologyRep G X 2 g) ⊓
          LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion (range j))) ≤ I ∧
      finrank ℚ ↥(classesIn (range j) 2 ⊓ primitivePart (P ^ (a + 1)) (cohomologyRep G X 2 g)) +
          finrank ℚ ↥(classesIn (range j) 2 ⊓
            primitivePart (P ^ (a + 1)) (cohomologyRep G X 2 g) ⊓
              LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion (range j)))) ≤
        (P ^ (a + 1)).totient + η + 2 * finrank ℚ I := by
  have : Fact P.Prime := ⟨hP⟩
  have := hq.toContinuousConstSMul
  have hN : 0 < P ^ (a + 1) := pow_pos hP.pos _
  have hN1 : ¬P ^ (a + 1) ∣ 1 := fun h =>
    (Nat.one_lt_pow (Nat.succ_ne_zero a) hP.one_lt).ne' (Nat.dvd_one.1 h)
  have hgen : ∀ x : G, x ∈ Subgroup.zpowers g := fun x => by
    rw [Subgroup.eq_top_of_card_eq (Subgroup.zpowers g)
      (by rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, hcard])]
    exact Subgroup.mem_top x
  have hg' : orderOf g⁻¹ = P ^ (a + 1) := by rw [orderOf_inv, hg]
  have hgen' : ∀ x : G, x ∈ Subgroup.zpowers g⁻¹ := fun x => by
    rw [Subgroup.zpowers_inv]
    exact hgen x
  -- the topology of the completion
  have hX := isAcyclic_univ_of_contractibleSpace (X := EuclideanSpace ℝ (Fin 4))
  let _ := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin 4)) (Completion p)
    (exists_chart_completion hf hflat hX hp h2)
  have : LocallyPathConnectedSpace (Completion p) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) _
  have : LocallyPathConnectedSpace Uh :=
    hq.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  have hbp := Completion.isClosedEmbedding_branchPlane (p := p) hf
  have hbflat := hasFlatChartAt_branchPlane hf hflat hX hp h2
  have hU0pc : IsPathConnected (q ⁻¹' range Completion.ofCover) := by
    rw [← Completion.compl_range_branchPlane]
    refine isPathConnected_preimage_compl_range hq hbp hbflat ?_
    rw [Completion.compl_range_branchPlane]
    exact range_nonempty _
  -- the pieces upstairs
  obtain ⟨r, hr, B, hB, hBinv, hBU, hB0, hI2, hI⟩ :=
    exists_branchPieces hf hflat hX hp h2 hgen' hq
  have hU0inv : ∀ (h : G), ∀ u ∈ q ⁻¹' range Completion.ofCover,
      h • u ∈ q ⁻¹' range Completion.ofCover := fun h u hu =>
    show q (h • u) ∈ range Completion.ofCover from (hq.map_smul h).symm ▸ hu
  let ρ₀ : ↥(q ⁻¹' range Completion.ofCover) ≃ₜ ↥(q ⁻¹' range Completion.ofCover) :=
    (Homeomorph.smul g⁻¹).subtype fun u => ⟨hU0inv g⁻¹ u, fun hu =>
      inv_smul_smul g⁻¹ u ▸ hU0inv g⁻¹⁻¹ _ hu⟩
  obtain ⟨E, _, _, _, πU, Gh, hπU, hEpc, hGπ, hGd, hGN, hfd⟩ :=
    exists_branchFreeCover hf hflat hcone hp h2 hT hfree hpT hfib hg' hgen' hq hU0pc ρ₀
      (fun _ => rfl)
  -- the sets in the closed manifold
  have hinv : ∀ {A : Set Uh}, (∀ (h : G), ∀ u ∈ A, h • u ∈ A) →
      ∀ x ∈ j '' A, g⁻¹ • x ∈ j '' A := fun {A} hA x ⟨u, hu, hux⟩ =>
    ⟨g⁻¹ • u, hA _ u hu, by rw [hje, hux]⟩
  let gX : X ≃ₜ X := Homeomorph.smul g⁻¹
  let res : ∀ A : Set X, (∀ x ∈ A, g⁻¹ • x ∈ A) → C(↥A, ↥A) := fun A hA =>
    ⟨fun x => ⟨g⁻¹ • x.1, hA x.1 x.2⟩,
      ((continuous_const_smul g⁻¹).comp continuous_subtype_val).subtype_mk _⟩
  have hgN : ∀ x, (gX : X → X)^[P ^ (a + 1)] x = x := fun x => by
    rw [show (gX : X → X) = fun x => g⁻¹ • x from rfl, smul_iterate, ← hg', pow_orderOf_eq_one]
    exact one_smul G x
  have hgXU : gX ⁻¹' range j = range j := Set.ext fun x => by
    refine ⟨fun ⟨u, hu⟩ => ⟨g • u, ?_⟩, fun ⟨u, hu⟩ => ⟨g⁻¹ • u, by rw [hje, hu]; rfl⟩⟩
    rw [hje, hu]
    exact smul_inv_smul g x
  let U₀ := q ⁻¹' range Completion.ofCover
  have hU₀ : IsOpen U₀ :=
    (Completion.isOpenEmbedding_ofCover hp.continuous).isOpen_range.preimage q.continuous
  let h₀ : ↥U₀ ≃ₜ ↥(j '' U₀) := hj.isEmbedding.homeomorphImage U₀
  let hIe : ↥(U₀ ∩ B) ≃ₜ ↥(j '' U₀ ∩ j '' B) :=
    (hj.isEmbedding.homeomorphImage (U₀ ∩ B)).trans
      (Homeomorph.setCongr (image_inter hj.injective))
  have hIinv : ∀ x ∈ j '' U₀ ∩ j '' B, g⁻¹ • x ∈ j '' U₀ ∩ j '' B :=
    fun x hx => ⟨hinv hU0inv x hx.1, hinv hBinv x hx.2⟩
  let ρI : C(↥(U₀ ∩ B), ↥(U₀ ∩ B)) :=
    ⟨fun y => ⟨g⁻¹ • y.1, hU0inv _ _ y.2.1, hBinv _ _ y.2.2⟩,
      ((continuous_const_smul g⁻¹).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨hI0, hI1, hI1le⟩ := hI ρI fun _ => rfl
  rw [hg'] at hI0 hI1 hI1le
  let eI := fun k => primitiveEquivOfHomeomorph hIe (fA := ρI) (fB := res _ hIinv)
    (fun y => Subtype.ext (hje g⁻¹ y.1)) (P ^ (a + 1)) k
  have : FiniteDimensional ℚ (primitivePart (P ^ (a + 1))
      (singularCohomologyB.map ℚ ℚ 0 (res _ hIinv))) := Module.Finite.equiv (eI 0).symm
  have : FiniteDimensional ℚ (primitivePart (P ^ (a + 1))
      (singularCohomologyB.map ℚ ℚ 1 (res _ hIinv))) := Module.Finite.equiv (eI 1).symm
  have hB' : ∀ k, k ≠ 0 → Subsingleton (singularCohomologyB ℚ ↥(j '' B) ℚ k) := fun k hk =>
    have := hB0 k hk
    subsingleton_of_homeomorph (hj.isEmbedding.homeomorphImage B).symm
  have hI' : ∀ k, 2 ≤ k → Subsingleton (singularCohomologyB ℚ ↥(j '' U₀ ∩ j '' B) ℚ k) :=
    fun k hk => have := hI2 k hk; subsingleton_of_homeomorph hIe.symm
  have := hB' 1 one_ne_zero
  have := hB' 2 two_ne_zero
  have := hB' 3 three_ne_zero
  have := hI' 2 le_rfl
  have := hI' 3 (by norm_num)
  have := hI' 4 (by norm_num)
  have := hfd 0
  have := hfd 1
  have := hfd 2
  -- the union has the cohomology of the whole piece
  have hsub : j '' U₀ ∪ j '' B ⊆ range j :=
    union_subset (image_subset_range _ _) (image_subset_range _ _)
  have hbij : ∀ k, Function.Bijective (singularCohomologyB.map ℚ ℚ k (inclusionMap hsub)) :=
    fun k => by
    let val : C(↥(U₀ ∪ B), Uh) := ⟨Subtype.val, continuous_subtype_val⟩
    have hval : Function.Bijective (singularCohomologyB.map ℚ ℚ k val) := by
      have hb := bijective_incl_trans (ModuleCat.of ℚ ℚ) hBU.subset (subset_univ _) k
        (bijective_incl_of_eq _ hBU k)
        (bijective_incl_preimage_planeAdjoin hq hbp hbflat (ModuleCat.of ℚ ℚ)
          (neg_lt_self hr) (neg_lt_self hr) k)
      have hi : Function.Bijective (singularCohomologyB.map ℚ ℚ k
          (restrictPair (ContinuousMap.id Uh) (A := U₀ ∪ B) (A' := univ) fun _ _ => trivial)) :=
        bijective_cohomology_of_bijective_homology _ k hb
      rw [show val = ((Homeomorph.Set.univ Uh : ↥(univ : Set Uh) ≃ₜ Uh) :
          C(↥(univ : Set Uh), Uh)).comp
            (restrictPair (ContinuousMap.id Uh) (A := U₀ ∪ B) (A' := univ) fun _ _ => trivial)
          from rfl, singularCohomologyB.map_comp, LinearMap.coe_comp]
      exact hi.comp (bijective_map_homeomorph _ k)
    let φA : ↥(U₀ ∪ B) ≃ₜ ↥(j '' U₀ ∪ j '' B) :=
      (hj.isEmbedding.homeomorphImage (U₀ ∪ B)).trans
        (Homeomorph.setCongr (image_union j U₀ B))
    let φU : Uh ≃ₜ ↥(range j) := hj.isEmbedding.toHomeomorph
    have key : (inclusionMap hsub).comp (φA : C(↥(U₀ ∪ B), ↥(j '' U₀ ∪ j '' B))) =
        (φU : C(Uh, ↥(range j))).comp val := rfl
    have h := congrArg (fun F => ⇑(singularCohomologyB.map ℚ ℚ k F)) key
    simp only [singularCohomologyB.map_comp, LinearMap.coe_comp] at h
    exact (Function.Bijective.of_comp_iff' (bijective_map_homeomorph φA k) _).1
      (h ▸ hval.comp (bijective_map_homeomorph φU k))
  -- assemble
  have hEzero : primitivePart (P ^ (a + 1))
      (singularCohomologyB.map ℚ ℚ 0 (Gh : C(E, E))) = ⊥ :=
    primitivePart_eq_bot_of_pow_eq_one hN hN1 (by
      rw [pow_one]; exact map_zero_eq_one_of_pathConnectedSpace _)
  have : PathConnectedSpace ↥(range j) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_range j.continuous)
  refine exists_isotropic_of_end (U₀ := j '' U₀) (G := (Gh : C(E, E)))
    (g₀ := res _ (hinv hU0inv)) (hπU.homeomorph_comp h₀) hN hO gX ?_ hgN hGN
    (fun x => Subtype.ext ?_) hGd (fun _ => rfl) hEzero hj.isOpen_range hgXU
    (hj.isOpenMap _ hU₀) (hj.isOpenMap _ hB) hsub hbij hend
    (gU := res _ fun x ⟨u, hu⟩ => ⟨g⁻¹ • u, by rw [hje, hu]⟩) (fun _ => rfl)
    (primitivePart_eq_bot_of_pow_eq_one hN hN1 (by
      rw [pow_one]; exact map_zero_eq_one_of_pathConnectedSpace _))
    (gB := res _ (hinv hBinv)) (fun _ => rfl) (gI := res _ hIinv) (fun _ => rfl) ?_
  · rw [show ((gX.symm : X ≃ₜ X) : C(X, X)) = ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) from
      ContinuousMap.ext fun x => show g⁻¹⁻¹ • x = g • x by rw [inv_inv]]
    exact hgO g
  · show j (πU (Gh x)).1 = g⁻¹ • j (πU x).1
    rw [hGπ]
    exact hje g⁻¹ _
  · rw [(eI 1).finrank_eq]
    exact hI1le

include hf hflat hcone hp h2 hT hfree hpT hfib hP hcard hq hs hρid hk₀ hρs hsfib hscov he heg
  hclosed hcores hO hgO hj hje in
/-- **The primitive bound.**  See the module docstring. -/
theorem natAbs_signatureOn_primitive_le_of_cover (g : G) (hg : orderOf g = P ^ (a + 1)) :
    ((Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)).signatureOn
      (classesIn (range j) 2 ⊓
        primitivePart (P ^ (a + 1)) (cohomologyRep G X 2 g))).natAbs ≤
      (P ^ (a + 1)).totient := by
  have : Fact P.Prime := ⟨hP⟩
  have := hq.toContinuousConstSMul
  have hN : 0 < P ^ (a + 1) := pow_pos hP.pos _
  have hgen : ∀ x : G, x ∈ Subgroup.zpowers g := fun x => by
    rw [Subgroup.eq_top_of_card_eq (Subgroup.zpowers g)
      (by rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, hcard])]
    exact Subgroup.mem_top x
  let gX : X ≃ₜ X := Homeomorph.smul g⁻¹
  have hgN : ∀ x, (gX : X → X)^[P ^ (a + 1)] x = x := fun x => by
    rw [show (gX : X → X) = fun x => g⁻¹ • x from rfl, smul_iterate,
      show (g⁻¹) ^ P ^ (a + 1) = 1 by rw [inv_pow, ← hg, pow_orderOf_eq_one, inv_one]]
    exact one_smul G x
  have hgXU : gX ⁻¹' range j = range j := Set.ext fun x => by
    refine ⟨fun ⟨u, hu⟩ => ⟨g • u, ?_⟩, fun ⟨u, hu⟩ => ⟨g⁻¹ • u, by rw [hje, hu]; rfl⟩⟩
    rw [hje, hu]
    exact smul_inv_smul g x
  -- the end
  have hfreeL : ∀ (h : G) (x : L), h • x = x → h = 1 := fun h x hx => by
    have := hq.isCancelSMul
    refine IsCancelSMul.right_cancel h 1 (e (x, 0)) ?_
    rw [one_smul, ← heg, hx]
  have hend : HasAcyclicEnd gX (P ^ (a + 1)) (range j) := by
    refine hasAcyclicEnd_of_collar gX hgXU (e := j.comp e) (hj.comp he)
      (by rintro _ ⟨y, rfl⟩; exact ⟨e y, rfl⟩)
      (Homeomorph.smul g⁻¹) (fun l t => ?_) (fun t => ?_) (fun t => ?_) fun k _ _ =>
        primitivePart_end_eq_bot hN hg (hgen k₀) hk₀ hfreeL hs hρid hρs hsfib hscov k
    · show g⁻¹ • j (e (l, t)) = j (e (g⁻¹ • l, t))
      rw [heg, hje]
    · rw [show (range j)ᶜ ∪ (j.comp e) '' (univ ×ˢ Ici t) = (j '' (e '' (univ ×ˢ Ici t))ᶜ)ᶜ by
        rw [hj.injective.compl_image_eq, compl_compl, ← image_comp, union_comm]; rfl]
      exact (hj.isOpenMap _ (hclosed t).isOpen_compl).isClosed_compl
    · rw [show (range j)ᶜ ∪ (j.comp e) '' (univ ×ˢ Ioi t) = (j '' (e '' (univ ×ˢ Ioi t))ᶜ)ᶜ by
        rw [hj.injective.compl_image_eq, compl_compl, ← image_comp, union_comm]; rfl]
      exact ((hcores t).image j.continuous).isClosed.isOpen_compl
  obtain ⟨I, hIA, -, hI, -, -, hm⟩ := exists_isotropic_of_cover hf hflat hcone hp h2 hT hfree hpT
    hfib hP hcard hq hO hgO hj hje g hg hend.hasPrimitiveEnd
  let gU : C(↥(range j), ↥(range j)) := ⟨fun x => ⟨gX x, (Set.ext_iff.1 hgXU x.1).2 x.2⟩,
    (gX.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hT' : cohomologyRep G X 2 g =
      singularCohomologyB.map ℚ ℚ 2 (gX : C(X, X)) := rfl
  rw [hT'] at hIA hm ⊢
  have hgXO : MapsOrientation (gX.symm : C(X, X)) O O := by
    rw [show ((gX.symm : X ≃ₜ X) : C(X, X)) = ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) from
      ContinuousMap.ext fun x => show g⁻¹⁻¹ • x = g • x by rw [inv_inv]]
    exact hgO g
  have : FiniteDimensional ℚ (singularCohomologyB ℚ X ℚ 2) :=
    Oriented.finiteDimensional_middle hO (by decide) rfl
  have hres : ∀ x ∈ classesIn (range j) 2 ⊓
      primitivePart (P ^ (a + 1)) (singularCohomologyB.map ℚ ℚ 2 (gX : C(X, X))),
      singularCohomologyB.map ℚ ℚ 2 (subsetInclusion (range j)) x = 0 → x = 0 :=
    fun x hx h => eq_zero_of_map_subsetInclusion hN hgN (gU := gU) (fun _ => rfl) hend
      hj.isOpen_range hx.1 hx.2 h
  have hR0 : classesIn (range j) 2 ⊓
      primitivePart (P ^ (a + 1)) (singularCohomologyB.map ℚ ℚ 2 (gX : C(X, X))) ⊓
      LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion (range j))) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => hres x hx.1 hx.2
  rw [hR0, finrank_bot, add_zero, add_zero] at hm
  exact natAbs_signatureOn_le_of_isotropic _ (Oriented.selfPairing_isSymm hO rfl (by decide))
    (fun x hx h => hres x hx (map_subsetInclusion_eq_zero_of_orthogonal hO gX hgXO hN hgN
      hj.isOpen_range hgXU hx.2 h)) hIA (fun x hx => hI hx x hx) hm

end CassonGordon

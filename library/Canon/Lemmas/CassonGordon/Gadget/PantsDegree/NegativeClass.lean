/-
A class of negative square in the gadget of the pants centre.
-/
import Canon.Lemmas.CassonGordon.Calibration.ProjectivePlane
import Canon.Lemmas.CassonGordon.Gadget.PantsDegree.LocalSign
import Canon.Lemmas.CassonGordon.Pairing.CornerPair
import Canon.Lemmas.Duality.Oriented.FiniteComplement
import Canon.Lemmas.Duality.Oriented.ProperClasses
import Canon.Lemmas.Duality.Oriented.ReverseOrientation
import Canon.Lemmas.Manifold.LocalCyclePushOn

/-!
# The negative class of the pants gadget

When the sum of the slopes of the three arms is negative, the degree map has finitely many points
over `[1 : 2 : 1]`, all in the centre and all reversing.  So in any compact oriented space in
which the gadget is open, the pull back of the class of a line has negative square.

## Main results

* `CassonGordon.PantsDegree.exists_mem_classesIn_selfPairing_neg`.
-/

open Set Function Topology Filter Complex Kirby Kirby.ProjectivePlane Manifold AlgebraicTopology
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace CassonGordon.PantsDegree

/-- The point `[1 : 2 : 1]`. -/
def regularPoint : ProjectivePlane := proj ![1, 2, 1]

/-- Its ratio of the first two coordinates. -/
theorem coord_regularPoint : coord 0 1 regularPoint = 2 := by
  rw [regularPoint, proj_of_ne (fun h => by simpa using congrFun h 0), coord_mk]
  simp

/-- At the punctures the ratio is `0` or `1`. -/
theorem regularPoint_notMem_punctures : regularPoint ∉ punctures := by
  have key : ∀ v : Fin 3 → ℂ, v ≠ 0 → v 1 / v 0 ≠ 2 → regularPoint ≠ proj v := fun v hv hne h =>
    hne (by rw [← coord_mk 0 1 ⟨v, hv⟩, ← proj_of_ne hv, ← h, coord_regularPoint])
  rintro (h | h | h | h)
  · exact key _ (fun e => by simpa using congrFun e 0) (by norm_num) h
  · exact key _ (fun e => by simpa using congrFun e 0) (by norm_num) h
  · exact key _ (fun e => by simpa using congrFun e 1) (by norm_num) h
  · exact key _ (fun e => by simpa using congrFun e 2) (by simp) h

variable {n : ℕ} [NeZero n] {a b : ℤ} {A : ∀ i, PantsArm n a b (PantsCentre.endOf i)}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction (rootsOfUnity n ℂ) W]
  (Φ : Gadget (PantsCentre.centre A) W) (P : Degrees A)

/-- **Over the regular point there is only the centre**, with a fibre which is not zero. -/
theorem exists_centre_of_map_eq {p : W} (hp : P.map Φ p = regularPoint) :
    ∃ x : PantsCentre n a b, Φ.centre x = p ∧ x.x ^ P.basePow = 2 ∧
      conj x.fibre ^ P.fibrePow * P.winding x.x = 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, Φ.centre x = p := by
    rcases Degrees.exists_rep Φ p with h | ⟨i, g, v, rfl⟩
    · exact h
    by_cases hm : (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region
    · exact ⟨g • (A i).map v, ((Φ.leg_eq_centre_iff i g v _).2 ⟨hm, rfl⟩).symm⟩
    exfalso
    rw [P.map_leg] at hp
    have h := congrArg (coord 0 1) hp
    rw [coord_regularPoint, proj_of_ne (P.legVec_ne_zero i _), coord_mk] at h
    have hd : P.legDisc i (v : EuclideanSpace ℝ (Fin 4)) = 0 := by
      rw [Degrees.legDisc, max_eq_left (not_lt.1 hm)]
      norm_num
    simp only [Degrees.legVec, hd] at h
    suffices key : ∀ (e : PantsEnd) (t : ℂ), P.endVec e 0 t 1 / P.endVec e 0 t 0 ≠ 2 from
      key _ _ h
    intro e t
    cases e <;> simp [Degrees.endVec, P.basePow_pos.ne']
  rw [P.map_centre, regularPoint, proj_of_ne (P.centreVec_ne_zero x),
    proj_of_ne (fun h => by simpa using congrFun h 0)] at hp
  obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 hp
  have h0 : c = 1 := by simpa [Degrees.centreVec] using congrFun hc 0
  subst h0
  rw [one_smul] at hc
  have hc1 := congrFun hc 1
  have hc2 := congrFun hc 2
  simp only [Degrees.centreVec, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    at hc1 hc2
  exact ⟨x, rfl, hc1.symm, hc2.symm⟩

/-- The points over the regular point are finitely many. -/
theorem finite_preimage_regularPoint : (P.map Φ ⁻¹' {regularPoint}).Finite := by
  have hroots : ∀ {m : ℕ}, 0 < m → ∀ c : ℂ, {z : ℂ | z ^ m = c}.Finite := fun {m} hm c =>
    (Polynomial.nthRoots m c).toFinset.finite_toSet.subset fun z hz => by
      simpa [Polynomial.mem_nthRoots hm] using hz
  let S : Set (ℂ × ℂ × ℂ) := ⋃ x ∈ {z : ℂ | z ^ P.basePow = 2},
    {x} ×ˢ ((conj ⁻¹' {z : ℂ | z ^ P.fibrePow = (P.winding x)⁻¹}) ×ˢ
      {z : ℂ | z ^ n = pantsFunction a b x})
  have hS : S.Finite := (hroots P.basePow_pos 2).biUnion fun x _ => (finite_singleton x).prod
    (((hroots P.fibrePow_pos _).preimage (starRingEnd ℂ).injective.injOn).prod
      (hroots (NeZero.pos n) _))
  refine ((hS.preimage (f := fun x : PantsCentre n a b => (x.x, x.fibre, x.root))
    (fun x _ y _ h => ?_)).image Φ.centre).subset fun p hp => ?_
  · simp only [Prod.mk.injEq] at h
    exact PantsCentre.ext h.1 h.2.1 h.2.2
  · obtain ⟨x, rfl, h1, h2⟩ := exists_centre_of_map_eq Φ P hp
    exact ⟨x, mem_biUnion h1 ⟨rfl, eq_inv_of_mul_eq_one_left h2, x.root_pow⟩, rfl⟩

/-- There is a point over the regular point. -/
theorem exists_map_eq_regularPoint : ∃ p, P.map Φ p = regularPoint := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) P.basePow_pos
  have h0 : x ≠ 0 := fun h => by simp [h, P.basePow_pos.ne'] at hx
  have h1 : x ≠ 1 := fun h => by simp [h] at hx
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (P.winding x)⁻¹ P.fibrePow_pos
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (pantsFunction a b x) (NeZero.pos n)
  refine ⟨Φ.centre (PantsCentre.mk x (conj z) y h0 h1 hy), ?_⟩
  rw [P.map_centre, regularPoint]
  congr 1
  funext k
  fin_cases k <;> simp [Degrees.centreVec, hx, hz, inv_mul_cancel₀ (P.winding_ne_zero h0 h1)]

variable [T2Space W] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- **The negative class.**  If the sum of the slopes is negative, the gadget, open in a compact
oriented space, carries a class of negative square. -/
theorem exists_mem_classesIn_selfPairing_neg
    (hneg : ∑ i, ((A i).weight : ℚ) / (A i).order < 0)
    {O : singularChain X 4 → X → Prop} (hX : IsOrientation O)
    {j : C(W, X)} (hj : IsOpenEmbedding j)
    (hjO : MapsOrientation j (fun z x => IsLocalCycleAt Φ.orientation z x) O) :
    ∃ x ∈ classesIn (range j) 2, Oriented.selfPairing hX (k := 2) rfl x x < 0 := by
  classical
  obtain ⟨P⟩ := Degrees.exists_of_sum_neg hneg
  -- the manifolds and their orientations
  have hint : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
      (x : M), (𝓡 4).IsInteriorPoint x := fun x => BoundarylessManifold.isInteriorPoint
  let oP : Manifold.Orientation (𝓡 4) ProjectivePlane := -ProjectivePlane.orientation
  let U : TopologicalSpace.Opens W :=
    ⟨P.map Φ ⁻¹' puncturedPlane, puncturedPlane.isOpen.preimage (P.continuous_map Φ)⟩
  let f : C(U, puncturedPlane) := ⟨fun p => ⟨P.map Φ p, p.2⟩,
    ((P.continuous_map Φ).comp continuous_subtype_val).subtype_mk _⟩
  let ι : C(U, X) := ⟨fun p => j p, hj.continuous.comp continuous_subtype_val⟩
  let κ : C(puncturedPlane, ProjectivePlane) := ⟨Subtype.val, continuous_subtype_val⟩
  let oU := Φ.orientation.restrictOpens U
  let oV := oP.restrictOpens puncturedPlane
  have hOU := Manifold.isOrientation_isLocalCycleAt oU finrank_euclideanSpace_fin
    (by norm_num : (4 : ℕ) ≠ 0) hint
  have hOV := Manifold.isOrientation_isLocalCycleAt oV finrank_euclideanSpace_fin
    (by norm_num : (4 : ℕ) ≠ 0) hint
  have hOC := Manifold.isOrientation_isLocalCycleAt ProjectivePlane.orientation
    finrank_euclideanSpace_fin (by norm_num : (4 : ℕ) ≠ 0) hint
  have hOP := Manifold.isOrientation_isLocalCycleAt oP finrank_euclideanSpace_fin
    (by norm_num : (4 : ℕ) ≠ 0) hint
  have hval : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
      (V : TopologicalSpace.Opens M) (q : V),
      MDifferentiableAt (𝓡 4) (𝓡 4) (Subtype.val : V → M) q := fun V q =>
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hιemb : IsOpenEmbedding ι := hj.comp U.isOpen.isOpenEmbedding_subtypeVal
  have hκemb : IsOpenEmbedding κ := puncturedPlane.isOpen.isOpenEmbedding_subtypeVal
  have hιO : MapsOrientation ι (fun (z : singularChain U 4) q => IsLocalCycleAt oU z q) O :=
    fun z q hz => by
      let v : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
      rw [show ι = j.comp v from rfl, singularChainPush_comp]
      exact hjO _ _ (hz.push (by simp) v (hint q) (hint _) (hval U q)
        (Φ.orientation.restrictOpens_preserves U q) fun _ h => Subtype.ext h)
  have hκO : MapsOrientation κ (fun (z : singularChain puncturedPlane 4) q => IsLocalCycleAt oV z q)
      fun (z : singularChain ProjectivePlane 4) q => IsLocalCycleAt oP z q := fun z q hz =>
    hz.push (by simp) κ (hint q) (hint _) (hval _ q) (oP.restrictOpens_preserves _ q)
      fun _ h => Subtype.ext h
  have hproper : ∀ K, IsCompact K → IsCompact (f ⁻¹' K) := fun K hK => by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    convert P.isCompact_preimage_map Φ (hK.image continuous_subtype_val)
      (by rintro _ ⟨q, -, rfl⟩; exact q.2) using 1
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨f q, hq, rfl⟩
    · rintro ⟨q, hq, he⟩
      refine ⟨⟨p, show P.map Φ p ∈ puncturedPlane from he ▸ q.2⟩, ?_, rfl⟩
      show f _ ∈ K
      convert hq using 1
      exact Subtype.ext he.symm
  -- the degree at the regular point
  let y₀ : puncturedPlane := ⟨regularPoint, regularPoint_notMem_punctures⟩
  have hfin : (f ⁻¹' {y₀}).Finite :=
    ((finite_preimage_regularPoint Φ P).preimage Subtype.val_injective.injOn).subset
      fun q hq => congrArg Subtype.val hq
  let s := hfin.toFinset
  have hs : f ⁻¹' {y₀} = ↑s := hfin.coe_toFinset.symm
  have hloc : ∀ q ∈ s, ∃ U' : Set U, IsOpen U' ∧ q ∈ U' ∧
      ∀ z ∈ singularChainsIn U U' 4,
        IsOrientedFundamentalChain (fun (z : singularChain U 4) q => IsLocalCycleAt oU z q) {q} z →
          IsLocalCycleAt oV (singularChainPush 4 f z) y₀ := by
    intro q hq
    have hq' : f q = y₀ := by simpa [s] using hq
    obtain ⟨x, hx, -, hx2⟩ := exists_centre_of_map_eq Φ P (congrArg Subtype.val hq')
    have hw : x.fibre ≠ 0 := fun h => by simp [h, P.fibrePow_pos.ne'] at hx2
    have hmd : MDifferentiableAt (𝓡 4) (𝓡 4) (P.map Φ) (q : W) :=
      hx ▸ (P.contMDiffAt_map Φ x).mdifferentiableAt (by simp)
    have hor : Φ.orientation.PreservesAt oP (P.map Φ) (q : W) := hx ▸ P.preservesAt_map Φ x hw
    have hfd : MDifferentiableAt (𝓡 4) (𝓡 4) f q := by
      have h := (((hx ▸ P.contMDiffAt_map Φ x :
        ContMDiffAt (𝓡 4) (𝓡 4) ∞ (P.map Φ) (q : W))).comp q
          contMDiff_subtype_val.contMDiffAt)
      exact (((isLocalDiffeomorph_subtype_val puncturedPlane (f q)).contMDiffAt_comp_iff_left
        f.continuous.continuousAt).1 h).mdifferentiableAt (by simp)
    have hUo : IsOpen ((s : Set U) \ {q})ᶜ :=
      (s.finite_toSet.sdiff (t := {q})).isClosed.isOpen_compl
    refine ⟨((s : Set U) \ {q})ᶜ, hUo, fun h => h.2 rfl, fun z hz hzf => ?_⟩
    rw [← hq']
    refine (hzf.2 q rfl).push_of_mem (W := ((s : Set U) \ {q})ᶜ) (by simp) f (hint q) (hint _) hfd
      ?_ hUo (fun h => h.2 rfl) (fun p hp he => ?_) hz
    · exact Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
        (oP.restrictOpens_preserves puncturedPlane (f q))
        (hor.comp (f := Subtype.val) (Φ.orientation.restrictOpens_preserves U q) hmd (hval U q))
        (hval _ _) hfd
    · by_contra hne
      exact hp ⟨hs.le (by rw [mem_preimage, he, hq']; rfl), hne⟩
  obtain ⟨zB, hzB⟩ := exists_isOrientedFundamentalChain hOV (isCompact_singleton (x := y₀))
  obtain ⟨z₀, hz₀, h₀⟩ := Oriented.homologousRel_push_card hOU hOV hs hloc (hzB.2 y₀ rfl)
  have hpos : 0 < s.card := by
    obtain ⟨p, hp⟩ := exists_map_eq_regularPoint Φ P
    refine Finset.card_pos.2 ⟨⟨p, show P.map Φ p ∈ puncturedPlane from
      hp ▸ regularPoint_notMem_punctures⟩, ?_⟩
    simpa [s] using (Subtype.ext hp : f ⟨p, _⟩ = y₀)
  -- the class of the line
  obtain ⟨h, hh⟩ := ProjectivePlane.exists_selfPairing_eq_one hOC
  have hmem : h ∈ classesIn (range κ) 2 := by
    rw [show range κ = puncturesᶜ from Subtype.range_coe,
      classesIn_compl_finite_eq_top (EuclideanSpace ℝ (Fin 4)) finite_punctures 1]
    trivial
  have : PreconnectedSpace puncturedPlane := preconnectedSpace_puncturedPlane
  obtain ⟨x, hx, hxx⟩ := Oriented.exists_mem_classesIn_selfPairing_eq rfl even_two hOU hOV hX hOP
    hιemb hιO hκemb hκO hproper hz₀ (hzB.2 y₀ rfl) h₀ hmem
  refine ⟨x, classesIn_mono (range_comp_subset_range Subtype.val j) 2 hx, ?_⟩
  have hrev : Oriented.selfPairing hOP (k := 2) rfl h h = -1 := by
    have key : ∀ {O' : singularChain ProjectivePlane 4 → ProjectivePlane → Prop}
        (hO' : IsOrientation O'),
        O' = (fun z q => IsLocalCycleAt ProjectivePlane.orientation (-z) q) →
        Oriented.selfPairing hO' (k := 2) rfl h h = -1 := by
      rintro O' hO' rfl
      rw [Oriented.selfPairing_reverse hOC hO' rfl, LinearMap.neg_apply, LinearMap.neg_apply, hh]
    exact key hOP (isLocalCycleAt_neg ProjectivePlane.orientation)
  rw [hxx, hrev]
  have : (0 : ℚ) < ((s.card : ℤ) : ℚ) := by exact_mod_cast hpos
  linarith

end CassonGordon.PantsDegree

end

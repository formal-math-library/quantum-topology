/-
Filling in the bottom tubes of a tangle.
-/
import Canon.FiniteTypeFoundations.Cobordism.Composition
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TangleUnique
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.TensorUnique
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentsTopChange

/-!
# The top part of a tangle

Forgetting the bottom components of a tangle fills the bottom tubes back in.  Of a composite,
only the lower factor is changed: if tangles present `M` stacked on `N` and `N`, the top part of
the first presents `M` stacked on what the top part of the second presents.

## Main definitions and results

* `FiniteTypeFoundations.BottomTopTangle.topPart`, `BottomTopTangle.PresentsClass`.
* `FiniteTypeFoundations.BottomTopTangle.PresentsClass.topPart_comp`.
-/

open Set Function Topology Metric
open scoped unitInterval
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations

variable {g h f : ℕ}

/-- An embedded cobordism is moved by a homeomorphism so that its top becomes any embedded
surface with the same image, the same rim and the same based loops. -/
theorem Cobordism.exists_homeomorph_top_eq {X : Type} [TopologicalSpace X] (M : Cobordism g f)
    {j : C(M.carrier, X)} (hj : IsEmbedding j) {d : C(standardSurface g, X)} (hd : IsEmbedding d)
    (hr : range d = range (j.comp M.top))
    (hrim : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 →
      d x = j (M.top x))
    (hloops : ∀ (i : Fin g) (γ : Path (surfaceBasepoint g) (surfaceBasepoint g)),
      γ = alphaLoop i ∨ γ = betaLoop i → ∃ b l,
        HomotopicWithin (range d) b (fun s => d (γ s)) l ∧
          HomotopicWithin (range d) b (fun s => j (M.top (γ s))) l) :
    ∃ H : M.carrier ≃ₜ M.carrier, (∀ x, j (H (M.top x)) = d x) ∧
      (∀ p, H (M.side p) = M.side p) ∧ ∀ x, H (M.bottom x) = M.bottom x := by
  have he : IsEmbedding (j.comp M.top) := hj.comp (M.isEmbedding_param.comp
    ((modelTop g f).continuous.isClosedEmbedding modelTop_injective).isEmbedding)
  let k : standardSurface g ≃ₜ standardSurface g :=
    hd.toHomeomorph.trans ((Homeomorph.setCongr hr).trans he.toHomeomorph.symm)
  have hk : ∀ x, j (M.top (k x)) = d x := fun x => congrArg Subtype.val
    (he.toHomeomorph.apply_symm_apply ⟨d x, hr ▸ mem_range_self x⟩)
  have hkrim : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → k x = x :=
    fun x hx => he.injective ((hk x).trans (hrim x hx))
  obtain ⟨W, h0, h1, hb, hW⟩ := exists_isotopy_rim k hkrim fun c hc => by
    have key : ∀ γ : Path (surfaceBasepoint g) (surfaceBasepoint g),
        (∃ b l, HomotopicWithin (range d) b (fun s => d (γ s)) l ∧
          HomotopicWithin (range d) b (fun s => j (M.top (γ s))) l) →
        mapOfEq (k : C(standardSurface g, standardSurface g))
          (hkrim (surfaceBasepoint g) (by simp [surfaceBasepoint]))
          (fromPath (Path.Homotopic.Quotient.mk γ)) =
            fromPath (Path.Homotopic.Quotient.mk γ) := by
      rintro γ ⟨b, l, hp, hq⟩
      rw [mapOfEq_fromPath_mk]
      refine congrArg fromPath (Path.Homotopic.Quotient.eq.2
        (homotopic_of_homotopicWithin_embedding he hr.symm ?_ hq))
      obtain ⟨A, a0, a1, ae, amem⟩ := hp
      exact ⟨A, fun s => (a0 s).trans (hk (γ s)).symm, a1, ae, amem⟩
    rcases hc with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [key _ (hloops i _ (.inl rfl)), key _ (hloops i _ (.inr rfl))]
  obtain ⟨H, hHt, hHs, hHb⟩ :=
    BottomTopTangle.exists_homeomorph_top_of_isotopy M k W h0 h1 hb hW
  exact ⟨H, fun x => (congrArg j (hHt x)).trans (hk x), hHs, hHb⟩

namespace BottomTopTangle

/-- The **top part** of a tangle: the same manifold with the top components alone. -/
def topPart (T : BottomTopTangle g f) : BottomTopTangle g 0 where
  toCobordism := T.toCobordism
  tube a := T.tube (a.map id Fin.elim0)
  isEmbedding_tube := by
    refine T.isEmbedding_tube.comp
      (f := fun p : ArcIndex g 0 × TubeDomain =>
        ((p.1.map id Fin.elim0, p.2) : ArcIndex g f × TubeDomain))
      (IsEmbedding.prodMap ?_ .id)
    refine (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      continuous_of_discreteTopology
      (Sum.map_injective.2 ⟨injective_id, fun i => i.elim0⟩) fun s _ => isClosed_discrete _).1
  tube_zero a w := by
    rcases a with i | i
    · exact T.tube_zero (.inl i) w
    · exact i.elim0
  tube_one a w := by
    rcases a with i | i
    · exact T.tube_one (.inl i) w
    · exact i.elim0
  tube_notMem a := T.tube_notMem _

variable (T : BottomTopTangle g f)

/-- What is outside all tubes is outside the top ones. -/
theorem exterior_subset_topPart : (T.exterior : Set T.carrier) ⊆ T.topPart.exterior :=
  fun x hx hx' => hx (by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨_, ha⟩)

/-- The bottom tubes are outside the top ones. -/
theorem tube_inr_mem_topPart (i : Fin f) (p : TubeDomain) :
    T.tube (.inr i) p ∈ T.topPart.exterior := by
  refine fun hx => ?_
  obtain ⟨a, p', -, e⟩ := mem_iUnion.1 hx
  rcases a with k | k
  · exact Sum.inl_ne_inr (congrArg Prod.fst (T.isEmbedding_tube.injective
      (a₁ := ((Sum.inl k : ArcIndex g f), p')) (a₂ := (Sum.inr i, p)) e))
  · exact k.elim0

/-- A point outside the top tubes is outside all tubes or in an open bottom one. -/
theorem mem_exterior_or_of_mem_topPart {x : T.carrier} (hx : x ∈ T.topPart.exterior) :
    x ∈ T.exterior ∨ ∃ (i : Fin f) (p : TubeDomain), ‖(p.2 : ℂ)‖ < 1 ∧ T.tube (.inr i) p = x :=
  or_iff_not_imp_left.2 fun hc => by
    obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hc)
    rcases a with i | i
    · exact absurd hx (not_not.2 (mem_iUnion.2 ⟨.inl i, p, hp, rfl⟩))
    · exact ⟨i, p, hp, rfl⟩

/-- A point of the top face outside the top tubes is outside all of them. -/
theorem mem_exterior_of_topFace {q : modelSurface 0 0}
    (hq : (q : Space) 2 = faceHeight true) (h : T.param q ∈ T.topPart.exterior) :
    T.param q ∈ T.exterior := by
  by_contra hc
  obtain ⟨a, e, w, hw, rfl⟩ := T.exists_endPoint_of_notMem hc
  rcases a with i | i
  · rw [← T.tube_end] at h
    exact h (mem_iUnion.2 ⟨.inl i, (_, w), hw, rfl⟩)
  · simp only [endPoint, facePoint_apply_two] at hq
    exact Bool.false_ne_true (eq_of_faceHeight_eq hq)

/-- The top part has the same dug top face. -/
theorem dugFace_topPart : (T.topPart.dugFace true : Set T.carrier) = T.dugFace true := by
  refine Subset.antisymm ?_ ?_
  · rintro x (⟨⟨q, hq, rfl⟩, hx⟩ | hx)
    · exact Or.inl ⟨⟨q, hq, rfl⟩, T.mem_exterior_of_topFace hq hx⟩
    · obtain ⟨a, ha, p, hp, rfl⟩ := mem_iUnion₂.1 hx
      rcases a with i | i
      · exact Or.inr (mem_iUnion₂.2 ⟨.inl i, rfl, p, hp, rfl⟩)
      · exact i.elim0
  · rintro x (⟨hx, hx'⟩ | hx)
    · exact Or.inl ⟨hx, T.exterior_subset_topPart hx'⟩
    · obtain ⟨a, ha, p, hp, rfl⟩ := mem_iUnion₂.1 hx
      rcases a with i | i
      · exact Or.inr (mem_iUnion₂.2 ⟨.inl i, rfl, p, hp, rfl⟩)
      · simp [ArcIndex.isTop] at ha

/-- The top part has the same based loops. -/
theorem loops_topPart (i : Fin g) (s : I) :
    (T.topPart.longitude (.inl i) s).1 = (T.longitude (.inl i) s).1 ∧
      (T.topPart.meridian (.inl i) s).1 = (T.meridian (.inl i) s).1 := by
  constructor <;> simp only [longitude, meridian, Path.trans_apply, Path.symm_apply,
    Function.comp_apply] <;> split_ifs <;> rfl

/-- A bottom point outside the tubes is a flat point of the bottom surface. -/
theorem exists_flat_of_bottom_mem (x : standardSurface 0) (hx : T.bottom x ∈ T.exterior) :
    ∃ y ∈ flatPart f, modelBottom 0 0 x = faceUnder false y := by
  obtain ⟨D, -, -, -, hDr, hDR⟩ := T.isFaceArcs_bottom.exists_map T
  have hq : (modelBottom 0 0 x : Space) 2 = faceHeight false := by
    obtain ⟨-, -, c2⟩ := coe_modelBottom (g := 0) x
    rw [c2, apply_two_eq_zero_of_square x]
    simp [faceHeight]
  obtain ⟨y, hy⟩ := hDR.symm.subset
    (show T.param (modelBottom 0 0 x) ∈ T.dugFace false from Or.inl ⟨⟨_, hq, rfl⟩, hx⟩)
  exact ⟨y, hDr y _ hy⟩

/-- A tangle and the cobordism which it presents, up to equivalence. -/
def PresentsClass (c : CobordismClass g f) : Prop :=
  ∃ M : Cobordism g f, T.Presents M ∧ CobordismClass.mk M = c

variable {T}

/-- A tangle presents one class. -/
theorem PresentsClass.unique {c d : CobordismClass g f} (hc : T.PresentsClass c)
    (hd : T.PresentsClass d) : c = d := by
  obtain ⟨M, hM, rfl⟩ := hc
  obtain ⟨N, hN, rfl⟩ := hd
  exact Quot.sound (hM.cobordism_equivalent hN)

/-- Every tangle presents a class. -/
theorem exists_presentsClass (T : BottomTopTangle g f) : ∃ c, T.PresentsClass c :=
  let ⟨M, hM⟩ := T.exists_presents
  ⟨_, M, hM, rfl⟩

/-- Tangles presenting one class lie in homeomorphic manifolds, parameter to parameter. -/
theorem PresentsClass.exists_homeomorph {T' : BottomTopTangle g f} {c : CobordismClass g f}
    (hc : T.PresentsClass c) (hc' : T'.PresentsClass c) :
    ∃ F : T.carrier ≃ₜ T'.carrier, ∀ q, F (T.param q) = T'.param q := by
  obtain ⟨M, hM, rfl⟩ := hc
  obtain ⟨N, hN, e⟩ := hc'
  obtain ⟨F, hF, -⟩ :=
    exists_homeomorph_of_presents (Cobordism.equivalent_of_mk_eq e.symm) hM hN
  exact ⟨F, hF⟩

/-- **The top part of a composite**: with `B` presenting `M` on `N`, and `T` presenting `N`, the
top part of `B` presents `M` on what the top part of `T` presents. -/
theorem presents_topPart_of_isComposite {B : BottomTopTangle g f} {T : BottomTopTangle h f}
    {M : Cobordism g h} {N : Cobordism h f} {C : Cobordism g f} {K : Cobordism h 0}
    {P : Cobordism g 0} (hB : B.Presents C) (hT : T.Presents N)
    (hC : Cobordism.IsComposite M N C) (hK : T.topPart.Presents K)
    (hP : Cobordism.IsComposite M K P) : B.topPart.Presents P := by
  classical
  obtain ⟨iB, hiB, hBr, hBs, hBf, hBt, hBT, hBl⟩ := hB
  obtain ⟨iT, hiT, hTr, hTs, hTf, hTt, hTT, hTl⟩ := hT
  obtain ⟨iK, hiK, hKr, hKs, hKf, -, hKT, hKl⟩ := hK
  obtain ⟨iM, jN, hiM, hjN, hCc, hCm, hCt, hCb, hCu, hCd⟩ := hC
  obtain ⟨iP, jP, hiP, hjP, hPc, hPm, hPt, hPb, hPu, hPd⟩ := hP
  have := B.isTopologicalManifold.t2Space
  have := T.isTopologicalManifold.t2Space
  have := P.isTopologicalManifold.t2Space
  have := M.compactSpace
  have := K.compactSpace
  have := P.compactSpace
  have := B.connectedSpace
  -- the lower filled factor with its top on the dug face, as that of `N`
  have hdT : IsEmbedding (iT.comp N.top) := hiT.comp (N.isEmbedding_param.comp
    ((modelTop h f).continuous.isClosedEmbedding modelTop_injective).isEmbedding)
  have hdr : range (iT.comp N.top) = T.dugFace true := hTT
  obtain ⟨H, hHt, hHs, hHb⟩ := K.exists_homeomorph_top_eq (X := T.carrier) hiK hdT
    (hdr.trans (T.dugFace_topPart.symm.trans hKT.symm))
    (fun x hx => by
      let y : sideFaces := ⟨!₂[(x : Space) 0, (x : Space) 1, 1], hx, abs_one.le⟩
      have hy : ∀ {k : ℕ} (L : Cobordism h k), L.top x = L.side y := fun L =>
        congrArg L.param (modelTop_eq_modelSide_iff.2 ⟨rfl, rfl, rfl⟩)
      show iT (N.top x) = iK (K.top x)
      rw [hy N, hy K, hTs]
      exact (hKs y).symm)
    fun i γ hγ => by
      have hS : range (iT.comp N.top) = (T.dugFace true : Set T.carrier) := hdr
      have hS' : (T.topPart.dugFace true : Set T.carrier) = range (iT.comp N.top) :=
        T.dugFace_topPart.trans hS.symm
      obtain ⟨hα, hβ⟩ := hKl i
      rw [hS'] at hα hβ
      obtain ⟨hα', hβ'⟩ := hTl i
      rw [← hS] at hα' hβ'
      rcases hγ with rfl | rfl
      · refine ⟨_, _, hα', ?_⟩
        rw [← funext fun s => (T.loops_topPart i s).1]
        exact hα
      · refine ⟨_, _, hβ', ?_⟩
        rw [← funext fun s => (T.loops_topPart i s).2]
        exact hβ
  -- the inclusion of what is under the middle surface
  let ψ : T.exterior ≃ₜ N.carrier :=
    (Homeomorph.setCongr hTr.symm).trans hiT.toHomeomorph.symm
  have hψ : ∀ n (hn : iT n ∈ T.exterior), ψ ⟨iT n, hn⟩ = n := fun n hn => by
    show hiT.toHomeomorph.symm _ = n
    exact (Homeomorph.symm_apply_eq _).2 (Subtype.ext rfl)
  let X : Set T.carrier := T.topPart.exterior
  have hXc : CompactSpace X := T.topPart.compactSpace_exterior
  have hextX : ∀ n, iT n ∈ X := fun n => T.exterior_subset_topPart (hTr ▸ mem_range_self n)
  let b : Fin f × (I × closedBall (0 : ℂ) 1) → X := fun p =>
    ⟨T.tube (.inr p.1) (unitTubeParam p.2), T.tube_inr_mem_topPart _ _⟩
  let u : Fin f × (I × closedBall (0 : ℂ) 1) → B.carrier := fun p =>
    B.tube (.inr p.1) (unitTubeParam p.2)
  have hbu : Continuous b ∧ Continuous u :=
    ⟨(continuous_prod_of_discrete_left.2 fun i =>
        (T.tube (.inr i)).continuous.comp unitTubeParam.continuous).subtype_mk _,
      continuous_prod_of_discrete_left.2 fun i =>
        (B.tube (.inr i)).continuous.comp unitTubeParam.continuous⟩
  have hbi : Injective b := by
    rintro ⟨i, t, w⟩ ⟨i', t', w'⟩ e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (T.isEmbedding_tube.injective
      (a₁ := ((Sum.inr i : ArcIndex h f), unitTubeParam (t, w)))
      (a₂ := (Sum.inr i', unitTubeParam (t', w'))) (congrArg Subtype.val e))
    obtain rfl := Sum.inr_injective e1
    obtain ⟨rfl, ew⟩ := Prod.mk.inj e2
    rw [show w = w' from Subtype.ext (congrArg Subtype.val ew :)]
  let Z : Set X := Subtype.val ⁻¹' T.exterior
  have hcov : range b ∪ Z = univ := eq_univ_of_forall fun x => by
    rcases T.mem_exterior_or_of_mem_topPart x.2 with hx | ⟨i, ⟨t, w⟩, hw, e⟩
    · exact Or.inr hx
    · exact Or.inl ⟨(i, t, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩), Subtype.ext e⟩
  let v : X → B.carrier := fun x =>
    if hx : (x : T.carrier) ∈ T.exterior then iB (jN (ψ ⟨x, hx⟩)) else Classical.arbitrary _
  have hv : ContinuousOn v Z := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun x : Z => iB (jN (ψ ⟨x.1.1, x.2⟩)) := by fun_prop
    refine hc.congr fun x => ?_
    rw [Set.domRestrict_apply]
    simp only [v]
    rw [dif_pos (show (x.1 : T.carrier) ∈ T.exterior from x.2)]
  have hvN : ∀ n, v ⟨iT n, hextX n⟩ = iB (jN n) := fun n =>
    (dif_pos (hTr ▸ mem_range_self n)).trans (by rw [hψ])
  obtain ⟨G, hGb, hGv⟩ := exists_map_of_cover hbu.1 hbi
    (T.isClosed_exterior.preimage continuous_subtype_val) hcov hbu.2 hv (by
      rintro ⟨i, t, w⟩ hp
      have h1 : ‖(w : ℂ)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 w.2) ((T.tube_mem_exterior_iff _ _).1 hp)
      let ζ : Circle := ⟨w, by simpa [Submonoid.unitSphere] using h1⟩
      have e := (bottom_eq_of_presents hTf hTt (handleTube f (i, t, ζ))).1 (i, t, ζ) rfl
      have e' : b (i, t, w) = ⟨iT (N.bottom (handleTube f (i, t, ζ))), hextX _⟩ :=
        Subtype.ext e.symm
      rw [e', hvN]
      exact ((bottom_eq_of_presents hBf hBt (handleTube f (i, t, ζ))).1 (i, t, ζ) rfl).symm.trans
        (congrArg iB (hCb _)))
  have hGN : ∀ (n : N.carrier) (hn : iT n ∈ X), G ⟨iT n, hn⟩ = iB (jN n) := fun n hn =>
    (hGv _ (hTr ▸ mem_range_self n : iT n ∈ T.exterior)).trans (hvN n)
  have hGt : ∀ i (p : TubeDomain) (hp : ‖(p.2 : ℂ)‖ ≤ 1) (hm : T.tube (.inr i) p ∈ X),
      G ⟨_, hm⟩ = B.tube (.inr i) p := fun i p hp hm =>
    hGb (i, p.1, ⟨p.2, mem_closedBall_zero_iff.2 hp⟩)
  have hXcases : ∀ x : X, (∃ n, x = ⟨iT n, hextX n⟩) ∨ ∃ i p, ∃ hp : ‖((p : TubeDomain).2 : ℂ)‖ < 1,
      x = ⟨T.tube (.inr i) p, T.tube_inr_mem_topPart i p⟩ := fun x => by
    rcases T.mem_exterior_or_of_mem_topPart x.2 with hx | ⟨i, p, hp, e⟩
    · obtain ⟨n, hn⟩ := hTr.symm.subset hx
      exact Or.inl ⟨n, Subtype.ext hn.symm⟩
    · exact Or.inr ⟨i, p, hp, Subtype.ext e.symm⟩
  have hout : ∀ c i (p : TubeDomain), ‖(p.2 : ℂ)‖ < 1 → iB c ≠ B.tube (.inr i) p :=
    fun c i p hp e => not_le.2 hp
      ((B.tube_mem_exterior_iff _ _).1 (e ▸ hBr ▸ mem_range_self c))
  have hGi : Injective G := by
    intro x y e
    rcases hXcases x with ⟨n, rfl⟩ | ⟨i, p, hp, rfl⟩ <;>
      rcases hXcases y with ⟨n', rfl⟩ | ⟨i', p', hp', rfl⟩
    · rw [hGN, hGN] at e
      exact Subtype.ext (congrArg iT (hjN.injective (hiB.injective e)))
    · rw [hGN, hGt _ _ hp'.le] at e
      exact absurd e (hout _ _ _ hp')
    · rw [hGN, hGt _ _ hp.le] at e
      exact absurd e.symm (hout _ _ _ hp)
    · rw [hGt _ _ hp.le, hGt _ _ hp'.le] at e
      obtain ⟨ea, ep⟩ := Prod.mk.inj (B.isEmbedding_tube.injective
        (a₁ := ((Sum.inr i : ArcIndex g f), p)) (a₂ := (Sum.inr i', p')) e)
      obtain rfl := Sum.inr_injective ea
      subst ep
      rfl
  -- the embedding of the composite
  have hKX : ∀ a, iK (H a) ∈ X := fun a => hKr.subset (mem_range_self (H a))
  let lo : C(K.carrier, B.carrier) :=
    G.comp ⟨fun a => (⟨iK (H a), hKX a⟩ : X), (iK.continuous.comp H.continuous).subtype_mk _⟩
  have hlo : Injective lo := fun a a' e =>
    H.injective (hiK.injective (congrArg Subtype.val (hGi e) :))
  have htopK : ∀ x, (⟨iK (H (K.top x)), hKX _⟩ : X) = ⟨iT (N.top x), hextX _⟩ := fun x =>
    Subtype.ext (hHt x)
  have hseam : ∀ x, iB (iM (M.bottom x)) = lo (K.top x) := fun x =>
    (congrArg iB ((hCm _ _).2 ⟨x, rfl, rfl⟩)).trans
      ((hGN _ _).symm.trans (congrArg G (htopK x).symm))
  have hmix : ∀ a c, iB (iM a) = lo c → iP a = jP c := by
    intro a c e
    rcases hXcases ⟨iK (H c), hKX c⟩ with ⟨n, hn⟩ | ⟨i, p, hp, hn⟩
    · have e' : iB (iM a) = iB (jN n) := e.trans ((congrArg G hn).trans (hGN n _))
      obtain ⟨x, rfl, rfl⟩ := (hCm _ _).1 (hiB.injective e')
      refine (hPm _ _).2 ⟨x, rfl, H.injective (hiK.injective ?_)⟩
      exact (congrArg Subtype.val hn).trans (hHt x).symm
    · exact absurd (e.trans ((congrArg G hn).trans (hGt i p hp.le _))) (hout _ _ _ hp)
  obtain ⟨J, hJM, hJK⟩ := exists_map_of_two_pieces hiP.injective hjP.injective hPc (iB.comp iM) lo
    fun a c e => by
      obtain ⟨x, rfl, rfl⟩ := (hPm _ _).1 e
      exact hseam x
  have hJi : Injective J := fun a a' e => by
    rcases hPc.symm.subset (mem_univ a) with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases hPc.symm.subset (mem_univ a') with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
      simp only [hJM, hJK, ContinuousMap.comp_apply] at e
    · rw [hiM.injective (hiB.injective e)]
    · exact hmix a c e
    · exact (hmix c a e.symm).symm
    · rw [hlo e]
  have htop : ∀ x, J (P.top x) = iB (C.top x) := fun x => by
    rw [hPt, hJM, hCt]; rfl
  -- the image
  have hrange : range J = (B.topPart.exterior : Set B.carrier) := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨a, rfl⟩
      rcases hPc.symm.subset (mem_univ a) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact mem_of_eq_of_mem (hJM a) (B.exterior_subset_topPart (hBr ▸ mem_range_self _))
      · refine mem_of_eq_of_mem (hJK a) ?_
        show G ⟨iK (H a), hKX a⟩ ∈ (B.topPart.exterior : Set B.carrier)
        rcases hXcases ⟨iK (H a), hKX a⟩ with ⟨n, hn⟩ | ⟨i, p, hp, hn⟩
        · rw [hn, hGN]; exact B.exterior_subset_topPart (hBr ▸ mem_range_self _)
        · rw [hn, hGt i p hp.le]; exact B.tube_inr_mem_topPart i p
    · have hlow : ∀ x : X, ∃ a, J a = G x := fun x => by
        obtain ⟨c, hc⟩ := hKr.symm.subset x.2
        refine ⟨jP (H.symm c), (hJK _).trans (congrArg G (Subtype.ext ?_))⟩
        show iK (H (H.symm c)) = x.1
        exact (congrArg iK (H.apply_symm_apply c)).trans hc
      rcases B.mem_exterior_or_of_mem_topPart hy with hy' | ⟨i, p, hp, rfl⟩
      · obtain ⟨c, rfl⟩ := hBr.symm.subset hy'
        rcases hCc.symm.subset (mem_univ c) with ⟨m, rfl⟩ | ⟨n, rfl⟩
        · exact ⟨iP m, hJM m⟩
        · obtain ⟨a, ha⟩ := hlow ⟨iT n, hextX n⟩
          exact ⟨a, ha.trans (hGN n _)⟩
      · obtain ⟨a, ha⟩ := hlow ⟨_, T.tube_inr_mem_topPart i p⟩
        exact ⟨a, ha.trans (hGt i p hp.le _)⟩
  refine ⟨J, (J.continuous.isClosedEmbedding hJi).isEmbedding, hrange, fun p => ?_,
    fun q q' e => ?_, fun i => i.elim0, ?_, fun i => ?_⟩
  · show J (P.side p) = B.side p
    rcases le_total 0 ((p : Space) 2) with hp | hp
    · rw [(Cobordism.IsComposite.side_eq hPu hPd p).1 hp, hJM, ContinuousMap.comp_apply,
        ← (Cobordism.IsComposite.side_eq hCu hCd p).1 hp]
      exact hBs p
    · rw [(Cobordism.IsComposite.side_eq hPu hPd p).2 hp, hJK]
      refine Eq.trans ?_ (hBs p)
      rw [(Cobordism.IsComposite.side_eq hCu hCd p).2 hp, ← hGN _ (hextX _)]
      refine congrArg G (Subtype.ext ?_)
      show iK (H (K.side _)) = iT (N.side _)
      rw [hHs, hTs]
      exact hKs _
  · obtain rfl : q' = q := Subtype.ext e
    show J (P.bottom q') = B.bottom q'
    have hKq : iK (H (K.bottom q')) = T.bottom q' := by
      rw [hHb]
      exact hKf q' q' rfl
    rw [hPb, hJK]
    show G ⟨iK (H (K.bottom q')), hKX _⟩ = B.bottom q'
    by_cases hT' : T.bottom q' ∈ T.exterior
    · obtain ⟨y, hy, hq⟩ := T.exists_flat_of_bottom_mem q' hT'
      have e1 : iT (N.bottom y) = T.bottom q' :=
        ((bottom_eq_of_presents hTf hTt y).2 hy).trans (congrArg T.param hq.symm)
      rw [show (⟨iK (H (K.bottom q')), hKX _⟩ : X) = ⟨iT (N.bottom y), hextX _⟩ from
        Subtype.ext (hKq.trans e1.symm), hGN, ← hCb]
      exact ((bottom_eq_of_presents hBf hBt y).2 hy).trans (congrArg B.param hq.symm)
    · obtain ⟨a, atEnd, w, hw, hq⟩ := T.exists_endPoint_of_notMem hT'
      rcases a with i | i
      · have h2 := congrArg (fun q : modelSurface 0 0 => (q : Space) 2) hq
        simp only [(coe_modelBottom q').2.2, apply_two_eq_zero_of_square q', endPoint,
          facePoint_apply_two] at h2
        simp [faceHeight, ArcIndex.isTop] at h2
        norm_num at h2
      · have e1 : T.tube (.inr i) (if atEnd then 1 else 0, w) = T.bottom q' := by
          rw [T.tube_end]; exact congrArg T.param hq.symm
        rw [show (⟨iK (H (K.bottom q')), hKX _⟩ : X) = ⟨_, T.tube_inr_mem_topPart i _⟩ from
          Subtype.ext (hKq.trans e1.symm), hGt i _ hw.le, B.tube_end]
        exact congrArg B.param (show endPoint (g := g) (.inr i) atEnd (w : ℂ) =
          modelBottom 0 0 q' from hq.symm)
  · exact (congrArg range (funext htop)).trans (hBT.trans B.dugFace_topPart.symm)
  · have hl := hBl i
    rw [← B.dugFace_topPart, ← funext fun s => (B.loops_topPart i s).1,
      ← funext fun s => (B.loops_topPart i s).2] at hl
    obtain ⟨⟨A, a0, a1, ae, am⟩, ⟨A', b0, b1, be, bm⟩⟩ := hl
    exact ⟨⟨A, fun s => (a0 s).trans (htop _).symm, a1, ae, am⟩,
      ⟨A', fun s => (b0 s).trans (htop _).symm, b1, be, bm⟩⟩

/-- **Filling commutes with composition from above.** -/
theorem PresentsClass.topPart_comp {B : BottomTopTangle g f} {T : BottomTopTangle h f}
    {c : CobordismClass g h} {a : CobordismClass h f} {k : CobordismClass h 0}
    (hB : B.PresentsClass (CobordismClass.comp c a)) (hT : T.PresentsClass a)
    (hk : T.topPart.PresentsClass k) : B.topPart.PresentsClass (CobordismClass.comp c k) := by
  obtain ⟨M, rfl⟩ := Quot.exists_rep c
  obtain ⟨N, hN, rfl⟩ := hT
  obtain ⟨K, hK, rfl⟩ := hk
  obtain ⟨C', hC', e⟩ := hB
  obtain ⟨C, hC⟩ := Cobordism.exists_isComposite M N
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite M K
  have he : CobordismClass.mk C' = CobordismClass.mk C := e.trans (CobordismClass.comp_mk hC)
  exact ⟨P, presents_topPart_of_isComposite (hC'.of_equivalent (Cobordism.equivalent_of_mk_eq he))
    hN hC hK hP, (CobordismClass.comp_mk hP).symm⟩

end BottomTopTangle

end FiniteTypeFoundations

end

import Canon.CobordismSingularities.Collar.Proofs.PointStrata
import Canon.CobordismSingularities.Collar.Proofs.Source

/-!
# The bordisms of the point datum

Every bordism of the datum of the point of codimension `c + 1` comes from one framed bordism with
free boundary with an exact collar and a boundary on the even positions: its stratum of
codimension `c`, read in the coordinates of the bordisms with free boundary.  So the strata give
an isomorphism of diagrams onto the bordisms of the datum.

## Main definitions

* `CobordismSingularities.Collar.pointBordHom`: the map of diagrams.

## Main results

* `CobordismSingularities.Collar.pointGraphs_injective`: the strata determine the bordism.
* `CobordismSingularities.Collar.exists_eq_pointGraphs`: every bordism of the datum is one.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local

noncomputable section

namespace CobordismSingularities.Collar

open CobordismProgram.Fold (FrGraph frameCoord)
open Test (IsCollared IsWallSupported wallTriple)

variable {n c l μ : ℕ} {K : Fin n → ℕ}

/-- The triple of the stratum of codimension `c` of a triple of a bordism with free boundary. -/
def bulkTriple (z : FrGraph (n - (c + 1)) n l) : StratumGraph n c (PLift (c ≤ c)) l :=
  posTriple (push (bulkCoord c)) (relabel (pointLabel c c le_rfl) (reframe (n - c)) z)

/-- The triple of the stratum of codimension `c + 1` under a triple of a bordism with free
boundary: the radial coordinate and the last coordinate of the value are left out. -/
def topTriple (z : FrGraph (n - (c + 1)) n l) : StratumGraph n (c + 1) (PLift (c ≤ c + 1)) l :=
  (((push (bulkCoord c) (Function.update z.1.1.1 0 0), z.1.1.2),
    (push (bulkCoord c) (Function.update z.1.2.1 0 0), z.1.2.2)),
    ⟨pointLabel c (c + 1) (Nat.le_succ c), WithLp.toLp 2 fun q => frameCoord z q.castSucc⟩)

/-- Nothing is lost in the stratum of codimension `c`. -/
theorem bulkTriple_injective (hc : c + 1 ≤ n) :
    Function.Injective (bulkTriple (n := n) (c := c) (l := l)) := by
  intro z z' h
  have hpush : ∀ v v' : ℕ → ℝ, push (bulkCoord c) v = push (bulkCoord c) v' → v = v' :=
    fun v v' e => funext fun p => by
      have := congrFun e (bulkCoord c p)
      rwa [push_apply (bulkCoord_injective c), push_apply (bulkCoord_injective c)] at this
  have h3 : reframe (n - c) z.2.snd = reframe (n - c) z'.2.snd :=
    congrArg (fun y : StratumGraph n c (PLift (c ≤ c)) l => y.2.snd) h
  refine Prod.ext (Prod.ext (Prod.ext
    (hpush _ _ (congrArg (fun y : StratumGraph n c (PLift (c ≤ c)) l => y.1.1.1) h))
    (congrArg (fun y : StratumGraph n c (PLift (c ≤ c)) l => y.1.1.2) h)) (Prod.ext
    (hpush _ _ (congrArg (fun y : StratumGraph n c (PLift (c ≤ c)) l => y.1.2.1) h))
    (congrArg (fun y : StratumGraph n c (PLift (c ≤ c)) l => y.1.2.2) h)))
    (TotalSpace.ext (Subsingleton.elim _ _) (heq_of_eq ?_))
  have e := congrArg (reframe (n - (c + 1) + 1)) h3
  rwa [reframe_reframe (by omega), reframe_reframe (by omega)] at e

/-- The stratum of codimension `c` of the strata of a bordism. -/
theorem pointGraphs_bulk_eq (hc : c + 1 ≤ n) (GW : Set (FrGraph (n - (c + 1)) n l)) :
    pointGraphs n c GW (Fin.last c).castSucc = bulkTriple '' GW := by
  rw [pointGraphs_bulk, linkProduct_pointEnd hc, Set.image_image]
  rfl

/-- The strata determine the bordism. -/
theorem pointGraphs_injective (hc : c + 1 ≤ n) :
    Function.Injective (pointGraphs (l := l) n c) := fun GW GW' h => by
  have e := congrFun h (Fin.last c).castSucc
  rw [pointGraphs_bulk_eq hc, pointGraphs_bulk_eq hc] at e
  exact Set.image_injective.2 (bulkTriple_injective hc) e

/-- **The cone over a stratum of codimension `c + 1` read in the coordinates of a bordism with
free boundary**: the conditions of an exact collar. -/
theorem bulkTriple_mem_cone_iff (hc : c + 1 ≤ n)
    {S : Set ((pointShape n c).Graph (Fin.last c).succ l)}
    (hS : ∀ w ∈ S, w.1.1.1 0 = 0 ∧ w.1.2.1 0 = 0) (z : FrGraph (n - (c + 1)) n l) :
    bulkTriple z ∈ (pointShape n c).coneGraph (Fin.last c) (Fin.last c) S ↔
      0 ≤ z.1.1.1 0 ∧ z.1.2.1 0 = frameCoord z (Fin.last (n - (c + 1))) ∧ topTriple z ∈ S := by
  have hr : radialCoord (c + 1) (Fin.last c : ℕ) = 0 := Nat.sub_self _
  have hι := bulkCoord_injective c
  have hsplit : ∀ v : ℕ → ℝ, push (bulkCoord c) v =
      (Pi.single 0 (v 0) : ℕ → ℝ) + push (bulkCoord c) (Function.update v 0 0) := fun v => by
    funext q
    rw [push_update hι, bulkCoord_zero, Pi.add_apply]
    rcases eq_or_ne q 0 with rfl | hq
    · rw [Pi.single_eq_same, Function.update_self, add_zero]
      exact push_apply hι v 0
    · rw [Pi.single_eq_of_ne hq, Function.update_of_ne hq, zero_add]
  constructor
  · rintro ⟨zS, hzS, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    obtain ⟨hx, -, -, hvx, u, hu, hval⟩ := mem_pointEnd_iff.1 hE
    have hu' : u = withLast zS.2.snd b := slots_injective (show c + (n - (c + 1) + 1) ≤ n by omega)
      (hu.symm.trans (h3.trans (linkDirection_eq_slots n c b zS.2.snd)))
    have hz0 : ∀ v : ℕ → ℝ, push (bulkCoord c) v 0 = v 0 := fun v => push_apply hι v 0
    have h1' : push (bulkCoord c) z.1.1.1 = (Pi.single 0 a : ℕ → ℝ) + zS.1.1.1 := by
      refine (congrArg Prod.fst h1 :).trans ?_
      rw [hx, hr, show linkEmb (c + 1) (Fin.last c : ℕ) 0 = 0 from push_zero_seq _, add_zero]
    have h2' : push (bulkCoord c) z.1.2.1 = (Pi.single 0 b : ℕ → ℝ) + zS.1.2.1 := by
      refine (congrArg Prod.fst h2 :).trans ?_
      rw [hvx, hr, show linkEmb (c + 1) (Fin.last c : ℕ) 0 = 0 from push_zero_seq _, add_zero]
    have ha' : z.1.1.1 0 = a := by
      rw [← hz0 z.1.1.1, h1']
      simp [(hS zS hzS).1]
    have hb' : z.1.2.1 0 = b := by
      rw [← hz0 z.1.2.1, h2']
      simp [(hS zS hzS).2]
    have hfr : frameCoord z = withLast zS.2.snd b := by
      have e : reframe (n - c) z.2.snd = reframe (n - c) u :=
        (congrArg (fun y => y.snd) h4 :).trans hval
      have e' := congrArg (reframe (n - (c + 1) + 1)) e
      rw [reframe_reframe (by omega), reframe_reframe (by omega), hu'] at e'
      exact e'
    refine ⟨ha' ▸ ha, ?_, ?_⟩
    · rw [hb', hfr]
      exact (withLast_last zS.2.snd b).symm
    have hzS' : zS = topTriple z := by
      refine Prod.ext (Prod.ext (Prod.ext ?_ (congrArg Prod.snd h1 :).symm)
        (Prod.ext ?_ (congrArg Prod.snd h2 :).symm)) ?_
      · refine add_left_cancel (a := (Pi.single 0 a : ℕ → ℝ)) (h1'.symm.trans ?_)
        rw [← ha']
        exact hsplit _
      · refine add_left_cancel (a := (Pi.single 0 b : ℕ → ℝ)) (h2'.symm.trans ?_)
        rw [← hb']
        exact hsplit _
      · refine TotalSpace.ext (eq_pointLabel _ _) (heq_of_eq (PiLp.ext fun q => ?_))
        exact (withLast_castSucc zS.2.snd b q).symm.trans
          (congrArg (fun v : EuclideanSpace ℝ (Fin (n - (c + 1) + 1)) => v q.castSucc) hfr).symm
    exact hzS' ▸ hzS
  · rintro ⟨ha, hb, hT⟩
    obtain ⟨zE, hE, hx, hvx, hu, hval⟩ :=
      exists_mem_pointEnd (n := n) (c := c) (frameCoord z)
    refine ⟨topTriple z, hT, zE, hE, z.1.1.1 0, z.1.2.1 0, ha, Prod.ext ?_ rfl, Prod.ext ?_ rfl,
      ?_, TotalSpace.ext (eq_pointLabel le_rfl _).symm (heq_of_eq hval.symm)⟩
    · show push (bulkCoord c) z.1.1.1 = _ + linkEmb (c + 1) (Fin.last c : ℕ) zE.1.1.1 + _
      rw [hx, hr, show linkEmb (c + 1) (Fin.last c : ℕ) 0 = 0 from push_zero_seq _, add_zero]
      exact hsplit _
    · show push (bulkCoord c) z.1.2.1 = _ + linkEmb (c + 1) (Fin.last c : ℕ) zE.1.2.1 + _
      rw [hvx, hr, show linkEmb (c + 1) (Fin.last c : ℕ) 0 = 0 from push_zero_seq _, add_zero]
      exact hsplit _
    · refine hu.trans ((linkDirection_eq_slots n c (z.1.2.1 0)
        (WithLp.toLp 2 fun q => frameCoord z q.castSucc)).trans (congrArg (slots c) ?_)).symm
      refine PiLp.ext fun i => ?_
      refine Fin.lastCases ?_ (fun q => ?_) i
      · rw [withLast_last, hb]
      · rw [withLast_castSucc]

/-- Finitely many coordinates are taken back by a change of coordinates. -/
theorem exists_back {ι : ℕ → ℕ} (hι : ι.Injective) (hle : ∀ p, p ≤ ι p) (R : ℕ) :
    ∃ e : ℕ → ℕ, Function.Injective e ∧ ∀ p, ι p < R → e (ι p) = p := by
  classical
  let e : ℕ → ℕ := fun q => if h : q ∈ Set.range ι ∧ q < R then h.1.choose else R + q
  have hspec : ∀ q (h : q ∈ Set.range ι ∧ q < R), h.1.choose < R ∧ ι h.1.choose = q :=
    fun q h => ⟨((hle _).trans_eq h.1.choose_spec).trans_lt h.2, h.1.choose_spec⟩
  refine ⟨e, fun q q' h => ?_, fun p hp => ?_⟩
  · simp only [e] at h
    split_ifs at h with h1 h2 h2
    · rw [← (hspec q h1).2, h]
      exact (hspec q' h2).2
    · have := (hspec q h1).1
      omega
    · have := (hspec q' h2).1
      omega
    · omega
  · have h : ι p ∈ Set.range ι ∧ ι p < R := ⟨⟨p, rfl⟩, hp⟩
    simp only [e, dif_pos h]
    exact hι (hspec _ h).2

/-- **Every bordism of the point datum is the strata of a bordism with free boundary** with exact
collar and supported boundary. -/
theorem exists_eq_pointGraphs (hc : c + 1 ≤ n) {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (c + 2), Fin μ → Set ((pointShape n c).Graph j l)}
    (hG : (pointShape n c).IsTuple I G) :
    ∃ p : StableFrBdryTuple (n - (c + 1)) n μ K l, p.1.1.1 = I ∧
      (∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) ∧ (∀ β, IsWallSupported (p.1.1.2 β)) ∧
      ∀ j β, pointGraphs n c (p.1.1.2 β) j = G j β := by
  have hN : n - c = n - (c + 1) + 1 := by omega
  have hι := bulkCoord_injective c
  obtain ⟨r, σ, hdisj, hσ⟩ := hG.1 (Fin.last c).castSucc
  have hh : c + 1 - ((Fin.last c).castSucc : Fin (c + 2)).val = 1 := Nat.add_sub_cancel_left c 1
  rw [hh] at hσ
  obtain ⟨e, he, hback⟩ := exists_back hι (le_bulkCoord c) (r + 1)
  have he0 : e 0 = 0 := hback 0 (Nat.succ_pos r)
  obtain ⟨r', τ, hτd, hτ⟩ := exists_pushed_doubles (h := 1) he
    (fun q hq => by rw [Nat.lt_one_iff.1 hq]; exact he0) σ hdisj (fun β => (hσ β).2.1)
    fun β => (hσ β).2.2
  choose τ' hτ'I hτ'M using fun β => exists_eq_dim (show _ = n - (c + 1) + 1 from hN) (τ β)
  let H : Fin μ → Set (FrGraph (n - (c + 1)) n l) := fun β =>
    relabel PUnit.unit (reframeEquiv hN).toLinearMap ''
      (posTriple (push e) '' G (Fin.last c).castSucc β)
  have hD : ∀ β, (τ' β).I = I ∧ IsSymmetric (τ' β).M 1 ∧ IsFramedPart (τ' β) 1 (H β) := fun β =>
    ⟨(hτ'I β).trans ((hτ β).1.trans (hσ β).1), by rw [hτ'M β]; exact (hτ β).2.1,
      ((hτ β).2.2.relabel PUnit.unit (reframeEquiv hN)).congr (hτ'M β)⟩
  -- the stratum of codimension `c` is the moved graph
  have hback' : ∀ β, ∀ z ∈ G (Fin.last c).castSucc β,
      bulkTriple (relabel PUnit.unit (reframeEquiv hN).toLinearMap (posTriple (push e) z)) = z := by
    intro β z hz
    obtain ⟨Φ, -, -, hGΦ⟩ := (hσ β).2.2
    obtain ⟨q, hq⟩ : z ∈ Set.range _ := hGΦ ▸ hz
    have hsupp := hG.2.1 (Fin.last c).castSucc β z hz
    have key : ∀ v : ℕ → ℝ, (∀ i, r ≤ i → v i = 0) →
        (∀ i ∉ stratumCoords (c + 1) c, v i = 0) →
        push (bulkCoord c) (push e v) = v := fun v hvr hvS => by
      rw [push_push hι he]
      refine push_eq_self (hι.comp he) fun i hi => ?_
      have hir : i < r := by
        by_contra h
        exact hi (hvr i (not_lt.1 h))
      obtain ⟨p, rfl⟩ : i ∈ Set.range (bulkCoord c) := by
        rw [range_bulkCoord]
        by_contra h
        exact hi (hvS i h)
      exact congrArg (bulkCoord c) (hback p (by omega))
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
      (TotalSpace.ext (eq_pointLabel le_rfl _).symm (heq_of_eq ?_))
    · refine key _ (fun i hi => ?_) fun i hi => (hsupp i hi).1
      rw [← hq]
      exact dif_neg (not_lt.2 hi)
    · refine key _ (fun i hi => ?_) fun i hi => (hsupp i hi).2
      rw [← hq]
      exact dif_neg (not_lt.2 hi)
    · exact reframe_reframe hN.le z.2.snd
  have hbulk : ∀ β, bulkTriple '' H β = G (Fin.last c).castSucc β := fun β => by
    simp only [H, Set.image_image]
    exact (Set.image_congr (hback' β)).trans (Set.image_id' _)
  have hmem : ∀ β (z : FrGraph (n - (c + 1)) n l),
      z ∈ H β ↔ bulkTriple z ∈ G (Fin.last c).castSucc β := fun β z => by
    rw [← hbulk β]
    exact ((bulkTriple_injective hc).mem_set_image).symm
  have htop : ∀ β, ∀ w ∈ G (Fin.last c).succ β, w.1.1.1 0 = 0 ∧ w.1.2.1 0 = 0 := fun β w hw =>
    hG.2.1 _ β w hw 0 (by simp [stratumCoords])
  -- the collar
  have hcol : ∀ β, ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
      (∀ q ∈ boxFamily I, 0 < ε q) ∧ ∀ z : FrGraph (n - (c + 1)) n l,
        z.1.1.1 0 < ε z.1.1.2 → (z ∈ H β ↔ 0 ≤ z.1.1.1 0 ∧
          z.1.2.1 0 = frameCoord z (Fin.last (n - (c + 1))) ∧
            topTriple z ∈ G (Fin.last c).succ β) := fun β => by
    obtain ⟨ε, hε, hpos, hcone⟩ := hG.2.2 (Fin.last c) (Fin.last c) β
    refine ⟨ε, hε, hpos, fun z hz => ?_⟩
    rw [hmem β z]
    refine (hcone (bulkTriple z) ?_).trans (bulkTriple_mem_cone_iff hc (htop β) z)
    show push (bulkCoord c) z.1.1.1 (radialCoord (c + 1) (Fin.last c : ℕ)) < _
    rw [show radialCoord (c + 1) (Fin.last c : ℕ) = bulkCoord c 0 from Nat.sub_self _,
      push_apply hι]
    exact hz
  choose ε hε hpos hcol using hcol
  have hwall : ∀ z : FrGraph (n - (c + 1)) n l, topTriple (wallTriple z) = topTriple z ∧
      (wallTriple z).1.1.1 0 = 0 ∧
      (wallTriple z).1.2.1 0 = frameCoord (wallTriple z) (Fin.last (n - (c + 1))) := fun z => by
    refine ⟨Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
      (TotalSpace.ext rfl (heq_of_eq (PiLp.ext fun q => ?_))), by simp [wallTriple],
      by simp [wallTriple, frameCoord]⟩
    · simp [topTriple, wallTriple]
    · simp [topTriple, wallTriple]
    · simp [topTriple, wallTriple, frameCoord]
  have hwmem : ∀ β (z : FrGraph (n - (c + 1)) n l), z.1.1.2 ∈ boxFamily I →
      (wallTriple z ∈ H β ↔ topTriple z ∈ G (Fin.last c).succ β) := fun β z hz => by
    rw [hcol β (wallTriple z) (by rw [(hwall z).2.1]; exact hpos β _ hz), (hwall z).1,
      and_iff_right (hwall z).2.1.ge, and_iff_right (hwall z).2.2]
  have hc' : ∀ β, IsCollared I (H β) := fun β => ⟨ε β, hε β, hpos β, fun z hz hlt => by
    rw [hcol β z hlt, hwmem β z hz]⟩
  obtain ⟨p, hp⟩ := exists_stableFrBdryTuple τ'
    (fun β β' hne => by
      show Disjoint (τ' β).M (τ' β').M
      rw [hτ'M, hτ'M]
      exact hτd hne) hD hc'
  have hpI : p.1.1.1 = I := congrArg Prod.fst hp
  have hpG : ∀ β, p.1.1.2 β = H β := fun β => congrFun (congrArg Prod.snd hp) β
  have hbox : ∀ β, ∀ z ∈ H β, z.1.1.2 ∈ boxFamily I := fun β z hz =>
    (hG.1 (Fin.last c).castSucc).subset_box β ((hmem β z).1 hz)
  refine ⟨p, hpI, fun β => by rw [hpI, hpG]; exact hc' β, fun β z hz h0 i hi => ?_, fun j β => ?_⟩
  · rw [hpG] at hz
    obtain ⟨-, hv, ht⟩ := (hcol β z (h0.symm ▸ hpos β _ (hbox β z hz))).1 hz
    have hi0 : i ≠ 0 := fun h => by simp [h] at hi
    have hq : bulkCoord c i ∉ stratumCoords (c + 1) ((Fin.last c).succ : Fin (c + 2)).val := by
      rw [Fin.val_succ, Fin.val_last, bulkCoord_mem_stratumCoords_iff]
      omega
    obtain ⟨h1, h2⟩ := hG.2.1 _ β _ ht _ hq
    constructor
    · simpa [topTriple, push_apply hι, hi0] using h1
    · intro _
      simpa [topTriple, push_apply hι, hi0] using h2
  rw [hpG]
  induction j using Fin.lastCases with
  | cast j =>
    induction j using Fin.lastCases with
    | last => rw [pointGraphs_bulk_eq hc, hbulk]
    | cast j =>
      rw [pointGraphs_eq_empty _ (show ((j.castSucc.castSucc : Fin (c + 2)) : ℕ) < c from j.isLt)]
      exact (Set.eq_empty_of_forall_notMem fun z _ =>
        absurd (z.2.proj.ofTopology : PLift (c ≤ (j : ℕ))).down (not_le.2 j.isLt)).symm
  | last =>
    rw [pointGraphs_last]
    ext w
    constructor
    · rintro ⟨zW, hW, h0, hv, h1, h2, h3, h4⟩
      obtain ⟨-, -, ht⟩ := (hcol β zW (h0.symm ▸ hpos β _ (hbox β zW hW))).1 hW
      have ew : w = topTriple zW := by
        refine Prod.ext (Prod.ext (h1.trans ?_) (h2.trans ?_))
          (TotalSpace.ext h3 (heq_of_eq (PiLp.ext h4)))
        · show _ = (push (bulkCoord c) (Function.update zW.1.1.1 0 0), zW.1.1.2)
          rw [Function.update_eq_self_iff.2 h0.symm]
        · show _ = (push (bulkCoord c) (Function.update zW.1.2.1 0 0), zW.1.2.2)
          rw [Function.update_eq_self_iff.2 hv.symm]
      rw [ew]
      exact ht
    · intro hw
      have hsupp : ∀ q ∉ Set.range (bulkCoord c), w.1.1.1 q = 0 ∧ w.1.2.1 q = 0 := fun q hq => by
        refine hG.2.1 (Fin.last (c + 1)) β w hw q fun hq' => hq ?_
        rw [range_bulkCoord]
        rcases hq' with h | ⟨h, hd⟩
        · exact Or.inl (by rw [Fin.val_last] at h; omega)
        · refine Or.inr ⟨h, ?_⟩
          rw [Fin.val_last] at hd
          exact (pow_dvd_pow 2 (Nat.le_succ c)).trans hd
      obtain ⟨h00, hv0⟩ := htop β w hw
      let zW : FrGraph (n - (c + 1)) n l :=
        ((((fun p => w.1.1.1 (bulkCoord c p)), w.1.1.2),
          ((fun p => w.1.2.1 (bulkCoord c p)), w.1.2.2)),
          ⟨PUnit.unit, withLast w.2.snd 0⟩)
      have ew : topTriple zW = w := by
        refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
          (TotalSpace.ext (eq_pointLabel _ _).symm (heq_of_eq (PiLp.ext fun q => ?_)))
        · show push (bulkCoord c) (Function.update (fun p => w.1.1.1 (bulkCoord c p)) 0 0) = _
          rw [Function.update_eq_self_iff.2 (show (0 : ℝ) = w.1.1.1 (bulkCoord c 0) from h00.symm)]
          exact push_comp hι fun q hq => (hsupp q hq).1
        · show push (bulkCoord c) (Function.update (fun p => w.1.2.1 (bulkCoord c p)) 0 0) = _
          rw [Function.update_eq_self_iff.2 (show (0 : ℝ) = w.1.2.1 (bulkCoord c 0) from hv0.symm)]
          exact push_comp hι fun q hq => (hsupp q hq).2
        · exact withLast_castSucc _ _ q
      have hlast : frameCoord zW (Fin.last (n - (c + 1))) = 0 := withLast_last _ _
      have hzW : zW ∈ H β := by
        refine (hcol β zW ?_).2 ⟨h00.ge, hv0.trans hlast.symm, ew.symm ▸ hw⟩
        show w.1.1.1 0 < _
        rw [h00]
        exact hpos β _ ((hG.1 _).subset_box β hw)
      refine ⟨zW, hzW, h00, hv0, ?_, ?_, eq_pointLabel _ _,
        fun q => (withLast_castSucc w.2.snd 0 q).symm⟩
      · exact Prod.ext (push_comp hι fun q hq => (hsupp q hq).1).symm rfl
      · exact Prod.ext (push_comp hι fun q hq => (hsupp q hq).2).symm rfl

/-- The strata, from the bordisms with free boundary with exact collar and supported boundary to
the bordisms of the point datum. -/
def pointBordHom (hc : c + 1 ≤ n) :
    (sourceSub (n - (c + 1)) n).toDiagram ⟶ Functor.uncurry.obj (pointDatum n c hc).bord where
  app U :=
    { app := fun L => ↾fun p =>
        ⟨(p.1.1.1.1, fun j β => pointGraphs n c (p.1.1.1.2 β) j),
          isTuple_pointGraphs hc p.1 p.2.1 p.2.2⟩
      naturality := fun L L' f => by
        ext p : 3
        refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
        exact pointGraphs_preimage _ _ j }
  naturality U U' a := by
    ext L p : 4
    refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
    refine (pointGraphs_inter _ _ j).trans (congrArg (· ∩ _) ?_)
    exact (pointGraphs_iUnion _ j).trans (Set.iUnion_congr fun β' => pointGraphs_iUnion _ j)

/-- The strata are an isomorphism. -/
theorem isIso_pointBordHom (hc : c + 1 ≤ n) : IsIso (pointBordHom hc) := by
  have : ∀ U, IsIso ((pointBordHom hc).app U) := fun U => by
    have : ∀ L, IsIso (((pointBordHom hc).app U).app L) := fun L => by
      refine (isIso_iff_bijective _).2 ⟨fun p p' h => ?_, fun t => ?_⟩
      · have hI : p.1.1.1.1 = p'.1.1.1.1 := congrArg (fun t => t.1.1) h
        have hG : p.1.1.1.2 = p'.1.1.1.2 := funext fun β => pointGraphs_injective hc
          (funext fun j => congrFun (congrFun (congrArg (fun t => t.1.2) h) j) β)
        exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext hI hG)))
      · obtain ⟨p, hI, hcp, hsp, hp⟩ := exists_eq_pointGraphs hc t.2
        exact ⟨⟨p, hcp, hsp⟩, Subtype.ext (Prod.ext hI (funext fun j => funext (hp j)))⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CobordismSingularities.Collar

import Canon.CobordismSingularities.Proofs.Structured.Assembly.EncodeProductTop

/-!
# The other strata of an encoded product

Near the boundary a product with moved fibres is the product of the point bordism with the links
read through the frames and placed by the walls of the smoothing.  Over a frame at a point of the
point bordism every point of a link gives one point of the product, with the composed walls, and
every point of the product arises so.

## Main results

* `CobordismSingularities.Structured.isWalls_frameRep`: the walls over a point of the point
  bordism.
* `CobordismSingularities.Structured.mem_productStratum_of_link`: vectors of the product.
* `CobordismSingularities.Structured.exists_bulkFrame`: every point comes from one of a link.
* `CobordismSingularities.Structured.isRepAt_product`: the representatives.
-/

open Bundle Set HigherBord Canon Canon.Bordism
open CobordismProgram.Fold (FrGraph)
open CobordismSingularities.Collar (frontGraph bulkCoord bulkTriple moveFrame smoothWalls push
  push_wallCoord slots boxComb_slots bulk_vector bulk_exists withLast)
open CobordismSingularities.Excision (IsFrameAt)
open CobordismSingularities.Structured.Excision (IsRepAt IsVecAt StratumRep ofShape boxComb
  IsWalls IsOver)
open CobordismSingularities.Test (unlabel)

noncomputable section

namespace CobordismSingularities.Structured

variable {n k l m : ℕ} {X : StructuredSingularityDatum n (k + 1)}
  {α : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l} {L L₁ : Type}
  {G : Fin m → Set (StratumGraph (n - (k + 1) + 1) 0 L l)}
  {H : Fin m → Set (StratumGraph (n - (k + 1) + 1) 1 L₁ l)}
  {GW : Fin m → Set (FrGraph (n - (k + 1)) n l)} {β : Fin m}

/-- The representative of the deepest stratum over a parameter with a moved frame: the frame, the
moved vectors and the walls of the smoothing. -/
abbrev frameRep (α : C(ExtSimplex l, X.TopFrame)) (S : SmoothingGraph k l)
    (f : Fin n → Canon.Bordism.Ambient n) (s : ExtSimplex l) :
    StratumRep (ofShape X.toStructuredShape) (Fin.last k).succ :=
  ⟨α s, moveFrame k f, smoothWalls S s⟩

/-- Its walls are walls. -/
theorem isWalls_frameRep (hS : X.IsSmoothing α S) (f : Fin n → Canon.Bordism.Ambient n)
    (s : ExtSimplex l) : IsWalls (Fin.last k) (frameRep α S f s) :=
  have h := Collar.isWalls_smoothWalls (f := α s) hS s rfl
  { unique := h.unique
    injective := h.injective
    domain := h.domain
    empty := h.empty
    add_mem := h.add_mem
    smul_mem := h.smul_mem
    point_eq := h.point_eq
    support := h.support }

section Bulk

variable {r c : ℕ} {K : Fin n → ℕ} {σ : PBordSimplex r (n - k) n K l}
  (hG : IsFramedGraph σ c (bulkTriple '' GW β))
  (hGW : GW β = frontGraph X.length_eq '' (unlabel '' G β))
  {p : TotalInf n l} {v : WithDiscreteTopology (PLift (k ≤ k)) × (Fin n → Canon.Bordism.Ambient n)}
  (hv : IsFrameAt (bulkTriple '' GW β) (push (bulkCoord k) p.1, p.2) v)

include hG hGW hv

/-- Over a point with a frame the bordism has a vector of every value, the combination of the moved
frame. -/
theorem exists_bulk_vector (u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))) :
    ∃ zN ∈ G β, ((zN.1.1.1, (lastTimes n k (1 / 2) zN.1.1.2.1, zN.1.1.2.2)) : TotalInf n l) = p ∧
      zN.2.snd = u ∧ ((wallSlotEmb k zN.1.2.1, lastTimes n k 0 zN.1.2.2) :
          Canon.Bordism.Ambient n) = boxComb (k + 1) (moveFrame k v.2) (slots k u) := by
  have hk : k < n := X.length_le
  obtain ⟨zW, hW, hp, hu⟩ := bulk_exists hk hG hv u
  have he := bulk_vector hk hG hv hW hp
  rw [hGW] at hW
  obtain ⟨_, ⟨zN, hN, rfl⟩, rfl⟩ := hW
  refine ⟨zN, hN, hp, hu, ?_⟩
  rw [boxComb_slots hk, ← hu, ← push_wallCoord]
  exact he

variable {j : Fin (k + 1)}

/-- **Vectors of a product**: a vector of a link at a point, moved, plus the combination of the
frame with the components of the link. -/
theorem mem_productStratum_of_link {e pt V : ℕ → ℝ} {U : Canon.Bordism.Ambient n}
    (hU : ((e, U), (pt, V)) ∈ smoothWalls S p.2.2 j) {b : ℝ}
    {w : EuclideanSpace ℝ (Fin (n - (k + 1)))} (hbw : U.2 = linkDirection n k b w)
    {val : (X.below.toStructuredShape.bundle j).Total}
    (hlink : (((e, U.1), (b, (⟨(α p.2.2).proj, (α p.2.2).basis.repr.symm w⟩ :
      X.topBundle.Total))), val) ∈ X.link (Fin.last k) j) :
    ((((pt + wallSlotEmb k p.1, p.2) : TotalInf n l),
        (V, (0 : Fin n → ℝ)) + boxComb (k + 1) (moveFrame k v.2) U.2), val) ∈
      X.productStratum α S (wallSlotEmb k) (shiftInf 0) (G β) j := by
  obtain ⟨zN, hN, hp, hu, hvel⟩ := exists_bulk_vector (X := X) hG hGW hv (withLast w b)
  obtain ⟨_, -, q, hq, ho⟩ := hU
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ho
  obtain rfl := hp
  refine ⟨zN, hN, (e, U.1), q, hq, ?_, ?_⟩
  · rw [hbw, Collar.linkDirection_eq_slots, ← hvel]
    exact Prod.ext (Prod.ext (add_comm _ _) rfl) (Prod.ext (add_comm _ _) (zero_add _))
  · have h₁ : (splitLast zN.2.snd).1 = b := by
      rw [hu]
      exact Collar.withLast_last w b
    have h₂ : (splitLast zN.2.snd).2 = w := by
      rw [hu]
      exact PiLp.ext fun i => Collar.withLast_castSucc w b i
    rw [h₁, h₂]
    exact hlink

end Bulk

section Point

variable {K : Fin n → ℕ} {r c : ℕ} {σ : PBordSimplex r (n - k) n K l}
  (hsym : IsWallSymmetric σ.M c)
  (hG : IsFramedGraph σ c (bulkTriple '' GW β))
  (hGW : GW β = frontGraph X.length_eq '' (unlabel '' G β))
  (hS : X.IsSmoothing α S)

include hsym hG hGW hS

/-- **Every point of a product lies over a point of a link**, read at a frame of the point
bordism. -/
theorem exists_bulkFrame {j : Fin (k + 1)} {z : X.below.toStructuredShape.Graph j l}
    (hz : z ∈ X.productStratum α S (wallSlotEmb k) (shiftInf 0) (G β) j) :
    ∃ (p : TotalInf n l)
      (v : WithDiscreteTopology (PLift (k ≤ k)) × (Fin n → Canon.Bordism.Ambient n)),
      IsFrameAt (bulkTriple '' GW β) (push (bulkCoord k) p.1, p.2) v ∧
      ∃ e r, (e, r) ∈ (ofShape X.toStructuredShape).link (Fin.last k) (α p.2.2) j ∧
        ∃ pt r', IsOver (frameRep α S v.2 p.2.2) e r pt r' ∧
          z.1.1 = (pt + wallSlotEmb k p.1, p.2) := by
  obtain ⟨zN, hN, e, q, hq, hz₁, -⟩ := hz
  let zW : FrGraph (n - (k + 1)) n l := frontGraph X.length_eq (unlabel zN)
  have hW : zW ∈ GW β := hGW ▸ mem_image_of_mem _ (mem_image_of_mem _ hN)
  obtain ⟨v, hv⟩ := CobordismSingularities.Excision.exists_isFrameAt hsym hG
    (mem_image_of_mem bulkTriple hW)
  obtain ⟨r, hr, -⟩ := (Collar.exists_mem_span_iff (α zN.1.1.2.2) j e.1
    ((e.2, 0) : Canon.Bordism.Ambient n)).2
      ⟨(Collar.exists_mem_smoothing_iff hS j _ e).1 ⟨q, hq⟩, fun _ _ => rfl⟩
  have hw := isWalls_frameRep hS v.2 zN.1.1.2.2
  have hq' : ((e.1, ((e.2, 0) : Canon.Bordism.Ambient n)), (shiftInf 0 q.1, shiftInf 0 q.2)) ∈
      (frameRep α S v.2 zN.1.1.2.2).walls j :=
    ⟨j.isLt, fun _ _ => rfl, q, hq, rfl⟩
  have h0 := hw.smul_mem j e.1 _ _ _ (0 : ℝ) hq'
  rw [zero_smul, zero_smul] at h0
  have hd : ∀ d : Fin n, ∃ V,
      ((e.1, r.vec d), (shiftInf 0 q.1, V)) ∈ (frameRep α S v.2 zN.1.1.2.2).walls j := fun d => by
    obtain ⟨⟨pt', V⟩, hV⟩ := (hw.domain j e.1 (r.vec d)).2
      ⟨r, hr, Submodule.subset_span (mem_range_self d)⟩
    obtain rfl := hw.point_eq j e.1 _ _ _ _ _ _ hV hq'
    exact ⟨V, hV⟩
  choose V hV using hd
  refine ⟨zW.1.1, v, hv, e.1, r, hr, shiftInf 0 q.1,
    ⟨r.frame, fun d => (V d, 0) + boxComb (k + 1) (moveFrame k v.2) (r.vec d).2,
      Excision.compWalls (smoothWalls S zN.1.1.2.2) e.1 r⟩,
    ⟨h0, rfl, fun d => ⟨V d, hV d, rfl⟩, rfl⟩, ?_⟩
  rw [hz₁]
  exact Prod.ext (add_comm _ _) rfl

end Point

section Rep

variable {K : Fin n → ℕ} (hS : X.IsSmoothing α S) (Q : X.toStructuredShape.Tuple m K l)
  (hQ : Q.strata = X.productBdryStrata α S G H) (hQw : Q.walls = X.productBdryWalls α S G H)
  (hGW : GW β = frontGraph X.length_eq '' (unlabel '' G β))
  {r₀ c : ℕ} {σ : PBordSimplex r₀ (n - k) n K l}
  (hG : IsFramedGraph σ c (bulkTriple '' GW β))

include hS hQ hQw hGW hG

/-- **The representative of a product over a point of a link**: the moved vectors plus the
combinations of the frame, with the composed walls. -/
theorem isRepAt_product {p : TotalInf n l}
    {v : WithDiscreteTopology (PLift (k ≤ k)) × (Fin n → Canon.Bordism.Ambient n)}
    (hv : IsFrameAt (bulkTriple '' GW β) (push (bulkCoord k) p.1, p.2) v)
    {j : Fin (k + 1)} {e pt : ℕ → ℝ}
    {r r' : StratumRep (ofShape X.toStructuredShape) (j.castLE (Nat.le_succ (k + 1)))}
    (hr : (e, r) ∈ (ofShape X.toStructuredShape).link (Fin.last k) (α p.2.2) j)
    (hover : IsOver (frameRep α S v.2 p.2.2) e r pt r') :
    IsRepAt Q β (j.castLE (Nat.le_succ (k + 1))) (pt + wallSlotEmb k p.1, p.2) r' := by
  have hw := isWalls_frameRep hS v.2 p.2.2
  have hstr : Q.strata (j.castLE (Nat.le_succ (k + 1))) β =
      X.productStratum α S (wallSlotEmb k) (shiftInf 0) (G β) j :=
    hQ ▸ X.productBdryStrata_castSucc _ _ _ _ j β
  have hvec : IsVecAt (Q.strata (j.castLE (Nat.le_succ (k + 1))) β)
      (pt + wallSlotEmb k p.1, p.2) r'.frame r'.vec := by
    have hmem : ∀ i : Fin (n - (j : ℕ)), (((pt + wallSlotEmb k p.1, p.2),
        r'.vec (i.castLE (Nat.sub_le _ _))), (⟨r'.frame.proj, r'.frame.basis i⟩ :
          (X.below.toStructuredShape.bundle j).Total)) ∈
        X.productStratum α S (wallSlotEmb k) (shiftInf 0) (G β) j := fun i => by
      obtain ⟨b, w, hd, hlink⟩ := hr.2.2 (Pi.single i 1)
      simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at hd hlink
      obtain ⟨V, hV, he⟩ := hover.vec (i.castLE (Nat.sub_le _ _))
      rw [he, hover.frame]
      exact mem_productStratum_of_link hG hGW hv hV hd hlink
    refine ⟨?_, fun d => ?_⟩
    · refine ⟨_, hstr ▸ hmem ⟨0, ?_⟩, rfl, rfl⟩
      have := j.isLt
      have := X.length_le
      omega
    · split_ifs with hd
      · exact hstr ▸ hmem ⟨d, hd⟩
      · obtain ⟨V, hV, he⟩ := hover.vec d
        rw [hr.1 d (not_lt.1 hd)] at hV he
        obtain rfl : V = 0 := congrArg Prod.snd (hw.unique _ _ hV _ hover.offset rfl)
        rw [he]
        show (0 : Canon.Bordism.Ambient n) + Excision.boxCombₗ _ _ 0 = 0
        rw [map_zero, add_zero]
  refine ⟨hvec, hover.walls.trans (funext fun j' => Set.ext fun x => ?_)⟩
  obtain ⟨V, hV, hcomb⟩ := exists_isOver_boxComb hw hover x.1.2.2
  obtain ⟨_, hlowV, q₀, hq₀, ho₀⟩ := hV
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)),
      slots k u = (boxComb (j : ℕ) r.vec x.1.2.2).2 :=
    ⟨_, Collar.slots_unslots X.length_eq _ hlowV⟩
  obtain ⟨zN, hN, hp, -, hvel⟩ := exists_bulk_vector (X := X) hG hGW hv u
  rw [hu] at hvel
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ho₀
  have hsum : boxComb (j : ℕ) r'.vec x.1.2.2 =
      ((shiftInf 0 q₀.2 + wallSlotEmb k zN.1.2.1, lastTimes n k 0 zN.1.2.2) :
        Canon.Bordism.Ambient n) := by
    refine hcomb.trans ((congrArg (((shiftInf 0 q₀.2, 0) : Canon.Bordism.Ambient n) + ·)
      hvel.symm).trans ?_)
    exact Prod.ext rfl (zero_add _)
  subst hp
  constructor
  · rintro ⟨p', u', pt₀, V₀, pt₁, V₁, hfib, h₀, ⟨_, -, q₁, hq₁, ho₁⟩, hout⟩
    rw [hr.2.1] at hfib
    obtain ⟨hlow, i', j'', hi', hj'', hwall⟩ := hfib
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ho₁
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
      ((hw.unique _ _ h₀ _ ⟨j.isLt, hlowV, q₀, hq₀, rfl⟩ rfl) :)
    refine ⟨i'.castSucc, j'', Fin.ext hi', hj'', hlow, ?_⟩
    show ((((shiftInf 0 q₀.1 + wallSlotEmb k zN.1.1.1, lastTimes n k (1 / 2) zN.1.1.2.1,
      zN.1.1.2.2), boxComb (j : ℕ) r'.vec x.1.2.2), (x.1.1, x.1.2.1)),
        ((shiftInf 0 q₀.1 + wallSlotEmb k zN.1.1.1) + x.2.1,
          (boxComb (j : ℕ) r'.vec x.1.2.2).1 + x.2.2)) ∈ Q.walls i'.castSucc j'' β
    rw [hQw, StructuredSingularityDatum.productBdryWalls, Fin.lastCases_castSucc, hsum]
    have hj : (j'' : ℕ) < k + 1 := (j''.isLt.trans_le i'.isLt).trans k.lt_succ_self
    refine ⟨zN.1, mem_image_of_mem _ hN, (e, (boxComb (j : ℕ) r.vec x.1.2.2).1), q₀,
      (e + p', (boxComb (j : ℕ) r.vec x.1.2.2).1 + u'), q₁, ?_, hwall, ?_, ?_, ?_⟩
    · rwa [show (i'.succ : Fin (k + 1)) = ⟨(j : ℕ), j.isLt⟩ from Fin.ext hi']
    · rw [show (j''.castLE _ : Fin (k + 1)) = ⟨j', hj'' ▸ hj⟩ from Fin.ext hj'',
        add_comm _ u']
      exact hq₁
    · exact Prod.ext (Prod.ext (add_comm _ _) rfl) (Prod.ext (add_comm _ _) rfl)
    · rw [hout]
      refine Prod.ext ?_ ?_
      · show shiftInf 0 q₀.1 + wallSlotEmb k zN.1.1.1 + (shiftInf 0 q₁.1 - shiftInf 0 q₀.1) =
          wallSlotEmb k zN.1.1.1 + shiftInf 0 q₁.1
        abel
      · show shiftInf 0 q₀.2 + wallSlotEmb k zN.1.2.1 + (shiftInf 0 q₁.2 - shiftInf 0 q₀.2) =
          wallSlotEmb k zN.1.2.1 + shiftInf 0 q₁.2
        abel
  · rintro ⟨i, jj, hi, rfl, hlow, hW⟩
    obtain ⟨i', rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    swap
    · exact absurd (congrArg Fin.val hi) (by simp; omega)
    change ((((shiftInf 0 q₀.1 + wallSlotEmb k zN.1.1.1, lastTimes n k (1 / 2) zN.1.1.2.1,
      zN.1.1.2.2), boxComb (j : ℕ) r'.vec x.1.2.2), (x.1.1, x.1.2.1)),
        ((shiftInf 0 q₀.1 + wallSlotEmb k zN.1.1.1) + x.2.1,
          (boxComb (j : ℕ) r'.vec x.1.2.2).1 + x.2.2)) ∈ Q.walls i'.castSucc jj β at hW
    rw [hQw, StructuredSingularityDatum.productBdryWalls, Fin.lastCases_castSucc, hsum] at hW
    obtain ⟨qN, -, eS, pS, e', q₁, hS₀, hwall, hq₁, he, ho⟩ := hW
    simp only [Prod.ext_iff, productVector] at he ho
    obtain ⟨⟨hpos, -, hs⟩, hvel', -⟩ := he
    have hj : i'.succ = (⟨(j : ℕ), j.isLt⟩ : Fin (k + 1)) :=
      Fin.ext (congrArg Fin.val hi :)
    rw [hj, ← hs] at hS₀
    rw [← hs] at hq₁ hwall
    obtain ⟨hzpos, hpS₁⟩ := wallSlotEmb_add_shiftInf_inj
      (fun q => (moved_bodySlot_eq_zero hS hq₀ q).1) (fun q => (moved_bodySlot_eq_zero hS hS₀ q).1)
      ((add_comm _ _).trans hpos)
    obtain ⟨hzvel, hpS₂⟩ := wallSlotEmb_add_shiftInf_inj
      (fun q => (moved_bodySlot_eq_zero hS hq₀ q).2) (fun q => (moved_bodySlot_eq_zero hS hS₀ q).2)
      ((add_comm _ _).trans hvel')
    obtain rfl : q₀ = pS := Prod.ext hpS₁ hpS₂
    obtain rfl := hS.eq_of_mem X hS₀ hq₀
    rw [← hzpos] at ho
    rw [← hzvel] at ho
    refine ⟨e'.1 - e, e'.2 - (boxComb (j : ℕ) r.vec x.1.2.2).1, shiftInf 0 q₀.1, shiftInf 0 q₀.2,
      shiftInf 0 q₁.1, shiftInf 0 q₁.2, ?_, ⟨j.isLt, hlowV, q₀, hq₀, rfl⟩,
      ⟨(jj.isLt.trans_le i'.isLt).trans k.lt_succ_self, fun d hd => ?_, q₁, ?_, rfl⟩, ?_⟩
    · rw [hr.2.1]
      refine ⟨hlow, i', jj, congrArg Fin.val hj, rfl, ?_⟩
      rw [add_sub_cancel, add_sub_cancel]
      exact hwall
    · exact (zero_add _).trans (hlowV d hd)
    · show ((_, (e + (e'.1 - e), (e'.2 - (boxComb (j : ℕ) r.vec x.1.2.2).1) +
        (boxComb (j : ℕ) r.vec x.1.2.2).1)), q₁) ∈ _
      rw [add_sub_cancel, sub_add_cancel]
      exact hq₁
    · refine Prod.ext ?_ ?_
      · refine add_left_cancel (a := shiftInf 0 q₀.1 + wallSlotEmb k zN.1.1.1) (ho.1.trans ?_)
        show wallSlotEmb k zN.1.1.1 + shiftInf 0 q₁.1 = shiftInf 0 q₀.1 + wallSlotEmb k zN.1.1.1 +
          (shiftInf 0 q₁.1 - shiftInf 0 q₀.1)
        abel
      · refine add_left_cancel (a := shiftInf 0 q₀.2 + wallSlotEmb k zN.1.2.1) (ho.2.trans ?_)
        show wallSlotEmb k zN.1.2.1 + shiftInf 0 q₁.2 = shiftInf 0 q₀.2 + wallSlotEmb k zN.1.2.1 +
          (shiftInf 0 q₁.2 - shiftInf 0 q₀.2)
        abel

end Rep

end CobordismSingularities.Structured

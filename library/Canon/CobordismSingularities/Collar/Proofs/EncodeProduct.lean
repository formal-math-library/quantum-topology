import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Coordinates
import Canon.CobordismSingularities.Collar.Proofs.Export
import Canon.CobordismSingularities.Collar.Proofs.PointBord
import Canon.CobordismSingularities.Proofs.Excision.EncodeConfig
import Canon.CobordismSingularities.Proofs.Excision.LinkVectors

/-!
# Encoding commutes with the product with a link

A bordism with free boundary gives a bordism of the point datum and, by the product with the link
at a label `x`, one of the datum.  The encoded second is the product of the encoded first with the
link at `x`: frames of the wall are moved along the change of coordinates, and a frame of the
product consists of the vectors that a frame of the bordism prescribes over the link.

## Main results

* `CobordismSingularities.Collar.strata_encode_product`: the strata.
* `CobordismSingularities.Collar.isProductConfig_encode_sourcePhi`: the product.
-/

open Bundle Set HigherBord Canon.Bordism
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

open CobordismProgram.Fold (FrGraph frameCoord)
open Test (wallGraph)

variable {n k l : ℕ}

/-- Coordinates placed for the double of the point datum are moved to those of the collar. -/
theorem collarMove_push (v : ℕ → ℝ) :
    collarMove k (push (bulkCoord k) v) = push (wallCoord k) v :=
  congrArg (push (wallCoord k)) (funext fun p => push_apply (bulkCoord_injective k) v p)

/-- The triples of the point datum moved near the top stratum, with the label `a`. -/
def moveTriple {Z Z' : Type} {b : ℕ} (a : Z')
    (z : GraphInf (EuclideanSpace ℝ (Fin b)) (Bundle.Trivial Z (EuclideanSpace ℝ (Fin b))) n l) :
    GraphInf (EuclideanSpace ℝ (Fin b)) (Bundle.Trivial Z' (EuclideanSpace ℝ (Fin b))) n l :=
  (((collarMove k z.1.1.1, z.1.1.2), (collarMove k z.1.2.1, z.1.2.2)), ⟨a, z.2.snd⟩)

section Wall

variable {m : ℕ} {Z : Type} {GW : Set (FrGraph m n l)}

/-- A boundary near the top stratum is the moved boundary of the point datum. -/
theorem moveTriple_image_wallPart (hin : GraphInf.IsInwardFramed GW) {Z' : Type} (a : Z')
    (a₀ : Z) :
    moveTriple (k := k) a '' wallPart (bulkCoord k) a₀ GW = wallPart (wallCoord k) a GW := by
  rw [wallPart_eq_image _ _ hin, wallPart_eq_image _ _ hin, Set.image_image, Set.image_image,
    Set.image_image]
  refine Set.image_congr fun w _ => ?_
  simp only [moveTriple, posTriple, relabel, collarMove_push]

/-- The boundary of the point datum uses only its coordinates. -/
theorem wallPart_coord {a₀ : Z}
    {z : GraphInf (EuclideanSpace ℝ (Fin m)) (Bundle.Trivial Z (EuclideanSpace ℝ (Fin m))) n l}
    (hz : z ∈ wallPart (bulkCoord k) a₀ GW) :
    (∃ v, z.1.1.1 = push (bulkCoord k) v) ∧ ∃ v, z.1.2.1 = push (bulkCoord k) v := by
  obtain ⟨zW, -, -, -, h1, h2, -, -⟩ := hz
  exact ⟨⟨_, (congrArg Prod.fst h1 :)⟩, _, (congrArg Prod.fst h2 :)⟩

end Wall

/-- Frames of moved graphs are moved frames. -/
theorem isFrameAt_moveTriple_iff {j : ℕ} {L₀ L : Type} {G : Set (StratumGraph n j L₀ l)}
    [Subsingleton L₀] (hG : ∀ z ∈ G, (∃ v, z.1.1.1 = push (bulkCoord k) v) ∧
      ∃ v, z.1.2.1 = push (bulkCoord k) v) (a : WithDiscreteTopology L) (q : TotalInf n l)
    (v : WithDiscreteTopology L × (Fin n → Ambient n)) :
    IsFrameAt (moveTriple (k := k) a '' G) q v ↔ v.1 = a ∧ ∃ q₀ v₀, IsFrameAt G q₀ v₀ ∧
      q = (collarMove k q₀.1, q₀.2) ∧ v.2 = moveFrame k v₀.2 := by
  have hinj : ∀ x x' : ℕ → ℝ, (∃ v, x = push (bulkCoord k) v) →
      (∃ v, x' = push (bulkCoord k) v) → collarMove k x = collarMove k x' → x = x' := by
    rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩ e
    rw [collarMove_push, collarMove_push] at e
    refine congrArg (push (bulkCoord k)) (funext fun p => ?_)
    have := congrFun e (wallCoord k p)
    rwa [push_apply (wallCoord_injective k), push_apply (wallCoord_injective k)] at this
  constructor
  · rintro ⟨⟨_, ⟨z, hz, rfl⟩, hzq, hza⟩, hd⟩
    have hpre : ∀ d : Fin n, ∃ e : Ambient n, (moveVector n k e = v.2 d) ∧
        if h : (d : ℕ) < n - j then
          ((z.1.1, e), ⟨z.2.proj, EuclideanSpace.single (⟨d, h⟩ : Fin (n - j)) (1 : ℝ)⟩) ∈ G
        else e = 0 := by
      intro d
      have h := hd d
      split_ifs at h with hdn
      · obtain ⟨z', hz', e⟩ := h
        have h1 : (collarMove k z'.1.1.1, z'.1.1.2) = q :=
          congrArg (fun y : StratumGraph n j L l => y.1.1) e
        have h2 : (collarMove k z'.1.2.1, z'.1.2.2) = v.2 d :=
          congrArg (fun y : StratumGraph n j L l => y.1.2) e
        have h3 : z'.2.snd = EuclideanSpace.single (⟨d, hdn⟩ : Fin (n - j)) (1 : ℝ) :=
          congrArg (fun y : StratumGraph n j L l => y.2.snd) e
        have h0 : z'.1.1 = z.1.1 := by
          have h := h1.trans hzq.symm
          exact Prod.ext (hinj _ _ (hG z' hz').1 (hG z hz).1 (congrArg Prod.fst h))
            (congrArg Prod.snd h :)
        refine ⟨z'.1.2, h2, ?_⟩
        rw [dif_pos hdn]
        have hz'eq : z' = ((z.1.1, z'.1.2),
            ⟨z.2.proj, EuclideanSpace.single (⟨d, hdn⟩ : Fin (n - j)) (1 : ℝ)⟩) :=
          Prod.ext (Prod.ext h0 rfl) (TotalSpace.ext
            (congrArg (WithTopology.toTopology ⊥) (Subsingleton.elim (α := L₀) _ _))
            (heq_of_eq h3))
        exact hz'eq ▸ hz'
      · refine ⟨0, ?_, ?_⟩
        · rw [map_zero, h]
        · rw [dif_neg hdn]
    choose e he he' using hpre
    exact ⟨hza.symm, z.1.1, (z.2.proj, e), ⟨⟨z, hz, rfl, rfl⟩, he'⟩, hzq.symm,
      funext fun d => (he d).symm⟩
  · rintro ⟨rfl, q₀, v₀, ⟨⟨z, hz, hzq, hza⟩, hd⟩, rfl, hv⟩
    refine ⟨⟨_, ⟨z, hz, rfl⟩, ?_, rfl⟩, fun d => ?_⟩
    · show (collarMove k z.1.1.1, z.1.1.2) = _
      rw [hzq]
    · have h := hd d
      split_ifs at h ⊢ with hdn
      · exact ⟨_, h, Prod.ext (Prod.ext rfl (congrFun hv d).symm) rfl⟩
      · rw [hv]
        show moveVector n k (v₀.2 d) = 0
        rw [h, map_zero]

section Bulk

variable {GW : Set (FrGraph (n - (k + 1)) n l)} {r c : ℕ} {K : Fin n → ℕ}
  {σ : PBordSimplex r (n - k) n K l}
  {v : WithDiscreteTopology (PLift (k ≤ k)) × (Fin n → Ambient n)} {p : TotalInf n l}

/-- The combination of a frame read in an equal dimension is that of the moved vectors. -/
theorem moveVector_sum_reframe (hk : k < n) (f : Fin n → Ambient n)
    (u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))) :
    moveVector n k (∑ i : Fin (n - k), reframe (n - k) u i • (f (i.castLE (Nat.sub_le _ _))).1,
      ∑ i : Fin (n - k), reframe (n - k) u i • (f (i.castLE (Nat.sub_le _ _))).2) =
      collarComb hk (moveFrame k f) u := by
  rw [show (∑ i : Fin (n - k), reframe (n - k) u i • (f (i.castLE (Nat.sub_le _ _))).1,
      ∑ i : Fin (n - k), reframe (n - k) u i • (f (i.castLE (Nat.sub_le _ _))).2) =
      ∑ i : Fin (n - k), reframe (n - k) u i • f (i.castLE (Nat.sub_le _ _)) from
    Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]), map_sum, collarComb]
  refine (Fintype.sum_equiv (finCongr (by omega)) _ _ fun q => ?_).symm
  rw [map_smul]
  show u q • moveFrame k f _ = reframe (n - k) u _ • moveVector n k _
  rw [show (finCongr _ q : Fin (n - k)) = ⟨(q : ℕ), by omega⟩ from rfl, reframe_apply _ _ q.2]
  rfl

/-- The vectors of a bordism over a point with a frame of the point datum are the combinations of
the moved frame. -/
theorem bulk_vector (hk : k < n) (hG : IsFramedGraph σ c (bulkTriple '' GW))
    (hv : IsFrameAt (bulkTriple '' GW) (push (bulkCoord k) p.1, p.2) v)
    {zW : FrGraph (n - (k + 1)) n l} (hW : zW ∈ GW) (hp : zW.1.1 = p) :
    ((push (wallCoord k) zW.1.2.1, zW.1.2.2) : Ambient n) =
      collarComb hk (moveFrame k v.2) zW.2.snd := by
  have hm : bulkTriple zW ∈ bulkTriple '' GW := mem_image_of_mem _ hW
  have e : bulkTriple zW = (((push (bulkCoord k) p.1, p.2),
      (push (bulkCoord k) zW.1.2.1, zW.1.2.2)), (bulkTriple zW).2) := by
    subst hp
    rfl
  rw [e] at hm
  have h := ((hv.mem_iff hG _ _).1 hm).2
  rw [← moveVector_sum_reframe hk, ← collarMove_push]
  exact congrArg (moveVector n k) h

/-- Over a point with a frame of the point datum the bordism has every value. -/
theorem bulk_exists (hk : k < n) (hG : IsFramedGraph σ c (bulkTriple '' GW))
    (hv : IsFrameAt (bulkTriple '' GW) (push (bulkCoord k) p.1, p.2) v)
    (u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))) :
    ∃ zW ∈ GW, zW.1.1 = p ∧ zW.2.snd = u := by
  obtain ⟨zW, hW, e⟩ := (hv.mem_iff hG _ ⟨v.1, reframe (n - k) u⟩).2 ⟨rfl, rfl⟩
  refine ⟨zW, hW, Prod.ext ?_ (congrArg (fun y : StratumGraph n k _ l => y.1.1.2) e :), ?_⟩
  · funext q
    have h := congrFun (congrArg (fun y : StratumGraph n k _ l => y.1.1.1) e :) (bulkCoord k q)
    simpa [bulkTriple, posTriple, relabel, push_apply (bulkCoord_injective k)] using h
  · have h : reframe (n - k) zW.2.snd = reframe (n - k) u :=
      congrArg (fun y : StratumGraph n k _ l => y.2.snd) e
    have h' := congrArg (reframe (n - (k + 1) + 1)) h
    rwa [reframe_reframe (by omega), reframe_reframe (by omega)] at h'

end Bulk

variable {X : SingularityDatum n (k + 1)} {x : X.Label (Fin.last (k + 1))}

/-- **Frames of a product with a link**: over a point with a frame of the bordism, the vectors
that it prescribes over the link. -/
theorem isFrameAt_linkProduct_iff (hk : k < n) {GW : Set (FrGraph (n - (k + 1)) n l)} {r c : ℕ}
    {K : Fin n → ℕ} {σ : PBordSimplex r (n - k) n K l} (hsym : IsWallSymmetric σ.M c)
    (hG : IsFramedGraph σ c (bulkTriple '' GW)) (j : Fin (k + 1)) (q : TotalInf n l)
    (v : WithDiscreteTopology (X.Label j.castSucc) × (Fin n → Ambient n)) :
    IsFrameAt (linkProduct (wallCoord k) (linkCoord (k + 1) k) k GW (X.link (Fin.last k) x j))
        q v ↔
      ∃ (p : TotalInf n l) (v₀ : WithDiscreteTopology (PLift (k ≤ k)) × (Fin n → Ambient n)),
        IsFrameAt (bulkTriple '' GW) (push (bulkCoord k) p.1, p.2) v₀ ∧
        ∃ zE ∈ X.link (Fin.last k) x j,
          q = (linkEmb (k + 1) k zE.1.1.1 + push (wallCoord k) p.1, p.2) ∧
          v.1 = zE.2.proj ∧
          ∀ d : Fin n, if hd : (d : ℕ) < n - (j : ℕ) then
              IsLinkVector (X := X.toShape) x j zE.1.1 (moveFrame k v₀.2) ⟨d, hd⟩ (v.2 d)
            else v.2 d = 0 := by
  constructor
  · rintro ⟨⟨z, ⟨zW, hW, zE, hE, h1, -, -, h4⟩, hzq, hzv⟩, hd⟩
    obtain ⟨v₀, hv₀⟩ := exists_isFrameAt hsym hG (mem_image_of_mem bulkTriple hW)
    refine ⟨zW.1.1, v₀, hv₀, zE, hE, ?_, ?_, fun d => ?_⟩
    · rw [← hzq, h1]
      exact Prod.ext (add_comm _ _) rfl
    · rw [← hzv, h4]
    · have h := hd d
      split_ifs at h ⊢ with hdn
      · obtain ⟨zW', hW', zE', hE', g1, g2, g3, g4⟩ := h
        have hq := (congrArg Prod.fst (g1.symm.trans (hzq.symm.trans h1)) :)
        obtain ⟨hpW, hpE⟩ := (push_add_push_inj (wallCoord_injective k)
          (linkCoord_injective k.le_succ) (disjoint_range_wallCoord k)).1 hq
        have hp : zW'.1.1 = zW.1.1 :=
          Prod.ext hpW (congrArg Prod.snd (g1.symm.trans (hzq.symm.trans h1)) :)
        refine (isLinkVector_iff (X := X.toShape) hk x j zE.1.1 _ ⟨d, hdn⟩ _).2
          ⟨((zE.1.1, zE'.1.2), zE'.2), link_translate (X.isLink (Fin.last k) x) hE' hE hpE, rfl, ?_,
            zW'.2.snd, g3, ?_⟩
        · exact (congrArg (fun b => TotalSpace.snd b) g4 :).symm
        · rw [← bulk_vector hk hG hv₀ hW' hp]
          refine g2.trans (Prod.ext (add_comm _ _) ?_)
          simp
      · exact h
  · rintro ⟨p, v₀, hv₀, zE, hE, rfl, hv1, hd⟩
    refine ⟨?_, fun d => ?_⟩
    · obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)), zE.1.2.2 = slots k u :=
        ⟨_, (slots_unslots (show k + (n - (k + 1) + 1) = n by omega) _ fun i hi =>
          (((X.isLink (Fin.last k) x).2 j zE hE).1 i hi).2).symm⟩
      obtain ⟨zW, hW, hp, hsnd⟩ := bulk_exists hk hG hv₀ u
      refine ⟨(((linkEmb (k + 1) k zE.1.1.1 + push (wallCoord k) p.1, p.2),
        (push (wallCoord k) zW.1.2.1 + push (linkCoord (k + 1) k) zE.1.2.1, zW.1.2.2)), zE.2),
        ⟨zW, hW, zE, hE, ?_, rfl, hsnd ▸ hu, rfl⟩, rfl, hv1.symm⟩
      rw [hp]
      exact Prod.ext (add_comm _ _) rfl
    · have h := hd d
      split_ifs at h ⊢ with hdn
      · obtain ⟨zE', hE', hxE, hval, u, hu, he⟩ :=
          (isLinkVector_iff (X := X.toShape) hk x j zE.1.1 _ ⟨d, hdn⟩ _).1 h
        obtain ⟨zW, hW, hp, hsnd⟩ := bulk_exists hk hG hv₀ u
        refine ⟨zW, hW, zE', hE', ?_, ?_, hsnd ▸ hu, ?_⟩
        · rw [hp, hxE]
          exact Prod.ext (add_comm _ _) rfl
        · show v.2 d = _
          rw [he, ← hsnd, ← bulk_vector hk hG hv₀ hW hp]
          refine Prod.ext (add_comm _ _) ?_
          simp
        · refine TotalSpace.ext ?_ (heq_of_eq hval.symm)
          show v.1 = zE'.2.proj
          rw [hv1]
          have hz := link_translate (X.isLink (Fin.last k) x) hE hE' (by rw [hxE])
          obtain ⟨r', σ', -, hσ'⟩ := (X.isLink (Fin.last k) x).1.1 j
          obtain ⟨w, hw⟩ := exists_isFrameAt (hσ' 0).2.1 (hσ' 0).2.2 hE'
          exact (hw.proj_eq (hσ' 0).2.2 hz rfl).trans
            (hw.proj_eq (hσ' 0).2.2 hE' rfl).symm
      · exact h

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- **The strata of an encoded product** are the product of the strata of the encoded bordism of
the point datum with the link. -/
theorem strata_encode_product (hc : k + 1 ≤ n)
    {GW : Fin m → Set (FrGraph (n - (k + 1)) n a.len)}
    (hin : ∀ β, GraphInf.IsInwardFramed (GW β))
    (P : (pointShape n k).Tuple m K a.len) (Q : X.toShape.Tuple m K a.len)
    (hP : ∀ j β, P.1.2 j β = pointGraphs n k (GW β) j)
    (hQ : ∀ j β, Q.1.2 j β = phiGraphs X x (GW β) j) (β : Fin m) :
    strata (encodeFields hc Q) β =
      productStrata (X := X.toShape) x (strata (encodeFields hc P) β) := by
  have hk : k < n := hc
  have hPb : P.1.2 (Fin.last k).castSucc β = bulkTriple '' GW β :=
    (hP _ β).trans (pointGraphs_bulk_eq hc _)
  obtain ⟨r, σ, -, hσ⟩ := P.2.1 (Fin.last k).castSucc
  have hsym := (hσ β).2.1
  have hG := (hσ β).2.2
  rw [hPb] at hG
  have hcoord : ∀ z ∈ P.1.2 (Fin.last (k + 1)) β,
      (∃ v, z.1.1.1 = push (bulkCoord k) v) ∧ ∃ v, z.1.2.1 = push (bulkCoord k) v := fun z hz => by
    rw [hP, pointGraphs_last] at hz
    exact wallPart_coord hz
  have hwall : ∀ xl : WithDiscreteTopology (X.Label (Fin.last (k + 1))),
      xl = WithTopology.toTopology ⊥ x →
        Q.1.2 (Fin.last (k + 1)) β = moveTriple (k := k) xl '' P.1.2 (Fin.last (k + 1)) β := by
    rintro _ rfl
    rw [hQ, hP, phiGraphs_last, pointGraphs_last]
    exact (moveTriple_image_wallPart (hin β) _ _).symm
  have : Subsingleton ((pointShape n k).Label (Fin.last (k + 1))) :=
    inferInstanceAs (Subsingleton (PLift _))
  ext ⟨⟨⟨y, t⟩, s⟩, val⟩
  rw [mem_strata_encodeFields]
  constructor
  · rintro ⟨j, x', hv, hfr⟩
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
    swap
    · rw [hwall _ rfl, isFrameAt_moveTriple_iff hcoord] at hfr
      obtain ⟨hx, q₀, v₀, hfr₀, hq, hv₂⟩ := hfr
      obtain rfl : x' = x := congrArg WithTopology.ofTopology hx
      obtain ⟨hy, ht⟩ := Prod.ext_iff.1 hq
      obtain ⟨rfl, hs⟩ := Prod.ext_iff.1 ht
      refine Or.inl ⟨hv, (((q₀.1, q₀.2.1), s),
        (WithTopology.toTopology ⊥ ⟨Fin.last (k + 1), v₀.1.ofTopology⟩, v₀.2)),
        (mem_strata_encodeFields hc P β _).2 ⟨Fin.last (k + 1), v₀.1.ofTopology, rfl, ?_⟩,
        rfl, Prod.ext (Prod.ext (Prod.ext hy rfl) rfl) hv₂⟩
      have e : (q₀.1, q₀.2.1, stdToExt s) = q₀ := Prod.ext rfl (Prod.ext rfl hs)
      exact e ▸ hfr₀
    · rw [hQ, phiGraphs_castSucc, isFrameAt_linkProduct_iff hk hsym hG] at hfr
      obtain ⟨p, v₀, hfr₀, zE, hE, hq, hx, hd⟩ := hfr
      obtain ⟨hy, ht⟩ := Prod.ext_iff.1 hq
      obtain ⟨rfl, hs⟩ := Prod.ext_iff.1 ht
      refine Or.inr ⟨moveFactor k (((push (bulkCoord k) p.1, p.2.1), s),
        ((WithTopology.toTopology ⊥ ⟨(Fin.last k).castSucc, v₀.1.ofTopology⟩, v₀.2) :
          ConfigValue (pointShape n k))),
        ⟨_, ⟨(mem_strata_encodeFields hc P β _).2
          ⟨(Fin.last k).castSucc, v₀.1.ofTopology, rfl, ?_⟩, rfl⟩, rfl⟩, j, zE, hE, ?_, ?_, hd⟩
      · rw [hPb]
        have e : (push (bulkCoord k) p.1, p.2.1, stdToExt s) = (push (bulkCoord k) p.1, p.2) :=
          Prod.ext rfl (Prod.ext rfl hs)
        exact e ▸ hfr₀
      · refine Prod.ext (Prod.ext ?_ rfl) rfl
        show y = linkEmb (k + 1) k zE.1.1.1 + collarMove k (push (bulkCoord k) p.1)
        rw [collarMove_push]
        exact hy
      · rw [hv, ← (show x' = zE.2.proj.ofTopology from congrArg WithTopology.ofTopology hx)]
  · rintro (⟨hv, zS, hzS, hcod, hz⟩ | ⟨w, ⟨zS, ⟨hzS, hcod⟩, rfl⟩, j, zE, hE, hz, hv, hd⟩)
    · obtain ⟨jS, xS, hvS, hfr⟩ := (mem_strata_encodeFields hc P β zS).1 hzS
      obtain rfl : jS = Fin.last (k + 1) := Fin.ext ((codim_eq hvS).symm.trans hcod)
      obtain ⟨hp, hv₂⟩ := Prod.ext_iff.1 hz
      obtain ⟨hp, rfl⟩ := Prod.ext_iff.1 hp
      obtain ⟨hy, rfl⟩ := Prod.ext_iff.1 hp
      refine ⟨Fin.last (k + 1), x, hv, ?_⟩
      rw [hwall _ rfl, isFrameAt_moveTriple_iff hcoord]
      exact ⟨rfl, _, _, hfr, Prod.ext hy rfl, hv₂⟩
    · obtain ⟨jS, xS, hvS, hfr⟩ := (mem_strata_encodeFields hc P β zS).1 hzS
      obtain rfl : jS = (Fin.last k).castSucc := Fin.ext ((codim_eq hvS).symm.trans hcod)
      obtain ⟨hp, rfl⟩ := Prod.ext_iff.1 hz
      obtain ⟨hy, rfl⟩ := Prod.ext_iff.1 hp
      obtain ⟨w, hw⟩ : ∃ w, zS.1.1.1 = push (bulkCoord k) w := by
        obtain ⟨z, hzG, hzq, -⟩ := hfr.1
        rw [hPb] at hzG
        obtain ⟨zW, -, rfl⟩ := hzG
        exact ⟨zW.1.1.1, (congrArg Prod.fst hzq :).symm⟩
      rw [hw, hPb] at hfr
      refine ⟨j.castSucc, zE.2.proj.ofTopology, hv, ?_⟩
      rw [hQ, phiGraphs_castSucc, isFrameAt_linkProduct_iff hk hsym hG]
      refine ⟨(w, zS.1.1.2, stdToExt zS.1.2), _, hfr, zE, hE, Prod.ext ?_ rfl, rfl, hd⟩
      rw [hy]
      show linkEmb (k + 1) k zE.1.1.1 + collarMove k zS.1.1.1 = _
      rw [hw, collarMove_push]

/-- **Encoding commutes with the product with a link.** -/
theorem isProductConfig_encode (hc : k + 1 ≤ n)
    {GW : Fin m → Set (FrGraph (n - (k + 1)) n a.len)}
    (hin : ∀ β, GraphInf.IsInwardFramed (GW β))
    (P : (pointShape n k).Tuple m K a.len) (Q : X.toShape.Tuple m K a.len) (hI : Q.1.1 = P.1.1)
    (hP : ∀ j β, P.1.2 j β = pointGraphs n k (GW β) j)
    (hQ : ∀ j β, Q.1.2 j β = phiGraphs X x (GW β) j) :
    IsProductConfig (X := X.toShape) x (encodeFields hc P) (encodeFields hc Q) where
  intervals_eq := by
    show ((ParamGrid.ofIntSimplex (encodeTuple hc Q).1.1).pull _).toIntervalGrid =
      ((ParamGrid.ofIntSimplex (encodeTuple hc P).1.1).pull _).toIntervalGrid
    exact congrArg (fun I => ((ParamGrid.ofIntSimplex I).pull _).toIntervalGrid) hI
  strata_eq := strata_encode_product hc hin P Q hP hQ

open CategoryTheory CobordismLow.Local in
/-- The encoded bordisms of the point datum and of the product on the source. -/
theorem isProductConfig_encode_sourcePhi (hx : IsProductLabel X x) {d : Index n}
    {L : SimplexCategoryᵒᵖ} (p : ((sourceSub (n - (k + 1)) n).toDiagram.obj d).obj L) :
    IsProductConfig (X := X.toShape) x
      (encodeFields (a := L.unop) (X := (pointDatum n k X.length_le).toShape) X.length_le
        (((pointBordHom (c := k) X.length_le).app d).app L p))
      (encodeFields (a := L.unop) (X := X.toShape) X.length_le
        (((sourcePhi hx).app d).app L p)) :=
  isProductConfig_encode X.length_le (GW := p.1.1.1.2) p.1.2 _ _ rfl (fun _ _ => rfl)
    fun _ _ => rfl

end CobordismSingularities.Collar

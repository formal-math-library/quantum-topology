import Canon.Lemmas.CobordismSingularities.Structured.OfFramedLinks

/-!
# Structured links over discrete labels

Structured links over discrete spaces of labels with trivial bundles, whose walls inside the links
are the products in complementary coordinates, come from framed links, and from only one family of
them: a link is read off through the coordinate frame at its label.  In length at most one there
are no walls inside links, so there the condition on the walls is empty.

## Main results

* `CobordismSingularities.SingularityShape.IsLink.frameCylinder_coordinates`: a framed link read
  through the coordinate frame is itself.
* `CobordismSingularities.SingularityShape.existsUnique_toStructured_eq`: the framed links of
  given structured ones.
-/

open CategoryTheory Bundle HigherBord

namespace CobordismSingularities

variable {n k : ℕ}

/-- The box vector at which a frame is read determines the radial component and the frame of the
stratum. -/
private theorem linkDirection_inj {i : ℕ} (hi : i < n) {b b' : ℝ}
    {v v' : EuclideanSpace ℝ (Fin (n - (i + 1)))}
    (h : linkDirection n i b v = linkDirection n i b' v') : b = b' ∧ v = v' := by
  refine ⟨?_, PiLp.ext fun e => ?_⟩
  · simpa [linkDirection] using congrFun h ⟨i, hi⟩
  · have he := congrFun h ⟨i + 1 + e, by have := e.isLt; omega⟩
    have hlt : i < i + 1 + (e : ℕ) := by omega
    simpa [linkDirection, hlt, show i + 1 + (e : ℕ) - (i + 1) = e by omega] using he

/-- The coordinate frame of the trivial bundle at a label. -/
noncomputable def coordinateFrame (r : ℕ) {L : Type} (x : WithDiscreteTopology L) :
    OrthonormalFrameB r (StratumBundle.ofLabels r L).Fiber :=
  ⟨x, EuclideanSpace.basisFun (Fin r) ℝ⟩

namespace SingularityShape

/-- A framed link read through the coordinate frame at its label is itself. -/
theorem IsLink.frameCylinder_coordinates {X : SingularityShape n k} {i : Fin k}
    {x : X.Label i.succ} (h : X.IsLink i x) (j : Fin ((i : ℕ) + 1)) :
    X.toStructured.frameCylinder i (coordinateFrame _ (WithTopology.toTopology ⊥ x)) j =
      X.link i x j := by
  ext z
  constructor
  · rintro ⟨hbox, hl, b, v, hzv, zF, hF, hq, hv, h4⟩
    refine Set.mem_of_eq_of_mem ?_ (h.mem_of_time hF hbox hl)
    exact Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst hq :).symm rfl)
      (Prod.ext (congrArg Prod.snd hq :).symm (hzv.trans hv.symm))) h4.symm
  · intro hz
    obtain ⟨b, v, hzv⟩ := exists_eq_linkDirection fun d hd => ((h.2 j z hz).1 d hd).2
    exact ⟨((h.1.1 j).subset_box 0 hz :), fun d hd => ((h.2 j z hz).1 d hd).1, b, v, hzv, z,
      hz, rfl, hzv, rfl⟩

/-- Structured links over discrete labels with trivial bundles whose walls inside the links are
products are those of exactly one family of framed links. -/
theorem existsUnique_toStructured_eq (hk : k ≤ n) (L : Fin (k + 1) → Type)
    (link : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)),
      Set ((PointVector × (ℝ × (StratumBundle.ofLabels (n - ((i : ℕ) + 1)) (L i.succ)).Total)) ×
        (StratumBundle.ofLabels (n - (j : ℕ))
          (L (j.castLE (Nat.succ_le_succ i.isLt.le)))).Total))
    (linkWall : ∀ (i : Fin k) (i' : Fin (i : ℕ)) (_ : Fin ((i' : ℕ) + 1)),
      Set (((WithDiscreteTopology (L i.succ) × PointVector) × PointVector) × PointVector))
    (hfib : ∀ (i : Fin k) (x : WithDiscreteTopology (L i.succ)),
      StructuredShape.IsLinkFibre
        ⟨fun j => StratumBundle.ofLabels (n - (j : ℕ)) (L j), link, linkWall⟩ i
        (coordinateFrame _ x))
    (hw : ∀ i i' j, ∀ w ∈ linkWall i i' j, w.2 = productPoint i i' w.1.1.2 w.1.2) :
    ∃! F : ∀ (i : Fin k) (_ : L i.succ) (j : Fin ((i : ℕ) + 1)),
        Set (StratumGraph n j (L (j.castLE (Nat.succ_le_succ i.isLt.le))) 0),
      (∀ i x, SingularityShape.IsLink (⟨L, F⟩ : SingularityShape n k) i x) ∧
        SingularityShape.toStructured (⟨L, F⟩ : SingularityShape n k) =
          (⟨fun j => StratumBundle.ofLabels (n - (j : ℕ)) (L j), link, linkWall⟩ :
            StructuredShape n k) := by
  let S : StructuredShape n k :=
    ⟨fun j => StratumBundle.ofLabels (n - (j : ℕ)) (L j), link, linkWall⟩
  let F : SingularityShape n k :=
    ⟨L, fun i x j => S.frameCylinder i (coordinateFrame _ (WithTopology.toTopology ⊥ x)) j⟩
  -- the frame-free form of the fibres read through the coordinate frames
  have hlink : ∀ i j, F.toStructured.link i j = link i j := by
    intro i j
    ext q
    constructor
    · rintro ⟨z, ⟨-, -, b, v, hzv, hz⟩, he, hb, hval⟩
      obtain ⟨hb', hv'⟩ :=
        linkDirection_inj (Nat.lt_of_lt_of_le i.isLt hk) (hb.symm.trans hzv)
      refine Set.mem_of_eq_of_mem ?_ hz
      exact Prod.ext (Prod.ext he.symm (Prod.ext hb'
        (TotalSpace.ext rfl (heq_of_eq hv')))) hval.symm
    · intro hq
      obtain ⟨q₀, hbox, hl⟩ := exists_linkTime n i
      exact ⟨(((q.1.1.1, q₀), (q.1.1.2, linkDirection n i q.1.2.1 q.1.2.2.snd)), q.2),
        ⟨hbox, hl, q.1.2.1, q.1.2.2.snd, rfl, hq⟩, rfl, rfl, rfl⟩
  -- the walls read through them are the products
  have hwalls : ∀ (i : Fin k) (x : WithDiscreteTopology (L i.succ)) (i' : Fin (i : ℕ))
      (j : Fin ((i' : ℕ) + 1)),
      S.frameWalls i (coordinateFrame _ x) i' j =
        (F.truncate i i.isLt.le).productWalls
          (fun a (_ : Fin 1) => F.link i x.ofTopology a) i' j 0 := by
    intro i x i' j
    obtain ⟨ι, hW, -⟩ := (hfib i x).2.2.1 i' j 0
    have hD : (S.truncate i i.isLt.le).wallDomain i' j
        (S.frameCylinder i (coordinateFrame _ x) i'.succ) =
        (F.truncate i i.isLt.le).toStructured.wallDomain i' j (F.link i x.ofTopology i'.succ) := by
      ext p
      have e := hlink (i'.castLE i.isLt.le) j
      constructor
      · rintro ⟨zS, hS, zE, hE, h⟩
        exact ⟨zS, hS, zE, (Set.ext_iff.1 e zE).2 hE, h⟩
      · rintro ⟨zS, hS, zE, hE, h⟩
        exact ⟨zS, hS, zE, (Set.ext_iff.1 e zE).1 hE, h⟩
    have hW' : S.frameWalls i (coordinateFrame _ x) i' j = (fun p => (p, ι p)) ''
        (S.truncate i i.isLt.le).wallDomain i' j
          (S.frameCylinder i (coordinateFrame _ x) i'.succ) := hW
    have hprod : ∀ p ∈ (S.truncate i i.isLt.le).wallDomain i' j
        (S.frameCylinder i (coordinateFrame _ x) i'.succ),
        ι p = productPoint i i' (p.1.1.1, p.1.2.1) p.2 := by
      intro p hp
      have hmem : (p, ι p) ∈ S.frameWalls i (coordinateFrame _ x) i' j :=
        (Set.ext_iff.1 hW' _).2 ⟨p, hp, rfl⟩
      exact hw i i' j _ hmem.2.2
    exact (hW'.trans (Set.image_congr
      (g := fun p : FamilyVector n 0 × PointVector =>
        (p, productPoint i i' (p.1.1.1, p.1.2.1) p.2))
      fun p hp => congrArg (Prod.mk p) (hprod p hp))).trans
      (congrArg (Set.image _) hD)
  have hwall : ∀ i i' j, F.toStructured.linkWall i i' j = linkWall i i' j := by
    intro i i' j
    ext w
    constructor
    · rintro ⟨zS, hS, hqS, zE, hE, hqE, hp⟩
      obtain ⟨-, -, b, v, hbv, -⟩ := id hE
      have hm : (((zS.1, w.1.2), w.2) : WallGraph n 0) ∈
          S.frameWalls i (coordinateFrame _ w.1.1.1) i' j := by
        refine (Set.ext_iff.1 (hwalls i w.1.1.1 i' j) _).2 ?_
        refine mem_productWalls.2 ⟨⟨zS, hS, (((zE.1.1.1, zE.1.2.1), (b, ⟨zS.2.proj, v⟩)), zE.2),
          ⟨zE, hE, rfl, hbv, rfl⟩, rfl, Prod.ext rfl hqE.symm⟩, ?_⟩
        rw [hp, ← hqS]
      have h := hm.2.2
      refine Set.mem_of_eq_of_mem ?_ h
      exact Prod.ext (Prod.ext (Prod.ext rfl hqS.symm) rfl) rfl
    · intro hw'
      obtain ⟨q₀, hbox, hl⟩ := exists_linkTime n i
      have hm : (((((w.1.1.2.1, q₀), (w.1.1.2.2, 0)), w.1.2), w.2) : WallGraph n 0) ∈
          S.frameWalls i (coordinateFrame _ w.1.1.1) i' j :=
        ⟨hbox, fun d hd => ⟨hl d hd, rfl⟩, hw'⟩
      obtain ⟨⟨zS, hS, zE, ⟨zF, hF, hqF, -, -⟩, hproj, hp⟩, hp2⟩ :=
        mem_productWalls.1 ((Set.ext_iff.1 (hwalls i w.1.1.1 i' j) _).1 hm)
      rw [hproj] at hF
      refine ⟨zS, hS, ?_, zF, hF, hqF.trans (congrArg Prod.snd hp :).symm, hp2⟩
      exact (congrArg (fun p => (p.1.1.1, p.1.2.1)) hp :).symm
  have heq : F.toStructured = S := by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · exact funext fun i => funext fun j => hlink i j
    · exact funext fun i => funext fun i' => funext fun j => hwall i i' j
  refine ⟨F.2, ⟨fun i x => ?_, heq⟩, fun G ⟨hG, hGS⟩ => ?_⟩
  · obtain ⟨hS, hsupp, -, hcol, -⟩ := hfib i (WithTopology.toTopology ⊥ x)
    refine ⟨⟨hS, hsupp, fun a b β => ?_⟩, fun j z hz => ⟨fun d hd => ⟨hz.2.1 d hd, ?_⟩, ?_⟩⟩
    · obtain ⟨ε, hc, hpos, hε⟩ := hcol a b β
      refine ⟨ε, hc, hpos, fun z hz => (hε z hz).trans ?_⟩
      obtain rfl : β = 0 := Fin.fin_one_eq_zero β
      have hcone := Set.ext_iff.1 (congrArg ((S.truncate i i.isLt.le).coneGraph a b
        (S.frameCylinder i (coordinateFrame _ (WithTopology.toTopology ⊥ x)) a.succ))
        (hwalls i (WithTopology.toTopology ⊥ x) a b)) z
      refine hcone.trans ?_
      refine Iff.trans ?_ (Set.ext_iff.1 (coneGraph_productWalls
        (X := F.truncate i i.isLt.le) (G := fun c (_ : Fin 1) => F.link i x c) a b 0) z)
      have e : (F.truncate i i.isLt.le).toStructured.link a b =
          (S.truncate i i.isLt.le).link a b := hlink (a.castLE i.isLt.le) b
      constructor
      · rintro ⟨zS, hS', zE, hE, h⟩
        exact ⟨zS, hS', zE, (Set.ext_iff.1 e zE).2 hE, h⟩
      · rintro ⟨zS, hS', zE, hE, h⟩
        exact ⟨zS, hS', zE, (Set.ext_iff.1 e zE).1 hE, h⟩
    · obtain ⟨-, -, b, v, hzv, -⟩ := hz
      rw [hzv]
      exact linkDirection_of_lt i b v hd
    · intro t ht hbox
      exact ⟨hbox, fun d hd => (ht d hd).trans (hz.2.1 d hd), hz.2.2⟩
  · funext i x j
    show G i x j = S.frameCylinder i (coordinateFrame _ (WithTopology.toTopology ⊥ x)) j
    refine ((hG i x).frameCylinder_coordinates j).symm.trans ?_
    have e : (SingularityShape.toStructured (⟨L, G⟩ : SingularityShape n k)).link i j = link i j :=
      congrFun (congrFun (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj hGS).2) :) i) j
    ext z
    constructor
    · rintro ⟨hbox, hl, b, v, hzv, hz⟩
      exact ⟨hbox, hl, b, v, hzv, (Set.ext_iff.1 e _).1 hz⟩
    · rintro ⟨hbox, hl, b, v, hzv, hz⟩
      exact ⟨hbox, hl, b, v, hzv, (Set.ext_iff.1 e _).2 hz⟩

end SingularityShape

end CobordismSingularities

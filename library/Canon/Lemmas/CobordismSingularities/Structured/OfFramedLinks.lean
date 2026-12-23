import Canon.Lemmas.CobordismSingularities.Structured.NegPointLink
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedWalls
import Canon.Lemmas.CobordismSingularities.Structured.RelabelledFrames

/-!
# Framed links as links of structured data

A link of a framed shape read through an orthonormal frame of its trivial bundle is that link with
its frame turned and the product walls.  Over the discrete space of labels the links form bundles,
one common width serving at every frame over a label.  The same holds with the frames of each
codimension moved by an isometry.

## Main results

* `CobordismSingularities.SingularityShape.isLinkFibre_toStructured`: the framed links read
  through any frame are fibres of links.
* `CobordismSingularities.SingularityShape.isLinkBundle_toStructured`: they form bundles.
* `CobordismSingularities.SingularityShape.isLinkFibre_toStructured_relabelled`,
  `CobordismSingularities.SingularityShape.isLinkBundle_toStructured_relabelled`: the same for the
  shape read in moved frames.
* `CobordismSingularities.SingularityShape.isLinkFibre_toStructured_negPointLink`,
  `CobordismSingularities.SingularityShape.isLinkBundle_toStructured_negPointLink`: the same for the
  shape with reflected links of codimension one.
-/

open CategoryTheory Bundle HigherBord

open scoped ContDiff Topology

namespace CobordismSingularities

section Fibres

variable {n k : ℕ} {X : SingularityShape n k}

/-- A box vector without looped components is one at which frames of links are read. -/
theorem exists_eq_linkDirection {i : ℕ} {w : Fin n → ℝ}
    (hw : ∀ d : Fin n, (d : ℕ) < i → w d = 0) :
    ∃ b v, w = linkDirection n i b v := by
  refine ⟨if h : i < n then w ⟨i, h⟩ else 0,
    WithLp.toLp 2 fun e => w ⟨i + 1 + e, by have := e.isLt; omega⟩, funext fun d => ?_⟩
  unfold linkDirection
  split_ifs with h1 h2 h3
  · exact congrArg w (Fin.ext (show (d : ℕ) = i + 1 + ((d : ℕ) - (i + 1)) by omega))
  · exact congrArg w (Fin.ext h2)
  · exact absurd (h2 ▸ d.isLt) h3
  · exact hw d (by omega)

/-- Reading frames at the box vectors is continuous. -/
theorem continuous_linkDirection (n i : ℕ) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (n - (i + 1))) =>
      linkDirection n i p.1 p.2 := by
  refine continuous_pi fun d => ?_
  unfold linkDirection
  split_ifs
  · exact (PiLp.continuous_apply 2 _ _).comp continuous_snd
  · exact continuous_fst
  · exact continuous_const

/-- A linear automorphism of the box vectors that turns the frame of the stratum beneath a link
and keeps the other components. -/
theorem exists_boxRotation (n i : ℕ) (A : EuclideanSpace ℝ (Fin (n - (i + 1))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (n - (i + 1)))) :
    ∃ T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
      (∀ w, ∀ d : Fin n, (d : ℕ) ≤ i → T w d = w d) ∧
      ∀ b v, T (linkDirection n i b v) = linkDirection n i b (A v) := by
  let tail : (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n - (i + 1))) := fun w =>
    WithLp.toLp 2 fun e => w ⟨i + 1 + e, by have := e.isLt; omega⟩
  let f :
    (EuclideanSpace ℝ (Fin (n - (i + 1))) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (n - (i + 1)))) →
      (Fin n → ℝ) → Fin n → ℝ := fun B w d =>
    if h : i < (d : ℕ) then B (tail w) ⟨(d : ℕ) - (i + 1), by omega⟩ else w d
  have htail : ∀ B w, tail (f B w) = B (tail w) := fun B w => by
    ext e
    show f B w ⟨i + 1 + e, _⟩ = _
    simp only [f, dif_pos (show i < i + 1 + (e : ℕ) by omega)]
    exact congrArg _ (Fin.ext (show i + 1 + (e : ℕ) - (i + 1) = e by omega))
  have hinv : ∀ B C, (∀ v, C (B v) = v) → ∀ w, f C (f B w) = w := fun B C hBC w =>
      funext fun d => by
    by_cases h : i < (d : ℕ)
    · rw [show f C (f B w) d = C (tail (f B w)) ⟨(d : ℕ) - (i + 1), by omega⟩ from dif_pos h,
        htail, hBC]
      exact congrArg w (Fin.ext (show i + 1 + ((d : ℕ) - (i + 1)) = d by omega))
    · exact (dif_neg h).trans (dif_neg h)
  have hlin : ∀ B, (∀ v w, f B (v + w) = f B v + f B w) ∧
      ∀ (t : ℝ) w, f B (t • w) = t • f B w := by
    refine fun B => ⟨fun v w => funext fun d => ?_, fun t w => funext fun d => ?_⟩
    · have e : tail (v + w) = tail v + tail w := rfl
      simp only [f, Pi.add_apply, e, map_add, PiLp.add_apply]
      split <;> rfl
    · have e : tail (t • w) = t • tail w := rfl
      simp only [f, Pi.smul_apply, e, map_smul, PiLp.smul_apply]
      split <;> rfl
  refine ⟨({ toFun := f A
             invFun := f A.symm
             left_inv := hinv A A.symm A.symm_apply_apply
             right_inv := hinv A.symm A A.apply_symm_apply
             map_add' := (hlin A).1
             map_smul' := (hlin A).2 } :
          (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)).toContinuousLinearEquiv,
    fun w d hd => dif_neg (by omega), fun b v => funext fun d => ?_⟩
  show f A (linkDirection n i b v) d = _
  have e : tail (linkDirection n i b v) = v := by
    ext e
    show linkDirection n i b v ⟨i + 1 + e, _⟩ = v e
    rw [linkDirection, dif_pos (show i < i + 1 + (e : ℕ) by omega)]
    exact congrArg _ (Fin.ext (show i + 1 + (e : ℕ) - (i + 1) = e by omega))
  simp only [f, e]
  rw [linkDirection, linkDirection]
  split <;> rfl

/-- Where a bundle's frame is turned the product with the cones is turned. -/
theorem SingularityShape.coneGraph_boxMap {l : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (i : Fin k) (j : Fin ((i : ℕ) + 1)) (G : Set (X.Graph i.succ l)) :
    X.coneGraph i j ((fun z : X.Graph i.succ l =>
        (((z.1.1, (z.1.2.1, T z.1.2.2)), z.2) : X.Graph i.succ l)) ⁻¹' G) =
      (fun z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l =>
        (((z.1.1, (z.1.2.1, T z.1.2.2)), z.2) :
          X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l)) ⁻¹' X.coneGraph i j G := by
  ext z
  constructor
  · rintro ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    exact ⟨_, hS, zE, hE, a, b, ha, h1,
      Prod.ext (congrArg (fun x => x.1) h2 :) (congrArg (fun x => T x.2) h2 :), h3, h4⟩
  · rintro ⟨zS, hS, zE, hE, a, b, ha, h1, h2, h3, h4⟩
    refine ⟨((zS.1.1, (zS.1.2.1, T.symm zS.1.2.2)), zS.2), ?_, zE, hE, a, b, ha, h1,
      Prod.ext (congrArg (fun x => x.1) h2 :) ?_, h3, h4⟩
    · show ((zS.1.1, (zS.1.2.1, T (T.symm zS.1.2.2))), zS.2) ∈ G
      rw [T.apply_symm_apply]
      exact hS
    · exact (T.symm_apply_apply _).symm.trans (congrArg (fun x => T.symm x.2) h2 :)

variable {i : Fin k} {j : Fin ((i : ℕ) + 1)}

/-- At a radial component and a vector of the stratum a link has one image. -/
theorem SingularityShape.toStructured_link_unique (hX : ∀ i x, X.IsLink i x)
    {q : (PointVector × (ℝ × (X.toStructured.bundle i.succ).Total))}
    {v v' : (X.toStructured.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total}
    (hv : (q, v) ∈ X.toStructured.link i j) (hv' : (q, v') ∈ X.toStructured.link i j) :
    v = v' := by
  obtain ⟨z, hz, he, hb, rfl⟩ := hv
  obtain ⟨z', hz', he', hb', rfl⟩ := hv'
  have hbox := ((hX i q.2.2.proj.ofTopology).1.1 j).subset_box 0 hz
  have hm := (hX i q.2.2.proj.ofTopology).mem_of_time hz' hbox fun d hd =>
    (((hX i q.2.2.proj.ofTopology).2 j z hz).1 d hd).1
  have := ((hX i q.2.2.proj.ofTopology).1.1 j).eq_of_fst (β := 0) hz hm (Prod.ext
    (Prod.ext (congrArg Prod.fst (he.trans he'.symm) :) rfl)
    (Prod.ext (congrArg Prod.snd (he.trans he'.symm) :) (hb.trans hb'.symm)))
  exact congrArg (fun y => y.2) this

/-- A point and vector of a link, with the frame of the stratum beneath, in frame-free form. -/
theorem SingularityShape.exists_mem_toStructured_link (hX : ∀ i x, X.IsLink i x)
    {x : X.Label i.succ} {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) 0}
    (hz : z ∈ X.link i x j) :
    ∃ zE ∈ X.toStructured.link i j, zE.1.1 = (z.1.1.1, z.1.2.1) ∧
      zE.1.2.2.proj = WithTopology.toTopology ⊥ x := by
  obtain ⟨b, v, hbv⟩ :=
    exists_eq_linkDirection fun d hd => (((hX i x).2 j z hz).1 d hd).2
  exact ⟨(((z.1.1.1, z.1.2.1), (b, ⟨WithTopology.toTopology ⊥ x, v⟩)), z.2),
    ⟨z, hz, rfl, hbv, rfl⟩, rfl, rfl⟩

/-- A fibre of the structured shape read through a frame is the link, its frame turned, with
the product walls; its strata are products with the cones up to one width at all times. -/
theorem SingularityShape.exists_frameTuple (hX : ∀ i x, X.IsLink i x) (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.toStructured.bundle i.succ).Fiber) :
    ∃ (G : ∀ j : Fin ((i : ℕ) + 1), Fin 1 → Set ((X.truncate i i.isLt.le).Graph j 0)),
      ((∀ j : Fin ((i : ℕ) + 1), IsStratum (K := fun d => (morphismIndex n i d).len)
          ((i : ℕ) - (j : ℕ)) (linkIntervals n i) (G j)) ∧
        (X.truncate i i.isLt.le).HasCones (K := fun d => (morphismIndex n i d).len)
          (linkIntervals n i) G) ∧
      (∀ j β, X.toStructured.frameCylinder i α j = G j β) ∧
      (∀ i' j β, X.toStructured.frameWalls i α i' j =
        (X.truncate i i.isLt.le).productWalls G i' j β) ∧
      ∀ (a : Fin (i : ℕ)) (b : Fin ((a : ℕ) + 1)) (q : (Fin n → ℝ) × ExtSimplex 0),
        q ∈ boxFamily (linkIntervals n i) → (∀ d : Fin n, (d : ℕ) < i → q.1 d = 1 / 2) →
        ∀ ε : (Fin n → ℝ) × ExtSimplex 0 → ℝ,
          (∀ z : X.Graph ((b.castLE (Nat.succ_le_succ a.isLt.le)).castLE
              (Nat.succ_le_succ i.isLt.le)) 0,
            z.1.1.1 (radialCoord i a) < ε z.1.1.2 →
              (z ∈ X.link i α.proj.ofTopology (b.castLE (Nat.succ_le_succ a.isLt.le)) ↔
                z ∈ (X.truncate i i.isLt.le).coneGraph a b
                  (X.link i α.proj.ofTopology a.succ))) →
          ∀ z : (X.truncate i i.isLt.le).Graph (b.castLE (Nat.succ_le_succ a.isLt.le)) 0,
            z.1.1.1 (radialCoord i a) < ε q →
              (z ∈ G (b.castLE (Nat.succ_le_succ a.isLt.le)) 0 ↔
                z ∈ (X.truncate i i.isLt.le).coneGraph a b (G a.succ 0)) := by
  obtain ⟨T, hT, hTA⟩ := exists_boxRotation n i α.basis.repr.symm
  let Φ : ∀ j : Fin ((i : ℕ) + 1), (X.truncate i i.isLt.le).Graph j 0 →
      (X.truncate i i.isLt.le).Graph j 0 := fun j z => ((z.1.1, (z.1.2.1, T z.1.2.2)), z.2)
  let x := α.proj.ofTopology
  have hL := hX i x
  -- the looped components are not moved
  have hlow : ∀ w : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < i → T w d = 0) ↔
      ∀ d : Fin n, (d : ℕ) < i → w d = 0 := fun w =>
    forall_congr' fun d => ⟨fun h hd => (hT w d hd.le).symm.trans (h hd),
      fun h hd => (hT w d hd.le).trans (h hd)⟩
  have hcyl : ∀ j : Fin ((i : ℕ) + 1), X.toStructured.frameCylinder i α j =
      Φ j ⁻¹' X.link i x j := by
    intro j
    ext z
    constructor
    · rintro ⟨hbox, hl, b, v, hzv, zF, hF, hq, hv, h4⟩
      have hm := hL.mem_of_time hF hbox hl
      have e : Φ j z = ((((zF.1.1.1, z.1.1.2), zF.1.2), zF.2) :
          (X.truncate i i.isLt.le).Graph j 0) :=
        Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst hq :).symm rfl)
          (Prod.ext (congrArg Prod.snd hq :).symm
            (((congrArg T hzv).trans (hTA b v)).trans hv.symm))) h4.symm
      show Φ j z ∈ X.link i x j
      rw [e]
      exact hm
    · intro hz
      have hl := (hL.2 j _ hz).1
      obtain ⟨b, v, hzv⟩ := exists_eq_linkDirection
        ((hlow z.1.2.2).1 fun d hd => (hl d hd).2)
      exact ⟨((hL.1.1 j).subset_box 0 (show Φ j z ∈ X.link i x j from hz) :),
        fun d hd => (hl d hd).1,
        b, v, hzv, Φ j z, hz, rfl,
        (congrArg T hzv).trans (hTA b v), rfl⟩
  refine ⟨fun j _ => Φ j ⁻¹' X.link i x j,
    ⟨fun j => ?_, fun j _ z hz p hp => ?_, fun a b _ => ?_⟩,
    fun j _ => hcyl j, fun i' j _ => ?_, fun a b q hq hql ε hcol z hz => ?_⟩
  · refine (hL.1.1 j).rotateTimes T fun _ z hz w hw => ?_
    have hl : ∀ d : Fin n, (d : ℕ) < i → z.1.2.2 d = 0 := fun d hd => ((hL.2 j z hz).1 d hd).2
    have hw' : ∀ d : Fin n, (d : ℕ) < i → w d = 0 := by
      rcases hw with rfl | rfl
      · exact (hlow _).2 hl
      · exact (hlow _).1 fun d hd => by rw [T.apply_symm_apply]; exact hl d hd
    obtain ⟨v, hv⟩ := hL.exists_mem_vector hz w hw'
    exact ⟨_, hv⟩
  · exact hL.1.2.1 j 0 (Φ j z) hz p hp
  · obtain ⟨ε, hc, hpos, hcol⟩ := hL.1.2.2 a b 0
    refine ⟨ε, hc, hpos, fun z hz => ?_⟩
    show Φ _ z ∈ X.link i x _ ↔ z ∈ (X.truncate i i.isLt.le).coneGraph a b
      (Φ a.succ ⁻¹' X.link i x a.succ)
    exact (hcol (Φ _ z) hz).trans
      (Set.ext_iff.1 (SingularityShape.coneGraph_boxMap T a b _) z).symm
  · -- the walls inside the fibre are the products
    ext w
    constructor
    · rintro ⟨hbox, hl, zS, hS, hq, zE, hE, hq', hp⟩
      obtain ⟨v, hv⟩ := hL.exists_mem_vector (hL.mem_of_time hS hbox fun d hd => (hl d hd).1)
        (T w.1.1.2.2) ((hlow _).2 fun d hd => (hl d hd).2)
      obtain ⟨zE', hE', hb, hproj⟩ := SingularityShape.exists_mem_toStructured_link hX hE
      refine ⟨w.1,
        ⟨((w.1.1, ⟨zS.2.proj, v⟩) : (X.truncate i i.isLt.le).Graph i'.succ 0), ?_,
        zE', hE', hproj, Prod.ext rfl ((hb.trans hq').symm)⟩, Prod.ext rfl hp.symm⟩
      have e : Φ i'.succ (w.1.1, ⟨zS.2.proj, v⟩) =
          ((((zS.1.1.1, w.1.1.1.2), (zS.1.2.1, T w.1.1.2.2)), ⟨zS.2.proj, v⟩) :
            (X.truncate i i.isLt.le).Graph i'.succ 0) :=
        Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst hq :).symm rfl)
          (Prod.ext (congrArg Prod.snd hq :).symm rfl)) rfl
      show Φ i'.succ _ ∈ X.link i x i'.succ
      rw [e]
      exact hv
    · rintro ⟨q, ⟨zS, hS, zE, ⟨zF, hF, hq, -, -⟩, hproj, rfl⟩, rfl⟩
      have hl := (hL.2 _ _ hS).1
      refine ⟨((hL.1.1 _).subset_box 0 (show Φ _ zS ∈ X.link i x _ from hS) :),
        fun d hd => ⟨(hl d hd).1,
        (hlow zS.1.2.2).1 (fun d hd => (hl d hd).2) d hd⟩, Φ _ zS, hS, rfl, zF, ?_, hq, rfl⟩
      rw [hproj] at hF
      exact hF
  · -- the width does not depend on the time
    let A := X.link i x (b.castLE (Nat.succ_le_succ a.isLt.le))
    let B := (X.truncate i i.isLt.le).coneGraph a b (X.link i x a.succ)
    have hA : ∀ y ∈ A, ∀ q', q' ∈ boxFamily (linkIntervals n i) →
        (∀ d : Fin n, (d : ℕ) < i → q'.1 d = 1 / 2) →
        ((((y.1.1.1, q'), y.1.2), y.2) :
          (X.truncate i i.isLt.le).Graph (b.castLE (Nat.succ_le_succ a.isLt.le)) 0) ∈ A :=
      fun y hy q' => hL.mem_of_time hy
    have hB : ∀ y ∈ B, ∀ q', q' ∈ boxFamily (linkIntervals n i) →
        (∀ d : Fin n, (d : ℕ) < i → q'.1 d = 1 / 2) →
        ((((y.1.1.1, q'), y.1.2), y.2) :
          (X.truncate i i.isLt.le).Graph (b.castLE (Nat.succ_le_succ a.isLt.le)) 0) ∈ B := by
      rintro y ⟨zS, hS, zE, hE, r, s, hr, h1, h2, h3, h4⟩ q' hq' hl'
      exact ⟨_, hL.mem_of_time hS hq' hl', zE, hE, r, s, hr,
        Prod.ext (congrArg (fun p => p.1) h1 :) rfl, h2, h3, h4⟩
    refine Iff.trans (show Φ _ z ∈ A ↔ Φ _ z ∈ B from ?_)
      (Set.ext_iff.1 (SingularityShape.coneGraph_boxMap T a b _) z).symm
    let y := Φ _ z
    let y' : (X.truncate i i.isLt.le).Graph (b.castLE (Nat.succ_le_succ a.isLt.le)) 0 :=
      (((y.1.1.1, q), y.1.2), y.2)
    have hy' : y' ∈ A ↔ y' ∈ B := hcol y' hz
    constructor
    · intro h
      exact hB y' (hy'.1 (hA y h q hq hql)) _ ((hL.1.1 _).subset_box 0 (show y ∈ A from h) :)
        fun d hd => ((hL.2 _ _ h).1 d hd).1
    · intro h
      obtain ⟨zS, hS, zE, hE, r, s, hr, h1, -⟩ := id h
      have ht : y.1.1.2 = zS.1.1.2 := congrArg (fun p => p.2) h1
      exact hA y' (hy'.2 (hB y h q hq hql)) _ (ht ▸ (hL.1.1 _).subset_box 0 hS)
        fun d hd => ht ▸ ((hL.2 _ _ hS).1 d hd).1

/-- Framed links read through any frame are fibres of links. -/
theorem SingularityShape.isLinkFibre_toStructured (hX : ∀ i x, X.IsLink i x) (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.toStructured.bundle i.succ).Fiber) :
    X.toStructured.IsLinkFibre i α := by
  obtain ⟨G, hG, hcyl, hw, -⟩ := SingularityShape.exists_frameTuple hX i α
  have h := SingularityShape.isStratified_productWalls_of_hasCones
    (fun a y => hX (a.castLE i.isLt.le) y) hG.1 hG.2
  show StructuredShape.IsStratified _ _ (fun j _ => X.toStructured.frameCylinder i α j)
    fun i' j _ => X.toStructured.frameWalls i α i' j
  rw [show (fun j (_ : Fin 1) => X.toStructured.frameCylinder i α j) = G from
      funext fun j => funext fun β => hcyl j β,
    show (fun i' j (_ : Fin 1) => X.toStructured.frameWalls i α i' j) =
      (X.truncate i i.isLt.le).productWalls G from
      funext fun i' => funext fun j => funext fun β => hw i' j β]
  exact h

/-- The framed links form bundles over the discrete spaces of labels. -/
theorem SingularityShape.isLinkBundle_toStructured (hX : ∀ i x, X.IsLink i x) (i : Fin k) :
    X.toStructured.IsLinkBundle i := by
  obtain ⟨q₀, hq₀, hl₀⟩ := exists_linkTime n i
  have : DiscreteTopology (X.toStructured.bundle i.succ).Base :=
    inferInstanceAs (DiscreteTopology (WithDiscreteTopology (X.Label i.succ)))
  have hsnd : Continuous fun t : (X.toStructured.bundle i.succ).Total =>
      (t.snd : EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1)))) :=
    continuous_snd.comp (Bundle.Trivial.homeomorphProd (WithDiscreteTopology (X.Label i.succ))
      (EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1))))).continuous
  refine ⟨fun j => ?_, fun i' j => ⟨fun q => productPoint i i' q.1.2 q.2, ?_, ?_⟩,
    fun i' j w₀ hw₀ => ?_, fun x₀ => ?_⟩
  · -- the images are continuous on the union over the labels
    choose F hF using fun q : ↥(Prod.fst '' X.toStructured.link i j) => q.2
    refine ⟨fun q => (F q).2, continuous_iff_continuousAt.2 fun q₁ => ?_, ?_⟩
    · let x := q₁.1.2.2.proj
      obtain ⟨r, σ, -, hσ⟩ := (hX i x.ofTopology).1.1 j
      obtain ⟨-, -, Fσ, hFσ, -, hG⟩ := hσ 0
      change X.link i x.ofTopology j = _ at hG
      let D : Set ↥(Prod.fst '' X.toStructured.link i j) := {q | q.1.2.2.proj = x}
      have hD : IsOpen D := (isOpen_discrete {x}).preimage ((FiberBundle.continuous_proj _ _).comp
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
      let φ : ↥(Prod.fst '' X.toStructured.link i j) →
          Total r n 0 × ((Fin r → ℝ) × (Fin n → ℝ)) := fun q =>
        (((fun p : Fin r => q.1.1.1 p), q₀), ((fun p : Fin r => q.1.1.2 p),
          linkDirection n i q.1.2.1 q.1.2.2.snd))
      have hmem : ∀ q ∈ D, ∃ h : φ q ∈ cornerBundle (σ 0).M (i - (j : ℕ)),
          (F q).2 = Fσ ⟨φ q, h⟩ := by
        intro q hq
        obtain ⟨⟨z, hz, he, hb, hval⟩, hfst⟩ := hF q
        rw [hfst] at hz he hb
        have hq' : q.1.2.2.proj = x := hq
        rw [hq'] at hz
        have hm := (hX i x.ofTopology).mem_of_time hz hq₀ hl₀
        rw [hG] at hm
        obtain ⟨c, hc⟩ := hm
        have e1 : extendZero r c.1.1.1 = q.1.1.1 :=
          (congrArg (fun y => y.1.1.1) hc :).trans (congrArg Prod.fst he :)
        have e2 : extendZero r c.1.2.1 = q.1.1.2 :=
          (congrArg (fun y => y.1.2.1) hc :).trans (congrArg Prod.snd he :)
        have hcq : c.1 = φ q := by
          refine Prod.ext (Prod.ext (funext fun p => ?_) ?_) (Prod.ext (funext fun p => ?_) ?_)
          · show c.1.1.1 p = q.1.1.1 p
            rw [← e1]
            simp [extendZero]
          · exact (congrArg (fun y => y.1.1.2) hc :)
          · show c.1.2.1 p = q.1.1.2 p
            rw [← e2]
            simp [extendZero]
          · exact (congrArg (fun y => y.1.2.2) hc :).trans hb
        refine ⟨hcq ▸ c.2, ?_⟩
        rw [← hval]
        exact ((congrArg Prod.snd hc :).symm).trans (congrArg Fσ (Subtype.ext hcq))
      have hφ : Continuous φ := by
        refine Continuous.prodMk (Continuous.prodMk ?_ continuous_const) (Continuous.prodMk ?_ ?_)
        · exact continuous_pi fun p => (continuous_apply (p : ℕ)).comp
            (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
        · exact continuous_pi fun p => (continuous_apply (p : ℕ)).comp
            (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
        · exact (continuous_linkDirection n i).comp
            ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
              (hsnd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
      refine ContinuousOn.continuousAt ?_ (hD.mem_nhds rfl)
      rw [continuousOn_iff_continuous_domRestrict]
      have e : D.domRestrict (fun q => (F q).2) = fun q : D => Fσ ⟨φ q.1, (hmem q.1 q.2).1⟩ :=
        funext fun q => (hmem q.1 q.2).2
      rw [e]
      exact hFσ.comp (Continuous.subtype_mk (hφ.comp continuous_subtype_val) _)
    · ext p
      constructor
      · intro hp
        refine ⟨⟨p.1, p, hp, rfl⟩, Prod.ext rfl ?_⟩
        obtain ⟨hm, he⟩ := hF ⟨p.1, p, hp, rfl⟩
        exact SingularityShape.toStructured_link_unique hX (q := p.1)
          (Set.mem_of_eq_of_mem (Prod.ext he.symm rfl) hm) hp
      · rintro ⟨q, rfl⟩
        exact Set.mem_of_eq_of_mem (Prod.ext (hF q).2.symm rfl) (hF q).1
  · ext p
    constructor
    · intro hp
      obtain ⟨zS, -, -, zE, -, -, h⟩ := id hp
      refine ⟨p.1, ⟨p, hp, rfl⟩, Prod.ext rfl ?_⟩
      exact h.symm
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨zS, -, -, zE, -, -, h⟩ := id hp
      refine Set.mem_of_eq_of_mem (y := p) (Prod.ext rfl ?_) hp
      exact h.symm
  · exact ((((continuous_linkEmb i'.isLt.le).comp (continuous_fst.comp continuous_snd)).add
      (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
      (((continuous_linkEmb i'.isLt.le).comp (continuous_snd.comp continuous_snd)).add
      (continuous_snd.comp (continuous_snd.comp continuous_fst)))).continuousOn
  · -- the walls inside the links are smooth families
    obtain ⟨zS₀, hS₀, hq₀S, zE₀, -, -, -⟩ := hw₀
    let x := w₀.1.1.1
    have hm₀ := (hX i x.ofTopology).mem_of_time hS₀ hq₀ hl₀
    obtain ⟨U₀, hU₀, hzU, hlab⟩ := ((hX i x.ofTopology).1.1 i'.succ).exists_isOpen_label
      (β := 0) hm₀
    obtain ⟨s, hs⟩ := ((hX i x.ofTopology).1.1 i'.succ).exists_bound
    obtain ⟨r, hr⟩ :=
      ((hX (i'.castLE i.isLt.le) zS₀.2.proj.ofTopology).1.1 j).exists_bound
    let U : Set ((X.toStructured.bundle i.succ).Base × (ℕ → ℝ)) :=
      {y | y.1 = x ∧ (y.2, q₀) ∈ U₀}
    obtain ⟨r', Ψ, hΨ, hΨ'⟩ := exists_productFamily (k := (i : ℕ)) i'.isLt.le U
      (c := fun y => y.2) continuous_snd r s
    refine ⟨U, ((isOpen_discrete {x}).preimage continuous_fst).inter
      (hU₀.preimage (continuous_snd.prodMk continuous_const)),
      ⟨rfl, ?_⟩, r, r', Ψ, hΨ, ?_⟩
    · rw [← congrArg Prod.fst hq₀S]
      exact hzU
    rintro w ⟨zS, hS, hqS, zE, hE, hqE, hp⟩ ⟨hwx, hwU⟩ h0
    have hwx' : w.1.1.1 = x := hwx
    rw [hwx'] at hS
    have hmS := (hX i x.ofTopology).mem_of_time hS hq₀ hl₀
    have hlab' : zS.2.proj = zS₀.2.proj := hlab (((zS.1.1.1, q₀), zS.1.2), zS.2) hmS (by
      show (zS.1.1.1, q₀) ∈ U₀
      rw [show zS.1.1.1 = w.1.1.2.1 from congrArg Prod.fst hqS]
      exact hwU)
    rw [hlab'] at hE
    obtain ⟨h1, h2⟩ := hΨ' (w.1.1.1, w.1.1.2.1)
      (fun p hp => by
        rw [← show zS.1.1.1 = w.1.1.2.1 from congrArg Prod.fst hqS]
        exact (hs 0 zS hS p hp).1) (fun p => w.1.2.1 p) (fun p => w.1.2.2 p)
    have he1 : extendZero r (fun p => w.1.2.1 p) = w.1.2.1 := by
      rw [← hqE]
      exact extendZero_restrict fun p hp => (hr 0 zE hE p hp).1
    have he2 : extendZero r (fun p => w.1.2.2 p) = w.1.2.2 := by
      rw [← hqE]
      exact extendZero_restrict fun p hp => (hr 0 zE hE p hp).2
    rw [he1] at h1
    rw [he2] at h2
    refine ⟨fun p => w.1.2.1 p, fun p => w.1.2.2 p, (Prod.ext he1 he2).symm, ?_⟩
    rw [hp]
    refine Prod.ext h1.symm (Eq.trans ?_ h2.symm)
    show linkEmb i i' w.1.2.2 + w.1.1.2.2 = _
    rw [h0, add_zero]
  · -- over a single label
    let x := x₀.ofTopology
    have hb := fun j : Fin ((i : ℕ) + 1) => ((hX i x).1.1 j).exists_bound
    choose rj hrj using hb
    have hc := fun p : Σ a : Fin (i : ℕ), Fin ((a : ℕ) + 1) => (hX i x).1.2.2 p.1 p.2 0
    choose εp hεc hεpos hcol using hc
    let ε := Finset.univ.inf' Finset.univ_nonempty
      fun o : Option (Σ a : Fin (i : ℕ), Fin ((a : ℕ) + 1)) => o.elim 1 fun p => εp p q₀
    refine ⟨{x₀}, Finset.univ.sup rj, ε, isOpen_discrete _, rfl, (Finset.lt_inf'_iff _).2
      fun o _ => ?_, fun j => ?_, fun α hα => ?_⟩
    · cases o with
      | none => exact one_pos
      | some p => exact hεpos p q₀ hq₀
    · refine ⟨Prod.snd, Prod.snd, continuous_snd.continuousOn, continuous_snd.continuousOn,
        fun x' hx' => ?_, fun _ => id, ⟨fun a _ => contDiff_id, fun q => ?_⟩, ?_⟩
      · obtain rfl : x' = x₀ := hx'
        exact ⟨fun q hq => ⟨hq, rfl⟩, fun q hq => ⟨hq, rfl⟩⟩
      · exact ((contDiff_id.continuous_iteratedFDeriv (mod_cast le_top)).comp
          continuous_snd).continuousOn
      · intro x' _ q hq
        obtain ⟨w, ⟨z, hz, he, -⟩, hw⟩ := hq
        have hw1 : w.1.2.2.proj = x₀ := congrArg Prod.fst hw
        have hw2 : w.1.1 = q := congrArg Prod.snd hw
        rw [hw1] at hz
        rw [hw2] at he
        subst he
        have hp : ∀ p, Finset.univ.sup rj ≤ p → z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := fun p hp =>
          hrj j 0 z hz p ((Finset.le_sup (f := rj) (Finset.mem_univ j)).trans hp)
        have e : (extendZero (Finset.univ.sup rj) (fun p => z.1.1.1 p),
            extendZero (Finset.univ.sup rj) (fun p => z.1.2.1 p)) = (z.1.1.1, z.1.2.1) :=
          Prod.ext (extendZero_restrict fun p hp' => (hp p hp').1)
            (extendZero_restrict fun p hp' => (hp p hp').2)
        refine ⟨fun p => z.1.1.1 p, fun p => z.1.2.1 p, e.symm, ?_⟩
        rw [fderiv_id]
        exact e.symm
    · obtain ⟨G, hG, hcyl, hw, hwidth⟩ := SingularityShape.exists_frameTuple hX i α
      have hαx : α.proj = x₀ := hα
      have hconst : ∀ (a : Fin (i : ℕ)) (b : Fin ((a : ℕ) + 1)),
          ∀ z : (X.truncate i i.isLt.le).Graph (b.castLE (Nat.succ_le_succ a.isLt.le)) 0,
            z.1.1.1 (radialCoord i a) < ε →
              (z ∈ G (b.castLE (Nat.succ_le_succ a.isLt.le)) 0 ↔
                z ∈ (X.truncate i i.isLt.le).coneGraph a b (G a.succ 0)) := fun a b z hz =>
        hwidth a b q₀ hq₀ hl₀ (εp ⟨a, b⟩) (by rw [hαx]; exact hcol ⟨a, b⟩) z
          (hz.trans_le
          (Finset.inf'_le (fun o : Option (Σ a : Fin (i : ℕ), Fin ((a : ℕ) + 1)) =>
            o.elim 1 fun p => εp p q₀) (b := some ⟨a, b⟩) (Finset.mem_univ _) :))
      refine ⟨fun i' j => ?_, fun i' i'' j => ?_⟩
      · rw [hcyl i'.succ 0, hcyl _ 0, hw i' j 0]
        intro z hz
        show z ∈ G _ 0 ↔ z ∈ (X.truncate i i.isLt.le).toStructured.coneGraph i' j _ _
        rw [SingularityShape.coneGraph_productWalls]
        exact hconst i' j z hz
      · rw [hcyl i'.succ 0, hw i' _ 0, hw i' _ 0, hw (i''.castLE i'.isLt.le) j 0]
        exact SingularityShape.isNested_productWalls (fun a y => hX (a.castLE i.isLt.le) y)
          hG.1 hG.2.1 i' i'' j 0 fun a b _ z hz => hconst a b z hz

/-- The framed links read in moved frames are fibres of links. -/
theorem SingularityShape.isLinkFibre_toStructured_relabelled (ψ : FrameMoves n)
    (hX : ∀ i x, X.IsLink i x) (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.toStructured.bundle i.succ).Fiber) :
    (X.relabelledShape ψ).IsLinkFibre i α :=
  X.isLinkFibre_relabelled ψ i α (SingularityShape.isLinkFibre_toStructured hX i _)

/-- The framed links read in moved frames form bundles. -/
theorem SingularityShape.isLinkBundle_toStructured_relabelled (ψ : FrameMoves n)
    (hX : ∀ i x, X.IsLink i x) (i : Fin k) : (X.relabelledShape ψ).IsLinkBundle i :=
  X.isLinkBundle_relabelled ψ i (SingularityShape.isLinkBundle_toStructured hX i)

/-- The framed links, those of codimension one reflected, are fibres of links. -/
theorem SingularityShape.isLinkFibre_toStructured_negPointLink (hX : ∀ i x, X.IsLink i x)
    (i : Fin k) (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.toStructured.bundle i.succ).Fiber) :
    X.toStructured.negPointLink.IsLinkFibre i α :=
  (SingularityShape.isLinkFibre_toStructured hX i α).negPointLink

/-- The framed links, those of codimension one reflected, form bundles. -/
theorem SingularityShape.isLinkBundle_toStructured_negPointLink (hX : ∀ i x, X.IsLink i x)
    (i : Fin k) : X.toStructured.negPointLink.IsLinkBundle i :=
  (SingularityShape.isLinkBundle_toStructured hX i).negPointLink

end Fibres

end CobordismSingularities

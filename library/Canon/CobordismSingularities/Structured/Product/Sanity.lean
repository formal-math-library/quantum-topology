import Canon.CobordismSingularities.DomainWall
import Canon.CobordismSingularities.Link.Sanity
import Canon.CobordismSingularities.LinkEvaluation
import Canon.CobordismSingularities.Structured.OfFramed.Sanity
import Canon.CobordismSingularities.Structured.Product
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Tuple
import Canon.Lemmas.CobordismSingularities.Structured.LengthOneFrames
import Canon.Lemmas.CobordismSingularities.Structured.ProductSmoothings
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingClosed
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingExists
import Canon.Lemmas.CobordismSingularities.Structured.SmoothingPoints

/-!
# Tests for the products with the links

The product with the framed point at the end of the half-interval, whose last frame vector is the
radial direction, is the moved fibre itself, read through the frames; so are the identifications of
its walls.  The product with the half-interval has a point of the deepest stratum over
every frame, its vertex, whose value is the frame, and the moved fibres identify its wall.
The products do not change when the orthogonal group acts on both arguments, and agree along the
inclusions.
At the slots left free by the fibres a product has the coordinates of the bordism alone, the
coordinate across the free boundary at the new radial one.
The product with a point off the origin is the fibre translated; the product with the end is the
object of the fibre, a closed cell, for a framed datum the link object at the standard frame.
Over a domain wall the products have the two points of the link, one on each side with opposite
framings, the one with the half-interval also the wall between the sides; negating the frame of the
wall negates the components of the vectors along it.  A datum with a sphere as link gives a sphere
as fibre.  Over data of length one the smoothing does not matter.  Over any closed framed manifold
the product with the half-interval is the cone on it.
-/

namespace CobordismSingularities.ProductSanity

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

variable {n k : ℕ}

/-- The link box in the last directions, with the time `1/2` before them, is the box of a link of
codimension `k + 1`. -/
theorem mem_box_link (h : k + (n - (k + 1) + 1) = n) (t : Fin n → ℝ)
    (ht : ∀ i : Fin n, (i : ℕ) < k → t i = 1 / 2)
    (s : ExtSimplex 0) :
    ((t, s) : (Fin n → ℝ) × ExtSimplex 0) ∈
        boxFamily (StructuredSingularityDatum.linkIntervalsOver n k 0) ↔
      (((fun p => t (lastDirection h p)), s) : (Fin (n - (k + 1) + 1) → ℝ) × ExtSimplex 0) ∈
        boxFamily (linkIntervals (n - (k + 1) + 1) 0) := by
  constructor
  · intro hb p
    have h2 := hb (lastDirection h p)
    by_cases hp : (p : ℕ) = 0
    · simpa [StructuredSingularityDatum.linkIntervalsOver, linkIntervals, lastDirection, hp,
        upperInterval, IntSimplex.spatial] using h2
    · simpa [StructuredSingularityDatum.linkIntervalsOver, linkIntervals, lastDirection, hp,
        IntSimplex.unitFamily, IntSimplex.spatial] using h2
  · intro hb i
    rcases lt_trichotomy (i : ℕ) k with hi | hi | hi
    · simp only [StructuredSingularityDatum.linkIntervalsOver, linkIntervals, if_pos hi]
      have hl : (morphismIndex n k i).len = 1 := by rw [morphismIndex_of_lt hi]
      simp [endIntervals, IntSimplex.spatial, ht i hi, hl]
      norm_num
    · have h2 := hb 0
      have e : lastDirection h 0 = i := Fin.ext (by simp [lastDirection, hi])
      simp only [e] at h2
      simpa [StructuredSingularityDatum.linkIntervalsOver, linkIntervals, hi, upperInterval,
        IntSimplex.spatial] using h2
    · have h2 := hb ⟨(i : ℕ) - k, by omega⟩
      have e : lastDirection h ⟨(i : ℕ) - k, by omega⟩ = i :=
        Fin.ext (show k + ((i : ℕ) - k) = i by omega)
      simp only [e] at h2
      simpa [StructuredSingularityDatum.linkIntervalsOver, linkIntervals, Nat.sub_eq_zero_iff_le,
        not_le.2 hi, hi.ne', not_lt.2 hi.le, IntSimplex.unitFamily, IntSimplex.spatial] using h2

/-- At the end of the half-interval the last frame component is the radial one and the others are
those of the stratum. -/
theorem splitLast_halfIntervalFrame (d : ℕ) (u : Fin (d + 1) → ℝ) :
    splitLast ((CobordismProgram.halfIntervalFrame d).repr.symm (WithLp.toLp 2 u)) =
      (u 0, WithLp.toLp 2 fun q : Fin d => u q.succ) := by
  have key : ∀ p, (CobordismProgram.halfIntervalFrame d).repr.symm (WithLp.toLp 2 u) p =
      u (finRotate (d + 1) p) := fun p => by
    simp [CobordismProgram.halfIntervalFrame, OrthonormalBasis.reindex, finRotate_apply,
      EuclideanSpace.basisFun, Equiv.piCongrLeft'_apply]
  refine Prod.ext ?_ ?_
  · show (CobordismProgram.halfIntervalFrame d).repr.symm (WithLp.toLp 2 u) (Fin.last d) = u 0
    rw [key, finRotate_last]
  · refine congrArg (WithLp.toLp 2) (funext fun q => ?_)
    rw [key, finRotate_apply, Fin.coeSucc_eq_succ]

/-- A vector of times in the last directions is a box component of a link. -/
theorem lastTimes_eq_linkDirection (u : Fin (n - (k + 1) + 1) → ℝ) :
    lastTimes n k 0 u = linkDirection n k (u 0) (WithLp.toLp 2 fun q => u q.succ) := by
  funext i
  rcases lt_trichotomy (i : ℕ) k with hi | hi | hi
  · simp [lastTimes, linkDirection, hi, not_lt.2 hi.le, hi.ne]
  · simp [lastTimes, linkDirection, hi]
  · simp [lastTimes, linkDirection, hi, not_lt.2 hi.le]
    exact congrArg u (Fin.ext (show (i : ℕ) - k = (i : ℕ) - (k + 1) + 1 by omega))

/-- **The product with the point is the link.** The stratum of the product of the moved fibres
with the end of the half-interval is the moved fibre read through the frames. -/
theorem productStrata_point (X : StructuredSingularityDatum n (k + 1))
    (α : ExtSimplex 0 → X.TopFrame) (S : SmoothingGraph k 0) (j : Fin (k + 1)) :
    X.productStrata α S (halfIntervalEnd (n - (k + 1))).cell.1.2 j 0 =
      X.smoothedCylinder α S j := by
  have hk := X.length_eq
  have hslot : bodySlotEmb k 0 = 0 := Function.extend_zero _
  ext z
  constructor
  · rintro ⟨zN, hN, e, p, hS, h1, h2⟩
    obtain ⟨e1, e2, e3, e4⟩ := (StrSimplex.mem_graphInf_box _ _ _ zN).1 hN
    have hp : z.1 = (((p.1, (lastTimes n k (1 / 2) zN.1.1.2.1, zN.1.1.2.2))),
        (p.2, lastTimes n k 0 zN.1.2.2)) := by
      rw [h1]
      simp [productVector, e1, e3, hslot]
    refine ⟨?_, fun i hi => ?_, e, ?_, zN.1.2.2 0, WithLp.toLp 2 fun q => zN.1.2.2 q.succ, ?_, ?_⟩
    · have ht : (fun q => lastTimes n k (1 / 2) zN.1.1.2.1 (lastDirection hk q)) =
          zN.1.1.2.1 := funext fun q => by simp [lastTimes, lastDirection]
      rw [hp]
      refine (mem_box_link hk _ (fun i hi => by simp [lastTimes, hi]) _).2 ?_
      rw [ht]
      exact e2
    · rw [hp]
      simp [lastTimes, hi]
    · rw [hp]
      exact hS
    · rw [hp]
      exact lastTimes_eq_linkDirection _
    · rw [hp]
      have hs : splitLast zN.2.snd =
          (zN.1.2.2 0, WithLp.toLp 2 fun q => zN.1.2.2 q.succ) := by
        rw [e4]
        exact splitLast_halfIntervalFrame _ _
      rw [hs] at h2
      exact h2
  · rintro ⟨hbox, hhalf, e, hS, b, v, hv, hlink⟩
    let t : Fin (n - (k + 1) + 1) → ℝ := fun q => z.1.1.2.1 (lastDirection hk q)
    let u : Fin (n - (k + 1) + 1) → ℝ := Fin.cons b (fun q => v q)
    refine ⟨(((0, (t, z.1.1.2.2)), (0, u)), ⟨PUnit.unit,
      (CobordismProgram.halfIntervalFrame _).repr.symm (WithLp.toLp 2 u)⟩),
      (StrSimplex.mem_graphInf_box _ _ _ _).2
        ⟨rfl, (mem_box_link hk _ hhalf _).1 hbox, rfl, rfl⟩, e, (z.1.1.1, z.1.2.1), hS, ?_, ?_⟩
    · simp only [productVector, hslot, zero_add, id_eq]
      refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)) (Prod.ext rfl ?_)
      · by_cases hi : (i : ℕ) < k
        · simp [lastTimes, hi, hhalf i hi]
        · simp [lastTimes, hi, t, lastDirection, Nat.add_sub_cancel' (not_lt.1 hi)]
      · rw [hv, lastTimes_eq_linkDirection]
        simp [u]
    · rw [show splitLast _ = _ from splitLast_halfIntervalFrame _ u]
      simpa [u] using hlink

/-- **The walls of the product with the point are those of the link.** -/
theorem productWalls_point (X : StructuredSingularityDatum n (k + 1))
    (α : ExtSimplex 0 → X.TopFrame) (S : SmoothingGraph k 0) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) :
    X.productWalls α S (halfIntervalEnd (n - (k + 1))).cell.1.2 i j 0 =
      X.smoothedWalls α S i j := by
  have hk := X.length_eq
  have hslot : bodySlotEmb k 0 = 0 := Function.extend_zero _
  ext w
  constructor
  · rintro ⟨q, ⟨zN, hN, rfl⟩, eS, pS, e, p, hS, hW, hp, h1, h2⟩
    obtain ⟨e1, e2, e3, -⟩ := (StrSimplex.mem_graphInf_box _ _ _ zN).1 hN
    have hw : w.1.1 = (((pS.1, (lastTimes n k (1 / 2) zN.1.1.2.1, zN.1.1.2.2))),
        (pS.2, lastTimes n k 0 zN.1.2.2)) := by
      rw [h1]
      simp [productVector, e1, e3, hslot]
    have hw2 : w.2 = p := by
      rw [h2]
      simp [e1, e3, hslot]
    refine ⟨?_, fun d hd => ?_, eS, e, ?_, ?_, ?_⟩
    · rw [hw]
      refine (mem_box_link hk _ (fun i hi => by simp [lastTimes, hi]) _).2 ?_
      rw [show (fun q => lastTimes n k (1 / 2) zN.1.1.2.1 (lastDirection hk q)) = zN.1.1.2.1 from
        funext fun q => by simp [lastTimes, lastDirection]]
      exact e2
    · rw [hw]
      simp [lastTimes, hd]
    · rw [hw]
      exact hS
    · rw [hw]
      exact hW
    · rw [hw, hw2]
      exact hp
  · rintro ⟨hbox, hhalf, eS, e, hS, hW, hp⟩
    let t : Fin (n - (k + 1) + 1) → ℝ := fun q => w.1.1.1.2.1 (lastDirection hk q)
    let u : Fin (n - (k + 1) + 1) → ℝ := fun q => w.1.1.2.2 (lastDirection hk q)
    refine ⟨((0, (t, w.1.1.1.2.2)), (0, u)), ⟨((((0, (t, w.1.1.1.2.2)), (0, u))), ⟨PUnit.unit,
      (CobordismProgram.halfIntervalFrame _).repr.symm (WithLp.toLp 2 u)⟩),
      (StrSimplex.mem_graphInf_box _ _ _ _).2
        ⟨rfl, (mem_box_link hk _ (fun i hi => (hhalf i hi).1) _).1 hbox, rfl, rfl⟩, rfl⟩,
      eS, (w.1.1.1.1, w.1.1.2.1), e, w.2, hS, hW, hp, ?_, ?_⟩
    · simp only [productVector, hslot, zero_add, id_eq]
      refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
        (Prod.ext rfl (funext fun i => ?_))
      · by_cases hi : (i : ℕ) < k
        · simp [lastTimes, hi, (hhalf i hi).1]
        · simp [lastTimes, hi, t, lastDirection, Nat.add_sub_cancel' (not_lt.1 hi)]
      · by_cases hi : (i : ℕ) < k
        · simp [lastTimes, hi, (hhalf i hi).2]
        · simp [lastTimes, hi, u, lastDirection, Nat.add_sub_cancel' (not_lt.1 hi)]
    · simp [hslot]

/-- The stratum of the free boundary of a product has the values of the frames: its frame
coordinates are those of the boundary's framing. -/
theorem productTop_value (X : StructuredSingularityDatum n (k + 1)) {l : ℕ} {L : Type}
    (α : ExtSimplex l → X.TopFrame)
    (H : Set (GraphInf (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Trivial L (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1) + 1) l))
    {z : X.toStructuredShape.Graph (Fin.last (k + 1)) l} (hz : z ∈ X.productTop α H) :
    ∃ zS ∈ H, z.1.1.1 = wallSlotEmb k zS.1.1.1 ∧ z.2.proj = (α zS.1.1.2.2).proj ∧
      ∀ v, (⟨(α zS.1.1.2.2).proj, v⟩ : X.topBundle.Total) = z.2 →
        (α zS.1.1.2.2).basis.repr v = zS.2.snd := by
  obtain ⟨zS, hS, h1, h2⟩ := hz
  refine ⟨zS, hS, ?_, congrArg TotalSpace.proj h2, fun v hv => ?_⟩
  · rw [h1]
    simp [productVector]
  · rw [h2] at hv
    rw [eq_of_heq (TotalSpace.mk.inj hv).2, LinearIsometryEquiv.apply_symm_apply]

/-! ### The products -/

/-- The multi-index of the `k`-morphisms has no entry `1` in the last directions. -/
theorem lastDirections_zero (e : k + (n - (k + 1) + 1) = n) :
    (lastDirections e).obj (morphismIndex n k) = morphismIndex (n - (k + 1) + 1) 0 := by
  funext j
  show morphismIndex n k (lastDirection e j) = morphismIndex (n - (k + 1) + 1) 0 j
  simp [morphismIndex, lastDirection]

variable (X : StructuredSingularityDatum n (k + 1))

/-- The suspended end of the half-interval: a closed `k`-morphism of the suspended framed
bordisms. -/
noncomputable def endElement :
    ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj
      ((1 : ℕ), op (morphismIndex n k))) _⦋0⦌ :=
  ⟨(𝟙 _, ((Functor.uncurry.obj (PBordFrGamma (n - (k + 1) + 1) (n - (k + 1) + 1))).map
      (Prod.mkHom (𝟙 _) (eqToHom (lastDirections_zero X.length_eq)).op :
        (((1 : ℕ), op (morphismIndex (n - (k + 1) + 1) 0)) : SegalGamma × _) ⟶
          ((1 : ℕ), op ((lastDirections X.length_eq).obj (morphismIndex n k))))).app (op ⦋0⦌)
        (halfIntervalEnd (n - (k + 1))).cell), fun h => by
      obtain ⟨d, hd, a, ha⟩ := h
      have he := congrArg Fin.val ((ha (Fin.last _)).trans (ha 0).symm)
      change (morphismIndex n k d).len = 0 at he
      simp [morphismIndex_of_lt hd] at he⟩

/-- The suspended half-interval: the cone on the end, out of the empty manifold. -/
noncomputable def halfElement :
    ((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj
      ((1 : ℕ), op (morphismIndex n (k + 1)))) _⦋0⦌ :=
  ⟨(toLooped n k, ((Functor.uncurry.obj (halfIntervalEnd (n - (k + 1))).datum.bord).map
      (Prod.mkHom (𝟙 _) (eqToHom (lastDirections_morphismIndex X.length_eq)).op :
        (((1 : ℕ), op (morphismIndex (n - (k + 1) + 1) 1)) : SegalGamma × _) ⟶
          ((1 : ℕ), op ((lastDirections X.length_eq).obj (morphismIndex n (k + 1)))))).app (op ⦋0⦌)
        ((halfIntervalEnd (n - (k + 1))).datum.cone
          (halfIntervalEnd (n - (k + 1))).singularLabel)), fun h => by
      obtain ⟨d, hd, a, ha⟩ := (looped_comp_toLooped (𝟙 (morphismIndex n (k + 1)))).1 (by
        rwa [Category.id_comp])
      have he := congrArg Fin.val ((ha (Fin.last _)).trans (ha 0).symm)
      simp [morphismIndex_of_lt (Nat.lt_succ_of_lt hd)] at he⟩

/-- Selecting all intervals along an equality keeps the graphs of a tuple inside their boxes. -/
theorem map_eqToHom_framed {d : ℕ} {K K' : Fin d → SimplexCategory} (h : K' = K)
    (p : (((PBordFrGamma d d).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    (((Functor.uncurry.obj (PBordFrGamma d d)).map
      (Prod.mkHom (𝟙 _) (eqToHom h).op : (((1 : ℕ), op K) : SegalGamma × _) ⟶
        ((1 : ℕ), op K'))).app (op ⦋0⦌) p).1.2 = p.1.2 := by
  subst h
  rw [show (Prod.mkHom (𝟙 _) (eqToHom rfl).op : (((1 : ℕ), op K') : SegalGamma × _) ⟶ _) = 𝟙 _
    from rfl, CategoryTheory.Functor.map_id]
  rfl

/-- The same for manifolds with free boundary. -/
theorem map_eqToHom_bdry {d : ℕ} {K K' : Fin (d + 1) → SimplexCategory} (h : K' = K)
    (p : (((halfIntervalEnd d).datum.bord.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    (((Functor.uncurry.obj (halfIntervalEnd d).datum.bord).map
      (Prod.mkHom (𝟙 _) (eqToHom h).op : (((1 : ℕ), op K) : SegalGamma × _) ⟶
        ((1 : ℕ), op K'))).app (op ⦋0⦌) p).1.2 = p.1.2 := by
  subst h
  rw [show (Prod.mkHom (𝟙 _) (eqToHom rfl).op : (((1 : ℕ), op K') : SegalGamma × _) ⟶ _) = 𝟙 _
    from rfl, CategoryTheory.Functor.map_id]
  rfl

/-- **`E_x` itself.** The product with the end of the half-interval is the moved fibre with its
walls: the bordism that a functor on the shorter datum reads at a point. -/
theorem product_endElement (s : X.smoothFrames _⦋0⦌) (j : Fin (k + 1)) :
    ((X.product.1.app ((1 : ℕ), op (morphismIndex n k))).app (op ⦋0⦌) (endElement X, s)).1.2.1 j
        (0 : Fin 1) =
      X.smoothedCylinder s.1.1 s.1.2 j := by
  refine Eq.trans ?_ (productStrata_point X s.1.1 s.1.2 j)
  show X.productStratum _ _ _ _ ((endElement X).1.2.1.2 (0 : Fin 1)) j = _
  rw [show (endElement X).1.2.1.2 = (halfIntervalEnd (n - (k + 1))).cell.1.2 from
    map_eqToHom_framed _ _]
  rfl

/-- The walls of the product with the end of the half-interval are those of the moved fibre. -/
theorem product_endElement_walls (s : X.smoothFrames _⦋0⦌) (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    ((X.product.1.app ((1 : ℕ), op (morphismIndex n k))).app (op ⦋0⦌) (endElement X, s)).1.2.2 i j
        (0 : Fin 1) =
      X.smoothedWalls s.1.1 s.1.2 i j := by
  refine Eq.trans ?_ (productWalls_point X s.1.1 s.1.2 i j)
  show X.productWall _ _ _ _ (_ '' (endElement X).1.2.1.2 (0 : Fin 1)) i j = _
  rw [show (endElement X).1.2.1.2 = (halfIntervalEnd (n - (k + 1))).cell.1.2 from
    map_eqToHom_framed _ _]
  rfl

/-- The suspended half-interval has, in every tangential direction, a vector of the free boundary at
the middle times, whose frame coordinates are that direction. -/
theorem exists_mem_halfElement (v : Fin (n - (k + 1)) → ℝ) :
    ∃ zS ∈ (halfElement X).1.2.1.2 (Fin.last 1) (0 : Fin 1),
      zS.1.1.2 = (fun _ => 1 / 2, ExtSimplex.vertex 0) ∧ zS.1.1.1 = 0 ∧ zS.1.2.1 = 0 ∧
        zS.2.snd = WithLp.toLp 2 v ∧ zS.1.2.2 = Fin.cons 0 v := by
  let d := n - (k + 1)
  let zS : (halfIntervalEnd d).datum.toShape.Graph (Fin.last 1) 0 :=
    ((((0 : ℕ → ℝ), (fun _ => 1 / 2, ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (Fin.cons 0 v : Fin (d + 1) → ℝ))),
      ⟨WithTopology.toTopology ⊥ (halfIntervalEnd d).singularLabel,
        vertexFrame (halfIntervalEnd d).datum.length_le (Fin.cons 0 v)⟩)
  have hS : zS ∈ (halfElement X).1.2.1.2 (Fin.last 1) (0 : Fin 1) := by
    have he : (halfElement X).1.2.1.2 = ((halfIntervalEnd d).datum.cone
        (halfIntervalEnd d).singularLabel).1.2 :=
      map_eqToHom_bdry (lastDirections_morphismIndex X.length_eq)
        ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel)
    rw [he]
    refine ((halfIntervalEnd d).datum.coneGraphs_last
      (halfIntervalEnd d).singularLabel (0 : Fin 1)).symm.subset
      ⟨rfl, fun q => ?_, fun _ _ => rfl, rfl, fun q hq => ?_, rfl⟩
    · rw [(SingularityDatum.coneIntervals_span q _).1, (SingularityDatum.coneIntervals_span q _).2]
      norm_num [zS]
    · rw [show q = 0 from Fin.ext (Nat.lt_one_iff.1 hq)]
      rfl
  refine ⟨zS, hS, rfl, rfl, rfl, congrArg (WithLp.toLp 2) (funext fun q => ?_), rfl⟩
  exact (congrArg (Fin.cons (α := fun _ => ℝ) 0 v) (Fin.ext (Nat.add_comm 1 q.val))).trans
    (Fin.cons_succ _ _ q)

/-- **The cone point.** The product with the half-interval has, over every frame and in every
tangential direction, a vector of the deepest stratum at the times `1/2` of the first `k + 1`
directions, and its value is the vector with these coordinates in the frame. -/
theorem exists_mem_productBdry_top (s : X.smoothFrames _⦋0⦌) (v : Fin (n - (k + 1)) → ℝ) :
    ∃ z ∈ ((X.productBdry ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
        (halfElement X, s)).1.2.1 (Fin.last (k + 1)) (0 : Fin 1),
      (∀ d : Fin n, (d : ℕ) ≤ k → z.1.1.2.1 d = 1 / 2) ∧
        (∀ q, z.1.2.2 (lastDirection X.length_eq q.succ) = v q) ∧
        z.2 = (⟨(s.1.1 z.1.1.2.2).proj,
          (s.1.1 z.1.1.2.2).basis.repr.symm (WithLp.toLp 2 v)⟩ : X.topBundle.Total) := by
  obtain ⟨zS, hS, ht, -, -, hv, hu⟩ := exists_mem_halfElement X v
  refine ⟨(productVector (wallSlotEmb k) zS.1 0, _),
    (X.productBdryStrata_last _ _ _ _ (0 : Fin 1)).symm.subset ⟨zS, hS, rfl, rfl⟩,
    fun i hi => ?_, fun q => ?_, ?_⟩
  · by_cases h : (i : ℕ) < k <;> simp [productVector, lastTimes, h, ht]
  · simp [productVector, lastTimes, lastDirection, hu, ← Fin.succ_mk]
  · exact congrArg (fun w : EuclideanSpace ℝ (Fin (n - (k + 1))) =>
      (⟨(s.1.1 zS.1.1.2.2).proj, (s.1.1 zS.1.1.2.2).basis.repr.symm w⟩ : X.topBundle.Total)) hv

/-- **The wall of the cone point.** Every moved vector of the fibre over the frame is in the
identification of the wall of the product with the half-interval: its image is the moved vector,
with the radial coordinate `0` in front. -/
theorem exists_mem_productBdry_wall (s : X.smoothFrames _⦋0⦌) (j : Fin (k + 1))
    {e p : PointVector} (h : ((ExtSimplex.vertex 0, e), p) ∈ s.1.2 j) :
    ∃ w ∈ ((X.productBdry ((1 : ℕ), op (morphismIndex n (k + 1)))).app (op ⦋0⦌)
        (halfElement X, s)).1.2.2 (Fin.last k) j (0 : Fin 1),
      w.1.2 = e ∧ w.2 = (shiftInf 0 p.1, shiftInf 0 p.2) := by
  obtain ⟨zS, hS, ht, hp, hv, -, -⟩ := exists_mem_halfElement X 0
  let w : WallGraph n 0 := ((productVector (wallSlotEmb k) zS.1 0, e),
    (wallSlotEmb k zS.1.1.1 + shiftInf 0 p.1, wallSlotEmb k zS.1.2.1 + shiftInf 0 p.2))
  have hz : wallSlotEmb k 0 = 0 := Function.extend_zero _
  have h' : ((zS.1.1.2.2, e), p) ∈ s.1.2 j := by
    rw [ht]
    exact h
  refine ⟨w, ?_, rfl, by simp [w, hp, hv, hz]⟩
  refine (congrFun (congrFun (Fin.lastCases_last (motive := fun i : Fin (k + 1) =>
    Fin ((i : ℕ) + 1) → Fin 1 → Set (WallGraph n 0))) j) 0).symm.subset ?_
  exact ⟨zS.1, ⟨zS, hS, rfl⟩, p, h', rfl, rfl⟩

/-- The framed point with the first body coordinate `a`. -/
noncomputable def endElementAt (a : ℝ) :
    ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj
      ((1 : ℕ), op (morphismIndex n k))) _⦋0⦌ :=
  ⟨(𝟙 _, (endElement X).1.2.shift a), fun h => by
    obtain ⟨d, hd, c, hc⟩ := h
    have he := congrArg Fin.val ((hc (Fin.last _)).trans (hc 0).symm)
    change (morphismIndex n k d).len = 0 at he
    simp [morphismIndex_of_lt hd] at he⟩

/-- **A point off the origin.** The product with a framed point at the first body coordinate `a` is
the moved fibre translated by `a` along the slot of that coordinate. -/
theorem product_endElementAt (s : X.smoothFrames _⦋0⦌) (a : ℝ) (j : Fin (k + 1)) :
    ((X.product.1.app ((1 : ℕ), op (morphismIndex n k))).app (op ⦋0⦌) (endElementAt X a, s)).1.2.1 j
        (0 : Fin 1) =
      (fun z => (((Pi.single (bodySlot k 0) a + z.1.1.1, z.1.1.2), z.1.2), z.2)) ''
        X.smoothedCylinder s.1.1 s.1.2 j := by
  have h0 : bodySlotEmb k 0 = 0 := Function.extend_zero _
  have hshift : shiftInf a (0 : ℕ → ℝ) = Pi.single 0 a := funext fun p => by
    cases p <;> simp [shiftInf]
  have hzero : shiftInf 0 (0 : ℕ → ℝ) = 0 := funext fun p => by cases p <;> simp [shiftInf]
  have ha : bodySlotEmb k (shiftInf a 0) = Pi.single (bodySlot k 0) a := by
    rw [hshift]
    funext p
    by_cases hp : ∃ q, bodySlot k q = p
    · obtain ⟨q, rfl⟩ := hp
      rw [bodySlotEmb_apply]
      simp [Pi.single_apply, (bodySlot_injective k).eq_iff]
    · rw [bodySlotEmb_eq_zero fun q hq => hp ⟨q, hq⟩,
        Pi.single_eq_of_ne fun e => hp ⟨0, e.symm⟩]
  have hN : ∀ w ∈ (endElement X).1.2.1.2 (0 : Fin 1), w.1.1.1 = 0 ∧ w.1.2.1 = 0 := fun w hw => by
    rw [show (endElement X).1.2.1.2 = (halfIntervalEnd (n - (k + 1))).cell.1.2 from
      map_eqToHom_framed _ _] at hw
    obtain ⟨h1, -, h3, -⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
    exact ⟨h1, h3⟩
  rw [← product_endElement X s j]
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, e, p, hS, h1, h2⟩
    refine ⟨(productVector (bodySlotEmb k) w.1 p, z.2), ⟨w, hw, e, p, hS, rfl, h2⟩,
      Prod.ext ?_ rfl⟩
    rw [h1]
    obtain ⟨e1, e2⟩ := hN w hw
    simp [productVector, GraphInf.shift, e1, e2, h0, ha, hzero]
  · rintro ⟨y, ⟨w, hw, e, p, hS, h1, h2⟩, rfl⟩
    refine ⟨GraphInf.shift a w, ⟨w, hw, rfl⟩, e, p, hS, ?_, h2⟩
    obtain ⟨e1, e2⟩ := hN w hw
    simp [productVector, GraphInf.shift, e1, e2, h0, h1, ha, hzero]

/-- Selecting all intervals along an equality keeps them. -/
theorem map_eqToHom_intervals {d : ℕ} {K K' : Fin d → SimplexCategory} (h : K' = K)
    (p : (((PBordFrGamma d d).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (q : Fin d)
    {K'' : SimplexCategory} (e : K'' = K' q) :
    ((((Functor.uncurry.obj (PBordFrGamma d d)).map
      (Prod.mkHom (𝟙 _) (eqToHom h).op : (((1 : ℕ), op K) : SegalGamma × _) ⟶
        ((1 : ℕ), op K'))).app (op ⦋0⦌) p).1.1 q).reindex (eqToHom e).toOrderHom =
      (p.1.1 q).reindex (eqToHom (e.trans (congrFun h q))).toOrderHom := by
  subst h
  rw [show (Prod.mkHom (𝟙 _) (eqToHom rfl).op : (((1 : ℕ), op K') : SegalGamma × _) ⟶ _) = 𝟙 _
    from rfl, CategoryTheory.Functor.map_id]
  rfl

/-- **The value at the point is `E_x`.** The product with the end of the half-interval is the object
of the fibre. -/
theorem product_endElement_eq_linkObject (s : X.smoothFrames _⦋0⦌) :
    (X.product.1.app ((1 : ℕ), op (morphismIndex n k))).app (op ⦋0⦌) (endElement X, s) =
      X.linkObject.app (op ⦋0⦌) s := by
  refine StructuredShape.Tuple.ext (funext fun i => ?_)
    (fun j b => ?_) fun i j b => ?_
  · show productIntervals X.length_eq (𝟙 _) _ i = _
    rw [productIntervals]
    split
    · rfl
    · refine (map_eqToHom_intervals _ _ _ _).trans ?_
      show (linkIntervals (n - (k + 1) + 1) 0 _).reindex _ =
        (linkIntervals n k i).spatial fun _ => 0
      rw [show (fun _ : Fin (0 + 1) => (0 : Fin (0 + 1))) = id from
        funext fun x => Fin.ext (by omega), IntSimplex.spatial_id]
      rename_i hi
      have hl : ∀ {K K' : SimplexCategory} (e : K = K') (I : IntSimplex K'.len 0)
          (J : IntSimplex K.len 0), HEq I J → I.reindex (eqToHom e).toOrderHom = J := by
        intro K K' e I J hIJ
        subst e
        obtain rfl := eq_of_heq hIJ
        rfl
      refine hl _ _ _ ?_
      simp only [linkIntervals, Nat.not_lt_zero, if_false, if_neg hi]
      have hM : morphismIndex (n - (k + 1) + 1) 0 ⟨(i : ℕ) - k, by omega⟩ = ⦋0⦌ := by
        simp [morphismIndex]
      have hN : morphismIndex n k i = ⦋0⦌ := by simp [morphismIndex, hi]
      rw [hM, hN]
      by_cases h2 : (i : ℕ) - k = 0
      · rw [if_pos h2, if_pos (show (i : ℕ) = k by omega)]
      · rw [if_neg h2, if_neg (show ¬ (i : ℕ) = k by omega)]
  · obtain rfl : b = (0 : Fin 1) := Fin.fin_one_eq_zero b
    exact product_endElement X s j
  · obtain rfl : b = (0 : Fin 1) := Fin.fin_one_eq_zero b
    exact product_endElement_walls X s i j

/-- **An object of the looping.** The object of a fibre, the value of the product at the end of the
half-interval, is empty on every looped face: a closed `k`-morphism. -/
theorem linkObject_closed (s : X.smoothFrames _⦋0⦌) :
    (UnitPart.looped k (morphismIndex n k)).IsTrivialOn (A := X.below.bord)
      (X.linkObject.app (op ⦋0⦌) s) :=
  X.isTrivialOn_smoothedFibre s

/-- In the looped directions the product has the intervals of a link. -/
theorem product_endElement_intervals (s : X.smoothFrames _⦋0⦌) (i : Fin n) (hi : (i : ℕ) < k) :
    ((X.product.1.app ((1 : ℕ), op (morphismIndex n k))).app (op ⦋0⦌) (endElement X, s)).1.1 i =
      StructuredSingularityDatum.linkIntervalsOver n k 0 i := by
  show productIntervals X.length_eq (𝟙 _) _ i = _
  rw [productIntervals, dif_pos hi]
  rfl

/-- At the slots of the body coordinates a product has the coordinates of the bordism alone. -/
theorem product_slots {x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (q : ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x).obj L)
    (s : X.smoothFrames.obj L) (j : Fin (k + 1)) (b : Fin x.1)
    {z : X.below.toStructuredShape.Graph j L.unop.len}
    (hz : z ∈ ((X.product.1.app x).app L (q, s)).1.2.1 j b) :
    ∃ zN ∈ q.1.2.1.2 b, ∀ i, z.1.1.1 (bodySlot k i) = zN.1.1.1 i ∧
      z.1.2.1 (bodySlot k i) = zN.1.2.1 i := by
  obtain ⟨zN, hN, e, p, hS, h1, -⟩ := hz
  obtain ⟨σ, hS', -, -, h0, -⟩ := s.2.1 j
  rw [hS'] at hS
  obtain ⟨d, hd, he⟩ := hS
  have hp : p = σ d := (congrArg Prod.snd he).symm
  refine ⟨zN, hN, fun i => ?_⟩
  obtain ⟨a, a'⟩ := h0 d hd i
  rw [h1, hp]
  refine ⟨?_, ?_⟩
  · show bodySlotEmb k zN.1.1.1 (bodySlot k i) + (σ d).1 (bodySlot k i) = _
    rw [a, add_zero, bodySlotEmb_apply]
  · show bodySlotEmb k zN.1.2.1 (bodySlot k i) + (σ d).2 (bodySlot k i) = _
    rw [a', add_zero, bodySlotEmb_apply]

/-- A point of a moved fibre vanishes at every slot of a manifold with free boundary. -/
theorem shiftInf_wallSlot {l : ℕ} {α : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l}
    (hs : X.IsSmoothing α S) {j : Fin (k + 1)} {d : ExtSimplex l × PointVector} {p : PointVector}
    (hp : (d, p) ∈ S j) (i : ℕ) :
    shiftInf 0 p.1 (wallSlot k i) = 0 ∧ shiftInf 0 p.2 (wallSlot k i) = 0 := by
  obtain ⟨σ, hS, -, -, h0, -⟩ := hs.1 j
  rw [hS] at hp
  obtain ⟨d', hd, he⟩ := hp
  have hp' : p = σ d' := (congrArg Prod.snd he).symm
  cases i with
  | zero =>
    rw [wallSlot_zero]
    exact ⟨rfl, rfl⟩
  | succ i => exact hp' ▸ h0 d' hd i

/-- At the slots of a manifold with free boundary, the first of which is the new radial
coordinate, its product has the coordinates of the manifold alone, in the regular strata and in
the wall along the free boundary. -/
theorem productBdry_slots {x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (q : ((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x).obj L)
    (s : X.smoothFrames.obj L) (j : Fin (k + 1)) (b : Fin x.1) :
    (∀ z ∈ ((X.productBdry x).app L (q, s)).1.2.1 j.castSucc b,
      ∃ zN ∈ q.1.2.1.2 0 b, ∀ i, z.1.1.1 (wallSlot k i) = zN.1.1.1 i ∧
        z.1.2.1 (wallSlot k i) = zN.1.2.1 i) ∧
    ∀ w ∈ ((X.productBdry x).app L (q, s)).1.2.2 (Fin.last k) j b,
      ∃ zS ∈ q.1.2.1.2 1 b, ∀ i, w.2.1 (wallSlot k i) = zS.1.1.1 i ∧
        w.2.2 (wallSlot k i) = zS.1.2.1 i := by
  constructor
  · intro z hz
    obtain ⟨zN, hN, e, p, hS, h1, -⟩ :=
      (X.productBdryStrata_castSucc _ _ _ _ j b).subset hz
    refine ⟨zN, hN, fun i => ?_⟩
    obtain ⟨a, a'⟩ := shiftInf_wallSlot X s.2 hS i
    rw [h1]
    refine ⟨?_, ?_⟩
    · show wallSlotEmb k zN.1.1.1 (wallSlot k i) + shiftInf 0 p.1 (wallSlot k i) = _
      rw [a, add_zero, wallSlotEmb_apply]
    · show wallSlotEmb k zN.1.2.1 (wallSlot k i) + shiftInf 0 p.2 (wallSlot k i) = _
      rw [a', add_zero, wallSlotEmb_apply]
  · intro w hw
    obtain ⟨v, ⟨zS, hS, rfl⟩, p, hp, -, h2⟩ :=
      (congrFun (congrFun (Fin.lastCases_last (motive := fun i : Fin (k + 1) =>
        Fin ((i : ℕ) + 1) → Fin x.1 → Set (WallGraph n L.unop.len))) j) b).subset hw
    refine ⟨zS, hS, fun i => ?_⟩
    obtain ⟨a, a'⟩ := shiftInf_wallSlot X s.2 hp i
    rw [h2]
    refine ⟨?_, ?_⟩
    · show wallSlotEmb k zS.1.1.1 (wallSlot k i) + shiftInf 0 p.1 (wallSlot k i) = _
      rw [a, add_zero, wallSlotEmb_apply]
    · show wallSlotEmb k zS.1.2.1 (wallSlot k i) + shiftInf 0 p.2 (wallSlot k i) = _
      rw [a', add_zero, wallSlotEmb_apply]

/-- Rotating the framing of a bordism and the frames by one family of orthogonal matrices does not
change the product: the frame coordinates of the bordism are read in the rotated frames. -/
theorem product_rotate {x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L)
    (q : ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x).obj L)
    (s : X.smoothFrames.obj L) :
    (X.product.1.app x).app L
        (smulApp _ ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x) g q,
          smulApp _ _ g s) = (X.product.1.app x).app L (q, s) :=
  X.product_invariant x L g q s

/-- The same for manifolds with free boundary. -/
theorem productBdry_rotate {x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L)
    (q : ((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x).obj L)
    (s : X.smoothFrames.obj L) :
    (X.productBdry x).app L
        (smulApp _ ((boundarySuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x) g q,
          smulApp _ _ g s) = (X.productBdry x).app L (q, s) :=
  X.productBdry_invariant x L g q s

/-- A framed bordism, included among the manifolds with free boundary as one whose boundary is
empty, has as product the included product, with all its strata and walls. -/
theorem productBdry_included {x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (q : ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x).obj L)
    (s : X.smoothFrames.obj L) :
    (X.productBdry x).app L
        (((Functor.whiskerRight (cubeProductModMap _ k X.length_eq
          (Functor.uncurry.map (halfIntervalEndModInclusion (n - (k + 1))))) (Mod.forget _)).app
            x).app L q, s) =
      ((X.inclusion.app x.1).app x.2).app L ((X.product.1.app x).app L (q, s)) :=
  (congrArg (fun φ => φ.app L (q, s)) (X.product_inclusion x)).symm

/-- Over the boundary of the looped directions the products are empty. -/
theorem product_looped {x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (q : ((framedSuspension k (n - (k + 1)) X.length_eq ⋙ Mod.forget _).obj x).obj L)
    (s : X.smoothFrames.obj L)
    (h : (UnitPart.looped k (morphismIndex n k)).Mem q.1.1) (j : Fin (k + 1)) (b : Fin x.1) :
    ((X.product.1.app x).app L (q, s)).1.2.1 j b = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨zN, hN, -⟩ := hz
  exact (StructuredSingularityDatum.framed_empty_of_unitPoint _ (q.2 h) b).subset hN

/-- **Framed data.** Over a framed datum the object at the standard frame of a label, smoothed as
its cone has it, is the link object of that datum with its product walls. -/
theorem linkObject_toStructured (Y : SingularityDatum n (k + 1))
    (x : Y.Label (Fin.last (k + 1))) :
    Y.toStructured.linkObject.app (op ⦋0⦌) (Y.linkFrame x) =
      Y.below.toStructuredTuple (Y.linkObject x) :=
  StructuredShape.Tuple.ext (linkIntervalsOver_zero n k)
    (fun j _ => Y.smoothedCylinder_linkSmoothing x j)
    fun i j b => by
      rw [Fin.fin_one_eq_zero b]
      exact Y.smoothedWalls_linkSmoothing x i j

/-- **One body.** The object at a smoothed family of frames is the fibre viewed through the frames,
and it is a simplex of closed bordisms because the moves are a smoothing. -/
theorem linkObject_eq_viewedFibre {L : SimplexCategoryᵒᵖ} (s : X.smoothFrames.obj L) :
    X.linkObject.app L s = X.viewedFibre s ∧ X.IsSmoothing s.1.1 s.1.2 :=
  ⟨rfl, s.2⟩

/-- **`x̃ ↦ E_x̃` is equivariant.** The end of the half-interval and the frames rotated by the
same `g` have as product the object at the frames. -/
theorem product_endElement_rotate (g : (orthogonalSing (n - (k + 1))) _⦋0⦌)
    (s : X.smoothFrames _⦋0⦌) :
    (X.product.1.app ((1 : ℕ), op (morphismIndex n k))).app (op ⦋0⦌)
        (smulApp (orthogonalSing (n - (k + 1))) ((framedSuspension k (n - (k + 1)) X.length_eq ⋙
          Mod.forget _).obj ((1 : ℕ), op (morphismIndex n k))) g (endElement X),
          smulApp (orthogonalSing (n - (k + 1))) X.smoothFrames g s) =
      X.linkObject.app (op ⦋0⦌) s :=
  (product_rotate X g (endElement X) s).trans (product_endElement_eq_linkObject X s)

/-- **Equivariance.** Rotating the frames by `g` keeps the moved points and turns the tangent
vectors of the object in the last `n - (k + 1)` directions by `g`, with the same values. -/
theorem linkObject_rotate {L : SimplexCategoryᵒᵖ}
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)).obj L)
    (s : X.smoothFrames.obj L) (j : Fin (k + 1))
    (z : X.below.toStructuredShape.Graph j L.unop.len) :
    z ∈ (X.linkObject.app L (smulApp _ _ g s)).1.2.1 j (0 : Fin 1) ↔
      (((z.1.1, z.1.2.1, timeRotation k
        ((show C(ExtSimplex L.unop.len, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) from g)
          z.1.1.2.2)⁻¹ z.1.2.2), z.2) : X.below.toStructuredShape.Graph j L.unop.len) ∈
        (X.linkObject.app L s).1.2.1 j (0 : Fin 1) :=
  StructuredSingularityDatum.mem_smoothedCylinder_smul _ _

/-! ### Domain walls -/

/-- The link of a domain wall has a point on each side, with zero velocity in `ℝ^∞`. -/
theorem exists_wall_link_point (d : ℕ) (s : Bool) :
    ∃ z ∈ (wallDatum d).link (Fin.last 0) PUnit.unit 0,
      z.1.1.1 = shiftInf (if s then 0 else 1) 0 ∧ z.1.2.1 = shiftInf 0 0 ∧
        z.2.proj.ofTopology = s := by
  let t : Fin (d + 1) → ℝ := fun i => if (i : ℕ) = 0 then 7 / 8 else 1 / 2
  have hb : ((t, ExtSimplex.vertex 0) : (Fin (d + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (d + 1) 0) := by
    intro i
    simp only [linkIntervals, Nat.not_lt_zero, if_false]
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, if_true, t]
      exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
    · simp only [hi, if_false, t]
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  refine ⟨(((shiftInf (if s then 0 else 1) 0, (t, ExtSimplex.vertex 0)), (shiftInf 0 0, 0)),
    ⟨WithTopology.toTopology ⊥ s, wallFrame d s 0⟩),
    Set.mem_iUnion.2 ⟨if s then 0 else 1, mem_wallPoints.2 ⟨?_, hb, rfl, ?_⟩⟩, rfl, rfl, rfl⟩
  · cases s <;> simp
  · cases s <;> rfl

/-- The first coordinate of a point of a link stays where it is under the move of the cone. -/
theorem linkEmb_first (v : ℕ → ℝ) : linkEmb 0 0 v 0 = v 0 :=
  linkEmb_apply_linkCoord le_rfl v 0

/-- The product of the end of the half-interval with the fibre of a domain wall has the two
points of the fibre, one on each side. -/
theorem exists_mem_product_wallDatum (d : ℕ) (s : Bool) :
    ∃ z ∈ (((wallDatum d).toStructured.product.1.app ((1 : ℕ), op (morphismIndex (d + 1) 0))).app
        (op ⦋0⦌) (endElement (wallDatum d).toStructured,
          (wallDatum d).linkFrame PUnit.unit)).1.2.1 0 (0 : Fin 1),
      z.2.proj.ofTopology = s ∧ z.1.1.1 0 = if s then 0 else 1 := by
  obtain ⟨z, hz, h1, -, h3⟩ := exists_wall_link_point d s
  refine ⟨linkGraph 0 0 z, ?_, h3, (linkEmb_first _).trans (by rw [h1]; rfl)⟩
  refine (product_endElement (wallDatum d).toStructured _ 0).symm.subset ?_
  exact ((wallDatum d).smoothedCylinder_linkSmoothing PUnit.unit 0).symm.subset ⟨z, hz, rfl⟩

/-- The product of the half-interval with the fibre of a domain wall is a wall with its two
sides: each point of the fibre times the inside of the half-interval, at the radial coordinate
`1/2` of the half-interval, and the singular stratum. -/
theorem exists_mem_productBdry_wallDatum (d : ℕ) (s : Bool) :
    let X := (wallDatum d).toStructured
    let P := ((X.productBdry ((1 : ℕ), op (morphismIndex (d + 1) 1))).app (op ⦋0⦌)
      (X.halfCell, (wallDatum d).linkFrame PUnit.unit)).1.2
    (∃ z ∈ P.1 0 (0 : Fin 1), z.2.proj.ofTopology = s ∧ z.1.1.1 0 = 1 / 2 ∧
        z.1.1.1 1 = if s then 0 else 1) ∧
      (P.1 (Fin.last 1) (0 : Fin 1)).Nonempty := by
  intro X P
  obtain ⟨z, hz, h1, h2, h3⟩ := exists_wall_link_point d s
  have he : (wallDatum d).toStructuredTuple ((wallDatum d).cone PUnit.unit) =
      (X.productBdry ((1 : ℕ), op (morphismIndex (d + 1) 1))).app (op ⦋0⦌)
        (X.halfCell, (wallDatum d).linkFrame PUnit.unit) :=
    (wallDatum d).toStructuredTuple_cone PUnit.unit
  refine ⟨⟨bendPoint (wallDatum d).coneDirection (1 / 2) (linkGraph 0 0 z), ?_, h3, ?_, ?_⟩, ?_⟩
  · show _ ∈ ((X.productBdry ((1 : ℕ), op (morphismIndex (d + 1) 1))).app (op ⦋0⦌)
      (X.halfCell, (wallDatum d).linkFrame PUnit.unit)).1.2.1 0 (0 : Fin 1)
    rw [← he]
    exact ((wallDatum d).coneGraphs_castSucc PUnit.unit 0 0).symm.subset
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, _, ⟨z, hz, rfl⟩, rfl⟩
  · exact (coneRadial_eq_self (by norm_num [abs_le]))
  · show linkEmb 0 0 z.1.1.1 0 = _
    rw [linkEmb_first, h1]
    rfl
  · show (((X.productBdry ((1 : ℕ), op (morphismIndex (d + 1) 1))).app (op ⦋0⦌)
      (X.halfCell, (wallDatum d).linkFrame PUnit.unit)).1.2.1 (Fin.last 1) (0 : Fin 1)).Nonempty
    rw [← he]
    refine ⟨(((0, (fun i => 1 / 2, ExtSimplex.vertex 0)), (0, 0)),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, vertexFrame (wallDatum d).length_le 0⟩),
      ((wallDatum d).coneGraphs_last PUnit.unit (0 : Fin 1)).symm.subset
      ⟨rfl, fun q => ?_, fun _ _ => rfl, rfl, fun q _ => rfl, rfl⟩⟩
    rw [(SingularityDatum.coneIntervals_span q _).1, (SingularityDatum.coneIntervals_span q _).2]
    norm_num

/-- The wall of that singular stratum has the two points of the fibre, one on each side, at the
radial coordinate `0`. -/
theorem exists_mem_productBdry_wallDatum_wall (d : ℕ) (s : Bool) :
    ∃ w ∈ (((wallDatum d).toStructured.productBdry ((1 : ℕ), op (morphismIndex (d + 1) 1))).app
        (op ⦋0⦌) (halfElement (wallDatum d).toStructured,
          (wallDatum d).linkFrame PUnit.unit)).1.2.2 (Fin.last 0) 0 (0 : Fin 1),
      w.2.1 0 = 0 ∧ w.2.1 1 = if s then 0 else 1 := by
  obtain ⟨z, hz, h1, -, -⟩ := exists_wall_link_point d s
  obtain ⟨w, hw, -, hp⟩ := exists_mem_productBdry_wall (wallDatum d).toStructured
    ((wallDatum d).linkFrame PUnit.unit) 0
    (e := (z.1.1.1, z.1.2.1)) (p := (linkEmb 0 0 z.1.1.1, linkEmb 0 0 z.1.2.1))
    ⟨((wallDatum d).mem_linkVectors_toStructured PUnit.unit).2 ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨w, hw, by rw [hp]; rfl, ?_⟩
  rw [hp]
  show linkEmb 0 0 z.1.1.1 0 = _
  rw [linkEmb_first, h1]
  rfl

/-- **The two points of a wall have opposite framings.** Over a domain wall the product with the end
of the half-interval has, on each side and with every vector `u`, a point with the value of `u` in
the frame of that side: the radial vector is reversed on the negative side alone. -/
theorem exists_mem_product_wallDatum_vector (d : ℕ) (s : Bool) (u : Fin (d + 1) → ℝ) :
    ∃ z ∈ (((wallDatum d).toStructured.product.1.app ((1 : ℕ), op (morphismIndex (d + 1) 0))).app
        (op ⦋0⦌) (endElement (wallDatum d).toStructured,
          (wallDatum d).linkFrame PUnit.unit)).1.2.1 0 (0 : Fin 1),
      z.1.1.1 0 = (if s then 0 else 1) ∧ z.1.2.2 = u ∧
        z.2 = ⟨WithTopology.toTopology ⊥ s, wallFrame d s u⟩ := by
  let t : Fin (d + 1) → ℝ := fun i => if (i : ℕ) = 0 then 7 / 8 else 1 / 2
  have hb : ((t, ExtSimplex.vertex 0) : (Fin (d + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (d + 1) 0) := by
    intro i
    simp only [linkIntervals, Nat.not_lt_zero, if_false]
    by_cases hi : (i : ℕ) = 0
    · simp only [hi, if_true, t]
      exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
    · simp only [hi, if_false, t]
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  let y : StratumGraph (d + 1) 0 Bool 0 :=
    (((shiftInf (if s then 0 else 1) 0, (t, ExtSimplex.vertex 0)), (shiftInf 0 0, u)),
      ⟨WithTopology.toTopology ⊥ s, wallFrame d s u⟩)
  have hy : y ∈ (wallDatum d).link (Fin.last 0) PUnit.unit 0 := by
    refine Set.mem_iUnion.2 ⟨if s then 0 else 1, mem_wallPoints.2 ⟨?_, hb, rfl, ?_⟩⟩
    · cases s <;> simp [y]
    · cases s <;> rfl
  refine ⟨linkGraph 0 0 y, ?_, (linkEmb_first _).trans (by simp [y, shiftInf]), rfl, rfl⟩
  refine (product_endElement (wallDatum d).toStructured _ 0).symm.subset ?_
  exact ((wallDatum d).smoothedCylinder_linkSmoothing PUnit.unit 0).symm.subset ⟨y, hy, rfl⟩

/-- The object of the fibre of a domain wall has the two points, with opposite framings. -/
theorem exists_mem_linkObject_wallDatum (d : ℕ) (s : Bool) (u : Fin (d + 1) → ℝ) :
    ∃ z ∈ ((wallDatum d).toStructured.linkObject.app (op ⦋0⦌)
        ((wallDatum d).linkFrame PUnit.unit)).1.2.1 0 (0 : Fin 1),
      z.1.1.1 0 = (if s then 0 else 1) ∧ z.1.2.2 = u ∧
        z.2 = ⟨WithTopology.toTopology ⊥ s, wallFrame d s u⟩ := by
  obtain ⟨z, hz, h⟩ := exists_mem_product_wallDatum_vector d s u
  exact ⟨z, (product_endElement (wallDatum d).toStructured _ 0).subset hz, h⟩

/-- **Equivariance, with values.** Over a domain wall, with the frame of the wall negated, the
product with the end of the half-interval has on each side and with every vector `u` a point with
the value of the vector whose first component, the radial one, is that of `u` and whose components
along the wall are negated. -/
theorem exists_mem_product_wallDatum_neg (d : ℕ) (s : Bool) (u : Fin (d + 1) → ℝ) :
    ∃ g : Matrix.orthogonalGroup (Fin (d + 1 - (0 + 1))) ℝ, g.1 = -1 ∧
      ∃ z ∈ (((wallDatum d).toStructured.product.1.app ((1 : ℕ), op (morphismIndex (d + 1) 0))).app
          (op ⦋0⦌) (endElement (wallDatum d).toStructured,
            smulApp (orthogonalSing (d + 1 - (0 + 1))) (wallDatum d).toStructured.smoothFrames
              (ContinuousMap.const _ g) ((wallDatum d).linkFrame PUnit.unit))).1.2.1 0 (0 : Fin 1),
        z.1.1.1 0 = (if s then 0 else 1) ∧ z.1.2.2 = u ∧
          z.2 = ⟨WithTopology.toTopology ⊥ s,
            wallFrame d s fun i => if i = 0 then u i else -u i⟩ := by
  let g : Matrix.orthogonalGroup (Fin (d + 1 - (0 + 1))) ℝ :=
    ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩
  obtain ⟨z, hz, h1, h2, h3⟩ :=
    exists_mem_linkObject_wallDatum d s fun i => if i = 0 then u i else -u i
  refine ⟨g, rfl, ((z.1.1, z.1.2.1, u), z.2), ?_, h1, rfl, h3⟩
  rw [product_endElement_eq_linkObject]
  refine (linkObject_rotate (wallDatum d).toStructured _ _ 0 _).2 ?_
  have hg : (g⁻¹).1 = -1 := by
    show star (-1 : Matrix (Fin (d + 1 - (0 + 1))) (Fin (d + 1 - (0 + 1))) ℝ) = -1
    simp
  have hu : timeRotation 0 g⁻¹ u = z.1.2.2 := by
    rw [h2]
    funext i
    show (if h : 0 < (i : ℕ) then _ else u i) = _
    by_cases hi : i = 0
    · subst hi
      simp
    · have hi' : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
      rw [dif_pos hi', if_neg hi, hg, Matrix.neg_mulVec, Matrix.one_mulVec]
      exact congrArg (fun j => -u j) (Fin.ext (Nat.sub_add_cancel hi'))
  refine Eq.mpr (congrArg (· ∈ _) ?_) hz
  exact Prod.ext (Prod.ext rfl (Prod.ext rfl hu)) rfl

/-! ### A sphere -/

/-- **A fibre sphere.** For the datum with a sphere `S^i` as link there is a smoothed frame at
which the product with the end of the half-interval is the sphere: read at the moved places, its
points fill the unit sphere of the first `i + 1` body coordinates. -/
theorem exists_product_sphere (n : ℕ) (i : Fin n) :
    ∃ (X : StructuredSingularityDatum n (i.val + 1)) (s : X.smoothFrames _⦋0⦌),
      (fun z q => z.1.1.1 (i.val + linkBody i.val q)) ''
          ((X.product.1.app ((1 : ℕ), op (morphismIndex n i.val))).app (op ⦋0⦌)
            (endElement X, s)).1.2.1 0 (0 : Fin 1) =
        {v | ∑ q : Fin (i.val + 1), v q ^ 2 = 1 ∧ ∀ p, i.val < p → v p = 0} := by
  let Y := LinkSanity.sphere n i
  let X := Y.datum.toStructured
  let α : X.TopFrame :=
    ⟨WithTopology.toTopology ⊥ Y.singularLabel, EuclideanSpace.basisFun (Fin (n - (i.val + 1))) ℝ⟩
  refine ⟨X, ⟨(_, _), X.isSmoothing_movedFibre α⟩, ?_⟩
  refine (congrArg (_ '' ·) (product_endElement X _ 0)).trans ?_
  show _ '' X.smoothedCylinder (fun _ => α) (X.movedFibre α) 0 = _
  rw [X.smoothedCylinder_movedFibre α 0,
    show X.toStructuredShape.frameCylinder (Fin.last i.val) α 0 =
      Y.datum.link (Fin.last i.val) Y.singularLabel 0 from
      OfFramedSanity.frameCylinder_standard Y.datum (Fin.last i.val) Y.singularLabel 0,
    show Y.datum.link (Fin.last i.val) Y.singularLabel 0 =
      (Link.baseDatum i).baseGraph (Link.regularLabel i.val) '' Y.cell.1.2 (0 : Fin 1) from
      congrFun (SingularityDatum.baseInclusion_graphs (Link.baseDatum i)
        (Link.regularLabel i.val) _ Y.cell).2.1 0]
  refine (Set.image_image _ _ _).trans ((Set.image_image _ _ _).trans ?_)
  rw [← sphereTuple_points i (DatumSanity.standardFrame n)]
  refine Set.image_congr fun z _ => funext fun q => ?_
  show linkEmb i.val i.val (prefixInf i.val 1 z.1.1.1) (i.val + linkBody i.val q) = z.1.1.1 q
  rw [show i.val + linkBody i.val q = linkCoord i.val i.val (i.val + q) by
      rw [linkCoord_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left],
    linkEmb_apply_linkCoord le_rfl]
  simp [prefixInf]

/-- **Example 4.3.10 with an arbitrary framed `Y`, framed labels in place of `BO(n)`.** For the
datum of a point over a closed framed manifold `Y` the product with the half-interval has a vertex,
and every vector of `Y` is identified with a vector of the wall at the radial coordinate `0`: the
cone on `Y`. -/
theorem productBdry_link_cone {n : ℕ} {i : Fin n} (Y : Link n i) :
    let X := Y.datum.toStructured
    let α : X.TopFrame :=
      ⟨WithTopology.toTopology ⊥ Y.singularLabel,
        EuclideanSpace.basisFun (Fin (n - (i.val + 1))) ℝ⟩
    let P := ((X.productBdry ((1 : ℕ), op (morphismIndex n (i.val + 1)))).app (op ⦋0⦌)
      (halfElement X, (⟨(ContinuousMap.const _ α, X.movedFibre α),
        X.isSmoothing_movedFibre α⟩ : X.smoothFrames _⦋0⦌))).1.2
    (P.1 (Fin.last (i.val + 1)) (0 : Fin 1)).Nonempty ∧
      ∀ z ∈ Y.cell.1.2 (0 : Fin 1), ∃ w ∈ P.2 (Fin.last i.val) 0 (0 : Fin 1),
        w.1.2 = (prefixInf i.val 1 z.1.1.1, prefixInf i.val 0 z.1.2.1) ∧ w.2.1 0 = 0 ∧
          w.2 = (shiftInf 0 (linkEmb i.val i.val (prefixInf i.val 1 z.1.1.1)),
            shiftInf 0 (linkEmb i.val i.val (prefixInf i.val 0 z.1.2.1))) := by
  intro X α P
  obtain ⟨w, hw, -⟩ := exists_mem_productBdry_top X
    (⟨(ContinuousMap.const _ α, X.movedFibre α), X.isSmoothing_movedFibre α⟩ :
      X.smoothFrames _⦋0⦌) 0
  refine ⟨⟨w, hw⟩, fun z hz => ?_⟩
  have hL : (Link.baseDatum i).baseGraph (Link.regularLabel i.val) z ∈
      X.toStructuredShape.frameCylinder (Fin.last i.val) α 0 := by
    rw [show X.toStructuredShape.frameCylinder (Fin.last i.val) α 0 =
        Y.datum.link (Fin.last i.val) Y.singularLabel 0 from
        OfFramedSanity.frameCylinder_standard Y.datum (Fin.last i.val) Y.singularLabel 0,
      show Y.datum.link (Fin.last i.val) Y.singularLabel 0 =
        (Link.baseDatum i).baseGraph (Link.regularLabel i.val) '' Y.cell.1.2 (0 : Fin 1) from
        congrFun (SingularityDatum.baseInclusion_graphs (Link.baseDatum i)
          (Link.regularLabel i.val) _ Y.cell).2.1 0]
    exact ⟨z, hz, rfl⟩
  obtain ⟨-, -, b, v, -, hl⟩ := hL
  obtain ⟨w, hw, he, hp⟩ := exists_mem_productBdry_wall X
    (⟨(ContinuousMap.const _ α, X.movedFibre α), X.isSmoothing_movedFibre α⟩ :
      X.smoothFrames _⦋0⦌) 0 (e := (prefixInf i.val 1 z.1.1.1, prefixInf i.val 0 z.1.2.1))
    (p := (linkEmb i.val i.val (prefixInf i.val 1 z.1.1.1),
      linkEmb i.val i.val (prefixInf i.val 0 z.1.2.1))) ⟨⟨_, hl, rfl⟩, rfl⟩
  exact ⟨w, hw, he, by rw [hp]; rfl, hp⟩

/-! ### Framed data and the choice of the smoothing -/

/-- **The framed case.** For a framed datum the product with the end at the standard frame has the
strata of the link object. -/
theorem product_endElement_linkObject {n k : ℕ} (Y : SingularityDatum n (k + 1))
    (y : Y.Label (Fin.last (k + 1))) (j : Fin (k + 1)) :
    ((Y.toStructured.product.1.app ((1 : ℕ), op (morphismIndex n k))).app (op ⦋0⦌)
        (endElement Y.toStructured, Y.linkFrame y)).1.2.1 j (0 : Fin 1) =
      (Y.linkObject y).1.2 j (0 : Fin 1) :=
  (product_endElement Y.toStructured _ j).trans (Y.smoothedCylinder_linkSmoothing y j)

/-- With a point as link the component of the product of a bordism does not depend on the
smoothing. -/
theorem product_pointDatum_smoothing (d : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ)
    (q : ((framedSuspension 0 (1 - (0 + 1)) SimpleData.pointDatum.length_eq ⋙
      Mod.forget _).obj d) _⦋0⦌)
    (s t : SimpleData.pointDatum.smoothFrames _⦋0⦌) :
    SSet.π₀.mk ((SimpleData.pointDatum.product.1.app d).app (op ⦋0⦌) (q, s)) =
      SSet.π₀.mk ((SimpleData.pointDatum.product.1.app d).app (op ⦋0⦌) (q, t)) :=
  SimpleData.mk_product_eq d q s t

/-- **The choice of the smoothing in length one.** Over every datum of length one, whatever its
bundles and finite fibres, the component of the product of a bordism with the fibre over a frame
does not depend on the smoothing of that frame. -/
theorem product_smoothing_length_one {n : ℕ} (X : StructuredSingularityDatum n 1)
    (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (q : ((framedSuspension 0 (n - (0 + 1)) X.length_eq ⋙ Mod.forget _).obj x) _⦋0⦌)
    (s t : X.smoothFrames _⦋0⦌)
    (h : X.forgetSmoothing.app (op ⦋0⦌) s = X.forgetSmoothing.app (op ⦋0⦌) t) :
    SSet.π₀.mk ((X.product.1.app x).app (op ⦋0⦌) (q, s)) =
      SSet.π₀.mk ((X.product.1.app x).app (op ⦋0⦌) (q, t)) := by
  obtain ⟨e, h1, h0⟩ := X.exists_edge_of_forget_eq h
  rw [← h1, ← h0]
  exact X.mk_product_eq_of_edge x q e

open MonoidalCategory in
/-- **The product over the frames themselves in length one.** Up to homotopy the products with the
fibres come from exactly one family over the frames, without smoothings. -/
theorem existsUnique_product_length_one {n : ℕ} (X : StructuredSingularityDatum n 1)
    (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ∃! m : HomotopyClass ((framedSuspension 0 (n - (0 + 1)) X.length_eq ⋙ Mod.forget _).obj x ⊗
        X.singularFrames) ((Functor.uncurry.obj X.below.bord).obj x),
      HomotopyClass.precomp (_ ◁ X.forgetSmoothing) _ m = HomotopyClass.mk (X.product.1.app x) :=
  ((X.precomp_bijective_forgetSmoothing_lengthOne _).2 _).existsUnique _

open MonoidalCategory in
/-- **The products with the cones over the frames themselves in length one.** Up to homotopy they
come from exactly one family over the frames. -/
theorem existsUnique_productBdry_length_one {n : ℕ} (X : StructuredSingularityDatum n 1)
    (x : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
    ∃! m : HomotopyClass ((boundarySuspension 0 (n - (0 + 1)) X.length_eq ⋙ Mod.forget _).obj x ⊗
        X.singularFrames) ((X.bord.obj x.1).obj x.2),
      HomotopyClass.precomp (_ ◁ X.forgetSmoothing) _ m = HomotopyClass.mk (X.productBdry x) :=
  ((X.precomp_bijective_forgetSmoothing_lengthOne _).2 _).existsUnique _

/-- **The objects of the fibres over the frames themselves in length one.** Up to homotopy they
form exactly one family over the frames. -/
theorem existsUnique_linkObject_length_one {n : ℕ} (X : StructuredSingularityDatum n 1) :
    ∃! m : HomotopyClass X.singularFrames
        ((X.below.bord.obj (1 : ℕ)).obj (op (morphismIndex n 0))),
      HomotopyClass.precomp X.forgetSmoothing _ m = HomotopyClass.mk X.linkObject :=
  (X.precomp_bijective_forgetSmoothing_lengthOne _).1.existsUnique _

end CobordismSingularities.ProductSanity

import Canon.Lemmas.CobordismSingularities.Test.PointCone
import Canon.CobordismSingularities.Walls.Proofs.SideStrata
import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# The sides of bordisms with points as link

Let every link of a shape of length one consist of one point for each label of codimension zero,
each framed as the end of the half-interval, possibly with the last value negated.  In a bordism
of this shape the open stratum of a label, translated back by the position of its point and with
that sign undone, is together with the stratum of codimension one a bordism with the one point as
link: a side.  The sides determine the bordism, and sides with equal strata of codimension one
whose translates are disjoint come from one bordism.

## Main definitions

* `CobordismSingularities.Walls.IsSignedPointsLink X pos sgn`: the links.
* `CobordismSingularities.Walls.sideTriple`, `liftTriple`: the translation of triples and back.
* `CobordismSingularities.Walls.sideTuple`: the side of a label.
* `CobordismSingularities.Walls.unionTuple`: the bordism of given sides.

## Main results

* `CobordismSingularities.Walls.sideTuple_spatial`, `sideTuple_reindex`, `sideTuple_gamma`.
* `CobordismSingularities.Walls.disjoint_lift_sideTuple`: translated forward, sides are disjoint.
* `CobordismSingularities.Walls.sideTuple_injective`, `sideTuple_unionTuple`.
-/

open CategoryTheory Bundle HigherBord CobordismProgram

noncomputable section

namespace CobordismSingularities.Walls

open Test (IsPointLink)

variable {n l l' m m' : ℕ}

/-- The last value negated or not. -/
def flipLast (n : ℕ) (s : Bool) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).trans
    ((LinearEquiv.piCongrRight fun i : Fin (n + 1) =>
      if s = true ∧ i = Fin.last n then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ).trans
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm)

/-- The values of the flip. -/
theorem flipLast_apply (s : Bool) (v : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    flipLast n s v i = if s = true ∧ i = Fin.last n then -v i else v i := by
  by_cases h : s = true ∧ i = Fin.last n <;> simp [flipLast, h]

/-- The flip is its own inverse. -/
@[simp] theorem flipLast_flipLast (s : Bool) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    flipLast n s (flipLast n s v) = v := by
  refine PiLp.ext fun i => ?_
  rw [flipLast_apply, flipLast_apply]
  split <;> simp

/-- Every link has, for every label of codimension zero, one point at the position of the label,
framed as the end of the half-interval with the last value negated as the sign asks. -/
structure IsSignedPointsLink (X : SingularityShape (n + 1) 1) (pos : X.Label 0 → ℕ → ℝ)
    (sgn : X.Label 0 → Bool) : Prop where
  /-- The shape is a singularity datum. -/
  isLink : ∀ i x, X.IsLink i x
  /-- The positions are finitely supported. -/
  finite : ∀ a, ∃ N, ∀ p, N ≤ p → pos a p = 0
  /-- A triple of a link lies over the position of its label, without position velocity, and
  has as value the signed vector in the frame. -/
  mem : ∀ x, ∀ z ∈ X.link 0 x 0, z.1.1.1 = pos z.2.proj.ofTopology ∧ z.1.2.1 = 0 ∧
    (z.2.snd : EuclideanSpace ℝ (Fin (n + 1))) = flipLast n (sgn z.2.proj.ofTopology)
      (∑ i, z.1.2.2 i • halfIntervalFrame n i)
  /-- Every label and every vector in the directions of the cylinder occur. -/
  exists_mem : ∀ x a (u : Fin (n + 1) → ℝ), ∃ z ∈ X.link 0 x 0,
    z.2.proj.ofTopology = a ∧ z.1.2.2 = u

/-- The place in a bordism of a position in a link: the odd positions. -/
def linkPos (v : ℕ → ℝ) : ℕ → ℝ := linkEmb 1 0 v

/-- It has no first component. -/
theorem linkPos_zero_apply (v : ℕ → ℝ) : linkPos v 0 = 0 :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => by simp [linkCoord] at hp

/-- It is finitely supported with the position. -/
theorem linkPos_finite {v : ℕ → ℝ} (h : ∃ N, ∀ p, N ≤ p → v p = 0) :
    ∃ N, ∀ p, N ≤ p → linkPos v p = 0 := by
  obtain ⟨N, hN⟩ := h
  refine ⟨2 * N + 1, fun q hq => ?_⟩
  by_cases hr : ∃ p, linkCoord 1 0 p = q
  · obtain ⟨p, rfl⟩ := hr
    rw [linkPos, linkEmb_apply_linkCoord (Nat.zero_le 1)]
    refine hN p ?_
    simp [linkCoord, linkBody] at hq
    omega
  · exact Function.extend_apply' _ _ _ hr

variable {X Y : SingularityShape (n + 1) 1}

/-- The translation back of a triple of the side `a`. -/
def sideTriple (pos : X.Label 0 → ℕ → ℝ) (sgn : X.Label 0 → Bool) (Y : SingularityShape (n + 1) 1)
    [Unique (Y.Label 0)] (a : X.Label 0) (z : X.Graph 0 l) : Y.Graph 0 l :=
  relabel (fun _ => (default : Y.Label 0)) (flipLast n (sgn a)) (translate (-linkPos (pos a)) z)

/-- A triple of a side put at its place. -/
def liftTriple (pos : X.Label 0 → ℕ → ℝ) (sgn : X.Label 0 → Bool) (a : X.Label 0)
    (z : Y.Graph 0 l) : X.Graph 0 l :=
  translate (linkPos (pos a)) (relabel (fun _ => a) (flipLast n (sgn a)) z)

/-- A triple of the stratum of codimension one with the label of another shape. -/
def wallLabelled (X : SingularityShape (n + 1) 1) (Y : SingularityShape (n + 1) 1)
    [Unique (Y.Label (0 : Fin 1).succ)] (z : X.Graph (0 : Fin 1).succ l) :
    Y.Graph (0 : Fin 1).succ l :=
  relabel (fun _ => (default : Y.Label (0 : Fin 1).succ)) (LinearEquiv.refl ℝ _) z

section Triples

variable (pos : X.Label 0 → ℕ → ℝ) (sgn : X.Label 0 → Bool) [Unique (Y.Label 0)]

/-- Putting a triple at its place and translating it back gives it again. -/
theorem sideTriple_liftTriple (a : X.Label 0) (z : Y.Graph 0 l) :
    sideTriple pos sgn Y a (liftTriple pos sgn a z) = z := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) (TotalSpace.ext ?_ (heq_of_eq ?_))
  · show z.1.1.1 + linkPos (pos a) + -linkPos (pos a) = z.1.1.1
    exact add_neg_cancel_right _ _
  · exact congrArg (WithTopology.toTopology ⊥) (Subsingleton.elim (α := Y.Label 0) _ _)
  · exact flipLast_flipLast _ _

/-- Translating a triple of the label back and putting it at its place gives it again. -/
theorem liftTriple_sideTriple {a : X.Label 0} {z : X.Graph 0 l}
    (hz : z.2.proj.ofTopology = a) : liftTriple pos sgn a (sideTriple pos sgn Y a z) = z := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) (TotalSpace.ext ?_ (heq_of_eq ?_))
  · show z.1.1.1 + -linkPos (pos a) + linkPos (pos a) = z.1.1.1
    exact neg_add_cancel_right _ _
  · exact congrArg (WithTopology.toTopology ⊥) hz.symm
  · exact flipLast_flipLast _ _

/-- A part with the label `a`, translated back, consists of the triples whose lifts are in it. -/
theorem mem_image_sideTriple {a : X.Label 0} {G : Set (X.Graph 0 l)} {z : Y.Graph 0 l} :
    z ∈ sideTriple pos sgn Y a '' (G ∩ {w | w.2.proj.ofTopology = a}) ↔
      liftTriple pos sgn a z ∈ G := by
  constructor
  · rintro ⟨w, ⟨hw, hwa⟩, rfl⟩
    rwa [liftTriple_sideTriple pos sgn hwa]
  · exact fun h => ⟨_, ⟨h, rfl⟩, sideTriple_liftTriple pos sgn a z⟩

/-- A part put at its place consists of the triples of the label whose translates are in it. -/
theorem mem_image_liftTriple {a : X.Label 0} {G : Set (Y.Graph 0 l)} {z : X.Graph 0 l} :
    z ∈ liftTriple pos sgn a '' G ↔
      z.2.proj.ofTopology = a ∧ sideTriple pos sgn Y a z ∈ G := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨rfl, (sideTriple_liftTriple pos sgn a w).symm ▸ hw⟩
  · exact fun h => ⟨_, h.2, liftTriple_sideTriple pos sgn h.1⟩

end Triples

variable {pos : X.Label 0 → ℕ → ℝ} {sgn : X.Label 0 → Bool}

/-- **The cone on the points, one side at a time.**  A triple of the label `a` is in the product
of a stratum with the cones exactly when its translate is in the product with the cone on the
point. -/
theorem mem_coneGraph_sideTriple [Unique (Y.Label 0)] [Unique (Y.Label (0 : Fin 1).succ)]
    (hX : IsSignedPointsLink X pos sgn) (hY : IsPointLink Y) {a : X.Label 0}
    {G : Set (X.Graph (0 : Fin 1).succ l)} {z : X.Graph 0 l} (hz : z.2.proj.ofTopology = a) :
    z ∈ X.coneGraph 0 0 G ↔ sideTriple pos sgn Y a z ∈ Y.coneGraph 0 0 (wallLabelled X Y '' G) := by
  constructor
  · rintro ⟨zS, hS, zE, hE, r, b, hr, h1, h2, h3, h4⟩
    obtain ⟨hx, hvx, hval⟩ := hX.mem _ _ hE
    have ha : zE.2.proj.ofTopology = a := by rw [← h4]; exact hz
    obtain ⟨zE', hE', hu⟩ := hY.exists_mem (wallLabelled X Y zS).2.proj.ofTopology
      (linkDirection (n + 1) 0 b zS.2.snd)
    obtain ⟨hx', hvx', hval'⟩ := hY.mem _ _ hE'
    refine ⟨_, ⟨zS, hS, rfl⟩, zE', hE', r, b, hr, ?_, ?_, hu, ?_⟩
    · rw [hx', Test.linkEmb_zero, add_zero]
      refine Prod.ext ?_ (congrArg Prod.snd h1 :)
      show z.1.1.1 + -linkPos (pos a) = _
      rw [congrArg Prod.fst h1, hx, ha, linkPos]
      show _ + zS.1.1.1 + -linkEmb 1 0 (pos a) = _ + zS.1.1.1
      simp only [Fin.val_zero]
      abel
    · rw [hvx', Test.linkEmb_zero, add_zero]
      rw [hvx, Test.linkEmb_zero, add_zero] at h2
      exact h2
    · refine TotalSpace.ext ?_ (heq_of_eq ?_)
      · exact congrArg (WithTopology.toTopology ⊥) (Subsingleton.elim (α := Y.Label 0) _ _)
      · show flipLast n (sgn a) z.2.snd = zE'.2.snd
        rw [show (z.2.snd : EuclideanSpace ℝ (Fin (n + 1))) = zE.2.snd from congrArg
          (fun y : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
            (Bundle.Trivial (WithDiscreteTopology (X.Label _)) (EuclideanSpace ℝ (Fin (n + 1)))) =>
              (y.snd : EuclideanSpace ℝ (Fin (n + 1)))) h4, hval, ha, flipLast_flipLast, hval',
          h3, hu]
        rfl
  · rintro ⟨_, ⟨zS, hS, rfl⟩, zE', hE', r, b, hr, h1, h2, h3, h4⟩
    obtain ⟨hx', hvx', hval'⟩ := hY.mem _ _ hE'
    obtain ⟨zE, hE, ha, hu⟩ := hX.exists_mem zS.2.proj.ofTopology a
      (linkDirection (n + 1) 0 b zS.2.snd)
    obtain ⟨hx, hvx, hval⟩ := hX.mem _ _ hE
    refine ⟨zS, hS, zE, hE, r, b, hr, ?_, ?_, hu, ?_⟩
    · rw [hx', Test.linkEmb_zero, add_zero] at h1
      refine Prod.ext ?_ (congrArg Prod.snd h1 :)
      have e : z.1.1.1 + -linkPos (pos a) = _ := congrArg Prod.fst h1
      show z.1.1.1 = _
      rw [hx, ha, ← neg_add_cancel_right z.1.1.1 (linkPos (pos a)), e, linkPos]
      show _ + zS.1.1.1 + linkEmb 1 0 (pos a) = _ + linkEmb 1 0 (pos a) + zS.1.1.1
      simp only [Fin.val_zero]
      abel
    · rw [hvx', Test.linkEmb_zero, add_zero] at h2
      rw [hvx, Test.linkEmb_zero, add_zero]
      exact h2
    · refine TotalSpace.ext ?_ (heq_of_eq ?_)
      · exact congrArg (WithTopology.toTopology ⊥) (hz.trans ha.symm)
      · show (z.2.snd : EuclideanSpace ℝ (Fin (n + 1))) = zE.2.snd
        rw [hval, ha, hu, ← flipLast_flipLast (sgn a) z.2.snd]
        refine congrArg (flipLast n (sgn a)) ?_
        refine ((congrArg (fun y : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial (WithDiscreteTopology (Y.Label _)) (EuclideanSpace ℝ (Fin (n + 1)))) =>
            (y.snd : EuclideanSpace ℝ (Fin (n + 1)))) h4).trans hval').trans ?_
        rw [h3]
        rfl

/-- The graphs of the side of a label. -/
def sideGraphs (pos : X.Label 0 → ℕ → ℝ) (sgn : X.Label 0 → Bool) (Y : SingularityShape (n + 1) 1)
    [Unique (Y.Label 0)] [Unique (Y.Label (0 : Fin 1).succ)] (a : X.Label 0)
    (G : ∀ j : Fin 2, Fin m → Set (X.Graph j l)) : ∀ j : Fin 2, Fin m → Set (Y.Graph j l)
  | 0, β => sideTriple pos sgn Y a '' (G 0 β ∩ {w | w.2.proj.ofTopology = a})
  | 1, β => wallLabelled X Y '' G 1 β

variable {K K' : Fin (n + 1) → ℕ} {I : ∀ d : Fin (n + 1), IntSimplex (K d) l}
  {G : ∀ j : Fin 2, Fin m → Set (X.Graph j l)}

/-- Every position may be used by the open stratum. -/
theorem mem_stratumCoords_zero (p : ℕ) : p ∈ stratumCoords 1 0 := by
  rcases Nat.eq_zero_or_pos p with h | h
  · exact Or.inl (show p < 1 by omega)
  · exact Or.inr ⟨h, by simp⟩

/-- **The side of a label is a bordism with the point as link.** -/
theorem isTuple_sideGraphs [Unique (Y.Label 0)] [Unique (Y.Label (0 : Fin 1).succ)]
    (hX : IsSignedPointsLink X pos sgn) (hY : IsPointLink Y) (hG : X.IsTuple I G)
    (a : X.Label 0) : Y.IsTuple I (sideGraphs pos sgn Y a G) := by
  refine ⟨fun j => ?_, ⟨fun j β z hz p hp => ?_, fun i j β => ?_⟩, hY.isLink, hG.length_le⟩
  · match j with
    | 0 =>
      obtain ⟨N, hN⟩ := linkPos_finite (hX.finite a)
      have h := isStratum_labelPart (isStratum_translate (v := -linkPos (pos a)) (N := N) (hG.1 0)
          (fun p (hp : N ≤ p) => by simp [hN p hp]) (c := 1) fun p hp => by
            obtain rfl : p = 0 := by omega
            simp [linkPos_zero_apply])
        le_rfl {a} (fun _ => (default : Y.Label 0)) (flipLast n (sgn a))
      refine cast (congrArg (IsStratum (n := n + 1) (j := 0) 1 I) (funext fun β => ?_)) h
      ext z
      constructor
      · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hwa⟩, rfl⟩
        exact ⟨w, ⟨hw, hwa⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hwa⟩, rfl⟩
        exact ⟨_, ⟨⟨w, hw, rfl⟩, hwa⟩, rfl⟩
    | 1 =>
      have h := isStratum_labelPart (hG.1 (0 : Fin 1).succ) zero_le_one Set.univ
        (fun _ => (default : Y.Label (0 : Fin 1).succ)) (LinearEquiv.refl ℝ _)
      refine cast (congrArg (IsStratum (n := n + 1) (j := 1) 0 I) (funext fun β => ?_)) h
      show _ = wallLabelled X Y '' G 1 β
      congr 1
      exact Set.inter_univ _
  · match j with
    | 0 => exact absurd (mem_stratumCoords_zero p) hp
    | 1 =>
      obtain ⟨w, hw, rfl⟩ := hz
      exact hG.2.1 1 β w hw p hp
  · match i, j with
    | 0, 0 =>
      obtain ⟨ε, hε, hpos, hcone⟩ := hG.2.2 0 0 β
      refine ⟨ε, hε, hpos, fun z hlt => ?_⟩
      show z ∈ sideTriple pos sgn Y a '' _ ↔ z ∈ Y.coneGraph 0 0 (wallLabelled X Y '' G 1 β)
      rw [mem_image_sideTriple]
      refine (hcone _ ?_).trans ((mem_coneGraph_sideTriple hX hY rfl).trans ?_)
      · have h0 : (liftTriple pos sgn a z).1.1.1 (radialCoord 1 0) = z.1.1.1 (radialCoord 1 0) := by
          show z.1.1.1 (radialCoord 1 0) + linkPos (pos a) 0 = _
          rw [linkPos_zero_apply, add_zero]
        exact h0.symm ▸ hlt
      · show sideTriple pos sgn Y a (liftTriple pos sgn a z) ∈ _ ↔ _
        rw [sideTriple_liftTriple]
        rfl

/-- The side of a label of a tuple. -/
def sideTuple [Unique (Y.Label 0)] [Unique (Y.Label (0 : Fin 1).succ)]
    (hX : IsSignedPointsLink X pos sgn) (hY : IsPointLink Y) (a : X.Label 0)
    (p : X.Tuple m K l) : Y.Tuple m K l :=
  ⟨(p.1.1, sideGraphs pos sgn Y a p.1.2), isTuple_sideGraphs hX hY p.2 a⟩

section Natural

variable [Unique (Y.Label 0)] [Unique (Y.Label (0 : Fin 1).succ)]
  (hX : IsSignedPointsLink X pos sgn) (hY : IsPointLink Y) (a : X.Label 0)

/-- Sides commute with the spatial structure maps. -/
theorem sideTuple_spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) :
    sideTuple hX hY a (p.spatial f) = (sideTuple hX hY a p).spatial f := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => Set.ext fun z => ?_))
  match j with
  | 0 =>
    show z ∈ sideTriple pos sgn Y a '' _ ↔ GraphInf.map f z ∈ sideTriple pos sgn Y a '' _
    rw [mem_image_sideTriple, mem_image_sideTriple]
    rfl
  | 1 =>
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨GraphInf.map f w, hw, rfl⟩
    · rintro ⟨w, hw, e⟩
      refine ⟨(z.1, w.2), ?_, Prod.ext rfl (congrArg Prod.snd e :)⟩
      have e1 : w.1 = (GraphInf.map f z).1 := congrArg Prod.fst e
      show GraphInf.map f (z.1, w.2) ∈ p.1.2 1 β
      rwa [show GraphInf.map f (z.1, w.2) = w from Prod.ext e1.symm rfl]

/-- Sides commute with the simplicial structure maps. -/
theorem sideTuple_reindex (g : ∀ d : Fin (n + 1), Fin (K' d + 1) →o Fin (K d + 1))
    (p : X.Tuple m K l) : sideTuple hX hY a (p.reindex g) = (sideTuple hX hY a p).reindex g := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  match j with
  | 0 =>
    show sideTriple pos sgn Y a '' ((p.1.2 0 β ∩ {z | z.1.1.2 ∈ boxFamily fun d =>
        (p.1.1 d).reindex (g d)}) ∩ {w | w.2.proj.ofTopology = a}) = _
    rw [Set.inter_right_comm]
    exact Set.image_inter_preimage (sideTriple pos sgn Y a) _
      {z | z.1.1.2 ∈ boxFamily fun d => (p.1.1 d).reindex (g d)}
  | 1 =>
    exact Set.image_inter_preimage (wallLabelled X Y) _
      {z | z.1.1.2 ∈ boxFamily fun d => (p.1.1 d).reindex (g d)}

/-- Sides commute with pointed maps. -/
theorem sideTuple_gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : X.Tuple m K l) :
    sideTuple hX hY a (p.gamma f) = (sideTuple hX hY a p).gamma f := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => funext fun β => ?_))
  match j with
  | 0 =>
    show sideTriple pos sgn Y a ''
      ((⋃ β', ⋃ (_ : f β'.succ = β.succ), p.1.2 0 β') ∩ {w | w.2.proj.ofTopology = a}) = _
    simp only [Set.iUnion_inter, Set.image_iUnion]
    rfl
  | 1 => exact Set.image_iUnion₂ _ _

/-- **The sides determine the bordism.** -/
theorem sideTuple_injective [Nonempty (X.Label 0)] [Subsingleton (X.Label (0 : Fin 1).succ)]
    {p q : X.Tuple m K l} (h : ∀ a, sideTuple hX hY a p = sideTuple hX hY a q) : p = q := by
  have hI : p.1.1 = q.1.1 := congrArg (fun t => t.1.1) (h (Classical.arbitrary _))
  refine Subtype.ext (Prod.ext hI (funext fun j => funext fun β => Set.ext fun z => ?_))
  match j with
  | 0 =>
    have e := Set.ext_iff.1 (congrFun (congrFun (congrArg (fun t => t.1.2)
      (h z.2.proj.ofTopology)) 0) β) (sideTriple pos sgn Y z.2.proj.ofTopology z)
    change sideTriple pos sgn Y _ z ∈ sideTriple pos sgn Y _ '' _ ↔
      sideTriple pos sgn Y _ z ∈ sideTriple pos sgn Y _ '' _ at e
    rw [mem_image_sideTriple, mem_image_sideTriple, liftTriple_sideTriple pos sgn rfl] at e
    exact e
  | 1 =>
    have e : wallLabelled X Y '' p.1.2 1 β = wallLabelled X Y '' q.1.2 1 β :=
      congrFun (congrFun (congrArg (fun t => t.1.2) (h (Classical.arbitrary _))) 1) β
    refine Set.ext_iff.1 (Set.image_injective.2 (fun w w' hw => ?_) e) z
    refine Prod.ext (congrArg Prod.fst hw :) (TotalSpace.ext ?_ (heq_of_eq ?_))
    · exact congrArg (WithTopology.toTopology ⊥)
        (Subsingleton.elim (α := X.Label (0 : Fin 1).succ) _ _)
    · exact congrArg (fun y : Y.Graph (0 : Fin 1).succ l =>
        (y.2.snd : EuclideanSpace ℝ (Fin (n + 1 - 1)))) hw

/-- **Translated forward, the sides of a bordism are disjoint.** -/
theorem disjoint_lift_sideTuple (p : X.Tuple m K l) {a a' : X.Label 0} {β β' : Fin m}
    (hne : (a, β) ≠ (a', β')) :
    Disjoint ((fun z => z.1.1) '' (liftTriple pos sgn a '' (sideTuple hX hY a p).1.2 0 β))
      ((fun z => z.1.1) '' (liftTriple pos sgn a' '' (sideTuple hX hY a' p).1.2 0 β')) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := p.2.1 0
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
  obtain ⟨hza, hz⟩ := (mem_image_liftTriple pos sgn).1 hz
  obtain ⟨hza', hz'⟩ := (mem_image_liftTriple pos sgn).1 hz'
  change _ ∈ sideTriple pos sgn Y a '' _ at hz
  change _ ∈ sideTriple pos sgn Y a' '' _ at hz'
  rw [mem_image_sideTriple, liftTriple_sideTriple pos sgn hza] at hz
  rw [mem_image_sideTriple, liftTriple_sideTriple pos sgn hza'] at hz'
  obtain ⟨F, -, hlin, hGF⟩ := (hσ β).2.2
  obtain ⟨F', -, -, hGF'⟩ := (hσ β').2.2
  obtain ⟨v, rfl⟩ := (Set.ext_iff.1 hGF z).1 hz
  obtain ⟨v', rfl⟩ := (Set.ext_iff.1 hGF' z').1 hz'
  have hx : v'.1.1 = v.1.1 := Total.toInf_injective e
  by_cases hβ : β' = β
  · subst hβ
    refine hne (Prod.ext ?_ rfl)
    obtain ⟨b, g, hg⟩ := hlin v.1.1 v.2.1.1 v.2.2
    obtain ⟨w, hw⟩ := (Set.ext_iff.1 hGF _).1 ((Set.ext_iff.1 hGF' _).2 ⟨v', rfl⟩)
    have h1 : w.1.1 = v'.1.1 := Total.toInf_injective (congrArg (fun y => y.1.1) hw)
    have h2 : F w = F' v' := congrArg Prod.snd hw
    rw [hg w (h1.trans hx)] at h2
    rw [← hza, ← hza']
    show (F v).proj.ofTopology = (F' v').proj.ofTopology
    rw [hg v rfl, ← h2]
  · exact Set.disjoint_left.1 (hdisj fun h => hβ h.symm) v.2.1.1 (hx ▸ v'.2.1.1)

end Natural

/-- The graphs of the bordism with given sides. -/
def unionGraphs (X : SingularityShape (n + 1) 1) (pos : X.Label 0 → ℕ → ℝ)
    (sgn : X.Label 0 → Bool) [Unique (X.Label (0 : Fin 1).succ)]
    (P : X.Label 0 → Fin m → Set (Y.Graph 0 l)) (W : Fin m → Set (Y.Graph 1 l)) :
    ∀ j : Fin 2, Fin m → Set (X.Graph j l)
  | 0, β => ⋃ a, liftTriple pos sgn a '' P a β
  | 1, β => wallLabelled Y X '' W β

variable [Unique (Y.Label 0)] [Unique (Y.Label (0 : Fin 1).succ)]
  [Unique (X.Label (0 : Fin 1).succ)] [Finite (X.Label 0)] [Nonempty (X.Label 0)]

/-- **Sides with one stratum of codimension one, disjoint when put at their places, form a
bordism.** -/
theorem isTuple_unionGraphs (hX : IsSignedPointsLink X pos sgn) (hY : IsPointLink Y)
    (q : X.Label 0 → Y.Tuple m K l) (hI : ∀ a, (q a).1.1 = I) (W : Fin m → Set (Y.Graph 1 l))
    (hW : ∀ a, (q a).1.2 1 = W)
    (hdisj : ∀ a a' β β', (a, β) ≠ (a', β') →
      Disjoint ((fun z => z.1.1) '' (liftTriple pos sgn a '' (q a).1.2 0 β))
        ((fun z => z.1.1) '' (liftTriple pos sgn a' '' (q a').1.2 0 β'))) :
    X.IsTuple I (unionGraphs X pos sgn (fun a => (q a).1.2 0) W) := by
  let a₀ : X.Label 0 := Classical.arbitrary _
  refine ⟨fun j => ?_, ⟨fun j β z hz p hp => ?_, fun i j β => ?_⟩, hX.isLink,
    Nat.le_add_left 1 n⟩
  · match j with
    | 0 =>
      refine isStratum_iUnion le_rfl (fun a => ?_) hdisj
      obtain ⟨N, hN⟩ := linkPos_finite (hX.finite a)
      have h := isStratum_translate (v := linkPos (pos a)) (c := 1)
        (isStratum_labelPart (hI a ▸ (q a).2.1 0) le_rfl Set.univ (fun _ => a)
          (flipLast n (sgn a))) hN fun p hp => by
          obtain rfl : p = 0 := by omega
          exact linkPos_zero_apply _
      refine cast (congrArg (IsStratum (n := n + 1) (j := 0) 1 I) (funext fun β => ?_)) h
      ext z
      simp [liftTriple, Set.image_image]
    | 1 =>
      have h := isStratum_labelPart (hI a₀ ▸ (q a₀).2.1 (0 : Fin 1).succ) zero_le_one Set.univ
        (fun _ => (default : X.Label (0 : Fin 1).succ)) (LinearEquiv.refl ℝ _)
      refine cast (congrArg (IsStratum (n := n + 1) (j := 1) 0 I) (funext fun β => ?_)) h
      show _ = wallLabelled Y X '' W β
      rw [← hW a₀]
      congr 1
      exact Set.inter_univ _
  · match j with
    | 0 => exact absurd (mem_stratumCoords_zero p) hp
    | 1 =>
      obtain ⟨w, hw, rfl⟩ := hz
      exact (q a₀).2.2.1 1 β w ((hW a₀).symm ▸ hw) p hp
  · match i, j with
    | 0, 0 =>
      classical
      have := Fintype.ofFinite (X.Label 0)
      choose ε hε hpos hcone using fun a : X.Label 0 => (q a).2.2.2 0 0 β
      refine ⟨fun t => (Finset.univ (α := X.Label 0)).inf' Finset.univ_nonempty fun a => ε a t,
        ContinuousOn.finset_inf'_apply _ fun a _ => hI a ▸ hε a,
        fun t ht => (Finset.lt_inf'_iff _).2 fun a _ => hpos a t ((hI a).symm ▸ ht),
        fun z hlt => ?_⟩
      let a : X.Label 0 := z.2.proj.ofTopology
      have h1 : z ∈ unionGraphs X pos sgn (fun a => (q a).1.2 0) W 0 β ↔
          sideTriple pos sgn Y a z ∈ (q a).1.2 0 β := by
        constructor
        · intro hz
          obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hz
          obtain ⟨hab, hb⟩ := (mem_image_liftTriple pos sgn).1 hb
          subst hab
          exact hb
        · exact fun hz => Set.mem_iUnion.2 ⟨a, (mem_image_liftTriple pos sgn).2 ⟨rfl, hz⟩⟩
      refine h1.trans ((hcone a _ ?_).trans (Iff.trans ?_
        (mem_coneGraph_sideTriple (Y := Y) hX hY rfl).symm))
      · have h0 : (sideTriple pos sgn Y a z).1.1.1 (radialCoord 1 0) =
            z.1.1.1 (radialCoord 1 0) := by
          show z.1.1.1 (radialCoord 1 0) + -linkPos (pos a) 0 = _
          rw [linkPos_zero_apply, neg_zero, add_zero]
        exact h0.symm ▸ hlt.trans_le (Finset.inf'_le (fun b => ε b z.1.1.2) (Finset.mem_univ a))
      · have e : wallLabelled X Y '' (wallLabelled Y X '' W β) = W β := by
          rw [Set.image_image]
          refine (Set.image_congr fun w _ => ?_).trans (Set.image_id _)
          exact Prod.ext rfl (TotalSpace.ext (congrArg (WithTopology.toTopology ⊥)
            (Subsingleton.elim (α := Y.Label (0 : Fin 1).succ) _ _)) HEq.rfl)
        show _ ↔ _ ∈ Y.coneGraph 0 0 (wallLabelled X Y '' (wallLabelled Y X '' W β))
        rw [e, ← hW a]
        rfl

/-- The bordism with given sides. -/
def unionTuple (hX : IsSignedPointsLink X pos sgn) (hY : IsPointLink Y)
    (q : X.Label 0 → Y.Tuple m K l) (I : ∀ d : Fin (n + 1), IntSimplex (K d) l)
    (hI : ∀ a, (q a).1.1 = I) (W : Fin m → Set (Y.Graph 1 l)) (hW : ∀ a, (q a).1.2 1 = W)
    (hdisj : ∀ a a' β β', (a, β) ≠ (a', β') →
      Disjoint ((fun z => z.1.1) '' (liftTriple pos sgn a '' (q a).1.2 0 β))
        ((fun z => z.1.1) '' (liftTriple pos sgn a' '' (q a').1.2 0 β'))) : X.Tuple m K l :=
  ⟨(I, unionGraphs X pos sgn (fun a => (q a).1.2 0) W), isTuple_unionGraphs hX hY q hI W hW hdisj⟩

/-- **The sides of the bordism with given sides are these.** -/
theorem sideTuple_unionTuple (hX : IsSignedPointsLink X pos sgn) (hY : IsPointLink Y)
    (q : X.Label 0 → Y.Tuple m K l) (I : ∀ d : Fin (n + 1), IntSimplex (K d) l)
    (hI : ∀ a, (q a).1.1 = I) (W : Fin m → Set (Y.Graph 1 l)) (hW : ∀ a, (q a).1.2 1 = W)
    (hdisj : ∀ a a' β β', (a, β) ≠ (a', β') →
      Disjoint ((fun z => z.1.1) '' (liftTriple pos sgn a '' (q a).1.2 0 β))
        ((fun z => z.1.1) '' (liftTriple pos sgn a' '' (q a').1.2 0 β'))) (a : X.Label 0) :
    sideTuple hX hY a (unionTuple hX hY q I hI W hW hdisj) = q a := by
  refine Subtype.ext (Prod.ext (hI a).symm (funext fun j => funext fun β => ?_))
  match j with
  | 0 =>
    ext z
    show z ∈ sideTriple pos sgn Y a '' _ ↔ _
    rw [mem_image_sideTriple]
    constructor
    · intro hz
      obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hz
      obtain ⟨hab, hb⟩ := (mem_image_liftTriple pos sgn).1 hb
      obtain rfl : a = b := hab
      rwa [sideTriple_liftTriple] at hb
    · exact fun hz => Set.mem_iUnion.2 ⟨a, z, hz, rfl⟩
  | 1 =>
    show wallLabelled X Y '' (wallLabelled Y X '' W β) = (q a).1.2 1 β
    rw [Set.image_image, hW a]
    refine (Set.image_congr fun w _ => ?_).trans (Set.image_id _)
    exact Prod.ext rfl (TotalSpace.ext (congrArg (WithTopology.toTopology ⊥)
      (Subsingleton.elim (α := Y.Label (0 : Fin 1).succ) _ _)) HEq.rfl)

end CobordismSingularities.Walls

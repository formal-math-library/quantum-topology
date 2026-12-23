import Canon.BlobComplex.CollaredGluing
import Canon.Lemmas.ChainFactorization.Blob.MapModel
import Canon.Lemmas.QuantisationTheory.BlobBoundary.GluedAlong
import Canon.Lemmas.QuantisationTheory.BlobCollar
import Canon.Lemmas.TopManifold.Double
import Canon.Models.ChainFactorization.Gluing.Prism

/-!
# Tests for parts of the boundary and collared gluings

* The rest is the closure of the complement of the part, and conversely.
* An end of an interval and a side of a square are parts; the circle has no part and the interval
  is no part of its own boundary.
* A field on three sides of the square restricts to a value at two corners exactly if it has it
  there, in the same order.
* Gluing along `Y` identifies the two copies of `Y` point by point and nothing else; it is unique
  up to homeomorphism, and so is a collared gluing.
* `Y × [-1, 0]` and `Y × [1, 2]` have the collared gluing `Y × [-1, 2]` and are glued to
  `Y × [-1, 1]`; the side of the collar is in the boundary, its inside is not.
* Inserting the collar does not change the glued squares up to homeomorphism.
* Two intervals glued along both ends are a circle, also with a collar between them; a gluing
  along `Y`, with or without collar, is closed exactly if nothing is left of the two boundaries.
* Two manifolds with one boundary have a closed collared gluing along it, in every dimension.
* Connected pieces along a connected `Y` have a connected collared gluing.
-/

noncomputable section

open Set Topology

namespace BlobComplex.CollaredGluingSanity

open ManifoldSanity MapModel PrismModel

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y}

theorem dense_compl_rim : ∀ {k : ℕ} (Y : Manifold k), Dense Y.rimᶜ
  | 0, Y => by rw [Manifold.rim_eq_empty_of_zero, compl_empty]; exact dense_univ
  | _ + 1, Y => TopManifold.dense_compl_boundary_of_forall_exists_chart
      Y.isTopologicalManifold.exists_halfSpace_chart

/-- The rest is the closure of the complement of the part. -/
theorem range_restIncl_eq_closure (p : BoundaryPart M Y) :
    range p.restIncl = closure (range p.incl)ᶜ := by
  have h : (range p.incl)ᶜ = p.restIncl '' p.rest.rimᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := (p.mem_range_or x).resolve_left hx
      exact ⟨a, fun ha => hx ((p.restIncl_mem_range_incl_iff a).2 ha), rfl⟩
    · rintro ⟨a, ha, rfl⟩ hx
      exact ha ((p.restIncl_mem_range_incl_iff a).1 hx)
  rw [h, (p.restIncl.continuous.isClosedEmbedding p.restIncl_injective).closure_image_eq,
    (dense_compl_rim p.rest).closure_eq, image_univ]

/-- The part is the closure of the complement of the rest. -/
theorem range_incl_eq_closure (p : BoundaryPart M Y) :
    range p.incl = closure (range p.restIncl)ᶜ := by
  have h : (range p.restIncl)ᶜ = p.incl '' Y.rimᶜ := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := (p.mem_range_or x).resolve_right hx
      exact ⟨a, fun ha => hx ((p.incl_mem_range_restIncl_iff a).2 ha), rfl⟩
    · rintro ⟨a, ha, rfl⟩ hx
      exact ha ((p.incl_mem_range_restIncl_iff a).1 hx)
  rw [h, (p.incl.continuous.isClosedEmbedding p.incl_injective).closure_image_eq,
    (dense_compl_rim Y).closure_eq, image_univ]

/-- A point inside the part is not in the rest. -/
theorem incl_notMem_rest (p : BoundaryPart M Y) {y : Y} (hy : y ∉ Y.rim) :
    p.incl y ∉ range p.restIncl :=
  fun h => hy ((p.incl_mem_range_restIncl_iff y).1 h)

/-- An end of the interval and a side of the square are parts. -/
theorem nonempty_examples :
    Nonempty (BoundaryPart (below point) point) ∧ Nonempty (BoundaryPart (below interval) interval) :=
  ⟨⟨lowerEnd point rfl⟩, ⟨squareTop⟩⟩

/-- A point is no part of the boundary of the circle. -/
theorem isEmpty_part_circle : IsEmpty (BoundaryPart circle point) :=
  ⟨fun p => TopManifold.boundary_unitAddCircle.subset (p.incl PUnit.unit).2⟩

/-- Three points. -/
def threePoints : Manifold 0 where
  carrier := Fin 3
  isTopologicalManifold := TopManifold.isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-- Three points are no part of the two ends of the interval. -/
theorem isEmpty_part_three : IsEmpty (BoundaryPart interval threePoints) := by
  refine ⟨fun p => ?_⟩
  have cases : ∀ v : Fin 3, ((show unitInterval from (p.incl v).1) : ℝ) = 0 ∨
      ((show unitInterval from (p.incl v).1) : ℝ) = 1 := fun v =>
    (mem_rim_interval _).1 (p.incl v).2
  have inj : ∀ v w : Fin 3, ((show unitInterval from (p.incl v).1) : ℝ) =
      ((show unitInterval from (p.incl w).1) : ℝ) → v = w := fun v w h =>
    p.incl_injective (Subtype.ext (Subtype.ext h))
  rcases cases 0 with h₀ | h₀ <;> rcases cases 1 with h₁ | h₁ <;> rcases cases 2 with h₂ | h₂ <;>
    first
    | exact absurd (inj 0 1 (h₀.trans h₁.symm)) (by decide)
    | exact absurd (inj 0 2 (h₀.trans h₂.symm)) (by decide)
    | exact absurd (inj 1 2 (h₁.trans h₂.symm)) (by decide)

/-- The seam identification is the one inside the boundary of `M`. -/
theorem restIncl_seamHomeo (p : BoundaryPart M Y) (y : Y.rim) :
    p.restIncl (p.seamHomeo y).1 = p.incl y.1 :=
  congrArg Subtype.val (p.isEmbedding_restIncl_rim.toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr p.range_incl_rim (p.isEmbedding_incl_rim.toHomeomorph y)))

/-- At the two corners the seam of the square keeps the parameter. -/
theorem seamHomeo_squareTop (y : interval.rim) : (squareTop.seamHomeo y).1 = y.1 :=
  squareTop.restIncl_injective ((restIncl_seamHomeo squareTop y).trans
    ((sidesIncl_eq_endIncl_iff (show (-1 : ℝ) < 0 by norm_num) ⟨0, by norm_num⟩
      ⟨-1, by norm_num⟩ (Or.inr rfl) (Or.inl rfl) (by norm_num) y.1 y.1).2 ⟨rfl, (mem_rim_interval y.1).1 y.2⟩).symm)

variable (T : Type) [TopologicalSpace T]

/-- A map on three sides restricts to a value at the corners exactly if it has it there. -/
theorem restricts_squareTop (d : (maps 1 T).BoundaryValue interval)
    (c : MapField 1 T interval) :
    squareTop.Restricts (S := maps 1 T) d c ↔ ∀ x : interval.boundary, d.1 x = c.1 x.1 := by
  show (maps 1 T).map (squareTop.seamHomeo : interval.boundary ≃ₜ squareTop.rest.boundary) d =
    (maps 1 T).bd c ↔ _
  constructor
  · intro h x
    have := congrArg (fun f : MapField 1 T interval.boundary => f.1 (squareTop.seamHomeo x)) h
    refine Eq.trans ?_ (this.trans (congrArg c.1 (seamHomeo_squareTop x)))
    exact (congrArg d.1 (squareTop.seamHomeo.symm_apply_apply x)).symm
  · intro h
    refine MapField.ext fun z => ?_
    obtain ⟨x, rfl⟩ := squareTop.seamHomeo.surjective z
    exact (congrArg d.1 (squareTop.seamHomeo.symm_apply_apply x)).trans
      ((h x).trans (congrArg c.1 (seamHomeo_squareTop x)).symm)

/-- The coordinate along the interval, as a field. -/
def along : MapField 1 ℝ interval :=
  ⟨⟨fun v : unitInterval => (v : ℝ), continuous_subtype_val⟩, le_rfl⟩

/-- The reversed coordinate. -/
def backwards : MapField 1 ℝ interval :=
  ⟨⟨fun v : unitInterval => 1 - (v : ℝ), continuous_const.sub continuous_subtype_val⟩, le_rfl⟩

/-- The order of the corners matters: the coordinate restricts to its own values, the reversed
coordinate does not. -/
theorem restricts_order :
    squareTop.Restricts (S := maps 1 ℝ) ((maps 1 ℝ).bd along) along ∧
      ¬ squareTop.Restricts (S := maps 1 ℝ) ((maps 1 ℝ).bd along) backwards := by
  refine ⟨(restricts_squareTop ℝ _ _).2 fun _ => rfl, fun h => ?_⟩
  have := (restricts_squareTop ℝ _ _).1 h
    ⟨((0 : unitInterval) : interval), (mem_rim_interval 0).2 (Or.inl rfl)⟩
  change (0 : ℝ) = 1 - 0 at this
  norm_num at this

/-- A field on the rest determines the value on `∂Y` that it restricts to. -/
theorem restricts_determines : ∀ {N : ℕ} (S : SystemOfFields N) {M : Manifold 2} {Y : Manifold 1}
    (p : BoundaryPart M Y) (d d' : S.BoundaryValue Y) (c : S.Field p.rest),
      p.Restricts d c → p.Restricts d' c → d = d' :=
  fun S _ Y p d d' c h h' => by
    let e : Y.boundary ≃ₜ p.rest.boundary := p.seamHomeo
    change S.map e d = S.bd c at h
    change S.map e d' = S.bd c at h'
    exact (S.map e).injective (h.trans h'.symm)

/-- Where the part has no boundary there is no condition. -/
theorem restricts_point {n : ℕ} (S : SystemOfFields n) (d : S.BoundaryValue point)
    (c : S.Field (lowerEnd point rfl).rest) : (lowerEnd point rfl).Restricts d c :=
  trivial

/-- Gluing along `Y` identifies the copies of each point. -/
theorem proj_incl (W : p.GluedAlong p') (y : Y) :
    W.gluing.proj (Sum.inl (p.incl y).1) = W.gluing.proj (Sum.inr (p'.incl y).1) :=
  (W.gluing.proj_eq_iff _ _).2
    (Or.inr ⟨W.seamEquiv y, Or.inl ⟨(W.fst_eq y).symm, (W.snd_eq y).symm⟩⟩)

/-- Nothing else is identified. -/
theorem proj_eq_iff (W : p.GluedAlong p') (x z : M.sum M') :
    W.gluing.proj x = W.gluing.proj z ↔ x = z ∨ ∃ y,
      (x = Sum.inl (p.incl y).1 ∧ z = Sum.inr (p'.incl y).1) ∨
        (x = Sum.inr (p'.incl y).1 ∧ z = Sum.inl (p.incl y).1) := by
  rw [W.gluing.proj_eq_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := W.seamEquiv.surjective q
    exact ⟨y, by rw [← W.fst_eq, ← W.snd_eq]; exact hq⟩
  · rintro ⟨y, hy⟩
    exact ⟨W.seamEquiv y, by rw [W.fst_eq, W.snd_eq]; exact hy⟩

/-- Two manifolds glued along `Y` are homeomorphic, compatibly with the gluing maps. -/
theorem glued_unique (W W' : p.GluedAlong p') :
    ∃ e : W.total ≃ₜ W'.total, ∀ x, e (W.gluing.proj x) = W'.gluing.proj x := by
  have quot : ∀ V : p.GluedAlong p', Topology.IsQuotientMap V.gluing.proj := fun V =>
    V.gluing.proj.continuous.isClosedMap.isQuotientMap V.gluing.proj.continuous
      V.gluing.proj_surjective
  have hc : Function.FactorsThrough W'.gluing.proj W.gluing.proj := fun x z h =>
    (proj_eq_iff W' x z).2 ((proj_eq_iff W x z).1 h)
  let φ : C(W.total, W'.total) := (quot W).lift W'.gluing.proj hc
  have hφ : ∀ x, φ (W.gluing.proj x) = W'.gluing.proj x :=
    ContinuousMap.congr_fun ((quot W).lift_comp W'.gluing.proj hc)
  refine ⟨Manifold.homeoOfBijective φ φ.continuous ⟨fun a b h => ?_, fun b => ?_⟩, hφ⟩
  · obtain ⟨x, rfl⟩ := W.gluing.proj_surjective a
    obtain ⟨z, rfl⟩ := W.gluing.proj_surjective b
    rw [hφ, hφ] at h
    exact (proj_eq_iff W x z).2 ((proj_eq_iff W' x z).1 h)
  · obtain ⟨x, rfl⟩ := W'.gluing.proj_surjective b
    exact ⟨_, hφ x⟩

/-- All three pieces of a collared gluing, together. -/
def pieces (X : CollaredGluing p p') :
    C(M.sum ((Y.cylinder (zero_lt_one' ℝ)).sum M'), X.total) :=
  ⟨Sum.elim X.left (Sum.elim X.collar X.right), continuous_sumElim.2
    ⟨X.left.continuous, continuous_sumElim.2 ⟨X.collar.continuous, X.right.continuous⟩⟩⟩

theorem pieces_surjective (X : CollaredGluing p p') : Function.Surjective (pieces X) := fun x => by
  rcases X.mem_range_or x with ⟨m, rfl⟩ | ⟨q, rfl⟩ | ⟨m, rfl⟩
  exacts [⟨Sum.inl m, rfl⟩, ⟨Sum.inr (Sum.inl q), rfl⟩, ⟨Sum.inr (Sum.inr m), rfl⟩]

theorem pieces_eq (X X' : CollaredGluing p p') (a b)
    (h : pieces X a = pieces X b) : pieces X' a = pieces X' b := by
  rcases a with a | a | a <;> rcases b with b | b | b
  · exact congrArg X'.left (X.left_injective h)
  · exact (X'.left_eq_collar_iff a b).2 ((X.left_eq_collar_iff a b).1 h)
  · exact (X.left_ne_right a b h).elim
  · exact ((X'.left_eq_collar_iff b a).2 ((X.left_eq_collar_iff b a).1 h.symm)).symm
  · exact congrArg X'.collar (X.collar_injective h)
  · exact ((X'.right_eq_collar_iff b a).2 ((X.right_eq_collar_iff b a).1 h.symm)).symm
  · exact (X.left_ne_right b a h.symm).elim
  · exact (X'.right_eq_collar_iff a b).2 ((X.right_eq_collar_iff a b).1 h)
  · exact congrArg X'.right (X.right_injective h)

/-- Two collared gluings are homeomorphic, compatibly with the three inclusions. -/
theorem collared_unique (X X' : CollaredGluing p p') :
    ∃ e : X.total ≃ₜ X'.total, ∀ a, e (pieces X a) = pieces X' a := by
  have hq : Topology.IsQuotientMap (pieces X) :=
    (pieces X).continuous.isClosedMap.isQuotientMap (pieces X).continuous (pieces_surjective X)
  have hc : Function.FactorsThrough (pieces X') (pieces X) := fun a b h => pieces_eq X X' a b h
  let φ : C(X.total, X'.total) := hq.lift (pieces X') hc
  have hφ : ∀ a, φ (pieces X a) = pieces X' a :=
    ContinuousMap.congr_fun (hq.lift_comp (pieces X') hc)
  refine ⟨Manifold.homeoOfBijective φ φ.continuous ⟨fun a b h => ?_, fun b => ?_⟩, hφ⟩
  · obtain ⟨a, rfl⟩ := pieces_surjective X a
    obtain ⟨b, rfl⟩ := pieces_surjective X b
    rw [hφ, hφ] at h
    exact pieces_eq X' X a b h
  · obtain ⟨a, rfl⟩ := pieces_surjective X' b
    exact ⟨_, hφ a⟩

/-- The collar starts on `Y` in `M` and ends on `Y` in `M'`. -/
theorem collar_ends (X : CollaredGluing p p') (y : Y) :
    X.left (p.incl y).1 = X.collar (y, ⟨0, by norm_num⟩) ∧
      X.right (p'.incl y).1 = X.collar (y, ⟨1, by norm_num⟩) :=
  ⟨(X.left_eq_collar_iff _ _).2 ⟨rfl, rfl⟩, (X.right_eq_collar_iff _ _).2 ⟨rfl, rfl⟩⟩

/-- The inside of the collar is outside both manifolds. -/
theorem collar_notMem (X : CollaredGluing p p') (q : Y.cylinder (zero_lt_one' ℝ))
    (h0 : 0 < (q.2 : ℝ)) (h1 : (q.2 : ℝ) < 1) :
    X.collar q ∉ range X.left ∧ X.collar q ∉ range X.right :=
  ⟨fun ⟨m, hm⟩ => h0.ne' ((X.left_eq_collar_iff m q).1 hm).2,
    fun ⟨m, hm⟩ => h1.ne ((X.right_eq_collar_iff m q).1 hm).2⟩

/-- The far end of the collar is outside `M`. -/
theorem collar_far_end_notMem (X : CollaredGluing p p') (y : Y) :
    X.collar (y, ⟨1, by norm_num⟩) ∉ range X.left :=
  fun ⟨_, hm⟩ => one_ne_zero ((X.left_eq_collar_iff _ _).1 hm).2

theorem squareTop_incl (v : interval) :
    (squareTop.incl v).1.1 = v ∧ ((squareTop.incl v).1.2 : ℝ) = 0 :=
  ⟨rfl, rfl⟩

theorem squareBottom_incl (v : interval) :
    (squareBottom.incl v).1.1 = v ∧ ((squareBottom.incl v).1.2 : ℝ) = 1 :=
  ⟨rfl, rfl⟩

/-- The standard collared gluings and glued manifolds exist, for a point and for the interval. -/
theorem nonempty_gluings :
    Nonempty (CollaredGluing (lowerEnd point rfl) (upperEnd point rfl)) ∧
      Nonempty (CollaredGluing squareTop squareBottom) ∧
      Nonempty ((lowerEnd point rfl).GluedAlong (upperEnd point rfl)) ∧
      Nonempty (squareTop.GluedAlong squareBottom) :=
  ⟨⟨collared (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)⟩,
    ⟨collared squareTop_incl squareBottom_incl⟩,
    ⟨glued (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)⟩,
    ⟨glued squareTop_incl squareBottom_incl⟩⟩

/-- Two squares are glued without a twist: the corner over `0` meets the corner over `0` only. -/
theorem squares_untwisted (W : squareTop.GluedAlong squareBottom) :
    W.gluing.proj (Sum.inl (squareTop.incl (0 : unitInterval)).1) ≠
      W.gluing.proj (Sum.inr (squareBottom.incl (1 : unitInterval)).1) := by
  intro h
  rcases (proj_eq_iff W _ _).1 h with h | ⟨y, ⟨h₁, h₂⟩ | ⟨h₁, -⟩⟩
  · exact Sum.inl_ne_inr h
  · have h₁ := congrArg (fun q : below interval => ((show unitInterval from q.1) : ℝ))
      (Sum.inl.inj h₁)
    have h₂ := congrArg (fun q : above interval => ((show unitInterval from q.1) : ℝ))
      (Sum.inr.inj h₂)
    change ((0 : unitInterval) : ℝ) = _ at h₁
    change ((1 : unitInterval) : ℝ) = _ at h₂
    exact zero_ne_one (α := ℝ) (h₁.trans h₂.symm)
  · exact Sum.inl_ne_inr h₁

/-- The side of the collar lies in the boundary, its centre does not. -/
theorem boundary_squares :
    let X := collared squareTop_incl squareBottom_incl
    X.collar ((0 : unitInterval), ⟨1 / 2, by norm_num⟩) ∈ X.total.boundarySet ∧
      X.collar ((⟨1 / 2, by norm_num⟩ : unitInterval), ⟨1 / 2, by norm_num⟩) ∉
        X.total.boundarySet := by
  intro X
  have key : ∀ (v : unitInterval) (x : Icc (0 : ℝ) 1), X.collar (v, x) ∈ X.total.boundarySet ↔
      ((v : ℝ) = 0 ∨ (v : ℝ) = 1) ∨ (x : ℝ) = -1 ∨ (x : ℝ) = 2 := fun v x =>
    (interval.mem_boundarySet_cylinder (show (-1 : ℝ) < 2 by norm_num)
      (v, ⟨x.1, by linarith [x.2.1], by linarith [x.2.2]⟩)).trans
      (or_congr (mem_rim_interval v) Iff.rfl)
  refine ⟨(key 0 _).2 (Or.inl (Or.inl rfl)), fun h => ?_⟩
  rcases (key _ _).1 h with (h | h) | h | h <;> norm_num at h

/-- Every collared gluing of the squares is homeomorphic to every manifold glued from them. -/
theorem collared_homeomorphic_glued (X : CollaredGluing squareTop squareBottom)
    (W : squareTop.GluedAlong squareBottom) : Nonempty (X.total ≃ₜ W.total) := by
  let X₀ := collared squareTop_incl squareBottom_incl
  let W₀ := glued squareTop_incl squareBottom_incl
  obtain ⟨e, -⟩ := collared_unique X X₀
  obtain ⟨e', -⟩ := glued_unique W₀ W
  let stretch : Icc (-1 : ℝ) 2 ≃ₜ Icc (-1 : ℝ) 1 :=
    (iccHomeoI (-1) 2 (by norm_num)).trans (iccHomeoI (-1) 1 (by norm_num)).symm
  exact ⟨(e.trans ((Homeomorph.refl interval).prodCongr stretch : X₀.total ≃ₜ W₀.total)).trans e'⟩

/-- No points. -/
def noPoints : Manifold 0 where
  carrier := Empty
  isTopologicalManifold := ⟨inferInstance, inferInstance, fun x => x.elim⟩

/-- The two ends of the interval, with nothing left over. -/
def bothEnds : BoundaryPart interval twoPoints where
  incl := ⟨fun b => endPoint (if (show Bool from b) then 1 else 0)
      (by cases (show Bool from b) <;> simp) PUnit.unit, continuous_of_discreteTopology (α := Bool)⟩
  incl_injective a b h := by
    have h := congrArg (fun x : interval.boundary => ((show unitInterval from x.1) : ℝ)) h
    rcases (a : Bool) with _ | _ <;> rcases (b : Bool) with _ | _
    exacts [rfl, absurd h zero_ne_one, absurd h one_ne_zero, rfl]
  rest := noPoints
  restIncl := ⟨Empty.elim, continuous_of_discreteTopology (α := Empty)⟩
  restIncl_injective a := a.elim
  mem_range_or x := Or.inl <| by
    rcases (mem_rim_interval (show unitInterval from x.1)).1 x.2 with h | h
    · exact ⟨(false : Bool), Subtype.ext (Subtype.ext h.symm)⟩
    · exact ⟨(true : Bool), Subtype.ext (Subtype.ext h.symm)⟩
  incl_mem_range_restIncl_iff _ := ⟨fun ⟨a, _⟩ => a.elim, fun h => h.elim⟩
  restIncl_mem_range_incl_iff a := a.elim

/-- Reals in `[0, 1]` with one image on the circle are equal or the two ends. -/
theorem coe_eq_coe_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : (a : UnitAddCircle) = b) : a = b ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by
  have hone : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_period, ← QuotientAddGroup.mk_zero]
  rcases ha.2.lt_or_eq with ha1 | rfl <;> rcases hb.2.lt_or_eq with hb1 | rfl
  · exact Or.inl ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨ha.1, by simpa using ha1⟩
      ⟨hb.1, by simpa using hb1⟩).1 h)
  · exact Or.inr (Or.inl ⟨(AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      ⟨ha.1, by simpa using ha1⟩ ⟨le_rfl, by norm_num⟩).1 (h.trans hone), rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
      ⟨le_rfl, by norm_num⟩ ⟨hb.1, by simpa using hb1⟩).1 (hone.symm.trans h)).symm⟩)
  · exact Or.inl rfl

/-- Two half circles give the closed manifold of the source: two intervals glued along both ends
are a circle. -/
theorem exists_glued_circle : ∃ (p p' : BoundaryPart interval twoPoints) (W : p.GluedAlong p'),
    IsEmpty p.rest ∧ IsEmpty p'.rest ∧ Nonempty (W.total ≃ₜ circle) := by
  let f : C(interval.sum interval, circle) :=
    ⟨Sum.elim (fun t : unitInterval => (((t : ℝ) / 2 : ℝ) : UnitAddCircle))
      fun t : unitInterval => ((1 - (t : ℝ) / 2 : ℝ) : UnitAddCircle),
      continuous_sumElim.2 ⟨(AddCircle.continuous_mk' 1).comp
          (continuous_subtype_val.div_const 2),
        (AddCircle.continuous_mk' 1).comp
          (continuous_const.sub (continuous_subtype_val.div_const 2))⟩⟩
  have hone : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_period, ← QuotientAddGroup.mk_zero]
  have hhalf : ∀ t : unitInterval, (t : ℝ) / 2 ∈ Icc (0 : ℝ) 1 ∧ 1 - (t : ℝ) / 2 ∈ Icc (0 : ℝ) 1 :=
    fun t => ⟨⟨by linarith [t.2.1], by linarith [t.2.2]⟩,
      ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
  let g : Gluing (interval.sum interval) circle :=
    { seam := twoPoints
      fst := ⟨fun b => ⟨Sum.inl (bothEnds.incl b).1,
        (Manifold.inl_mem_boundarySet _).2 (bothEnds.incl b).2⟩,
        continuous_of_discreteTopology (α := Bool)⟩
      snd := ⟨fun b => ⟨Sum.inr (bothEnds.incl b).1,
        (Manifold.inr_mem_boundarySet _).2 (bothEnds.incl b).2⟩,
        continuous_of_discreteTopology (α := Bool)⟩
      fst_injective := fun a b h => bothEnds.incl_injective
        (Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
      snd_injective := fun a b h => bothEnds.incl_injective
        (Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)))
      disjoint_range := disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ =>
        Sum.inl_ne_inr (congrArg Subtype.val (hp.trans hq.symm))
      proj := f
      proj_surjective := fun x => by
        obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) (0 + 1), (t : UnitAddCircle) = x :=
          ⟨AddCircle.equivIco 1 0 x, (AddCircle.equivIco 1 0 x).2, AddCircle.coe_equivIco⟩
        rcases le_total t (1 / 2) with h | h
        · exact ⟨Sum.inl (⟨2 * t, by linarith [ht.1], by linarith⟩ : unitInterval),
            congrArg (fun r : ℝ => (r : UnitAddCircle)) (by show 2 * t / 2 = t; ring)⟩
        · exact ⟨Sum.inr (⟨2 - 2 * t, by linarith [ht.2], by linarith⟩ : unitInterval),
            congrArg (fun r : ℝ => (r : UnitAddCircle)) (by show 1 - (2 - 2 * t) / 2 = t; ring)⟩
      proj_eq_iff := ?_ }
  · exact ⟨bothEnds, bothEnds,
      { total := circle, gluing := g, seamEquiv := Homeomorph.refl _,
        fst_eq := fun _ => rfl, snd_eq := fun _ => rfl },
      ⟨Empty.elim⟩, ⟨Empty.elim⟩, ⟨Homeomorph.refl _⟩⟩
  intro x y
  have hmix : ∀ a b : unitInterval, f (Sum.inl a) = f (Sum.inr b) → a = b ∧
      ((a : ℝ) = 0 ∨ (a : ℝ) = 1) := fun a b h => by
    rcases coe_eq_coe_Icc (hhalf a).1 (hhalf b).2 h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨Subtype.ext (by linarith [a.2.2, b.2.2]), Or.inr (by linarith [a.2.2, b.2.2])⟩
    · exact ⟨Subtype.ext (by linarith), Or.inl (by linarith)⟩
    · linarith [a.2.2]
  have hend : ∀ a : unitInterval, (a : ℝ) = 0 ∨ (a : ℝ) = 1 →
      ∃ b : Bool, (bothEnds.incl b).1 = (a : interval) := fun a ha => by
    rcases ha with h | h
    exacts [⟨false, Subtype.ext h.symm⟩, ⟨true, Subtype.ext h.symm⟩]
  constructor
  · intro h
    rcases x with a | a <;> rcases y with b | b
    · refine Or.inl (congrArg Sum.inl (Subtype.ext ?_))
      rcases coe_eq_coe_Icc (hhalf a).1 (hhalf b).1 h with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        linarith [(show unitInterval from a).2.2, (show unitInterval from b).2.2]
    · obtain ⟨rfl, hab⟩ := hmix a b h
      obtain ⟨c, hc⟩ := hend a hab
      exact Or.inr ⟨c, Or.inl ⟨congrArg Sum.inl hc.symm, congrArg Sum.inr hc.symm⟩⟩
    · obtain ⟨rfl, hab⟩ := hmix b a h.symm
      obtain ⟨c, hc⟩ := hend b hab
      exact Or.inr ⟨c, Or.inr ⟨congrArg Sum.inr hc.symm, congrArg Sum.inl hc.symm⟩⟩
    · refine Or.inl (congrArg Sum.inr (Subtype.ext ?_))
      rcases coe_eq_coe_Icc (hhalf a).2 (hhalf b).2 h with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        linarith [(show unitInterval from a).2.2, (show unitInterval from b).2.2]
  · have hglue : ∀ c : Bool,
        f (Sum.inl (bothEnds.incl c).1) = f (Sum.inr (bothEnds.incl c).1)
      | false => by
        show (((0 : ℝ) / 2 : ℝ) : UnitAddCircle) = ((1 - (0 : ℝ) / 2 : ℝ) : UnitAddCircle)
        rw [zero_div, sub_zero, hone]
      | true => congrArg (fun r : ℝ => (r : UnitAddCircle))
          (by show (1 : ℝ) / 2 = 1 - 1 / 2; norm_num)
    rintro (rfl | ⟨c, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    exacts [rfl, hglue c, (hglue c).symm]

/-- The source's case: two intervals and a collar over both of their ends make a closed manifold,
the circle, each of the four pieces a quarter of it. -/
theorem exists_collared_circle : ∃ X : CollaredGluing bothEnds bothEnds,
    X.total.boundarySet = ∅ ∧ Nonempty (X.total ≃ₜ circle) := by
  let onCircle (r : ℝ) : circle := (r : UnitAddCircle)
  have hcont : Continuous onCircle := AddCircle.continuous_mk' 1
  let l : C(interval, circle) :=
    ⟨fun t : unitInterval => onCircle ((t : ℝ) / 4), hcont.comp (continuous_subtype_val.div_const 4)⟩
  let r : C(interval, circle) :=
    ⟨fun t : unitInterval => onCircle (3 / 4 - (t : ℝ) / 4),
      hcont.comp (continuous_const.sub (continuous_subtype_val.div_const 4))⟩
  let pos : Bool → ℝ → ℝ := fun b s => if b then 1 / 4 + s / 4 else 1 - s / 4
  let c : C(twoPoints.cylinder (zero_lt_one' ℝ), circle) :=
    ⟨fun q : Bool × Icc (0 : ℝ) 1 => onCircle (pos q.1 q.2),
      hcont.comp <| by
        have : DiscreteTopology twoPoints := twoPoints.isTopologicalManifold.discreteTopology
        show Continuous fun q : twoPoints × Icc (0 : ℝ) 1 => pos q.1 q.2
        refine continuous_prod_of_discrete_left.2 fun (b : Bool) => ?_
        cases b
        · exact continuous_const.sub (continuous_subtype_val.div_const 4)
        · exact continuous_const.add (continuous_subtype_val.div_const 4)⟩
  have hpos : ∀ (b : Bool) (s : Icc (0 : ℝ) 1), pos b s ∈ Icc (0 : ℝ) 1 := fun b s => by
    obtain ⟨s, h₀, h₁⟩ := s
    cases b <;> constructor <;> simp [pos] <;> linarith
  have hl : ∀ t : unitInterval, (t : ℝ) / 4 ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have hr : ∀ t : unitInterval, 3 / 4 - (t : ℝ) / 4 ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have incl_eq : ∀ (b : Bool) (m : unitInterval),
      (bothEnds.incl b).1 = (m : interval) ↔ (m : ℝ) = if b then 1 else 0 := fun b m => by
    constructor
    · intro h
      have := congrArg (fun x : unitInterval => (x : ℝ)) h
      cases b <;> exact this.symm
    · intro h
      apply Subtype.ext
      cases b <;> exact h.symm
  refine ⟨{
    total := circle
    left := l
    collar := c
    right := r
    left_injective := fun a b h => Subtype.ext ?_
    collar_injective := ?_
    right_injective := fun a b h => Subtype.ext ?_
    mem_range_or := ?_
    left_eq_collar_iff := ?_
    right_eq_collar_iff := ?_
    left_ne_right := ?_
    boundarySet_eq := ?_ }, TopManifold.boundary_unitAddCircle, ⟨Homeomorph.refl _⟩⟩
  · rcases coe_eq_coe_Icc (hl a) (hl b) h with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      linarith [(show unitInterval from a).2.2, (show unitInterval from b).2.2]
  · rintro (⟨b, s⟩ : Bool × Icc (0 : ℝ) 1) (⟨b', s'⟩ : Bool × Icc (0 : ℝ) 1) h
    have := coe_eq_coe_Icc (hpos b s) (hpos b' s') h
    cases b <;> cases b' <;> simp only [pos, Bool.false_eq_true, ↓reduceIte] at this <;>
      rcases this with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      first
      | exact Prod.ext rfl (Subtype.ext (by linarith))
      | (exfalso; linarith [s.2.1, s.2.2, s'.2.1, s'.2.2])
  · rcases coe_eq_coe_Icc (hr a) (hr b) h with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      linarith [(show unitInterval from a).2.1, (show unitInterval from b).2.1]
  · intro x
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) (0 + 1), (t : UnitAddCircle) = x :=
      ⟨AddCircle.equivIco 1 0 x, (AddCircle.equivIco 1 0 x).2, AddCircle.coe_equivIco⟩
    have h₁ : t < 1 := by linarith [ht.2]
    by_cases h : t ≤ 1 / 4
    · exact Or.inl ⟨(⟨4 * t, by linarith [ht.1], by linarith⟩ : unitInterval),
        congrArg onCircle (show 4 * t / 4 = t by ring)⟩
    by_cases h' : t ≤ 1 / 2
    · exact Or.inr (Or.inl ⟨(true, (⟨4 * t - 1, by linarith, by linarith⟩ : Icc (0 : ℝ) 1)),
        congrArg onCircle (show 1 / 4 + (4 * t - 1) / 4 = t by ring)⟩)
    by_cases h'' : t ≤ 3 / 4
    · exact Or.inr (Or.inr ⟨(⟨3 - 4 * t, by linarith, by linarith⟩ : unitInterval),
        congrArg onCircle (show 3 / 4 - (3 - 4 * t) / 4 = t by ring)⟩)
    · exact Or.inr (Or.inl ⟨(false, (⟨4 - 4 * t, by linarith, by linarith⟩ : Icc (0 : ℝ) 1)),
        congrArg onCircle (show 1 - (4 - 4 * t) / 4 = t by ring)⟩)
  · intro (m : unitInterval) (⟨b, s⟩ : Bool × Icc (0 : ℝ) 1)
    refine ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
    · refine (fun h => ⟨(incl_eq b m).2 h.1, h.2⟩ :
        ((m : ℝ) = if b then 1 else 0) ∧ (s : ℝ) = 0 → _) ?_
      have := coe_eq_coe_Icc (hl m) (hpos b s) h
      cases b <;> simp only [pos, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> rcases this with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        constructor <;> linarith [m.2.1, m.2.2, s.2.1, s.2.2]
    · have hm := (incl_eq b m).1 h
      change onCircle _ = onCircle _
      change (s : ℝ) = _ at h'
      cases b <;> simp only [pos, Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;>
        rw [hm, h'] <;> simp [onCircle, AddCircle.coe_period] <;> rfl
  · intro (m : unitInterval) (⟨b, s⟩ : Bool × Icc (0 : ℝ) 1)
    refine ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
    · refine (fun h => ⟨(incl_eq b m).2 h.1, h.2⟩ :
        ((m : ℝ) = if b then 1 else 0) ∧ (s : ℝ) = 1 → _) ?_
      have := coe_eq_coe_Icc (hr m) (hpos b s) h
      cases b <;> simp only [pos, Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> rcases this with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        constructor <;> linarith [m.2.1, m.2.2, s.2.1, s.2.2]
    · have hm := (incl_eq b m).1 h
      change onCircle _ = onCircle _
      cases b <;> simp [pos] at hm h' ⊢ <;> simp [hm, h'] <;> norm_num
  · intro (m : unitInterval) (m' : unitInterval) h
    rcases coe_eq_coe_Icc (hl m) (hr m') h with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      linarith [m.2.1, m.2.2, m'.2.1, m'.2.2]
  · rw [show circle.boundarySet = ∅ from TopManifold.boundary_unitAddCircle]
    refine (eq_empty_iff_forall_notMem.2 ?_).symm
    rintro x ((⟨a, -⟩ | ⟨a, -⟩) | ⟨q, hq, -⟩)
    exacts [a.elim, a.elim, hq.elim]

/-- Connected pieces along a connected `Y` make a connected manifold: nothing is added. -/
theorem preconnected_total (X : CollaredGluing p p') [PreconnectedSpace M] [PreconnectedSpace M']
    [PreconnectedSpace Y] [Nonempty Y] : PreconnectedSpace X.total := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  have : PreconnectedSpace (Y.cylinder (zero_lt_one' ℝ)) :=
    inferInstanceAs (PreconnectedSpace (Y × Icc (0 : ℝ) 1))
  constructor
  let q₀ : Y.cylinder (zero_lt_one' ℝ) := (y, (⟨0, by norm_num⟩ : Icc (0 : ℝ) 1))
  let q₁ : Y.cylinder (zero_lt_one' ℝ) := (y, (⟨1, by norm_num⟩ : Icc (0 : ℝ) 1))
  have h₁ := IsPreconnected.union (s := range X.left) (t := range X.collar) (X.collar q₀)
    ⟨_, (X.left_eq_collar_iff (p.incl y).1 _).2 ⟨rfl, rfl⟩⟩ (mem_range_self _)
    (isPreconnected_range X.left.continuous) (isPreconnected_range X.collar.continuous)
  have h₂ := IsPreconnected.union (s := range X.left ∪ range X.collar) (t := range X.right)
    (X.collar q₁)
    (Or.inr (mem_range_self _)) ⟨_, (X.right_eq_collar_iff (p'.incl y).1 _).2 ⟨rfl, rfl⟩⟩
    h₁ (isPreconnected_range X.right.continuous)
  refine (?_ : univ = _) ▸ h₂
  exact (eq_univ_of_forall fun x => (X.mem_range_or x).elim (fun h => Or.inl (Or.inl h))
    fun h => h.elim (fun h => Or.inl (Or.inr h)) Or.inr).symm

/-- A collared gluing is closed, as in the source's splitting, exactly if nothing is left of the
two boundaries. -/
theorem collared_closed_iff (X : CollaredGluing p p') :
    X.total.boundarySet = ∅ ↔ IsEmpty p.rest ∧ IsEmpty p'.rest := by
  rw [X.boundarySet_eq]
  constructor
  · intro h
    exact ⟨⟨fun a => h.subset (Or.inl (Or.inl ⟨a, rfl⟩))⟩, ⟨fun a => h.subset (Or.inl (Or.inr ⟨a, rfl⟩))⟩⟩
  · rintro ⟨h, h'⟩
    have hY : Y.rim = ∅ := eq_empty_iff_forall_notMem.2 fun y hy =>
      h.elim ((p.incl_mem_range_restIncl_iff y).2 hy).choose
    simp [hY, range_eq_empty]

/-- `M ∪_Y M'` is closed exactly if nothing is left of the two boundaries. -/
theorem glued_closed_iff (W : p.GluedAlong p') :
    IsEmpty W.total.boundary ↔ IsEmpty p.rest ∧ IsEmpty p'.rest :=
  QuantisationTheory.BlobBoundary.isEmpty_boundary_gluedAlong_iff W

/-- There is a collared gluing along a point with boundary left over on both sides. -/
theorem exists_collared : ∃ (M M' : Manifold 1) (p : BoundaryPart M point)
    (p' : BoundaryPart M' point), Nonempty p'.rest ∧ Nonempty (CollaredGluing p p') :=
  ⟨below point, above point, lowerEnd point rfl, upperEnd point rfl, ⟨PUnit.unit⟩,
    nonempty_gluings.1⟩

/-- There is a collared gluing along an interval: the collar has a side. -/
theorem exists_collared_interval : ∃ (M M' : Manifold 2) (p : BoundaryPart M interval)
    (p' : BoundaryPart M' interval), Nonempty (CollaredGluing p p') :=
  ⟨below interval, above interval, squareTop, squareBottom, nonempty_gluings.2.1⟩

/-- A collared gluing of two intervals is no circle: it has boundary. -/
theorem not_circle (X : CollaredGluing (lowerEnd point rfl) (upperEnd point rfl)) :
    IsEmpty (X.total ≃ₜ circle) := by
  refine ⟨fun e => ?_⟩
  have h : X.left ((lowerEnd point rfl).restIncl PUnit.unit).1 ∈ X.total.boundarySet := by
    rw [X.boundarySet_eq]
    exact Or.inl (Or.inl ⟨PUnit.unit, rfl⟩)
  exact TopManifold.boundary_unitAddCircle.subset
    ((Manifold.image_boundarySet e).subset (mem_image_of_mem e h))

/-- The closed case: two manifolds whose boundaries are one manifold `Y` have, in every dimension,
a collared gluing along `Y` without boundary. -/
theorem exists_collared_closed {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k}
    (e : Y ≃ₜ M.boundary) (e' : Y ≃ₜ M'.boundary) :
    ∃ (p : BoundaryPart M Y) (p' : BoundaryPart M' Y) (X : CollaredGluing p p'),
      X.total.boundarySet = ∅ :=
  let ⟨p, p', X, _, _, h⟩ := QuantisationTheory.BlobCollar.exists_closed_collaredGluing e e'
  ⟨p, p', X, h⟩

end BlobComplex.CollaredGluingSanity

end

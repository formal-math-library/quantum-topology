import Canon.CobordismSingularities.Structured.OfFramed
import Canon.Lemmas.CobordismSingularities.DomainWall
import Canon.Lemmas.CobordismSingularities.HalfIntervalEndValue
import Canon.Lemmas.CobordismSingularities.Structured.TautologicalPoint

/-!
# Domain walls over `BO(n + 1)` and `BO(n)`

The datum of Example 4.3.23 of Lurie with classifying spaces: two copies of `BO(n + 1)` as the
labels of the two sides, `BO(n)` as those of the wall, all with their tautological bundles, and
over every plane `W` two points as link, one of each side.  Both are labelled by the plane that
`W` spans with a new first direction of `ℝ^∞`, and their values are the vectors of `W` moved up by
one coordinate, with the radial component, negated on the negative side, in the new one.

## Main definitions

* `CobordismSingularities.TautologicalWall.stabilise W`: the line `ℝ e₀` plus `W` moved up.
* `CobordismSingularities.TautologicalWall.sides n`: two copies of `BO(n + 1)` with their bundles.
* `CobordismSingularities.TautologicalWall.datum n`: the datum.

## Main results

* `CobordismSingularities.TautologicalWall.continuous_stabilise`: `BO(n) → BO(n + 1)` is
  continuous.
* `CobordismSingularities.TautologicalWall.linkVectors_shape`: the two points.
* `CobordismSingularities.TautologicalWall.linkVectors_eq_wallDatum`,
  `CobordismSingularities.TautologicalWall.exists_mem_link_of_wallDatum`: at every frame of every
  plane the link of `wallDatum` with its values.
-/

open CategoryTheory Bundle HigherBord HigherCat CobordismProgram TopCat

noncomputable section

namespace CobordismSingularities.TautologicalWall

variable {n : ℕ}

/-- The combination of the new direction and the moved vectors of a plane. -/
def lineSum (W : infiniteGrassmannian n) : ℝ × W.1 →ₗ[ℝ] (ℕ →₀ ℝ) :=
  (LinearMap.toSpanSingleton ℝ _ (Finsupp.single 0 1)).coprod
    ((Finsupp.lmapDomain ℝ ℝ Nat.succ).comp W.1.subtype)

/-- The coordinates of a combination. -/
theorem lineSum_apply (W : infiniteGrassmannian n) (b : ℝ) (v : W.1) :
    lineSum W (b, v) 0 = b ∧ ∀ m, lineSum W (b, v) (m + 1) = (v : ℕ →₀ ℝ) m := by
  have h : lineSum W (b, v) =
      b • Finsupp.single 0 1 + Finsupp.mapDomain Nat.succ (v : ℕ →₀ ℝ) :=
    rfl
  constructor
  · rw [h, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    simp
  · intro m
    rw [h, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapDomain_apply Nat.succ_injective]
    simp

/-- The combination is injective. -/
theorem lineSum_injective (W : infiniteGrassmannian n) : Function.Injective (lineSum W) := by
  rintro ⟨b, v⟩ ⟨b', v'⟩ h
  refine Prod.ext ?_ (Subtype.ext (Finsupp.ext fun m => ?_))
  · rw [← (lineSum_apply W b v).1, h, (lineSum_apply W b' v').1]
  · rw [← (lineSum_apply W b v).2 m, h, (lineSum_apply W b' v').2 m]

/-- The combinations have the rank of one more direction. -/
theorem rank_range_lineSum (W : infiniteGrassmannian n) :
    Module.rank ℝ (LinearMap.range (lineSum W)) = (n + 1 : ℕ) := by
  have : Module.Free ℝ W.1 := Module.Free.of_divisionRing ℝ W.1
  refine (LinearEquiv.ofInjective (lineSum W) (lineSum_injective W)).rank_eq.symm.trans ?_
  refine rank_prod'.trans ((congrArg₂ (· + ·) (Module.rank_self ℝ) W.2).trans ?_)
  push_cast
  exact add_comm _ _

/-- The plane spanned by a new first direction and `W` moved up by one coordinate. -/
def stabilise (W : infiniteGrassmannian n) : infiniteGrassmannian (n + 1) :=
  ⟨LinearMap.range (lineSum W), rank_range_lineSum W⟩

/-- The new plane is the sum of the new line and the moved plane. -/
theorem stabilise_val (W : infiniteGrassmannian n) :
    (stabilise W).1 =
      ℝ ∙ Finsupp.single 0 1 ⊔ W.1.map (Finsupp.lmapDomain ℝ ℝ Nat.succ) := by
  show LinearMap.range ((LinearMap.toSpanSingleton ℝ _ (Finsupp.single 0 1)).coprod
    ((Finsupp.lmapDomain ℝ ℝ Nat.succ).comp W.1.subtype)) = _
  rw [LinearMap.range_coprod, LinearMap.range_toSpanSingleton, LinearMap.range_comp,
    Submodule.range_subtype]

/-- A vector of `ℝ^q` moved up by one coordinate. -/
def moveUp {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin (q + 1)) :=
  WithLp.toLp 2 (Fin.cons 0 fun a => v a)

/-- A frame moved up with the new direction in front. -/
theorem orthonormal_cons {q : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin q)) (hv : Orthonormal ℝ v) :
    Orthonormal ℝ (Fin.cons (EuclideanSpace.single 0 1) fun i => moveUp (v i) :
      Fin (n + 1) → EuclideanSpace ℝ (Fin (q + 1))) := by
  rw [orthonormal_iff_ite] at hv ⊢
  have h : ∀ x y, inner ℝ (moveUp x) (moveUp y : EuclideanSpace ℝ (Fin (q + 1))) = inner ℝ x y :=
    fun x y => by simp [moveUp, PiLp.inner_apply, Fin.sum_univ_succ]
  have h0 : ∀ x : EuclideanSpace ℝ (Fin q),
      inner ℝ (EuclideanSpace.single (0 : Fin (q + 1)) (1 : ℝ)) (moveUp x) = 0 :=
    fun x => by simp [moveUp, EuclideanSpace.inner_single_left]
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp
  · simp [h0, (Fin.succ_ne_zero _).symm]
  · simp [real_inner_comm _ (moveUp _), h0, Fin.succ_ne_zero]
  · simp [h, hv]

/-- The coordinates of a moved vector. -/
theorem finiteCoordinates_moveUp {q : ℕ} (v : EuclideanSpace ℝ (Fin q)) :
    finiteCoordinates (q + 1) (moveUp v) =
      Finsupp.lmapDomain ℝ ℝ Nat.succ (finiteCoordinates q v) := by
  refine Finsupp.ext fun m => ?_
  rw [finiteCoordinates_apply, Finsupp.lmapDomain_apply]
  cases m with
  | zero => simp [moveUp, Finsupp.mapDomain_of_notMem_range]
  | succ m =>
    rw [Finsupp.mapDomain_apply Nat.succ_injective, finiteCoordinates_apply]
    split_ifs with h1 h2 h2
    · exact congrArg (fun i => (moveUp v) i) (show (⟨m + 1, h1⟩ : Fin (q + 1)) = Fin.succ ⟨m, h2⟩
        from rfl)
    all_goals first | omega | rfl

/-- **The map `BO(n) → BO(n + 1)`** is continuous. -/
theorem continuous_stabilise : Continuous (stabilise (n := n)) := by
  refine (Theta.continuous_iff_frames _).2 fun q => ?_
  let Φ : {v : Fin n → EuclideanSpace ℝ (Fin q) // Orthonormal ℝ v} →
      {v : Fin (n + 1) → EuclideanSpace ℝ (Fin (q + 1)) // Orthonormal ℝ v} :=
    fun v => ⟨_, orthonormal_cons v.1 v.2⟩
  have hΦ : Continuous Φ := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    cases i using Fin.cases
    · exact continuous_const
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
      cases a using Fin.cases
      · exact continuous_const
      · exact (PiLp.continuous_apply 2 _ _).comp
          ((continuous_apply _).comp continuous_subtype_val)
  refine ((Theta.continuous_plane (q + 1)).comp hΦ).congr fun v => Subtype.ext ?_
  refine Eq.trans ?_ (stabilise_val _).symm
  show Submodule.span ℝ (Set.range fun i => finiteCoordinates (q + 1) ((Φ v).1 i)) = _
  have h : (fun i => finiteCoordinates (q + 1) ((Φ v).1 i)) =
      Fin.cons (Finsupp.single 0 1)
        fun i => Finsupp.lmapDomain ℝ ℝ Nat.succ (finiteCoordinates q (v.1 i)) := by
    funext i
    cases i using Fin.cases with
    | zero =>
      refine Finsupp.ext fun m => ?_
      simp only [Φ, Fin.cons_zero, finiteCoordinates_apply, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · simp [← h2]
      · simp [Fin.ext_iff, Ne.symm h2]
      · omega
      · rfl
    | succ i => exact finiteCoordinates_moveUp (v.1 i)
  rw [h, Fin.range_cons, Submodule.span_insert]
  exact congrArg _ ((congrArg (Submodule.span ℝ) (Set.range_comp _ _)).trans
    (Submodule.map_span _ _).symm)

/-- The projection of the two copies onto `BO(r)`. -/
def copies (r : ℕ) : C(Bool × infiniteGrassmannian r, infiniteGrassmannian r) :=
  ⟨Prod.snd, continuous_snd⟩

/-- Two copies of `BO(n + 1)`, the two sides, each with its tautological bundle. -/
def sides (n : ℕ) : StratumBundle (n + 1) where
  Base := Bool × infiniteGrassmannian (n + 1)
  Fiber := TangentialFibre (copies (n + 1))

/-- The radial component of a side: itself on the positive, negated on the negative one. -/
def sign (s : Bool) : ℝ ≃ₗ[ℝ] ℝ :=
  bif s then LinearEquiv.refl ℝ ℝ else LinearEquiv.neg ℝ

/-- The label of the side `s` at a plane of the wall. -/
def sideLabel (s : Bool) (W : (TautologicalPoint.bundle n).Base) : (sides n).Base :=
  (s, stabilise W)

/-- The identification of the sum of a line and a plane with the fibre at its label of a side. -/
def fibreEquiv (s : Bool) (W : (TautologicalPoint.bundle n).Base) :
    (ℝ × (TautologicalPoint.bundle n).Fiber W) ≃ₗ[ℝ] (sides n).Fiber (sideLabel s W) :=
  ((sign s).prodCongr (LinearEquiv.refl ℝ _)).trans
    (LinearEquiv.ofInjective (lineSum W) (lineSum_injective W))

/-- The value of the point of the side `s` at a radial component and a vector. -/
def value (n : ℕ) (s : Bool) (b : ℝ) (v : (TautologicalPoint.bundle n).Total) : (sides n).Total :=
  ⟨sideLabel s v.proj, fibreEquiv s v.proj (b, v.2)⟩

/-- The vector of a value in coordinates. -/
theorem vec_value (s : Bool) (b : ℝ) (v : (TautologicalPoint.bundle n).Total) :
    TangentialFibre.vec (value n s b v).2 0 = (bif s then b else -b) ∧
      ∀ m, TangentialFibre.vec (value n s b v).2 (m + 1) = TangentialFibre.vec v.2 m := by
  obtain ⟨h0, h⟩ := lineSum_apply v.proj (sign s b) v.2
  exact ⟨h0.trans (by cases s <;> rfl), h⟩

/-- The values depend continuously on the side, the radial component and the vector. -/
theorem continuous_value :
    Continuous fun p : Bool × ℝ × (TautologicalPoint.bundle n).Total =>
      value n p.1 p.2.1 p.2.2 := by
  refine continuous_induced_rng.2 ((continuous_fst.prodMk (continuous_stabilise.comp
    ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n))
      (TautologicalPoint.bundle n).Fiber).comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_pi fun m => ?_))
  cases m with
  | zero =>
    refine (continuous_prod_of_discrete_left.2 fun s => ?_).congr fun p =>
      ((vec_value p.1 p.2.1 p.2.2).1).symm
    cases s
    exacts [continuous_fst.neg, continuous_fst]
  | succ m =>
    refine Continuous.congr ?_ fun p => ((vec_value p.1 p.2.1 p.2.2).2 m).symm
    exact (continuous_apply m).comp
      ((TangentialFibre.continuous_vec _).comp (continuous_snd.comp continuous_snd))

/-- The place of a point of the link: the positive at `0`, the negative at `1`, at rest. -/
def place (β : Fin 2) : PointVector := (shiftInf ((β : ℕ) : ℝ) 0, shiftInf 0 0)

/-- The bundles of the two sides and the wall, with the two points as link. -/
def shape (n : ℕ) : StructuredShape (n + 1) 1 :=
  ⟨fun j => match j with | ⟨0, _⟩ => sides n | ⟨1, _⟩ => TautologicalPoint.bundle n,
    fun i j => match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ =>
        {q | ∃ β, q.1.1 = place β ∧ q.2 = value n (wallPointSide β) q.1.2.1 q.1.2.2},
    fun i i' => match i, i' with | ⟨0, _⟩, ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)⟩

/-- Over every plane the link is the two points. -/
theorem linkVectors_shape (W : (TautologicalPoint.bundle n).Base) (q : PointVector) :
    (W, q) ∈ (shape n).linkVectors 0 0 ↔ ∃ β, q = place β := by
  constructor
  · rintro ⟨z, ⟨β, h1, -⟩, he⟩
    exact ⟨β, (congrArg Prod.snd he).symm.trans h1⟩
  · rintro ⟨β, rfl⟩
    let v : (TautologicalPoint.bundle n).Total := ⟨W, 0⟩
    exact ⟨((place β, ((0 : ℝ), v)), value n (wallPointSide β) 0 v), ⟨β, rfl, rfl⟩, rfl⟩

/-- Read through any frame the two points are a fibre. -/
theorem isLinkFibre_shape
    (α : OrthonormalFrameB (n + 1 - (((0 : Fin 1) : ℕ) + 1))
      ((shape n).bundle (Fin.succ 0)).Fiber) :
    (shape n).IsLinkFibre 0 α := by
  let W : (TautologicalPoint.bundle n).Base := α.proj
  let b₀ : OrthonormalBasis (Fin n) ℝ ((TautologicalPoint.bundle n).Fiber W) := α.basis
  let e : ∀ s : Bool, (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (sides n).Fiber (sideLabel s W) := fun s =>
    ((Fin.consLinearEquiv ℝ fun _ : Fin (n + 1) => ℝ).symm.trans
      ((LinearEquiv.refl ℝ ℝ).prodCongr
        ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans b₀.repr.symm.toLinearEquiv))).trans
      (fibreEquiv s W)
  let τ : Fin 2 → StrSimplex (EuclideanSpace ℝ (Fin (n + 1))) (sides n).Fiber 0 (n + 1) (n + 1)
      (fun d => (morphismIndex (n + 1) 0 d).len) 0 := fun β =>
    StrSimplex.box (linkIntervals (n + 1) 0) (sideLabel (wallPointSide β) W) (e (wallPointSide β))
  have hmem : ∀ (β : Fin 2)
      (z : GraphInf (EuclideanSpace ℝ (Fin (n + 1))) (sides n).Fiber (n + 1) 0),
      z ∈ GraphInf.shift ((β : ℕ) : ℝ) '' (τ β).graphInf ↔
        (z.1.1.1, z.1.2.1) = place β ∧ z.1.1.2 ∈ boxFamily (linkIntervals (n + 1) 0) ∧
          z.2 = ⟨sideLabel (wallPointSide β) W, e (wallPointSide β) z.1.2.2⟩ := by
    intro β z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
      exact ⟨Prod.ext (congrArg (shiftInf ((β : ℕ) : ℝ)) h1) (congrArg (shiftInf (0 : ℝ)) h3),
        h2, h4⟩
    · rintro ⟨h1, h2, h4⟩
      exact ⟨(((0, z.1.1.2), (0, z.1.2.2)), z.2),
        (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, h2, rfl, h4⟩,
        Prod.ext (Prod.ext (Prod.ext (congrArg Prod.fst h1).symm rfl)
          (Prod.ext (congrArg Prod.snd h1).symm rfl)) rfl⟩
  have h : IsBundleStratum (j := 0) 0 (linkIntervals (n + 1) 0)
      fun β : Fin 2 => GraphInf.shift ((β : ℕ) : ℝ) '' (τ β).graphInf := by
    refine (isBundleStratum_zero_iff (j := 0) _ _).2
      ⟨⟨0 + 1, fun β => ⟨(τ β).shift ((β : ℕ) : ℝ), rfl, (τ β).graphInf_shift _⟩⟩,
        fun β β' hne => Set.disjoint_left.2 ?_⟩
    rintro y ⟨z, hz, rfl⟩ ⟨z', hz', eq⟩
    have h : z'.1.1.1 0 = z.1.1.1 0 := congrArg (fun w => w.1 0) eq
    rw [show z.1.1.1 = (place β).1 from congrArg Prod.fst ((hmem β z).1 hz).1,
      show z'.1.1.1 = (place β').1 from congrArg Prod.fst ((hmem β' z').1 hz').1] at h
    exact hne (Fin.ext (Nat.cast_injective (R := ℝ) h).symm)
  refine (StructuredShape.isStratified_zero_iff _ _ _ _).2 ?_
  have hdir : ∀ (b : ℝ) (v : EuclideanSpace ℝ (Fin n)),
      linkDirection (n + 1) 0 b v = Fin.cons b fun a => v a := fun b v => by
    funext d
    refine Fin.cases ?_ (fun a => ?_) d <;> simp [linkDirection]
  have hval : ∀ (s : Bool) (b : ℝ) (v : EuclideanSpace ℝ (Fin n)),
      value n s b ⟨W, b₀.repr.symm v⟩ =
        (⟨sideLabel s W, e s (linkDirection (n + 1) 0 b v)⟩ : (sides n).Total) := fun s b v => by
    rw [hdir]
    simp [value, e, Fin.consLinearEquiv]
  have key : (⋃ β : Fin 2, ⋃ (_ : (![0, 1, 1] : Fin 3 → Fin 2) β.succ = (0 : Fin 1).succ),
      GraphInf.shift ((β : ℕ) : ℝ) '' (τ β).graphInf) = (shape n).frameCylinder 0 α 0 := by
    ext z
    refine Set.mem_iUnion₂.trans ⟨?_, ?_⟩
    · rintro ⟨β, -, hz⟩
      obtain ⟨h1, h2, h4⟩ := (hmem β z).1 hz
      have hu : z.1.2.2 =
          linkDirection (n + 1) 0 (z.1.2.2 0) (WithLp.toLp 2 (Fin.tail z.1.2.2)) :=
        ((hdir _ _).trans (Fin.cons_self_tail z.1.2.2)).symm
      refine ⟨h2, fun d hd => absurd hd (Nat.not_lt_zero _), _, _, hu, β, h1, h4.trans ?_⟩
      exact ((congrArg (fun u => (⟨sideLabel (wallPointSide β) W, e (wallPointSide β) u⟩ :
        (sides n).Total)) hu).trans (hval _ _ _).symm)
    · rintro ⟨h2, -, b, v, hu, β, h1, h4⟩
      refine ⟨β, by fin_cases β <;> rfl, (hmem β z).2 ⟨h1, h2, h4.trans ((hval _ b v).trans ?_)⟩⟩
      exact congrArg (fun u => (⟨sideLabel (wallPointSide β) W, e (wallPointSide β) u⟩ :
        (sides n).Total)) hu.symm
  have hg := h.gamma (m' := 1) ![0, 1, 1]
  have hkey : (fun b : Fin 1 => ⋃ β : Fin 2, ⋃ (_ : (![0, 1, 1] : Fin 3 → Fin 2) β.succ = b.succ),
      GraphInf.shift ((β : ℕ) : ℝ) '' (τ β).graphInf) =
      fun _ => (shape n).frameCylinder 0 α 0 := funext fun b => by
    obtain rfl : b = 0 := Fin.eq_zero b
    exact key
  exact hkey ▸ hg

/-- The two points form a bundle of links. -/
theorem isLinkBundle_shape : (shape n).IsLinkBundle 0 := by
  refine ⟨fun j => ?_, fun i' => i'.elim0, fun i' => i'.elim0,
    fun x₀ => ⟨Set.univ, 1, 1, isOpen_univ, trivial, one_pos, fun j => ?_, fun α _ =>
      ⟨fun i' => i'.elim0, fun i' => i'.elim0⟩⟩⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    let P : Set (PointVector × (ℝ × (TautologicalPoint.bundle n).Total)) :=
      Prod.fst '' (shape n).link 0 0
    have hp : ∀ β, decide ((place β).1 0 < 1 / 2) = wallPointSide β := by
      intro β
      fin_cases β <;> norm_num [place, shiftInf, wallPointSide]
    have hc : Continuous fun q : P => q.1.1.1 0 :=
      (continuous_apply 0).comp
        ((continuous_fst.comp continuous_fst).comp continuous_subtype_val)
    have hs : Continuous fun q : P => decide (q.1.1.1 0 < (1 : ℝ) / 2) := by
      refine (continuous_bool_rng true).2 ⟨?_, ?_⟩
      · have e : (fun q : P => decide (q.1.1.1 0 < (1 : ℝ) / 2)) ⁻¹' {true} =
            (fun q : P => q.1.1.1 0) ⁻¹' Set.Iic 0 := by
          ext ⟨_, w, ⟨β, h, -⟩, rfl⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_Iic, h]
          fin_cases β <;> norm_num [place, shiftInf]
        exact e ▸ isClosed_Iic.preimage hc
      · simpa [Set.preimage] using isOpen_Iio.preimage hc
    refine ⟨fun q => value n (decide (q.1.1.1 0 < (1 : ℝ) / 2)) q.1.2.1 q.1.2.2, ?_, ?_⟩
    · exact continuous_value.comp (hs.prodMk (continuous_snd.comp continuous_subtype_val))
    · ext z
      constructor
      · intro hz
        obtain ⟨β, h1, h2⟩ := hz
        have hb : decide (z.1.1.1 0 < (1 : ℝ) / 2) = wallPointSide β :=
          (congrArg (fun q : PointVector => decide (q.1 0 < (1 : ℝ) / 2)) h1).trans (hp β)
        exact ⟨⟨z.1, z, ⟨β, h1, h2⟩, rfl⟩, Prod.ext rfl
          ((congrArg (fun s => value n s z.1.2.1 z.1.2.2) hb).trans h2.symm)⟩
      · rintro ⟨⟨q, w, ⟨β, h1, h2⟩, rfl⟩, rfl⟩
        exact ⟨β, h1, congrArg (fun s => value n s w.1.2.1 w.1.2.2)
          ((congrArg (fun q : PointVector => decide (q.1 0 < (1 : ℝ) / 2)) h1).trans (hp β))⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    refine ⟨fun p => p.2, fun p => p.2, continuous_snd.continuousOn, continuous_snd.continuousOn,
      fun x _ => ⟨fun q hq => ?_, fun q hq => ?_⟩, fun _ v => v, ?_, fun x _ q hq => ?_⟩
    · exact ⟨(linkVectors_shape x q).2 ((linkVectors_shape _ q).1 hq), rfl⟩
    · exact ⟨(linkVectors_shape _ q).2 ((linkVectors_shape x q).1 hq), rfl⟩
    · exact ⟨fun _ _ => contDiff_id, fun d => ((contDiff_id (𝕜 := ℝ)
        (E := Fin 1 → ℝ) (n := (d : WithTop ℕ∞))).continuous_iteratedFDeriv
          le_rfl).comp_continuousOn continuous_snd.continuousOn⟩
    · obtain ⟨β, rfl⟩ := (linkVectors_shape _ q).1 hq
      refine ⟨fun _ => ((β : ℕ) : ℝ), 0, ?_, ?_⟩
      · refine Prod.ext (funext fun m => ?_) (funext fun m => ?_) <;>
          cases m <;> simp [place, shiftInf, extendZero]
      · refine Prod.ext (funext fun m => ?_) (funext fun m => ?_) <;>
          cases m <;> simp [place, shiftInf, extendZero]

/-- **Example 4.3.23.** The datum of domain walls over classifying spaces. -/
def datum (n : ℕ) : StructuredSingularityDatum (n + 1) 1 where
  length_le := Nat.le_add_left 1 n
  bundle := (shape n).1
  link := (shape n).2.1
  linkWall := (shape n).2.2
  isLink i α := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isLinkFibre_shape α
  isLinkBundle i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isLinkBundle_shape

/-- The two copies of `BO(r)` as a sum of spaces. -/
def copiesHomeomorph (n : ℕ) :
    (sides n).Base ≃ₜ infiniteGrassmannian (n + 1) ⊕ infiniteGrassmannian (n + 1) where
  toEquiv := Equiv.boolProdEquivSum _
  continuous_toFun := continuous_prod_of_discrete_left.2 fun s => by
    cases s
    exacts [continuous_inl, continuous_inr]
  continuous_invFun := continuous_sum_dom.2
    ⟨continuous_const.prodMk continuous_id, continuous_const.prodMk continuous_id⟩

/-- At every plane the link has the points of the link of `wallDatum`. -/
theorem linkVectors_eq_wallDatum (W : (TautologicalPoint.bundle n).Base) (q : PointVector) :
    (W, q) ∈ (shape n).linkVectors 0 0 ↔
      (WithTopology.toTopology ⊥ PUnit.unit, q) ∈
        (wallDatum n).toStructured.toStructuredShape.linkVectors 0 0 := by
  rw [linkVectors_shape]
  constructor
  · rintro ⟨β, rfl⟩
    obtain ⟨⟨t, u⟩, ht, -⟩ := exists_linkTime (n + 1) 0
    obtain rfl : u = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    let d : Fin (n + 1) → ℝ := linkDirection (n + 1) 0 0 0
    refine ⟨((place β, ((0 : ℝ), ⟨WithTopology.toTopology ⊥ PUnit.unit,
      (0 : EuclideanSpace ℝ (Fin (n + 1 - (0 + 1))))⟩)),
      ⟨WithTopology.toTopology ⊥ (wallPointSide β), wallFrame n (wallPointSide β) d⟩),
      ⟨((((place β).1, (t, ExtSimplex.vertex 0)), ((place β).2, d)),
        ⟨WithTopology.toTopology ⊥ (wallPointSide β), wallFrame n (wallPointSide β) d⟩),
        Set.mem_iUnion.2 ⟨β, mem_wallPoints.2 ⟨rfl, ht, rfl, rfl⟩⟩, rfl, rfl, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨w, hw, hq, -, -⟩, he⟩
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hw
    obtain ⟨h1, -, h3, -⟩ := mem_wallPoints.1 hβ
    exact ⟨β, (congrArg Prod.snd he).symm.trans (hq.symm.trans (Prod.ext h1 h3))⟩

/-- **The pointwise framed variant.** A frame of a plane of the wall carries every point and
vector of the link of `wallDatum` to one of this datum on the same side, with the last coordinate
of its value along the new direction. -/
theorem exists_mem_link_of_wallDatum (W : (TautologicalPoint.bundle n).Base)
    (c : OrthonormalBasis (Fin n) ℝ ((TautologicalPoint.bundle n).Fiber W)) :
    ∀ q ∈ (wallDatum n).toStructured.link 0 0,
      ∃ z : (PointVector × (ℝ × (TautologicalPoint.bundle n).Total)) × (sides n).Total,
        z ∈ (datum n).link 0 0 ∧
        z.1 = (q.1.1, (q.1.2.1,
          ⟨W, c.repr.symm (show EuclideanSpace ℝ (Fin n) from q.1.2.2.snd)⟩)) ∧
        z.2.proj.1 = q.2.proj.ofTopology ∧
        TangentialFibre.vec z.2.2 0 =
          (show EuclideanSpace ℝ (Fin (n + 1)) from q.2.snd) (Fin.last n) ∧
        ∀ i : Fin n, (show EuclideanSpace ℝ (Fin (n + 1)) from q.2.snd) i.castSucc =
          (show EuclideanSpace ℝ (Fin n) from q.1.2.2.snd) i := by
  rintro q ⟨w, hw, h1, hv, hq⟩
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hw
  obtain ⟨hx, -, hy, h4⟩ := mem_wallPoints.1 hβ
  let v : (TautologicalPoint.bundle n).Total :=
    ⟨W, c.repr.symm (show EuclideanSpace ℝ (Fin n) from q.1.2.2.snd)⟩
  have hu : (show EuclideanSpace ℝ (Fin (n + 1)) from q.2.snd) =
      wallFrame n (wallPointSide β) w.1.2.2 :=
    (congrArg TotalSpace.snd hq).symm.trans (congrArg TotalSpace.snd h4 :)
  obtain ⟨hl, he⟩ := halfIntervalFrame_apply n fun d : Fin (n + 1) =>
    (if wallPointSide β = false ∧ d = 0 then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ)
      (w.1.2.2 d)
  refine ⟨((q.1.1, (q.1.2.1, v)), value n (wallPointSide β) q.1.2.1 v),
    ⟨β, h1.symm.trans (Prod.ext hx hy), rfl⟩, rfl, ?_, (vec_value _ _ _).1.trans ?_, fun i => ?_⟩
  · rw [← hq, h4]
    rfl
  · rw [hu]
    refine Eq.trans ?_ hl.symm
    cases wallPointSide β <;> simp [hv, linkDirection]
  · rw [hu]
    refine (he i).trans ?_
    simp [hv, linkDirection, Fin.succ_ne_zero]

end CobordismSingularities.TautologicalWall

/-
Closed surfaces with coloured marked points.
-/
import Canon.FurtherTheory.GraphHQFT.Colouring

/-!
# Coloured `G`-surfaces

The arcs of a coloured `G`-graph end in marked points of the boundary.  A marked point has a tangent
direction and a sign, and it is coloured by a crossed category: it has a colour for every homotopy
class of paths off the marked points from the base point to it.

## Main definitions

* `FurtherTheory.GraphHQFT.MarkedSurface`: marked `G`-surfaces, with the tracks of marked points.
* `FurtherTheory.GraphHQFT.ColouredSurface`: coloured `G`-surfaces.
* `FurtherTheory.GraphHQFT.ColouredSurface.IsoOnto`: isomorphisms onto unions of components.
* `FurtherTheory.GraphHQFT.ColouredSurface.DisjointUnion`: disjoint unions.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Direction

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]

/-- The points of a surface that come close to `a` from the tangent direction `v`: in the chart at
`a`, the direction in which they lie from `a` tends to `v`. -/
def approach (a : M) (v : Module.Ray ℝ (TangentSpace (𝓡 2) a)) : Filter M :=
  𝓝 a ⊓ comap (fun m => NormedSpace.normalize (extChartAt (𝓡 2) a m - extChartAt (𝓡 2) a a))
    (𝓝 (NormedSpace.normalize (show EuclideanSpace ℝ (Fin 2) from v.someVector)))

/-- The point `m` of a surface, turned about the point `a` by the angle `θ` in the chart at `a`. -/
def turn (a m : M) (θ : ℝ) : M :=
  let w := extChartAt (𝓡 2) a m - extChartAt (𝓡 2) a a
  (extChartAt (𝓡 2) a).symm (extChartAt (𝓡 2) a a +
    !₂[Real.cos θ * w 0 - Real.sin θ * w 1, Real.sin θ * w 0 + Real.cos θ * w 1])

/-- A differentiable map carries points that approach `y` from the direction `v` to points that
approach its value from the direction of its derivative along `v`. -/
theorem tendsto_normalize {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {D : E →L[ℝ] F} {y : E}
    (hf : HasFDerivAt f D y) {l : Filter ι} {u : ι → E} (hu : Tendsto u l (𝓝 y)) {v : E}
    (h : Tendsto (fun i => NormedSpace.normalize (u i - y)) l (𝓝 (NormedSpace.normalize v)))
    (hv : D v ≠ 0) :
    Tendsto (fun i => NormedSpace.normalize (f (u i) - f y)) l
      (𝓝 (NormedSpace.normalize (D v))) := by
  have hv₀ : v ≠ 0 := fun h₀ => hv (by rw [h₀, map_zero])
  have h₁ : D (NormedSpace.normalize v) = ‖v‖⁻¹ • D v := map_smul D _ _
  have h₂ : D (NormedSpace.normalize v) ≠ 0 :=
    h₁ ▸ smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hv₀)) hv
  have h₃ : Tendsto (fun i => ‖u i - y‖⁻¹ • (f (u i) - f y)) l
      (𝓝 (D (NormedSpace.normalize v))) := by
    have ho := ((hasFDerivAt_iff_isLittleO.1 hf).comp_tendsto hu).norm_right
    have := (ho.tendsto_inv_smul_nhds_zero).add ((D.continuous.tendsto _).comp h)
    rw [zero_add] at this
    refine this.congr fun i => ?_
    change _ + D (‖u i - y‖⁻¹ • (u i - y)) = _
    rw [map_smul]
    change ‖u i - y‖⁻¹ • (f (u i) - f y - D (u i - y)) + _ = _
    rw [← smul_add, sub_add_cancel]
  have h₄ : Tendsto NormedSpace.normalize (𝓝 (D (NormedSpace.normalize v)))
      (𝓝 (NormedSpace.normalize (D v))) := by
    rw [← NormedSpace.normalize_smul_of_pos (inv_pos.2 (norm_pos_iff.2 hv₀)) (D v), ← h₁]
    exact (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 h₂)).smul continuousAt_id
  refine (h₄.comp h₃).congr' ?_
  filter_upwards [h.eventually_ne (by simpa using hv₀ : NormedSpace.normalize v ≠ 0)] with i hi
  exact NormedSpace.normalize_smul_of_pos (inv_pos.2 (norm_pos_iff.2 fun h₀ => hi (by simp [h₀]))) _

/-- A differentiable map carries points that approach `a` from the direction `v` to points that
approach its value from the image of `v` under the derivative. -/
theorem tendsto_approach {f : M → N} {a : M} (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f a)
    {v : Module.Ray ℝ (TangentSpace (𝓡 2) a)} {w : Module.Ray ℝ (TangentSpace (𝓡 2) (f a))}
    (hv : mfderiv (𝓡 2) (𝓡 2) f a v.someVector ≠ 0)
    (h : SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) f a v.someVector) w.someVector) :
    Tendsto f (approach a v) (approach (f a) w) := by
  let v' : EuclideanSpace ℝ (Fin 2) := v.someVector
  let w' : EuclideanSpace ℝ (Fin 2) := w.someVector
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) f a
  have hD : HasFDerivWithinAt (writtenInExtChartAt (𝓡 2) (𝓡 2) a f) D (range (𝓡 2))
    (extChartAt (𝓡 2) a a) := hf.hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hD
  have hw : NormedSpace.normalize (D v') = NormedSpace.normalize w' := by
    obtain ⟨r, hr, e⟩ := SameRay.exists_pos_right h hv w.someVector_ne_zero
    exact (congrArg (NormedSpace.normalize (V := EuclideanSpace ℝ (Fin 2))) e).trans
      (NormedSpace.normalize_smul_of_pos hr w')
  refine tendsto_inf.2 ⟨hf.continuousAt.mono_left inf_le_left, tendsto_comap_iff.2 ?_⟩
  have ht := tendsto_normalize hD (l := approach a v) (u := extChartAt (𝓡 2) a) (v := v')
    ((continuousAt_extChartAt a).mono_left inf_le_left) (tendsto_comap.mono_left inf_le_right) hv
  rw [hw] at ht
  refine ht.congr' ?_
  have hs : (extChartAt (𝓡 2) a).source ∈ approach a v :=
    mem_inf_of_left (extChartAt_source_mem_nhds a)
  filter_upwards [hs] with m hm
  simp only [writtenInExtChartAt, Function.comp_apply, (extChartAt (𝓡 2) a).left_inv hm,
    (extChartAt (𝓡 2) a).left_inv (mem_extChartAt_source a)]

end Direction

/-- A **marked `G`-surface** over the pointed space `(X, x)`: a closed oriented surface with one
base point in each component, a finite set of marked points away from the base points, each with a
tangent direction and a sign, and a homotopy class of maps from the complement of the marked points
to `X` that send the base points to `x`. The tracks of a marked point are the homotopy classes of
paths from its base point to the point that is pushed from it in its tangent direction, and the
loops around it that they give are conjugate:
`FurtherTheory.GraphHQFT.MarkedSurface.exists_pushed_point`.

See more: turaev-virelizier-3-dimensional-homotopy p.17
Convention: the sign `+` is `true`; any pointed space in place of a `K(G, 1)`. -/
structure MarkedSurface (X : Type v') [TopologicalSpace X] (x : X) extends
    PointedClosedManifold.{0} 2 where
  /-- The marked points. -/
  marks : Set M
  finite_marks : marks.Finite
  disjoint_marks : Disjoint marks basepoints
  /-- The tangent direction of a marked point. -/
  direction (a : marks) : Module.Ray ℝ (TangentSpace (𝓡 2) (a : M))
  /-- The sign of a marked point. -/
  sign : marks → Bool
  /-- The class of maps `g : Σ ∖ A → X` with `g p = x` for all base points `p`. -/
  mapClass : BasedMap.HomotopyClass X x ↥marksᶜ (Subtype.val ⁻¹' basepoints)

namespace MarkedSurface

variable {X : Type v'} [TopologicalSpace X] {x : X}

section Track

variable (M : MarkedSurface X x)

/-- The base points. -/
abbrev Point : Type :=
  {p : ↥M.marksᶜ // (p : M.M) ∈ M.basepoints}

/-- The homotopy classes of loops off the marked points at the base point `p`. -/
abbrev Loop (p : M.Point) : Type :=
  Path.Homotopic.Quotient p.1 p.1

/-- The paths from the base point `p` that keep off the marked points until they arrive in the
marked point `a` from the direction of `a`. -/
def Arrival (p : M.Point) (a : M.marks) : Type :=
  {γ : Path (p.1 : M.M) a // (∀ t < 1, γ t ∉ M.marks) ∧
    Tendsto γ (𝓝[<] 1) (approach (a : M.M) (M.direction a))}

variable {M} {p : M.Point} {a : M.marks}

/-- Two such paths are homotopic through such paths. -/
def Arrival.Homotopic (γ γ' : M.Arrival p a) : Prop :=
  ∃ H : γ.1.Homotopy γ'.1, (∀ s, ∀ t < 1, H (s, t) ∉ M.marks) ∧
    ∀ s, Tendsto H (𝓝 s ×ˢ 𝓝[<] 1) (approach (a : M.M) (M.direction a))

theorem Arrival.Homotopic.refl (γ : M.Arrival p a) : γ.Homotopic γ :=
  ⟨.refl _, fun _ => γ.2.1, fun _ => γ.2.2.comp tendsto_snd⟩

variable (M p a) in
/-- A track of a marked point `a`: a homotopy class of paths from a base point that keep off the
marked points until they arrive in `a` from the direction of `a`. -/
def Track : Type :=
  Quot (Arrival.Homotopic (p := p) (a := a))

/-- The track of a path. -/
def Arrival.track (γ : M.Arrival p a) : M.Track p a :=
  Quot.mk _ γ

/-- `μ` is the element `μ_γ`: the class of the loops that run along `γ` until they are close to `a`,
once around `a`, against the orientation if the sign is `+` and along it if the sign is `-`, and
back. -/
def Arrival.IsMeridian (γ : M.Arrival p a) (μ : M.Loop p) : Prop :=
  ∀ᶠ t in 𝓝[<] (1 : I), ∃ (q : ↥M.marksᶜ) (δ : Path p.1 q) (c : Path q q),
    (∀ s, (δ s : M.M) = γ.1 (t * s)) ∧
    (∀ s, (c s : M.M) = turn (a : M.M) (γ.1 t)
      ((if M.sign a then -1 else 1) * ((M.orientation.sign a : ℤ) : ℝ) * (2 * Real.pi * s))) ∧
    .mk ((δ.trans c).trans δ.symm) = μ

/-- The time at which a product of two paths runs through the second one. -/
def secondHalf (t : I) : I :=
  ⟨max 0 (2 * t - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩

theorem tendsto_secondHalf : Tendsto secondHalf (𝓝[<] 1) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous secondHalf := by unfold secondHalf; fun_prop
    refine (this.tendsto' 1 1 (Subtype.ext ?_)).mono_left nhdsWithin_le_nhds
    norm_num [secondHalf]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h : (t : ℝ) < 1 := ht
    have h' : max 0 (2 * (t : ℝ) - 1) < 1 := max_lt zero_lt_one (by linarith)
    exact h'

/-- A product of paths arrives in the same way as the second one. -/
theorem tendsto_trans {Y : Type*} [TopologicalSpace Y] {y y' y'' : Y} (β : Path y y')
    {γ : Path y' y''} {l : Filter Y} (h : Tendsto γ (𝓝[<] 1) l) :
    Tendsto (β.trans γ) (𝓝[<] 1) l := by
  refine (h.comp tendsto_secondHalf).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (⟨1 / 2, by norm_num, by norm_num⟩ : I) < 1 from
    Subtype.mk_lt_mk.2 (by norm_num))] with t ht
  have h : (1 / 2 : ℝ) < t := ht.1
  rw [Path.trans_apply, dif_neg (not_le.2 h)]
  exact congrArg γ (Subtype.ext (max_eq_right (by linarith)))

/-- A product of a path off the marked points and one that keeps off them until it arrives keeps off
them until it arrives. -/
theorem trans_notMem {q q' : ↥M.marksᶜ} (β : Path q q') {γ : Path (q' : M.M) a}
    (h : ∀ t < 1, γ t ∉ M.marks) :
    ∀ t < 1, ((β.map continuous_subtype_val).trans γ) t ∉ M.marks := fun t ht => by
  rw [Path.trans_apply]
  split_ifs with h₀
  · exact (β _).2
  · have h' : (t : ℝ) < 1 := ht
    exact h _ (Subtype.coe_lt_coe.1 (by change 2 * (t : ℝ) - 1 < 1; linarith))

/-- The path `γ` after the loop `β`. -/
def Arrival.comp (β : Path p.1 p.1) (γ : M.Arrival p a) : M.Arrival p a :=
  ⟨(β.map continuous_subtype_val).trans γ.1, trans_notMem β γ.2.1,
    tendsto_trans _ γ.2.2⟩

/-- A homotopy of paths off the marked points and one of paths that arrive in the same way, run
through one after the other, are a homotopy of this kind. -/
theorem hcomp_arrives {q q' : ↥M.marksᶜ} {β β' : Path q q'} (K : β.Homotopy β')
    {γ γ' : Path (q' : M.M) a} {H : γ.Homotopy γ'} {l : Filter M.M}
    (h : (∀ s, ∀ t < 1, H (s, t) ∉ M.marks) ∧ ∀ s, Tendsto H (𝓝 s ×ˢ 𝓝[<] 1) l) :
    (∀ s, ∀ t < 1, (K.map ⟨_, continuous_subtype_val⟩).hcomp H (s, t) ∉ M.marks) ∧
      ∀ s, Tendsto ((K.map ⟨_, continuous_subtype_val⟩).hcomp H) (𝓝 s ×ˢ 𝓝[<] 1) l := by
  have e := Path.Homotopy.hcomp_apply (K.map ⟨_, continuous_subtype_val⟩) H
  refine ⟨fun s t ht => ?_, fun s => ?_⟩
  · refine (congrArg (· ∉ M.marks) (e (s, t))).mpr ?_
    split_ifs with h₀
    · exact (K (s, _)).2
    · have h' : (t : ℝ) < 1 := ht
      exact h.1 _ _ (Subtype.coe_lt_coe.1 (by change 2 * (t : ℝ) - 1 < 1; linarith))
  · refine ((h.2 s).comp (tendsto_id.prodMap tendsto_secondHalf)).congr' ?_
    filter_upwards [prod_mem_prod univ_mem (Ioo_mem_nhdsLT (show
      (⟨1 / 2, by norm_num, by norm_num⟩ : I) < 1 from Subtype.mk_lt_mk.2 (by norm_num)))]
      with t ht
    have h : (1 / 2 : ℝ) < t.2 := ht.2.1
    refine Eq.trans ?_ (e t).symm
    rw [dif_neg (not_le.2 h)]
    exact congrArg (fun r => H (t.1, r)) (Subtype.ext (max_eq_right (by linarith)))

theorem Arrival.Homotopic.comp {β β' : Path p.1 p.1} (h : β.Homotopic β') {γ γ' : M.Arrival p a}
    (h' : γ.Homotopic γ') : (γ.comp β).Homotopic (γ'.comp β') :=
  ⟨_, hcomp_arrives h.some h'.choose_spec⟩

/-- The track `β γ` for a class `β` of loops and a track `γ`. -/
def Track.comp (β : M.Loop p) (γ : M.Track p a) : M.Track p a :=
  Quotient.liftOn β (fun b => Quot.map (Arrival.comp b) (fun _ _ h => .comp (.refl b) h) γ)
    fun b b' h => by
      induction γ using Quot.ind with | mk c => exact Quot.sound (.comp h (.refl c))

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element of `G` of a loop, given by its image under any map in the homotopy class. -/
def elem (β : M.Loop p) : G :=
  Quotient.lift (fun f => φ (.op (FundamentalGroup.fromPath
    ((β.map f.1).cast (f.2 p.1 p.2).symm (f.2 p.1 p.2).symm))))
    (fun _ _ h => congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ)))
      (map_eq_of_homotopicRel (A := Subtype.val ⁻¹' _) h p.2 p.2 β)) M.mapClass

end Track

/-- An **isomorphism** `f` of the marked `G`-surface `M` onto the part `U` of the marked `G`-surface
`N`, which is a union of components: a diffeomorphism onto `U` that preserves the orientation, the
base points, the marked points with their tangent directions and signs, and the homotopy class of
the maps to `X`.  If `U` is all of `N`, these are the diffeomorphisms that are isomorphisms of
marked `G`-surfaces (`FurtherTheory.GraphHQFT.MarkedSurface.IsoOnto.exists_toFun_eq_iff`).  An
isomorphism carries the element `μ_γ` of a track to that of its image
(`FurtherTheory.GraphHQFT.MarkedSurface.IsoOnto.isMeridian_map`).

See more: turaev-virelizier-3-dimensional-homotopy p.18
Convention: onto a union `U` of components, as the ends of a cobordism are; in the source `U` is all of `N`. -/
structure IsoOnto (M N : MarkedSurface X x) (U : Set N.M) where
  /-- The map of the surfaces. -/
  toFun : M.M → N.M
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ toFun
  injective : Function.Injective toFun
  range_eq : range toFun = U
  isPreserving : M.orientation.IsPreserving N.orientation toFun
  mem_basepoints : ∀ m, toFun m ∈ N.basepoints ↔ m ∈ M.basepoints
  mem_marks : ∀ m, toFun m ∈ N.marks ↔ m ∈ M.marks
  direction_eq : ∀ a : M.marks,
    SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) toFun (a : M.M) (M.direction a).someVector)
      (N.direction ⟨toFun a, (mem_marks a).2 a.2⟩).someVector
  sign_eq : ∀ a : M.marks, N.sign ⟨toFun a, (mem_marks a).2 a.2⟩ = M.sign a
  mapClass_comp : N.mapClass.comap
    ⟨fun m : ↥M.marksᶜ => (⟨toFun m, fun h => m.2 ((mem_marks m).1 h)⟩ : ↥N.marksᶜ),
      (isLocalDiffeomorph.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
    (fun m hm => (mem_basepoints m.1).2 hm) = M.mapClass

namespace IsoOnto

variable {M N : MarkedSurface X x} {U : Set N.M} (f : M.IsoOnto N U) {p : M.Point} {a : M.marks}

/-- The map off the marked points. -/
def offMarks : C(↥M.marksᶜ, ↥N.marksᶜ) :=
  ⟨fun m => ⟨f.toFun m, fun h => m.2 ((f.mem_marks m).1 h)⟩,
    (f.isLocalDiffeomorph.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The image of a base point. -/
def point (p : M.Point) : N.Point :=
  ⟨f.offMarks p.1, (f.mem_basepoints p.1).2 p.2⟩

/-- The image of a marked point. -/
def mark (a : M.marks) : N.marks :=
  ⟨f.toFun a, (f.mem_marks a).2 a.2⟩

/-- The image of a class of loops. -/
def loop (β : M.Loop p) : N.Loop (f.point p) :=
  β.map f.offMarks

theorem tendsto_approach : Tendsto f.toFun (approach (a : M.M) (M.direction a))
    (approach (f.mark a : N.M) (N.direction (f.mark a))) := by
  refine GraphHQFT.tendsto_approach (f.isLocalDiffeomorph.mdifferentiable (by simp) _) ?_
    (f.direction_eq a)
  have h := f.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (a : M.M)
  rw [← h]
  exact fun h₀ => (M.direction a).someVector_ne_zero
    ((f.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (a : M.M)).injective
      (h₀.trans (map_zero _).symm))

/-- The image `f γ` of a path `γ` that arrives in a marked point. -/
def arrival (γ : M.Arrival p a) : N.Arrival (f.point p) (f.mark a) :=
  ⟨γ.1.map f.isLocalDiffeomorph.contMDiff.continuous,
    fun t ht h => γ.2.1 t ht ((f.mem_marks _).1 h), f.tendsto_approach.comp γ.2.2⟩

/-- The image `f γ` of a track `γ`. -/
def track (γ : M.Track p a) : N.Track (f.point p) (f.mark a) :=
  Quot.map f.arrival (by
    rintro γ γ' ⟨H, h, h'⟩
    exact ⟨H.map ⟨_, f.isLocalDiffeomorph.contMDiff.continuous⟩,
      fun s t ht h₀ => h s t ht ((f.mem_marks _).1 h₀), fun s => f.tendsto_approach.comp (h' s)⟩) γ

theorem track_comp (β : M.Loop p) (γ : M.Track p a) :
    (f.track γ).comp (f.loop β) = f.track (γ.comp β) := by
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  induction γ using Quot.ind with | mk γ =>
  exact congrArg (Quot.mk _) (Subtype.ext (Path.map_trans (β.map continuous_subtype_val) γ.1
    f.isLocalDiffeomorph.contMDiff.continuous).symm)

end IsoOnto

end MarkedSurface

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A **coloured `G`-surface**: a marked `G`-surface with a colouring by the crossed category `S`.
It gives every track `γ` of a marked point an object `u_γ` of degree `μ_γ`, and for every class `β`
of loops, with element `b`, an isomorphism `u_{β, γ} : u_{β γ} ≅ T_b u_γ`, such that the constant
loop gives the unit of the action of `G` and a product of loops its multiplication. The tracks of a
marked point are the homotopy classes of paths off the marked points to a point that is pushed from
it in its tangent direction: `FurtherTheory.GraphHQFT.SurfaceSanity.exists_equiv_track`. The
coloured surfaces of the source, by a crossed category in its own conventions, are those by the
monoidal opposite: `FurtherTheory.GraphHQFT.ColouredSurface.exists_equiv_crossedSurface`.

See more: turaev-virelizier-3-dimensional-homotopy p.18
Convention: the crossed category is braided, as the relative centre of a graded category is; its braiding does not enter a colouring. Its products are those of the source reversed and its degrees are inverted, `T_g = φ_{g⁻¹}`; so `μ_γ` turns against that of the source. -/
structure ColouredSurface (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G) extends
    MarkedSurface X x where
  /-- The colour `u_γ` of a track. -/
  colour {p : toMarkedSurface.Point} {a : marks} (γ : toMarkedSurface.Track p a) : C
  colour_mem {p : toMarkedSurface.Point} {a : marks} (γ : toMarkedSurface.Arrival p a)
    (μ : toMarkedSurface.Loop p) (h : γ.IsMeridian μ) :
    S.grading.component (MarkedSurface.elem φ μ) (colour γ.track)
  /-- The isomorphism `u_{β, γ}` for a class `β` of loops, with element `b`, and a track `γ`, where
  `γ'` is the track `β γ`. -/
  iso {p : toMarkedSurface.Point} {a : marks} (β : toMarkedSurface.Loop p)
    (γ γ' : toMarkedSurface.Track p a) (hγ : γ.comp β = γ') (b : G)
    (hb : MarkedSurface.elem φ β = b) : colour γ' ≅ (S.action.F b).obj (colour γ)
  iso_refl {p : toMarkedSurface.Point} {a : marks} (γ : toMarkedSurface.Track p a) (hγ hb) :
    iso (.refl p.1) γ γ hγ 1 hb = (S.action.unitIso.app (colour γ)).symm
  iso_trans {p : toMarkedSurface.Point} {a : marks} (β δ : toMarkedSurface.Loop p)
    (γ γ' γ'' : toMarkedSurface.Track p a) (b d : G) (hβ hδ hβδ hb hd hbd) :
    iso (β.trans δ) γ γ'' hβδ (b * d) hbd =
      iso β γ' γ'' hβ b hb ≪≫ (S.action.F b).mapIso (iso δ γ γ' hδ d hd) ≪≫
        (S.action.γ b d).app (colour γ)

namespace ColouredSurface

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- An **isomorphism** `(f, F)` of the coloured `G`-surface `M` onto the part `U` of the coloured
`G`-surface `N`, which is a union of components: an isomorphism `f` of marked surfaces onto `U` and,
for every track `γ` of a marked point of `M`, an isomorphism `F_γ : u_γ ≅ u'_fγ`, such that `F_βγ`
and `F_γ` agree along `u_{β, γ}` and `u'_{fβ, fγ}` for every class `β` of loops.  If `U` is all of
`N`, it is an isomorphism of coloured `G`-surfaces.  In this case isomorphism is an equivalence
relation (`FurtherTheory.GraphHQFT.ColouredSurface.isomorphic_equivalence`).

See more: turaev-virelizier-3-dimensional-homotopy p.18
Convention: onto a union `U` of components, as the ends of a cobordism are; in the source `U` is all of `N`. -/
structure IsoOnto (M N : ColouredSurface S φ) (U : Set N.M) extends
    toMarkedIso : M.toMarkedSurface.IsoOnto N.toMarkedSurface U where
  /-- The isomorphism `F_γ`, where `γ'` is the track `f γ`. -/
  colourIso {p : M.Point} {a : M.marks} (γ : M.Track p a)
    (γ' : N.Track (toMarkedIso.point p) (toMarkedIso.mark a))
    (h : toMarkedIso.track γ = γ') : M.colour γ ≅ N.colour γ'
  colourIso_comp {p : M.Point} {a : M.marks} (β : M.Loop p)
    (β' : N.Loop (toMarkedIso.point p)) (hβ : toMarkedIso.loop β = β')
    (γ ρ : M.Track p a) (γ' ρ' : N.Track (toMarkedIso.point p) (toMarkedIso.mark a))
    (h : toMarkedIso.track γ = γ') (h' : toMarkedIso.track ρ = ρ') (hρ : γ.comp β = ρ)
    (hρ' : γ'.comp β' = ρ') (b : G) (hb : MarkedSurface.elem φ β = b)
    (hb' : MarkedSurface.elem φ β' = b) :
    colourIso ρ ρ' h' ≪≫ N.iso β' γ' ρ' hρ' b hb' =
      M.iso β γ ρ hρ b hb ≪≫ (S.action.F b).mapIso (colourIso γ γ' h)

/-- The coloured `G`-surface `L` is the **disjoint union** of the coloured `G`-surfaces `M` and `N`:
they are isomorphic to complementary parts `U` and `V` of `L`.  This is a relation: `L` is any
coloured `G`-surface with such isomorphisms; there is one for all `M` and `N`, by
`FurtherTheory.GraphHQFT.ColouredSurface.exists_disjointUnion`, unique up to isomorphism, by
`FurtherTheory.GraphHQFT.ColouredSurface.DisjointUnion.exists_iso`.

See more: turaev-virelizier-3-dimensional-homotopy p.18 -/
structure DisjointUnion (M N L : ColouredSurface S φ) where
  /-- The part of `L` that is `M`. -/
  {U : Set L.M}
  /-- The part of `L` that is `N`. -/
  {V : Set L.M}
  isCompl : IsCompl U V
  /-- The inclusion of `M`. -/
  i : M.IsoOnto L U
  /-- The inclusion of `N`. -/
  j : N.IsoOnto L V

theorem DisjointUnion.isCompl_range {M N L : ColouredSurface S φ} (D : M.DisjointUnion N L) :
    IsCompl (range D.i.toFun) (range D.j.toFun) := by
  rw [D.i.range_eq, D.j.range_eq]
  exact D.isCompl

variable (S φ) in
/-- An X-surface as a coloured surface without marked points. -/
def ofXManifold (M : XManifold.{0} X x 2) : ColouredSurface S φ where
  toPointedClosedManifold := M.toPointedClosedManifold
  marks := ∅
  finite_marks := finite_empty
  disjoint_marks := empty_disjoint _
  direction a := a.2.elim
  sign a := a.2.elim
  mapClass := .mk ⟨M.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩,
    fun m hm => M.charMap_basepoint m hm⟩
  colour {_ a} _ := a.2.elim
  colour_mem {_ a} := a.2.elim
  iso {_ a} := a.2.elim
  iso_refl {_ a} := a.2.elim
  iso_trans {_ a} := a.2.elim

/-- An isomorphism of an X-surface onto components of another one is one of coloured surfaces
without marked points. -/
def IsoOnto.ofXManifold {M N : XManifold.{0} X x 2} (f : M.M → N.M)
    (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hi : Function.Injective f)
    (ho : M.orientation.IsPreserving N.orientation f)
    (hp : ∀ m, f m ∈ N.basepoints ↔ m ∈ M.basepoints) (hm : ∀ m, N.charMap (f m) = M.charMap m) :
    (ColouredSurface.ofXManifold S φ M).IsoOnto (.ofXManifold S φ N) (range f) where
  toFun := f
  isLocalDiffeomorph := hf
  injective := hi
  range_eq := rfl
  isPreserving := ho
  mem_basepoints := hp
  mem_marks _ := .rfl
  direction_eq a := a.2.elim
  sign_eq a := a.2.elim
  mapClass_comp := congrArg BasedMap.HomotopyClass.mk
    (Subtype.ext (ContinuousMap.ext fun m => hm m.1))
  colourIso {_ a} := a.2.elim
  colourIso_comp {_ a} := a.2.elim

/-- A disjoint union of X-surfaces is one of coloured surfaces without marked points. -/
def DisjointUnion.ofXManifold {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L) :
    (ColouredSurface.ofXManifold S φ M).DisjointUnion (.ofXManifold S φ N)
      (.ofXManifold S φ L) where
  i := .ofXManifold D.i D.isLocalDiffeomorph_i D.injective_i D.isPreserving_i (fun m => by
    rw [D.basepoints, mem_union, D.injective_i.mem_set_image, or_iff_left]
    rintro ⟨n, -, h⟩
    exact disjoint_left.1 D.isCompl_range.disjoint ⟨m, rfl⟩ ⟨n, h⟩) D.charMap_i
  j := .ofXManifold D.j D.isLocalDiffeomorph_j D.injective_j D.isPreserving_j (fun m => by
    rw [D.basepoints, mem_union, D.injective_j.mem_set_image, or_iff_right]
    rintro ⟨n, -, h⟩
    exact disjoint_left.1 D.isCompl_range.disjoint ⟨n, h⟩ ⟨m, rfl⟩) D.charMap_j
  isCompl := D.isCompl_range

end ColouredSurface

end FurtherTheory.GraphHQFT

import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Topology.PathTransport
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath

/-!
# Quotient covering maps with prescribed holonomy

Over a path-connected, locally path-connected and semilocally simply connected space `X`, every
anti-homomorphism `β : π₁(X, x₀) →* Gᵐᵒᵖ` is the holonomy of a quotient covering map for an
action of `G` (a principal `G`-bundle for the discrete group `G`):
`exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq`.

The construction does not pass through a universal cover. A *path transport*
(`PathTransport X G`) assigns an element of `G` to every path of `X`, multiplicatively under
concatenation and invariantly under homotopy. Its covering (`PathTransport.Cover`) has the
points `(x, g)` with `x : X` and `g : G`; the group acts by left multiplication on `g`, and a set
is open when with each point `(x, g)` it contains all points `(y, g * τ δ)` for the paths `δ`
from `x` that stay in some open set of `X`. Monodromy along a path `γ` is right multiplication
by the transport of `γ` (`PathTransport.Cover.monodromy_mk`). An anti-homomorphism `β` gives a
path transport by closing up paths to loops at `x₀` (`PathTransport.ofMonoidHom`).
-/

open Set Topology unitInterval

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] (τ : PathTransport X G)

/-- The transport of a constant path is trivial. -/
@[simp]
theorem map_refl (x : X) : τ.toFun (Path.refl x) = 1 := by
  have h := τ.map_trans (Path.refl x) (Path.refl x)
  rw [τ.map_homotopic ⟨Path.Homotopy.reflTrans (Path.refl x)⟩] at h
  exact (mul_eq_left.mp h.symm)

/-- Transport does not see a change of the end points along equalities. -/
@[simp]
theorem map_cast {x y x' y' : X} (γ : Path x y) (hx : x' = x) (hy : y' = y) :
    τ.toFun (γ.cast hx hy) = τ.toFun γ := by
  subst hx hy
  rfl

/-- Transport along a sub-path is multiplicative in the subdivision point. -/
theorem map_subpath_mul {a b : X} (γ : Path a b) (t₀ t₁ t₂ : I) :
    τ.toFun (γ.subpath t₀ t₁) * τ.toFun (γ.subpath t₁ t₂) = τ.toFun (γ.subpath t₀ t₂) := by
  rw [← τ.map_trans]
  exact τ.map_homotopic ⟨Path.Homotopy.subpathTransSubpath γ t₀ t₁ t₂⟩

/-- The total space of the covering attached to a path transport: a point of `X` together with
an element of the group. -/
@[ext]
structure Cover (τ : PathTransport X G) where
  /-- The point of the base. -/
  base : X
  /-- The element of the group. -/
  fiber : G

namespace Cover

variable {τ}

/-- The group acts on the total space by left multiplication on the group element. -/
instance : MulAction G τ.Cover where
  smul g e := ⟨e.base, g * e.fiber⟩
  one_smul e := by cases e; simp [HSMul.hSMul]
  mul_smul g h e := by cases e; simp [HSMul.hSMul, mul_assoc]

/-- The action does not move the point of the base. -/
@[simp]
theorem smul_base (g : G) (e : τ.Cover) : (g • e).base = e.base := rfl

/-- The action multiplies the group element on the left. -/
@[simp]
theorem smul_fiber (g : G) (e : τ.Cover) : (g • e).fiber = g * e.fiber := rfl

variable (τ) in
/-- The sheet over `U` through the point `(x, g)`: the points reached from it by transport along
paths that stay in `U`. -/
def sheet (U : Set X) (e : τ.Cover) : Set τ.Cover :=
  {e' | ∃ δ : Path e.base e'.base, range δ ⊆ U ∧ e'.fiber = e.fiber * τ.toFun δ}

/-- Sheets grow with the set of the base. -/
theorem sheet_mono {U V : Set X} (h : U ⊆ V) (e : τ.Cover) : sheet τ U e ⊆ sheet τ V e :=
  fun _ ⟨δ, hδ, h'⟩ => ⟨δ, hδ.trans h, h'⟩

/-- A point lies on its own sheet over any set containing its base point. -/
theorem mem_sheet_self {U : Set X} {e : τ.Cover} (h : e.base ∈ U) : e ∈ sheet τ U e :=
  ⟨Path.refl _, by simpa using h, by simp⟩

/-- The sheet through a point of a sheet is contained in that sheet. -/
theorem sheet_subset_of_mem {U : Set X} {e e' : τ.Cover} (h : e' ∈ sheet τ U e) :
    sheet τ U e' ⊆ sheet τ U e := by
  rintro e'' ⟨δ', hδ', h'⟩
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ.trans δ', ?_, ?_⟩
  · rw [Path.trans_range]
    exact union_subset hδ hδ'
  · rw [h', h, τ.map_trans, mul_assoc]

/-- The action carries sheets to sheets. -/
theorem smul_mem_sheet_iff {U : Set X} {e e' : τ.Cover} (g : G) :
    g • e' ∈ sheet τ U (g • e) ↔ e' ∈ sheet τ U e := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, by simpa [mul_assoc] using h⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, by simp [h, mul_assoc]⟩

/-- The topology of the total space: a set is open if with each point it contains a sheet
through it over some open set of the base. -/
instance : TopologicalSpace τ.Cover where
  IsOpen W := ∀ e ∈ W, ∃ U : Set X, IsOpen U ∧ e.base ∈ U ∧ sheet τ U e ⊆ W
  isOpen_univ := fun e _ => ⟨univ, isOpen_univ, mem_univ _, subset_univ _⟩
  isOpen_inter := by
    intro W₁ W₂ h₁ h₂ e ⟨he₁, he₂⟩
    obtain ⟨U₁, hU₁, hx₁, hs₁⟩ := h₁ e he₁
    obtain ⟨U₂, hU₂, hx₂, hs₂⟩ := h₂ e he₂
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, subset_inter
      ((sheet_mono inter_subset_left e).trans hs₁) ((sheet_mono inter_subset_right e).trans hs₂)⟩
  isOpen_sUnion := by
    intro S hS e ⟨W, hW, heW⟩
    obtain ⟨U, hU, hx, hs⟩ := hS W hW e heW
    exact ⟨U, hU, hx, hs.trans (subset_sUnion_of_mem hW)⟩

/-- The description of the open sets of the total space. -/
theorem isOpen_iff {W : Set τ.Cover} :
    IsOpen W ↔ ∀ e ∈ W, ∃ U : Set X, IsOpen U ∧ e.base ∈ U ∧ sheet τ U e ⊆ W :=
  Iff.rfl

/-- Sheets over open sets are open. -/
theorem isOpen_sheet {U : Set X} (hU : IsOpen U) (e : τ.Cover) : IsOpen (sheet τ U e) := by
  intro e' he'
  refine ⟨U, hU, ?_, sheet_subset_of_mem he'⟩
  obtain ⟨δ, hδ, -⟩ := he'
  exact hδ ⟨1, by simp⟩

/-- The projection to the base is continuous. -/
theorem continuous_base : Continuous (base : τ.Cover → X) := by
  refine continuous_def.mpr fun W hW e he => ⟨W, hW, he, ?_⟩
  rintro e' ⟨δ, hδ, -⟩
  exact hδ ⟨1, by simp⟩

/-- The group acts by continuous maps. -/
instance : ContinuousConstSMul G τ.Cover where
  continuous_const_smul g := by
    refine continuous_def.mpr fun W hW e he => ?_
    obtain ⟨U, hU, hx, hs⟩ := hW (g • e) he
    refine ⟨U, hU, hx, fun e' he' => hs ?_⟩
    exact (smul_mem_sheet_iff g).mpr he'


/-- The projection to the base is surjective. -/
theorem surjective_base : Function.Surjective (base : τ.Cover → X) :=
  fun x => ⟨⟨x, 1⟩, rfl⟩

/-- The image of a sheet in the base is the path component of its base point. -/
theorem base_image_sheet (U : Set X) (e : τ.Cover) :
    base '' sheet τ U e = pathComponentIn U e.base := by
  ext y
  constructor
  · rintro ⟨e', ⟨δ, hδ, -⟩, rfl⟩
    exact ⟨δ, fun t => hδ ⟨t, rfl⟩⟩
  · rintro ⟨δ, hδ⟩
    exact ⟨⟨y, e.fiber * τ.toFun δ⟩, ⟨δ, by rintro _ ⟨t, rfl⟩; exact hδ t, rfl⟩, rfl⟩

/-- Over a locally path-connected base the projection is an open map. -/
theorem isOpenMap_base [LocallyPathConnectedSpace X] : IsOpenMap (base : τ.Cover → X) := by
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨U, hU, hx, hs⟩ := hW e he
  refine Filter.mem_of_superset ?_ (image_mono hs)
  rw [base_image_sheet U e]
  exact (hU.pathComponentIn e.base).mem_nhds (mem_pathComponentIn_self hx)

/-- Two points have the same base point exactly when they lie in one orbit of the group. -/
theorem base_eq_iff_mem_orbit {e₁ e₂ : τ.Cover} :
    e₁.base = e₂.base ↔ e₁ ∈ MulAction.orbit G e₂ := by
  constructor
  · intro h
    refine ⟨e₁.fiber * e₂.fiber⁻¹, ?_⟩
    ext
    · exact h.symm
    · simp
  · rintro ⟨g, rfl⟩
    rfl

/-- Over a locally path-connected and semilocally simply connected base, the projection of the
covering attached to a path transport is a quotient covering map for the action of the group. -/
theorem isQuotientCoveringMap_base [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) : IsQuotientCoveringMap (base : τ.Cover → X) G where
  toIsQuotientMap := isOpenMap_base.isQuotientMap continuous_base surjective_base
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := base_eq_iff_mem_orbit
  disjoint e := by
    obtain ⟨U, hU, hsc⟩ := hX e.base
    refine ⟨sheet τ (interior U) e, (isOpen_sheet isOpen_interior e).mem_nhds
      (mem_sheet_self (mem_interior_iff_mem_nhds.mpr hU)), ?_⟩
    rintro g ⟨e', ⟨e'', ⟨δ, hδ, h⟩, rfl⟩, ⟨δ', hδ', h'⟩⟩
    have hh : τ.toFun δ = τ.toFun δ' :=
      τ.map_homotopic (hsc δ δ' (fun t => interior_subset (hδ ⟨t, rfl⟩))
        (fun t => interior_subset (hδ' ⟨t, rfl⟩)))
    simp only [smul_fiber, h, hh] at h'
    have : g * (e.fiber * τ.toFun δ') = 1 * (e.fiber * τ.toFun δ') := by rw [h', one_mul]
    exact mul_right_cancel this


variable (τ) in
/-- The candidate lift of a path `γ` through the point with group element `g` over its source:
at time `t` it carries the transport along the initial segment of `γ` up to `t`. -/
def liftFun {x y : X} (γ : Path x y) (g : G) (t : I) : τ.Cover :=
  ⟨γ t, g * τ.toFun (γ.subpath 0 t)⟩

/-- The candidate lift lies over the path. -/
@[simp]
theorem liftFun_base {x y : X} (γ : Path x y) (g : G) (t : I) :
    (liftFun τ γ g t).base = γ t := rfl

/-- The candidate lift starts at the given point over the source. -/
theorem liftFun_zero {x y : X} (γ : Path x y) (g : G) : liftFun τ γ g 0 = ⟨x, g⟩ := by
  ext
  · simp
  · simp [liftFun]

/-- The candidate lift ends at the point whose group element is multiplied on the right by the
transport of the whole path. -/
theorem liftFun_one {x y : X} (γ : Path x y) (g : G) :
    liftFun τ γ g 1 = ⟨y, g * τ.toFun γ⟩ := by
  ext
  · simp
  · simp [liftFun]

/-- The candidate lift of a path is continuous. -/
theorem continuous_liftFun {x y : X} (γ : Path x y) (g : G) : Continuous (liftFun τ γ g) := by
  refine continuous_def.mpr fun W hW => isOpen_iff_mem_nhds.mpr fun t₁ ht₁ => ?_
  obtain ⟨U, hU, hx, hs⟩ := hW _ ht₁
  have hnhds : γ ⁻¹' U ∈ 𝓝 t₁ := (hU.preimage γ.continuous).mem_nhds hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine Filter.mem_of_superset (Metric.ball_mem_nhds t₁ hε) fun t ht => hs ?_
  have hr : range (γ.subpath t₁ t) ⊆ U := by
    rw [Path.range_subpath]
    rintro _ ⟨s, hs, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht ⊢
    rw [mem_uIcc] at hs
    have h1 : (t₁ : ℝ) ≤ s ∧ (s : ℝ) ≤ t ∨ (t : ℝ) ≤ s ∧ (s : ℝ) ≤ t₁ := hs
    rw [abs_lt] at ht ⊢
    rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> constructor <;> linarith
  refine ⟨γ.subpath t₁ t, hr, ?_⟩
  change g * τ.toFun (γ.subpath 0 t) = g * τ.toFun (γ.subpath 0 t₁) * τ.toFun (γ.subpath t₁ t)
  rw [mul_assoc, τ.map_subpath_mul]

/-- Monodromy in the covering attached to a path transport is right multiplication by the
transport. -/
theorem monodromy_mk [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X)
    {x y : X} (γ : Path x y) (e : (base : τ.Cover → X) ⁻¹' {x}) :
    ((isQuotientCoveringMap_base hX).isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) e :
        τ.Cover) = ⟨y, e.1.fiber * τ.toFun γ⟩ := by
  have cov := (isQuotientCoveringMap_base (τ := τ) hX).isCoveringMap
  have h0 : γ 0 = base (e : τ.Cover) := γ.source.trans e.2.symm
  have key : liftFun τ γ e.1.fiber = cov.liftPath γ e h0 := by
    rw [cov.eq_liftPath_iff]
    refine ⟨continuous_liftFun γ _, rfl, ?_⟩
    rw [liftFun_zero]
    ext
    · exact e.2.symm
    · rfl
  change cov.liftPath γ e h0 1 = _
  rw [← key, liftFun_one]

end Cover


section OfMonoidHom

variable {x₀ : X} (β : FundamentalGroup X x₀ →* Gᵐᵒᵖ)

/-- The group element of a homotopy class of loops under an anti-homomorphism `β`, read as a
function that is multiplicative for concatenation. -/
noncomputable def loopValue (q : Path.Homotopic.Quotient x₀ x₀) : G :=
  (β (FundamentalGroup.fromPath q)).unop

/-- The group element of a concatenation of loops is the product of the group elements. -/
theorem loopValue_trans (q q' : Path.Homotopic.Quotient x₀ x₀) :
    loopValue β (q.trans q') = loopValue β q * loopValue β q' := by
  have h : FundamentalGroup.fromPath (q.trans q') =
      FundamentalGroup.fromPath q' * FundamentalGroup.fromPath q := rfl
  rw [loopValue, h, map_mul, MulOpposite.unop_mul]
  rfl

/-- The group element of the constant loop is trivial. -/
theorem loopValue_refl : loopValue β (Path.Homotopic.Quotient.refl x₀) = 1 := by
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.refl x₀) = 1 := rfl
  rw [loopValue, h, map_one, MulOpposite.unop_one]

/-- The group element of the reversed loop is the inverse. -/
theorem loopValue_symm (q : Path.Homotopic.Quotient x₀ x₀) :
    loopValue β q.symm = (loopValue β q)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← loopValue_trans, Path.Homotopic.Quotient.symm_trans,
    loopValue_refl]

variable [PathConnectedSpace X]

/-- The path transport of an anti-homomorphism `β` from the fundamental group at `x₀`: a path
from `x` to `y` is closed up to a loop at `x₀` by chosen paths from `x₀` to `x` and to `y`. -/
noncomputable def ofMonoidHom : PathTransport X G where
  toFun {x y} γ := loopValue β
    ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)).trans
      ((Path.Homotopic.Quotient.mk γ).trans
        (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).symm))
  map_trans {x y z} γ γ' := by
    rw [← loopValue_trans, Path.Homotopic.Quotient.mk_trans]
    congr 1
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  map_homotopic {x y γ γ'} h := by
    rw [Path.Homotopic.Quotient.eq.mpr h]

/-- Every anti-homomorphism from the fundamental group of a path-connected, locally
path-connected and semilocally simply connected space to a group `G` is the holonomy, at a
suitable point of the fibre, of a quotient covering map for an action of `G`. -/
theorem _root_.exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) :
    ∃ (E : Type (max u v)) (_ : TopologicalSpace E) (_ : MulAction G E) (p : E → X)
      (hp : IsQuotientCoveringMap p G) (e : p ⁻¹' {x₀}),
      hp.fundamentalGroupToMulOpposite e = β := by
  let τ := ofMonoidHom β
  let q₀ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x₀)
  refine ⟨τ.Cover, inferInstance, inferInstance, Cover.base,
    Cover.isQuotientCoveringMap_base hX, ⟨⟨x₀, (loopValue β q₀)⁻¹⟩, rfl⟩, ?_⟩
  ext γ
  obtain ⟨γ, rfl⟩ :
      ∃ γ' : Path x₀ x₀, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') = γ :=
    Path.Homotopic.Quotient.mk_surjective γ
  rw [IsQuotientCoveringMap.fundamentalGroupToMulOpposite_apply_eq_Iff]
  have := Cover.monodromy_mk (τ := τ) hX γ ⟨⟨x₀, (loopValue β q₀)⁻¹⟩, rfl⟩
  refine Eq.trans ?_ this.symm
  ext
  · rfl
  · change loopValue β (Path.Homotopic.Quotient.mk γ) * (loopValue β q₀)⁻¹ =
      (loopValue β q₀)⁻¹ * loopValue β (q₀.trans ((Path.Homotopic.Quotient.mk γ).trans q₀.symm))
    rw [loopValue_trans, loopValue_trans, loopValue_symm, inv_mul_cancel_left]

end OfMonoidHom

end PathTransport

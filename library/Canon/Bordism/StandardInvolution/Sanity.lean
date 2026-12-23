/-
Tests for the involution on the state spaces of the standard surfaces.
-/
import Canon.Bordism.StandardInvolution
import Canon.Lemmas.Bordism.ColouringConst
import Canon.Lemmas.Bordism.HalfTurnAction
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Topology.TorusChain.RowAxisTurn
import Canon.Topology.MappingClassGroup.StandardSurface.Sanity

/-!
# Tests for `BordismB.TQFT.involution`

* The surface is `StandardSurface g`, oriented by the pair of angles.
* The rotation carries `(z, w)` on torus `i` to `(-z, w)` on torus `g + 1 - i`; for the row of
  tori of revolution in space, centred at the origin, this is the half turn about the vertical
  axis; it is an involution and is orientation preserving.
* The involution squares to the identity and commutes with morphisms of theories.
* In the untwisted gauge theory it takes the test of a loop on torus `i` to the test of the
  loop turned by half on torus `g + 1 - i`, so the test of the longitude of torus `i` to that of
  torus `g + 1 - i`; for `i = 1` and `g ≥ 2` these are different states.
* It differs from the maps of the half turns about the two horizontal axes.
* For `g ≥ 2` it is not the identity in every theory; in a colouring theory it is the identity,
  as the surface is connected.
-/

namespace BordismB.StandardInvolutionSanity

open StandardSurface Set Real
open scoped Manifold ContDiff
open CategoryTheory FiniteGauge
open groupCohomology (isMulCocycle₃_one)
open StandardSurface.HalfTurnAction (pieceLoop longitudePath first rowAxisTurn
  preserves_rowAxisTurn)

universe u

/-- The carrier of the object is the standard surface of genus `g`. -/
theorem bordismObj_carrier (g : ℕ) :
    (bordismObj g).carrier = (StandardSurface g).carrier :=
  rfl

/-- The plane of the angles of each piece covers the object preserving the orientation. -/
theorem preservesAt_cover {g : ℕ} (k : TorusChain.Atlas.Idx g) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ TorusChain.PieceCover.coverDom k) :
    (Manifold.Orientation.euclidean 2).PreservesAt (bordismObj g).orientation
      (TorusChain.PieceCover.cover k) u :=
  TorusChain.PieceCover.preservesAt_cover k hu

/-- The rotation preserves the orientation of `StandardSurface g` and so gives a mapping class
of it. -/
theorem halfTurn_mem_diffeoGroup (g : ℕ) :
    (halfTurn g).toHomeomorph ∈ Surface.diffeoGroup (TorusChain.chartOrientation g) ∅ :=
  ⟨⟨⟨(halfTurn g).contMDiff, (halfTurn g).symm.contMDiff, preserves_halfTurn g⟩,
    fun _ hx => absurd
      ((ModelWithCorners.Boundaryless.boundary_eq_empty :
        (𝓡 2).boundary (ChainSpace g) = ∅) ▸ hx) (notMem_empty _)⟩,
    Set.image_empty _⟩

/-- Torus `i`, counted from `1`, goes to torus `g + 1 - i`, and `(z, w)` to `(-z, w)`. -/
theorem halfTurn_mk {g : ℕ} (k : Fin (chainLength g)) (p : Circle × Circle)
    (hp : p ∈ chainRegion g k) :
    ∃ (k' : Fin (chainLength g)) (p' : Circle × Circle) (hp' : p' ∈ chainRegion g k'),
      (k'.val + 1 = chainLength g + 1 - (k.val + 1)) ∧
      (p'.1 : ℂ) = -(p.1 : ℂ) ∧ p'.2 = p.2 ∧
      halfTurn g (Quot.mk _ ⟨(k, p), hp⟩) = Quot.mk _ ⟨(k', p'), hp'⟩ :=
  ⟨k.rev, TorusChain.HalfTurn.flip p, TorusChain.HalfTurn.flip_mem hp,
    by have := k.isLt; simp only [Fin.val_rev]; omega,
    TorusChain.HalfTurn.coe_flip_fst p, rfl, rfl⟩

/-- A row of `n` tori of revolution in space, centred at the origin along the first axis at
distance `d` from one another: the point with angles `(z, w)` of torus `k`. -/
noncomputable def rowPoint (n : ℕ) (R r d : ℝ) (k : Fin n) (p : Circle × Circle) : ℝ × ℝ × ℝ :=
  (((k.val : ℝ) - ((n : ℝ) - 1) / 2) * d + (R + r * (p.2 : ℂ).re) * (p.1 : ℂ).re,
    (R + r * (p.2 : ℂ).re) * (p.1 : ℂ).im, r * (p.2 : ℂ).im)

/-- In space the rotation is the half turn `(x, y, z) ↦ (-x, -y, z)` about the vertical axis
through the middle of the row. -/
theorem exists_rowPoint_halfTurn {g : ℕ} (R r d : ℝ) (k : Fin (chainLength g))
    (p : Circle × Circle) (hp : p ∈ chainRegion g k) :
    ∃ (k' : Fin (chainLength g)) (p' : Circle × Circle) (hp' : p' ∈ chainRegion g k'),
      halfTurn g (Quot.mk _ ⟨(k, p), hp⟩) = Quot.mk _ ⟨(k', p'), hp'⟩ ∧
      rowPoint (chainLength g) R r d k' p' =
        (-(rowPoint (chainLength g) R r d k p).1, -(rowPoint (chainLength g) R r d k p).2.1,
          (rowPoint (chainLength g) R r d k p).2.2) := by
  obtain ⟨k', p', hp', hk, h1, h2, h⟩ := halfTurn_mk k p hp
  refine ⟨k', p', hp', h, ?_⟩
  have hk' : (k'.val : ℝ) = (chainLength g : ℝ) - 1 - (k.val : ℝ) := by
    have := k.isLt
    have e : ((k'.val + 1 + k.val : ℕ) : ℝ) = (chainLength g : ℝ) := by
      exact_mod_cast (show k'.val + 1 + k.val = chainLength g by omega)
    push_cast at e
    linarith
  simp only [rowPoint, h1, h2, Complex.neg_re, Complex.neg_im, hk', Prod.mk.injEq]
  refine ⟨by ring, by ring, trivial⟩

/-- The rotation is an involution. -/
theorem halfTurn_halfTurn (g : ℕ) (x : (bordismObj g).carrier) :
    halfTurn g (halfTurn g x) = x :=
  TorusChain.HalfTurn.turnMap_turnMap x

/-- The involution of the state space squares to the identity. -/
theorem involution_comp_self {k : Type u} [Field k] (F : TQFT 2 (ModuleCat.{u} k)) (g : ℕ) :
    F.involution g ∘ₗ F.involution g = LinearMap.id := by
  have hc : ∀ {X Y Z : ClosedOrientedManifold 2} (a : X ⟶ Y) (b : Y ⟶ Z),
      (F.map (a ≫ b)).hom = (F.map b).hom ∘ₗ (F.map a).hom := fun a b => by
    rw [F.map_comp]
    rfl
  have e : (Hom.ofDiffeo ((halfTurn g).trans (halfTurn g))
      (preserves_trans (preserves_halfTurn g) (preserves_halfTurn g)) :
        bordismObj g ⟶ bordismObj g) = 𝟙 (bordismObj g) := by
    rw [Hom.ofDiffeo_congr (preserves_trans (preserves_halfTurn g) (preserves_halfTurn g))
      (preserves_refl (bordismObj g)) (halfTurn_halfTurn g)]
    exact Hom.ofDiffeo_refl _
  rw [← Hom.ofDiffeo_comp_ofDiffeo _ (preserves_halfTurn g) _ (preserves_halfTurn g)] at e
  have e' := (hc (Hom.ofDiffeo (halfTurn g) (preserves_halfTurn g) : bordismObj g ⟶ bordismObj g)
    (Hom.ofDiffeo (halfTurn g) (preserves_halfTurn g) : bordismObj g ⟶ bordismObj g)).symm.trans
    (congrArg (fun φ => (F.map φ).hom) e)
  rw [F.map_id] at e'
  exact e'

/-- A morphism of theories commutes with the involutions. -/
theorem app_comp_involution {k : Type u} [Field k] {F G : TQFT 2 (ModuleCat.{u} k)} (η : F ⟶ G)
    (g : ℕ) :
    (η.hom.hom.app (bordismObj g)).hom ∘ₗ F.involution g =
      G.involution g ∘ₗ (η.hom.hom.app (bordismObj g)).hom :=
  congrArg ModuleCat.Hom.hom
    (η.hom.hom.naturality (Hom.ofDiffeo (halfTurn g) (preserves_halfTurn g) :
      bordismObj g ⟶ bordismObj g))

section GaugeTheory

open FiniteGauge.StateSpace₃

variable {G : Type} [Group G] [Finite G]

/-- In the untwisted theory of a finite group the involution takes the state that evaluates a
class function on the holonomy along a loop `c` of torus `i` to the state that evaluates it
along `(-c₁, c₂)` on torus `g + 1 - i`. -/
theorem involution_loopTest (f : G → ℂ) (hf : ∀ a b, f (a * b) = f (b * a)) {g : ℕ}
    {k k' : Fin (chainLength g)} (hk : k.val + k'.val + 1 = chainLength g)
    {p p' : Circle × Circle} (c : Path p p) (c' : Path p' p')
    (hc : ∀ t, c t ∈ chainRegion g k) (hc' : ∀ t, c' t ∈ chainRegion g k')
    (h₁ : ∀ t, ((c' t).1 : ℂ) = -((c t).1 : ℂ)) (h₂ : ∀ t, (c' t).2 = (c t).2) :
    ∃ φ φ' : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one (bordismObj g),
      (∀ τ y, Manifold.IsFundamentalCycle (bordismObj g).orientation y →
        φ τ y = f (τ.toFun (pieceLoop k c hc))) ∧
      (∀ τ y, Manifold.IsFundamentalCycle (bordismObj g).orientation y →
        φ' τ y = f (τ.toFun (pieceLoop k' c' hc'))) ∧
      (dwTQFT (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one).involution g φ = φ' :=
  HalfTurnAction.exists_loopTest f hf _ _ _ _ fun τ =>
    congrArg f (HalfTurnAction.toFun_congr τ _ _ fun t => congrArg (Quot.mk _) (Subtype.ext
      (Prod.ext (Fin.ext (by
        have := Fin.val_rev k
        change k.rev.val = k'.val
        omega)) (Prod.ext
        (Circle.ext ((TorusChain.HalfTurn.coe_flip_fst (c t)).trans (h₁ t).symm)) (h₂ t).symm))))

/-- Handle `i` and handle `g + 1 - i` are exchanged: the state that evaluates a class function
along the longitude of torus `i` goes to the one along the longitude of torus `g + 1 - i`, with
the same direction. -/
theorem involution_longitude (f : G → ℂ) (hf : ∀ a b, f (a * b) = f (b * a)) {g : ℕ}
    {k k' : Fin (chainLength (g + 1))} (hk : k.val + k'.val = g) :
    ∃ φ φ' : StateSpace₃ (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one (bordismObj (g + 1)),
      (∀ τ y, Manifold.IsFundamentalCycle (bordismObj (g + 1)).orientation y →
        φ τ y = f (τ.toFun (longitudePath k))) ∧
      (∀ τ y, Manifold.IsFundamentalCycle (bordismObj (g + 1)).orientation y →
        φ' τ y = f (τ.toFun (longitudePath k'))) ∧
      (dwTQFT (fun _ _ _ : G => (1 : Circle)) isMulCocycle₃_one).involution (g + 1) φ = φ' :=
  HalfTurnAction.exists_loopTest_halfTurn f hf hk

end GaugeTheory

/-- With two group elements and at least two tori the state testing the longitude of the first
torus goes to that of the last torus, which is another state. -/
theorem exists_involution_exchange (g : ℕ) :
    ∃ φ φ' : StateSpace₃ (fun _ _ _ : Multiplicative (ZMod 2) => (1 : Circle)) isMulCocycle₃_one
        (bordismObj (g + 2)),
      (dwTQFT (fun _ _ _ : Multiplicative (ZMod 2) => (1 : Circle)) isMulCocycle₃_one).involution
          (g + 2) φ = φ' ∧ φ ≠ φ' ∧
      (∀ τ y, Manifold.IsFundamentalCycle (bordismObj (g + 2)).orientation y →
        φ τ y = if τ.toFun (longitudePath (first (g + 1))) = Multiplicative.ofAdd 1 then 1
          else 0) ∧
      (∀ τ y, Manifold.IsFundamentalCycle (bordismObj (g + 2)).orientation y →
        φ' τ y = if τ.toFun (longitudePath (g := g + 1) (Fin.last (g + 1))) =
          Multiplicative.ofAdd 1 then 1 else 0) :=
  HalfTurnAction.exists_exchange g

/-- The half turns about the two horizontal axes, that of the row and the one across it, reverse
the longitude of one torus, so their maps are not the involution. -/
theorem exists_involution_ne_horizontal :
    ∃ F : TQFT 2 (ModuleCat.{0} ℂ),
      F.involution 1 ≠ F.inducedMap (rowAxisTurn 1) (preserves_rowAxisTurn 1) ∧
      F.involution 1 ≠ F.inducedMap ((halfTurn 1).trans (rowAxisTurn 1))
        (preserves_trans (preserves_halfTurn 1) (preserves_rowAxisTurn 1)) := by
  obtain ⟨φ, φ', hφ, hφ', h⟩ := involution_longitude
    (fun a : Multiplicative (ZMod 3) => if a = Multiplicative.ofAdd 1 then (1 : ℂ) else 0)
    (fun a b => by rw [mul_comm]) (g := 0) (k := first 0) (k' := first 0) rfl
  obtain ⟨hr, hc⟩ := HalfTurnAction.inducedMap_horizontal_ne hφ hφ'
  exact ⟨dwTQFT (fun _ _ _ : Multiplicative (ZMod 3) => (1 : Circle)) isMulCocycle₃_one,
    fun e => hr ((DFunLike.congr_fun e φ).symm.trans h),
    fun e => hc ((DFunLike.congr_fun e φ).symm.trans h)⟩

/-- For at least two tori some theory has an involution that is not the identity. -/
theorem exists_involution_ne_id (g : ℕ) :
    ∃ F : TQFT 2 (ModuleCat.{0} ℂ), F.involution (g + 2) ≠ LinearMap.id :=
  StandardSurface.HalfTurnAction.exists_inducedMap_ne g

/-- In a colouring theory the involution is the identity: a colouring of a connected surface is
constant. -/
theorem involution_colouring {k : Type u} [Field k] (κ : Type) [Finite κ] (g : ℕ) :
    (colouringTQFT k κ 2).involution g = LinearMap.id := by
  have e : (colouringTQFT k κ 2).involution g =
      Colouring.pushforward k κ ⟨halfTurn g, (halfTurn g).continuous⟩ :=
    Colouring.colourMap_ofDiffeo (halfTurn g) (preserves_halfTurn g)
  rw [e]
  refine LinearMap.ext fun f => funext fun ψ => congrArg f (LocallyConstant.ext fun x => ?_)
  have : PreconnectedSpace (bordismObj g).carrier :=
    (TorusChain.Conn.chainConnected g).toPreconnectedSpace
  exact ψ.apply_eq_of_preconnectedSpace _ _

end BordismB.StandardInvolutionSanity

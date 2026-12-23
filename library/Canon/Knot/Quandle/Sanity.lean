/-
Tests of the fundamental quandle of a knot and of oriented tubular neighbourhoods.
-/
import Canon.Knot.Quandle
import Canon.Knot.Exterior
import Canon.Knot.SolidTorusOrientation.Sanity
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Knot.OpenTube
import Canon.Lemmas.Knot.PositiveTubeIsotopic
import Canon.Lemmas.Knot.Quandle.KnotGroup
import Canon.Lemmas.Knot.Quandle.NeighbourhoodIndependence
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TrefoilExteriorConjugates

/-!
# Tests of the fundamental quandle

* Oriented neighbourhoods: their unit solid torus is an orientation-preserving tube of the knot
  and the complement of the open one is an exterior, bounded by the boundary torus; every smooth
  knot has one, an explicit one is around the great circle; reflecting the disc factor, or
  reversing the knot, spoils the orientation.
* The meridian circle through a point is the meridian of the positive tube: around the great
  circle its angle is `exp (2πt)`.
* Two classes are equal exactly when the paths differ by a path on the boundary torus, up to
  homotopy with fixed end points; every class is that of a path from a point of the torus.
* The operation: the class `[α] ▷ [β]` is that of `α · β⁻¹ · m · β`, and the meridian loop at `p`
  that a class determines is carried to its conjugate: the map is a homomorphism to the
  conjugation quandle of the group of the exterior.
* The choices: any two oriented neighbourhoods of a knot and any two base points give isomorphic
  quandles, and so do knots that correspond under an ambient isotopy, or under a homeomorphism
  that carries a neighbourhood to a neighbourhood.
* The knot group: the quandle is connected and, for a smooth knot, its enveloping group is the
  knot group, with the generators going to meridians.
* The trefoil: the quandle has two generators `a`, `b` with the defining relations
  `a ◃ (b ◃ a) = b`, `b ◃ (a ◃ b) = a`, and three elements in cyclic relation.
* Values: the fundamental quandle of the great circle has one element; that of the trefoil is
  neither trivial nor involutory, so the operation differs from its inverse.
* Isomorphism of quandles is an equivalence relation, finer than equipotence; inversion identifies
  the right conjugation quandle of a group with the left one.
-/


namespace Knot

noncomputable section

open Metric Set Topology unitInterval Quandles
open scoped Manifold

variable {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-! ### Neighbourhoods -/

/-- A tube of a smooth knot, read on `S¹ × ℂ`, is an oriented neighbourhood when it preserves
orientation. -/
theorem Tube.isOrientedNeighbourhood
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    IsOrientedNeighbourhood (fun z => K 0 (Complex.arg (z : ℂ)))
      (fun p => T 0 (Complex.arg (p.1 : ℂ), p.2)) :=
  ⟨T.isOpenEmbedding_apply_arg, fun _ => T.core 0 _, T.preservesOrientation_apply_arg hT⟩

/-- Existence. Every smooth knot of the 3-sphere has an oriented tubular neighbourhood. -/
theorem exists_isOrientedNeighbourhood
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ ν, IsOrientedNeighbourhood (fun z : Circle => K 0 (Complex.arg (z : ℂ))) ν := by
  obtain ⟨T, -, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  exact ⟨_, T.isOrientedNeighbourhood hT⟩

/-- The unit solid torus of an oriented neighbourhood is an orientation-preserving tube. -/
theorem IsOrientedNeighbourhood.isPositiveTube (h : IsOrientedNeighbourhood k ν) :
    IsPositiveTube (Set.range k) fun p : Circle × closedBall (0 : ℂ) 1 => ν (p.1, (p.2 : ℂ)) := by
  refine isPositiveTube_iff_isTube_and_preservesOrientation.2 ⟨IsTube.of_isEmbedding
    (h.isOpenEmbedding.isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)) ?_, h.preservesOrientation⟩
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : (w : ℂ) = 0 := hw
    exact ⟨z, by rw [← h.core z]; show _ = ν (z, (w : ℂ)); rw [hw']⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, ⟨0, by simp⟩), rfl, h.core z⟩

/-- What is left outside is an exterior of the knot. -/
theorem IsOrientedNeighbourhood.isExterior (h : IsOrientedNeighbourhood k ν) :
    IsExterior (Set.range k) (neighbourhoodExterior ν) := by
  refine ⟨ν, h.isOpenEmbedding, ?_, rfl⟩
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    obtain rfl : w = 0 := hw
    exact ⟨z, (h.core z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 0), rfl, h.core z⟩

/-- A knot with an oriented neighbourhood is an embedded circle. -/
theorem IsOrientedNeighbourhood.isEmbedding (h : IsOrientedNeighbourhood k ν) : IsEmbedding k := by
  have hk : k = ν ∘ fun z => (z, (0 : ℂ)) := funext fun z => (h.core z).symm
  rw [hk]
  exact h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- Non-example. A constant map has no oriented neighbourhood. -/
theorem not_isOrientedNeighbourhood_const (c : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsOrientedNeighbourhood (fun _ => c) ν := by
  intro h
  have h1 : (1 : Circle) = -1 := h.isEmbedding.injective rfl
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h1
  norm_num at h2

/-- Non-example. The disc factor cannot be reflected. -/
theorem IsOrientedNeighbourhood.not_comp_conj (h : IsOrientedNeighbourhood k ν) :
    ¬ IsOrientedNeighbourhood k fun p => ν (p.1, (starRingEnd ℂ) p.2) :=
  fun h' => h.preservesOrientation.not_comp_discMirror h'.preservesOrientation

/-- Non-example. The circle factor cannot be reversed: the neighbourhood reads the direction of
the knot. -/
theorem IsOrientedNeighbourhood.not_comp_inv (h : IsOrientedNeighbourhood k ν) :
    ¬ IsOrientedNeighbourhood (fun z => k z⁻¹) fun p => ν (p.1⁻¹, p.2) := by
  intro h'
  exact h.preservesOrientation.not_comp_circleReverse h'.preservesOrientation

/-- Reversing both factors gives an oriented neighbourhood of the reversed knot, with the
opposite meridian. -/
theorem IsOrientedNeighbourhood.comp_conj_inv (h : IsOrientedNeighbourhood k ν) :
    IsOrientedNeighbourhood (fun z => k z⁻¹) fun p => ν (p.1⁻¹, (starRingEnd ℂ) p.2) where
  isOpenEmbedding := h.isOpenEmbedding.comp
    ((Homeomorph.inv Circle).prodCongr Complex.conjCLE.toHomeomorph).isOpenEmbedding
  core z := by simp [h.core]
  preservesOrientation := h.preservesOrientation.comp_discMirror_comp_circleReverse

/-- The boundary torus is the frontier of the exterior. -/
theorem IsOrientedNeighbourhood.image_neighbourhoodBoundary (h : IsOrientedNeighbourhood k ν) :
    Subtype.val '' neighbourhoodBoundary ν = frontier (neighbourhoodExterior ν) := by
  have hcl : IsClosed (neighbourhoodExterior ν) := by
    exact (h.isOpenEmbedding.isOpenMap _
      (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  show _ = frontier (ν '' {p | ‖p.2‖ < 1})ᶜ
  unfold neighbourhoodExterior at hcl
  rw [frontier, hcl.closure_eq,
    OpenTube.interior_compl_image_unitTube h.isOpenEmbedding]
  ext y
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨q, hq, hqy⟩, rfl⟩
    exact ⟨hy, fun hx => hx ⟨q, le_of_eq hq, hqy⟩⟩
  · rintro ⟨hy, hy'⟩
    obtain ⟨q, hq, rfl⟩ := not_not.1 hy'
    exact ⟨⟨ν q, hy⟩,
      ⟨q, le_antisymm hq (not_lt.1 fun hlt => hy ⟨q, hlt, rfl⟩), rfl⟩, rfl⟩

/-- Value. In `S¹ × ℂ` itself the exterior is `‖w‖ ≥ 1`. -/
theorem mem_neighbourhoodExterior_id :
    ((1, 2) : Circle × ℂ) ∈ neighbourhoodExterior (id : Circle × ℂ → Circle × ℂ) ∧
      ((1, 0) : Circle × ℂ) ∉ neighbourhoodExterior (id : Circle × ℂ → Circle × ℂ) := by
  simp [neighbourhoodExterior]

/-! ### Meridians -/

/-- The meridian circle through `ν (z, w)` runs along the boundary of the disc `ν ({z} × D²)`. -/
theorem IsOrientedNeighbourhood.meridianFamily_boundaryPoint (h : IsOrientedNeighbourhood k ν)
    (p : Circle × Circle) (t : I) :
    ((h.meridianFamily (h.boundaryPoint p, t)).1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ν (p.1, ((p.2 * Circle.exp (2 * Real.pi * t) : Circle) : ℂ)) := by
  have hs : h.boundaryHomeomorph.symm (h.boundaryPoint p) = p :=
    h.boundaryHomeomorph.symm_apply_apply p
  show ((h.boundaryHomeomorph ((h.boundaryHomeomorph.symm (h.boundaryPoint p)).1, _)).1 :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
  rw [hs]
  rfl

/-- The meridian circle is the meridian of the positive tube, in the group of the complement of
the knot: the direction of linking number `+1`. -/
theorem IsOrientedNeighbourhood.meridian_eq (h : IsOrientedNeighbourhood k ν)
    (j : C(neighbourhoodExterior ν, ↥(Set.range k)ᶜ))
    (hj : ∀ x, (j x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x) (p : Circle × Circle)
    (hp : j (h.boundaryPoint p).1 = h.isPositiveTube.isTube.boundaryTorus p) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((((MovingStart.loop h.meridianFamily h.meridianFamily_zero h.meridianFamily_one
          (h.boundaryPoint p)).map continuous_subtype_val).map j.continuous).cast hp.symm
            hp.symm)) =
      h.isPositiveTube.meridian p := by
  refine congrArg (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (Path.ext (funext fun t => Subtype.ext ?_))
  show (j _).1 = _
  rw [hj]
  exact h.meridianFamily_boundaryPoint p t

/-- Value. Around the great circle the meridian circle winds once, positively: the direction of
its last two coordinates turns as `exp (2πt)`. -/
theorem exists_greatCircle_meridianFamily :
    ∃ (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood k ν),
      (∀ z, (k z : EuclideanSpace ℝ (Fin 4)) = !₂[(z : ℂ).re, (z : ℂ).im, 0, 0]) ∧
      ∀ t : I, ∃ r > (0 : ℝ),
        (((h.meridianFamily (h.boundaryPoint (1, 1), t)).1 :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 2 =
            r * Real.cos (2 * Real.pi * t) ∧
        (((h.meridianFamily (h.boundaryPoint (1, 1), t)).1 :
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 3 =
            r * Real.sin (2 * Real.pi * t) := by
  have h := (SphereTube.tube 0).isOrientedNeighbourhood (SphereTube.preservesOrientation_tube 0)
  refine ⟨_, _, h, fun z => ?_, fun t => ?_⟩
  · rw [← (SphereTube.tube 0).core 0]
    show SphereTube.tubeFun 0 (Complex.arg (z : ℂ), 0) = _
    rw [SphereTube.tubeFun_zero]
    congr
    · rw [← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp, Circle.exp_arg]
    · rw [← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp, Circle.exp_arg]
  · refine ⟨(SphereTube.rho (Complex.arg (((1 : Circle) : ℂ)),
        ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ)))⁻¹,
      inv_pos.2 (SphereTube.rho_pos _), ?_, ?_⟩ <;>
    · rw [h.meridianFamily_boundaryPoint]
      show SphereTube.tubeFun 0 _ _ = _
      simp [SphereTube.tubeFun, SphereTube.twist, Complex.exp_re, Complex.exp_im]

/-! ### Elements -/

/-- Every element is the class of a path from a point of the boundary torus. -/
theorem FundamentalQuandle.exists_eq_ofPath (h : IsOrientedNeighbourhood k ν)
    (p : neighbourhoodExterior ν) (x : FundamentalQuandle h p) :
    ∃ (q : neighbourhoodBoundary ν) (a : Path (q : neighbourhoodExterior ν) p),
      (MovingStart.ofPath q a : FundamentalQuandle h p) = x := by
  obtain ⟨q, A, rfl⟩ := MovingStart.exists_eq_ofQuotient x
  obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective A
  exact ⟨q, a, rfl⟩

/-- Two paths have one class exactly when a path on the boundary torus followed by the second is
homotopic to the first, the end points fixed. -/
theorem FundamentalQuandle.ofPath_eq_ofPath_iff (h : IsOrientedNeighbourhood k ν)
    (p : neighbourhoodExterior ν) {q r : neighbourhoodBoundary ν}
    (a : Path (q : neighbourhoodExterior ν) p) (b : Path (r : neighbourhoodExterior ν) p) :
    (MovingStart.ofPath q a : FundamentalQuandle h p) = MovingStart.ofPath r b ↔
      ∃ γ : Path q r, a.Homotopic ((γ.map continuous_subtype_val).trans b) := by
  constructor
  · intro he
    obtain ⟨γ, hγ⟩ := MovingStart.exists_path_of_equiv (Quotient.exact he)
    have key : ∀ (q' r' : neighbourhoodBoundary ν) (a' : Path (q' : neighbourhoodExterior ν) p)
        (b' : Path (r' : neighbourhoodExterior ν) p) (γ' : Path q' r'),
        q' = q → r' = r → (∀ t, a' t = a t) → (∀ t, b' t = b t) →
        a'.Homotopic ((γ'.map continuous_subtype_val).trans b') →
        ∃ γ : Path q r, a.Homotopic ((γ.map continuous_subtype_val).trans b) := by
      rintro q' r' a' b' γ' rfl rfl ha hb hab
      rw [show a' = a from Path.ext (funext ha), show b' = b from Path.ext (funext hb)] at hab
      exact ⟨γ', hab⟩
    exact key _ _ _ _ γ (Subtype.ext a.source) (Subtype.ext b.source) (fun _ => rfl)
      (fun _ => rfl) (Path.Homotopic.Quotient.exact hγ)
  · rintro ⟨γ, hγ⟩
    have e : (Path.Homotopic.Quotient.mk a) =
        (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)).trans
          (Path.Homotopic.Quotient.mk b) := by
      rw [← Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.eq.2 hγ
    exact (congrArg (MovingStart.ofQuotient q) e).trans (MovingStart.ofQuotient_slide γ _)

/-! ### The operation -/

/-- The source's formula: `[α] ▷ [β] = [α · β⁻¹ · m · β]`, with `m` the circle
`t ↦ ν (z, w * exp (2πt))` through the start `ν (z, w)` of `β`. -/
theorem FundamentalQuandle.act_ofPath (h : IsOrientedNeighbourhood k ν)
    (p : neighbourhoodExterior ν) (q : neighbourhoodBoundary ν)
    (a : Path (q : neighbourhoodExterior ν) p) (z w : Circle)
    (b : Path ((h.boundaryPoint (z, w) : neighbourhoodBoundary ν) : neighbourhoodExterior ν) p)
    (m : Path ((h.boundaryPoint (z, w) : neighbourhoodBoundary ν) : neighbourhoodExterior ν)
      (h.boundaryPoint (z, w)))
    (hm : ∀ t : I, ((m t : neighbourhoodExterior ν) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ν (z, ((w * Circle.exp (2 * Real.pi * t) : Circle) : ℂ))) :
    @Shelf.act (FundamentalQuandle h p) _ (MovingStart.ofPath (h.boundaryPoint (z, w)) b)
        (MovingStart.ofPath q a) =
      MovingStart.ofPath q (a.trans (b.symm.trans (m.trans b))) := by
  have e : (MovingStart.loop h.meridianFamily h.meridianFamily_zero h.meridianFamily_one
      (h.boundaryPoint (z, w))).map continuous_subtype_val = m :=
    Path.ext (funext fun t => Subtype.ext ((h.meridianFamily_boundaryPoint _ t).trans (hm t).symm))
  show MovingStart.followedBy (MovingStart.classLasso _ _ _
    (MovingStart.ofQuotient _ (Path.Homotopic.Quotient.mk b)))
      (MovingStart.ofQuotient q (Path.Homotopic.Quotient.mk a)) = _
  rw [MovingStart.classLasso_ofQuotient, MovingStart.followedBy_ofQuotient, MovingStart.lasso, e,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  rfl

/-- Following a class with a loop `K` conjugates its meridian loop by `K`. -/
theorem classLasso_followedBy (h : IsOrientedNeighbourhood k ν) (p : neighbourhoodExterior ν)
    (K : Path.Homotopic.Quotient p p) (x : FundamentalQuandle h p) :
    MovingStart.classLasso h.meridianFamily h.meridianFamily_zero h.meridianFamily_one
        (MovingStart.followedBy K x) =
      K.symm.trans ((MovingStart.classLasso h.meridianFamily h.meridianFamily_zero
        h.meridianFamily_one x).trans K) := by
  obtain ⟨q, A, rfl⟩ := MovingStart.exists_eq_ofQuotient x
  rw [MovingStart.followedBy_ofQuotient, MovingStart.classLasso_ofQuotient,
    MovingStart.classLasso_ofQuotient]
  simp only [MovingStart.lasso, MovingStart.symm_trans_distrib, Path.Homotopic.Quotient.trans_assoc]

/-- The meridian loop at `p` of a class is a homomorphism to conjugation: that of `x ▷ y` is
`L_y⁻¹ L_x L_y`. -/
theorem FundamentalQuandle.classLasso_act (h : IsOrientedNeighbourhood k ν)
    (p : neighbourhoodExterior ν) (x y : FundamentalQuandle h p) :
    MovingStart.classLasso h.meridianFamily h.meridianFamily_zero h.meridianFamily_one
        (@Shelf.act (FundamentalQuandle h p) _ y x) =
      (MovingStart.classLasso h.meridianFamily h.meridianFamily_zero h.meridianFamily_one y
          ).symm.trans
        ((MovingStart.classLasso h.meridianFamily h.meridianFamily_zero h.meridianFamily_one x
            ).trans
          (MovingStart.classLasso h.meridianFamily h.meridianFamily_zero h.meridianFamily_one
            y)) :=
  classLasso_followedBy h p _ x

/-- Value. The fundamental quandle of a trefoil is neither trivial nor involutory: there are
classes with `x ▷ y ≠ x` and `x ▷ y ≠ x ▷⁻¹ y`. -/
theorem exists_trefoil_act_ne :
    ∃ (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood k ν) (p : neighbourhoodExterior ν)
      (x y : FundamentalQuandle h p), y ◃ x ≠ x ∧ y ◃ x ≠ y ◃⁻¹ x := by
  obtain ⟨ν, hν, hor, hex⟩ := exists_trefoil_exterior_conjugates
  obtain ⟨x₀, m, hx₀, hm, g, n, hn, hne₁, hne₂⟩ :
      ∃ (x₀ : neighbourhoodExterior ν) (m : Path x₀ x₀),
        (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν (1, 1) ∧
        (∀ t : I, (m t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          ν (1, (Circle.exp (2 * Real.pi * t) : ℂ))) ∧
        ∃ g n : Path.Homotopic.Quotient x₀ x₀,
          n = g.symm.trans ((Path.Homotopic.Quotient.mk m).trans g) ∧
          n.symm.trans ((Path.Homotopic.Quotient.mk m).trans n) ≠
            n.trans ((Path.Homotopic.Quotient.mk m).trans n.symm) ∧
          n.symm.trans ((Path.Homotopic.Quotient.mk m).trans n) ≠
            Path.Homotopic.Quotient.mk m := hex
  have h : IsOrientedNeighbourhood (fun z => ν (z, 0)) ν := ⟨hν, fun _ => rfl, hor⟩
  let q := h.boundaryPoint (1, 1)
  have hq : (q : neighbourhoodExterior ν) = x₀ :=
    Subtype.ext (hx₀.trans (by rw [← Circle.coe_one]; rfl)).symm
  obtain rfl : x₀ = (q : neighbourhoodExterior ν) := hq.symm
  let A : Path.Homotopic.Quotient (q : neighbourhoodExterior ν) q := Path.Homotopic.Quotient.refl _
  have e : (MovingStart.loop h.meridianFamily h.meridianFamily_zero h.meridianFamily_one
      q).map continuous_subtype_val = m :=
    Path.ext (funext fun t => Subtype.ext ((h.meridianFamily_boundaryPoint _ t).trans (by
      rw [one_mul]; exact (hm t).symm)))
  let L : FundamentalQuandle h (q : neighbourhoodExterior ν) → _ :=
    MovingStart.classLasso h.meridianFamily h.meridianFamily_zero h.meridianFamily_one
    (T := neighbourhoodBoundary ν) (p := (q : neighbourhoodExterior ν))
  let x : FundamentalQuandle h (q : neighbourhoodExterior ν) := MovingStart.ofQuotient q A
  let y : FundamentalQuandle h (q : neighbourhoodExterior ν) := MovingStart.ofQuotient q g
  have hx : L x = Path.Homotopic.Quotient.mk m := by
    simp only [L, x, MovingStart.classLasso_ofQuotient, MovingStart.lasso, e, A]
    rw [Path.Homotopic.Quotient.trans_refl, show
      (Path.Homotopic.Quotient.refl (q : neighbourhoodExterior ν)).symm =
        Path.Homotopic.Quotient.refl _ by
      rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm],
      Path.Homotopic.Quotient.refl_trans]
  have hy : L y = n := by
    show MovingStart.classLasso h.meridianFamily h.meridianFamily_zero h.meridianFamily_one
      (MovingStart.ofQuotient q g) = n
    rw [MovingStart.classLasso_ofQuotient, MovingStart.lasso, e]
    exact hn.symm
  have h1 : L (y ◃ x) = n.symm.trans ((Path.Homotopic.Quotient.mk m).trans n) := by
    rw [← hx, ← hy]
    exact FundamentalQuandle.classLasso_act h _ x y
  refine ⟨_, ν, h, _, x, y, fun hc => hne₂ (by rw [← h1, hc, hx]), fun hc => hne₁ ?_⟩
  have h2 : L (y ◃⁻¹ x) = (L y).symm.symm.trans ((L x).trans (L y).symm) :=
    classLasso_followedBy h _ _ x
  have hss : (L y).symm.symm = L y := by
    induction (L y) using Path.Homotopic.Quotient.ind with | mk a => ?_
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  rw [hss, hx, hy] at h2
  exact h1.symm.trans ((congrArg L hc).trans h2)

/-- Value. The fundamental quandle of a trefoil has more than one element: the start of a path may
only slide on the boundary torus. -/
theorem exists_trefoil_nontrivial :
    ∃ (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood k ν) (p : neighbourhoodExterior ν)
      (x y : FundamentalQuandle h p), x ≠ y := by
  obtain ⟨k, ν, h, p, x, y, hne, -⟩ := exists_trefoil_act_ne
  exact ⟨k, ν, h, p, _, _, hne⟩

/-- Value. The fundamental quandle of the great circle has a single element. -/
theorem exists_greatCircle_subsingleton :
    ∃ (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood k ν) (p : neighbourhoodExterior ν),
      (∀ z, (k z : EuclideanSpace ℝ (Fin 4)) = !₂[(z : ℂ).re, (z : ℂ).im, 0, 0]) ∧
      Nonempty (FundamentalQuandle h p) ∧ Subsingleton (FundamentalQuandle h p) := by
  let T := SphereTube.tube 0
  let ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => T 0 (Complex.arg (p.1 : ℂ), p.2)
  have h : IsOrientedNeighbourhood
      (fun z : Circle => SphereTube.greatCircle 0 (Complex.arg (z : ℂ)))
      ν := T.isOrientedNeighbourhood (SphereTube.preservesOrientation_tube 0)
  let q₀ := h.boundaryPoint (1, 1)
  refine ⟨_, ν, h, (q₀ : neighbourhoodExterior ν), fun z => ?_,
    ⟨MovingStart.ofPath q₀ (Path.refl _)⟩, ⟨fun x y => ?_⟩⟩
  · rw [← T.core 0]
    show SphereTube.tubeFun 0 (Complex.arg (z : ℂ), 0) = _
    rw [SphereTube.tubeFun_zero]
    congr
    · rw [← Complex.exp_ofReal_mul_I_re, ← Circle.coe_exp, Circle.exp_arg]
    · rw [← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp, Circle.exp_arg]
  -- the exterior is the Clifford solid torus, whose group comes from the boundary
  have hE : neighbourhoodExterior ν =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} := by
    show (ν '' {p | ‖p.2‖ < 1})ᶜ = _
    rw [T.image_apply_arg_unitTube, ← Surgery.Unknot.exterior_tube_zero, Tube.exterior]
  let G : T.exterior ≃ₜ neighbourhoodExterior ν := Homeomorph.setCongr (by
    show _ = (ν '' {p | ‖p.2‖ < 1})ᶜ
    rw [T.image_apply_arg_unitTube, Tube.exterior])
  have himg : G '' TopManifold.boundary 3 ↥T.exterior = neighbourhoodBoundary ν := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨⟨z, w⟩, hzw⟩ := T.bijective_boundaryTorusMap.2 ⟨b, hb⟩
      refine ⟨(z, (w : ℂ)), Circle.norm_coe w, ?_⟩
      exact congrArg (fun p : ↥(TopManifold.boundary 3 ↥T.exterior) =>
        ((p : ↥T.exterior) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) hzw
    · rintro ⟨⟨z, w⟩, hw, hx⟩
      refine ⟨(T.boundaryTorusMap (z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩)).1,
        (T.boundaryTorusMap (z, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩)).2, Subtype.ext hx⟩
  have htop : ∀ b : neighbourhoodBoundary ν, (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(neighbourhoodBoundary ν,
        neighbourhoodExterior ν)) b).range = ⊤ := by
    let G' : ↥({y | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} :
        Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₜ neighbourhoodExterior ν :=
      Homeomorph.setCongr hE.symm
    refine FundamentalGroup.range_map_subtype_eq_top_of_homeomorph G'
      (A := TopManifold.boundary 3 _) ?_ Surgery.Unknot.range_map_boundary_eq_top
    exact (TopManifold.image_boundary G').trans ((TopManifold.image_boundary G).symm.trans himg)
  have key : ∀ x : FundamentalQuandle h (q₀ : neighbourhoodExterior ν),
      x = MovingStart.ofPath q₀ (Path.refl _) := by
    intro x
    obtain ⟨⟨⟨z, hz⟩, ⟨⟨u, w⟩, hw, hzq⟩⟩, a, rfl⟩ := FundamentalQuandle.exists_eq_ofPath h _ x
    obtain ⟨r, hr⟩ : ∃ r : Circle × Circle, h.boundaryPoint r = ⟨⟨z, hz⟩, (u, w), hw, hzq⟩ :=
      h.boundaryPoint_bijective.2 _
    have γ : Path q₀ ⟨⟨z, hz⟩, (u, w), hw, hzq⟩ :=
      ((PathConnectedSpace.somePath (1, 1) r).map h.boundaryPoint.continuous).cast rfl hr.symm
    have hc : FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk
        (γ.map continuous_subtype_val)).trans (Path.Homotopic.Quotient.mk a)) ∈
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(neighbourhoodBoundary ν, neighbourhoodExterior ν)) q₀).range := by
      rw [htop q₀]
      trivial
    obtain ⟨c, hc⟩ := hc
    obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
    refine (FundamentalQuandle.ofPath_eq_ofPath_iff h _ a (Path.refl _)).2 ⟨γ.symm.trans l, ?_⟩
    refine Path.Homotopic.Quotient.exact ?_
    simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
    have hc' : (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)).trans
        (Path.Homotopic.Quotient.mk a) =
          Path.Homotopic.Quotient.mk (l.map continuous_subtype_val) := hc.symm
    rw [← hc', ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [key x, key y]

/-! ### The choices -/

/-- Independence of the choices. Any two oriented neighbourhoods of one oriented knot, with any
base points in their exteriors, give isomorphic quandles. -/
theorem FundamentalQuandle.isIsomorphic_of_choices
    {ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : IsOrientedNeighbourhood k ν)
    (h' : IsOrientedNeighbourhood k ν') (p : neighbourhoodExterior ν)
    (p' : neighbourhoodExterior ν') :
    Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p') :=
  h.isIsomorphic_of_same_knot h' p p'

/-- Transport. A homeomorphism of the sphere that carries an oriented neighbourhood to an oriented
neighbourhood of another knot gives isomorphic quandles, for every neighbourhood and base point
of that knot. -/
theorem FundamentalQuandle.isIsomorphic_of_carried
    {k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : IsOrientedNeighbourhood k ν) (hg : IsOrientedNeighbourhood k' (g ∘ ν))
    (h' : IsOrientedNeighbourhood k' ν') (p : neighbourhoodExterior ν)
    (p' : neighbourhoodExterior ν') :
    Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p') := by
  obtain ⟨e⟩ := h.isIsomorphic_of_homeomorph g hg p
    ⟨_, hg.mem_neighbourhoodExterior ((1 : Circle), (1 : Circle))⟩
  obtain ⟨e'⟩ := hg.isIsomorphic_of_same_knot h'
    ⟨_, hg.mem_neighbourhoodExterior ((1 : Circle), (1 : Circle))⟩ p'
  refine ⟨⟨e.toEquiv.trans e'.toEquiv, fun {x y} => ?_⟩⟩
  show e'.toFun (e.toFun (x ◃ y)) = _
  rw [e.map_act', e'.map_act']
  rfl

/-- Invariance. Oriented knots that correspond under a homeomorphism isotopic to the identity
have isomorphic quandles. -/
theorem FundamentalQuandle.isIsomorphic_of_isotopic
    {ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : (Homeomorph.refl _).IsotopicB g) (h : IsOrientedNeighbourhood k ν)
    (h' : IsOrientedNeighbourhood (fun z => g (k z)) ν') (p : neighbourhoodExterior ν)
    (p' : neighbourhoodExterior ν') :
    Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p') :=
  FundamentalQuandle.isIsomorphic_of_carried g h
    ⟨g.isOpenEmbedding.comp h.isOpenEmbedding, fun z => congrArg g (h.core z),
      (isPositiveTube_iff_isTube_and_preservesOrientation.1
        (h.isPositiveTube.comp_isotopic hg)).2⟩ h' p p'

/-! ### The knot group -/

/-- The quandle is connected: the maps `x ↦ x ▷ y` and their inverses carry any element to any
other. -/
theorem FundamentalQuandle.exists_envelAction (h : IsOrientedNeighbourhood k ν)
    (p : neighbourhoodExterior ν) (a b : FundamentalQuandle h p) :
    ∃ w : Rack.EnvelGroup (FundamentalQuandle h p), Rack.envelAction w a = b :=
  h.exists_envelAction_eq p a b

/-- The associated group. For a smooth knot the enveloping group of the quandle is the knot
group, every generator going to a conjugate of the positive meridian. -/
theorem FundamentalQuandle.exists_envelGroupEquiv (h : IsOrientedNeighbourhood k ν)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (hK : K.carrier = Set.range k)
    (p : neighbourhoodExterior ν) :
    ∃ π : Rack.EnvelGroup (FundamentalQuandle h p) ≃*
        FundamentalGroup ↥(Set.range k)ᶜ (h.isPositiveTube.isTube.boundaryTorus (1, 1)),
      ∀ a, IsConj (h.isPositiveTube.meridian (1, 1)) (π (Rack.toEnvelGroup _ a)) :=
  h.exists_envelGroupEquiv_of_link K hK p

/-! ### The trefoil -/

/-- Value. The fundamental quandle of the trefoil is presented by two generators `a`, `b` and the
relations `a ◃ (b ◃ a) = b`, `b ◃ (a ◃ b) = a`. -/
theorem exists_trefoil_presentation :
    ∃ (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood
        (fun z : Circle => torusKnot 2 3 (by decide) 0 (Complex.arg (z : ℂ))) ν)
      (p : neighbourhoodExterior ν) (a b : FundamentalQuandle h p),
      a ◃ (b ◃ a) = b ∧ b ◃ (a ◃ b) = a ∧
        ∀ (R : Type) [Quandle R] (a' b' : R), a' ◃ (b' ◃ a') = b' → b' ◃ (a' ◃ b') = a' →
          ∃! F : FundamentalQuandle h p →◃ R, F a = a' ∧ F b = b' :=
  exists_trefoil_quandle_presentation

/-- Value. The trefoil's quandle has three distinct elements with the cyclic relations of the
three arcs of its diagram. -/
theorem exists_trefoil_three_arcs :
    ∃ (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood
        (fun z : Circle => torusKnot 2 3 (by decide) 0 (Complex.arg (z : ℂ))) ν)
      (p : neighbourhoodExterior ν) (x₁ x₂ x₃ : FundamentalQuandle h p),
      x₂ ◃ x₁ = x₃ ∧ x₃ ◃ x₂ = x₁ ∧ x₁ ◃ x₃ = x₂ ∧ x₁ ≠ x₂ ∧ x₂ ≠ x₃ ∧ x₃ ≠ x₁ := by
  obtain ⟨ν, h, p, a, b, h₁, h₂, huniv⟩ := exists_trefoil_quandle_presentation
  have e : (b ◃ a) ◃ b = a := by
    have hd := Shelf.self_distrib (x := b) (y := a) (z := b)
    rw [Quandle.fix] at hd
    rw [← hd, h₂]
  obtain ⟨F, ⟨hFa, hFb⟩, -⟩ := huniv (Quandle.Dihedral 3) (0 : ZMod 3) (1 : ZMod 3)
    (show (2 * 0 - (2 * 1 - 0) : ZMod 3) = 1 by decide)
    (show (2 * 1 - (2 * 0 - 1) : ZMod 3) = 0 by decide)
  have hba : F (b ◃ a) = (2 : ZMod 3) := by
    rw [F.map_act, hFa, hFb]
    rfl
  refine ⟨ν, h, p, a, b, b ◃ a, rfl, e, h₁, ?_, ?_, ?_⟩
  · intro hc
    exact absurd (hFa.symm.trans ((congrArg F hc).trans hFb)) (by decide : (0 : ZMod 3) ≠ 1)
  · intro hc
    exact absurd (hFb.symm.trans ((congrArg F hc).trans hba)) (by decide : (1 : ZMod 3) ≠ 2)
  · intro hc
    exact absurd (hba.symm.trans ((congrArg F hc).trans hFa)) (by decide : (2 : ZMod 3) ≠ 0)

end

end Knot

/-! ### Isomorphisms of quandles -/

namespace Quandle

open Quandles

/-- Isomorphism is reflexive. -/
theorem IsIsomorphic.refl (Q : Type*) [Quandle Q] : IsIsomorphic Q Q :=
  ⟨{ toEquiv := Equiv.refl Q, map_act' := rfl }⟩

/-- Isomorphism is symmetric. -/
theorem IsIsomorphic.symm {Q Q' : Type*} [Quandle Q] [Quandle Q'] (h : IsIsomorphic Q Q') :
    IsIsomorphic Q' Q := by
  obtain ⟨e⟩ := h
  refine ⟨{ toEquiv := e.toEquiv.symm, map_act' := fun {x y} => e.toEquiv.injective ?_ }⟩
  show e.toEquiv (e.toEquiv.symm (x ◃ y)) = e.toEquiv (e.toEquiv.symm x ◃ e.toEquiv.symm y)
  rw [Equiv.apply_symm_apply]
  exact (show x ◃ y = e.toEquiv (e.toEquiv.symm x) ◃ e.toEquiv (e.toEquiv.symm y) by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]).trans e.map_act'.symm

/-- Isomorphism is transitive. -/
theorem IsIsomorphic.trans {Q Q' Q'' : Type*} [Quandle Q] [Quandle Q'] [Quandle Q'']
    (h : IsIsomorphic Q Q') (h' : IsIsomorphic Q' Q'') : IsIsomorphic Q Q'' := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  refine ⟨{ toEquiv := e.toEquiv.trans e'.toEquiv, map_act' := fun {x y} => ?_ }⟩
  show e'.toFun (e.toFun (x ◃ y)) = _
  rw [e.map_act', e'.map_act']
  rfl

/-- Non-example. The trivial and the dihedral quandle on three elements are not isomorphic. -/
theorem not_isIsomorphic_trivial_dihedral :
    ¬ IsIsomorphic (Trivial (Fin 3)) (Dihedral 3) := by
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := e.toEquiv.surjective (0 : ZMod 3)
  obtain ⟨y, hy⟩ := e.toEquiv.surjective (1 : ZMod 3)
  have h : e.toEquiv (x ◃ y) = e.toEquiv x ◃ e.toEquiv y := e.map_act'
  rw [show x ◃ y = y from rfl, hx, hy] at h
  revert h
  show (1 : ZMod 3) = 2 * 0 - 1 → False
  decide

/-- Non-example. Quandles of different sizes are not isomorphic. -/
theorem not_isIsomorphic_trivial_two_three :
    ¬ IsIsomorphic (Trivial (Fin 2)) (Trivial (Fin 3)) := fun ⟨e⟩ =>
  absurd (Fintype.card_congr (α := Fin 2) (β := Fin 3) e.toEquiv) (by simp)

/-- Example. Inversion is an isomorphism of the right conjugation quandle of a group onto the
left one. -/
theorem isIsomorphic_rightConj_conj (G : Type*) [Group G] :
    IsIsomorphic (RightConj G) (Conj G) :=
  ⟨{ toFun := fun x : G => (x⁻¹ : G)
     invFun := fun x : G => (x⁻¹ : G)
     left_inv := fun x : G => inv_inv x
     right_inv := fun x : G => inv_inv x
     map_act' := fun {x y : G} => by
      show (x⁻¹ * y * x)⁻¹ = x⁻¹ * y⁻¹ * x⁻¹⁻¹
      group }⟩

end Quandle

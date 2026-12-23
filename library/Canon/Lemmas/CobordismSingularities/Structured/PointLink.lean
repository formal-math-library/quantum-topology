import Canon.CobordismSingularities.Structured.Datum
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismSingularities.Structured.LengthZero
import Canon.Lemmas.CobordismSingularities.Structured.SimpleData

/-!
# A point as link over any bundle

For bundles `B` of rank `n + 1` and `B₁` of rank `n` and a continuous map of bundles from the sum
of a trivial line and `B₁` to `B` that is an isomorphism on every fibre, the point with the values
of this map is, over every label, a link: manifolds with boundary with a structure in `B` whose
boundary has one in `B₁`.

## Main definitions

* `CobordismSingularities.PointLink.datum`: this datum.
* `CobordismSingularities.PointLink.frameDatum`: the case of one singular label.

## Main results

* `CobordismSingularities.PointLink.linkVectors_shape`: over every label the link is one point.
* `CobordismSingularities.PointLink.frameDatum_spec`: every bundle of rank `n + 1` with an
  orthonormal frame at a point is the regular part of such a datum over one singular label.
-/

namespace CobordismSingularities.PointLink

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

variable {n : ℕ} (B : StratumBundle (n + 1)) (B₁ : StratumBundle n) (f : B₁.Base → B.Base)
  (e : ∀ x, (ℝ × B₁.Fiber x) ≃ₗ[ℝ] B.Fiber (f x))

/-- The value at a radial component and a vector of the bundle of the singular labels. -/
noncomputable def value (b : ℝ) (v : B₁.Total) : B.Total := ⟨f v.proj, e v.proj (b, v.2)⟩

/-- The two bundles, with one point as link over every singular label. -/
noncomputable def shape : StructuredShape (n + 1) 1 :=
  ⟨fun j => match j with | ⟨0, _⟩ => B | ⟨1, _⟩ => B₁,
    fun i j => match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => {q | q.1.1 = 0 ∧ q.2 = value B B₁ f e q.1.2.1 q.1.2.2},
    fun i i' => match i, i' with | ⟨0, _⟩, ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)⟩

/-- Over every label the link is the origin, at rest. -/
theorem linkVectors_shape (x : B₁.Base) (q : PointVector) :
    (x, q) ∈ (shape B B₁ f e).linkVectors 0 0 ↔ q = 0 := by
  constructor
  · rintro ⟨z, ⟨h1, -⟩, he⟩
    exact (congrArg Prod.snd he).symm.trans h1
  · rintro rfl
    let v : B₁.Total := ⟨x, 0⟩
    exact ⟨(((0 : PointVector), ((0 : ℝ), v)), value B B₁ f e 0 v), ⟨rfl, rfl⟩, rfl⟩

/-- The coordinates of a box, the first read as the radial component, the others through a
basis. -/
noncomputable def boxValue (x : B₁.Base) (b : OrthonormalBasis (Fin n) ℝ (B₁.Fiber x)) :
    (Fin (n + 1) → ℝ) ≃ₗ[ℝ] B.Fiber (f x) :=
  ((Fin.consLinearEquiv ℝ fun _ : Fin (n + 1) => ℝ).symm.trans
    ((LinearEquiv.refl ℝ ℝ).prodCongr
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.trans b.repr.symm.toLinearEquiv))).trans (e x)

/-- Read through any frame the point is a fibre. -/
theorem isLinkFibre_shape
    (α : OrthonormalFrameB (n + 1 - (((0 : Fin 1) : ℕ) + 1))
      ((shape B B₁ f e).bundle (Fin.succ 0)).Fiber) :
    (shape B B₁ f e).IsLinkFibre 0 α := by
  let x : B₁.Base := α.proj
  let b₀ : OrthonormalBasis (Fin n) ℝ (B₁.Fiber x) := α.basis
  let τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1))) B.Fiber 0 (n + 1) (n + 1)
      (fun d => (morphismIndex (n + 1) 0 d).len) 0 :=
    StrSimplex.box (linkIntervals (n + 1) 0) (f x) (boxValue B B₁ f e x b₀)
  refine (StructuredShape.isStratified_zero_iff _ _ _ _).2 ?_
  have h : IsBundleStratum (j := 0) 0 (linkIntervals (n + 1) 0) fun _ : Fin 1 => τ.graphInf :=
    (isBundleStratum_zero_iff (j := 0) _ _).2 ⟨⟨0, fun _ => ⟨τ, rfl, rfl⟩⟩,
      Subsingleton.pairwise⟩
  have hdir : ∀ (b : ℝ) (v : EuclideanSpace ℝ (Fin n)),
      linkDirection (n + 1) 0 b v = Fin.cons b fun a => v a := fun b v => by
    funext d
    refine Fin.cases ?_ (fun a => ?_) d <;> simp [linkDirection]
  have hval : ∀ (b : ℝ) (v : EuclideanSpace ℝ (Fin n)),
      value B B₁ f e b ⟨x, b₀.repr.symm v⟩ =
        (⟨f x, boxValue B B₁ f e x b₀ (linkDirection (n + 1) 0 b v)⟩ : B.Total) := fun b v => by
    rw [hdir]
    simp [value, boxValue, Fin.consLinearEquiv]
  have key : τ.graphInf = (shape B B₁ f e).frameCylinder 0 α 0 := by
    ext z
    refine (StrSimplex.mem_graphInf_box _ _ _ z).trans ⟨?_, ?_⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have hu : z.1.2.2 =
          linkDirection (n + 1) 0 (z.1.2.2 0) (WithLp.toLp 2 (Fin.tail z.1.2.2)) :=
        ((hdir _ _).trans (Fin.cons_self_tail z.1.2.2)).symm
      refine ⟨h2, fun d hd => absurd hd (Nat.not_lt_zero _), _, _, hu, Prod.ext h1 h3,
        h4.trans ?_⟩
      exact ((congrArg (fun u => (⟨f x, boxValue B B₁ f e x b₀ u⟩ : B.Total)) hu).trans
        (hval _ _).symm)
    · rintro ⟨h2, -, b, v, hu, h1, h4⟩
      refine ⟨congrArg Prod.fst h1, h2, congrArg Prod.snd h1, h4.trans ((hval b v).trans ?_)⟩
      exact congrArg (fun u => (⟨f x, boxValue B B₁ f e x b₀ u⟩ : B.Total)) hu.symm
  exact key ▸ h

/-- The points form a bundle of links. -/
theorem isLinkBundle_shape (h : Continuous fun p : ℝ × B₁.Total => value B B₁ f e p.1 p.2) :
    (shape B B₁ f e).IsLinkBundle 0 := by
  refine ⟨fun j => ?_, fun i' => i'.elim0, fun i' => i'.elim0,
    fun x₀ => ⟨Set.univ, 0, 1, isOpen_univ, trivial, one_pos, fun j => ?_, fun α _ =>
      ⟨fun i' => i'.elim0, fun i' => i'.elim0⟩⟩⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    refine ⟨fun q => value B B₁ f e q.1.2.1 q.1.2.2, ?_, ?_⟩
    · exact h.comp (continuous_snd.comp continuous_subtype_val)
    · ext z
      constructor
      · intro hz
        exact ⟨⟨z.1, z, hz, rfl⟩, Prod.ext rfl hz.2.symm⟩
      · rintro ⟨⟨q, w, hw, rfl⟩, rfl⟩
        exact ⟨hw.1, rfl⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have h0 : (0 : ℕ → ℝ) = extendZero 0 (0 : Fin 0 → ℝ) := funext fun i => by simp [extendZero]
    refine ⟨fun _ => (0 : PointVector), fun _ => (0 : PointVector), continuousOn_const,
      continuousOn_const, fun x _ => ⟨fun q hq => ?_, fun q hq => ?_⟩, fun _ _ => 0,
      SimpleData.isSmoothFamily_origin _ 0 0, fun x _ q hq => ⟨0, 0, ?_, ?_⟩⟩
    · exact ⟨(linkVectors_shape B B₁ f e x _).2 rfl,
        ((linkVectors_shape B B₁ f e _ q).1 hq).symm⟩
    · exact ⟨(linkVectors_shape B B₁ f e _ _).2 rfl,
        ((linkVectors_shape B B₁ f e x q).1 hq).symm⟩
    · exact ((linkVectors_shape B B₁ f e _ q).1 hq).trans (Prod.ext h0 h0)
    · exact Prod.ext h0 (h0.trans (by simp))

/-- **A point as link.** The datum of a map of bundles from the sum of a line and `B₁` to `B`. -/
noncomputable def datum (h : Continuous fun p : ℝ × B₁.Total => value B B₁ f e p.1 p.2) :
    StructuredSingularityDatum (n + 1) 1 where
  length_le := Nat.le_add_left 1 n
  bundle := (shape B B₁ f e).1
  link := (shape B B₁ f e).2.1
  linkWall := (shape B B₁ f e).2.2
  isLink i α := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isLinkFibre_shape B B₁ f e α
  isLinkBundle i := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact isLinkBundle_shape B B₁ f e h

/-- The point with the trivial bundle of rank `n`. -/
noncomputable def pointBundle (n : ℕ) : StratumBundle n where
  Base := PUnit
  Fiber := Trivial PUnit (EuclideanSpace ℝ (Fin n))

/-- A radial component and coordinates combined along a frame at a point of `B`: the radial
component goes to the first vector. -/
noncomputable def frameValue {x₀ : B.Base} (b : OrthonormalBasis (Fin (n + 1)) ℝ (B.Fiber x₀)) :
    (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] B.Fiber x₀ :=
  (((LinearEquiv.refl ℝ ℝ).prodCongr (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))).trans
    ((Fin.consLinearEquiv ℝ fun _ : Fin (n + 1) => ℝ).trans
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm)).trans b.repr.symm.toLinearEquiv

/-- The combination is linear in the vectors of the frame. -/
theorem frameValue_apply {x₀ : B.Base} (b : OrthonormalBasis (Fin (n + 1)) ℝ (B.Fiber x₀))
    (r : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    frameValue B b (r, v) = r • b 0 + ∑ a, v a • b a.succ := by
  show b.repr.symm (WithLp.toLp 2 (Fin.cons r fun a => v a)) = _
  rw [← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_succ]
  rfl

/-- The combination is continuous in the radial component and the vector. -/
theorem continuous_frameValue {x₀ : B.Base}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (B.Fiber x₀)) :
    Continuous fun p : ℝ × (pointBundle n).Total =>
      value B (pointBundle n) (fun _ => x₀) (fun _ => frameValue B b) p.1 p.2 := by
  refine (FiberBundle.totalSpaceMk_isInducing (EuclideanSpace ℝ (Fin (n + 1)))
    B.Fiber x₀).continuous.comp ?_
  show Continuous fun p : ℝ × (pointBundle n).Total =>
    frameValue B b (p.1, (show EuclideanSpace ℝ (Fin n) from p.2.2))
  exact (frameValue B b).toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_fst.prodMk ((continuous_snd.comp
      (Bundle.Trivial.homeomorphProd PUnit _).continuous).comp continuous_snd))

/-- **Every bundle with a frame at a point.** For a bundle `B` of rank `n + 1`, say the
tautological one over a classifying space, and an orthonormal frame at a point, the datum with
regular labels `B`, one singular label and a point as its link, valued through the frame. -/
noncomputable def frameDatum {x₀ : B.Base}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (B.Fiber x₀)) : StructuredSingularityDatum (n + 1) 1 :=
  datum B (pointBundle n) (fun _ => x₀) (fun _ => frameValue B b) (continuous_frameValue B b)

/-- The regular labels of the datum are those of `B`, the singular label is one point, and its
link is the origin at rest, with the radial component along the first vector of the frame and the
coordinates of the vector along the others. -/
theorem frameDatum_spec {x₀ : B.Base} (b : OrthonormalBasis (Fin (n + 1)) ℝ (B.Fiber x₀)) :
    (frameDatum B b).bundle 0 = B ∧ (frameDatum B b).bundle 1 = pointBundle n ∧
      ∀ z : (PointVector × (ℝ × (pointBundle n).Total)) × B.Total,
        z ∈ (frameDatum B b).link 0 0 ↔ z.1.1 = 0 ∧ z.2 = ⟨x₀, z.1.2.1 • b 0 +
          ∑ a, (show EuclideanSpace ℝ (Fin n) from z.1.2.2.2) a • b a.succ⟩ := by
  refine ⟨rfl, rfl, fun z => ?_⟩
  refine and_congr Iff.rfl (Eq.congr_right ?_)
  exact congrArg (TotalSpace.mk x₀) (frameValue_apply B b _ _)

end CobordismSingularities.PointLink

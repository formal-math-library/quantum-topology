/-
The framing vectors of marked points at incoming and outgoing ends.
-/
import Canon.Bordism.Bend
import Canon.CGP.Cylinder
import Canon.Lemmas.CGP.Keychain.BentDiagram
import Canon.Lemmas.Checks.CGPState.DecoratedSurfaces
import Canon.Published2.DecoratedSurface.Opposite

/-!
# Framing vectors at incoming and outgoing ends

The source describes the incoming end `S` of a cobordism, as a part of the boundary, by the opposite
surface `-S`, whose marked points have the opposite signs and the opposite vectors.  In
`CGP.CobordismGraph` the framing of a ribbon is compared with the vector of its marked point in the
same way at every end.  The `-S` that fits this rule keeps the vectors
(`Published2.DecoratedSurface.opposite`).  The `-S` of the source (`Checks.CGPState.opposite`) fits
another rule, in which the vector of a marked point is multiplied by its sign.

For each rule, with its `-S`, the condition on the ends of a ribbon graph depends only on the
boundary with its marked points, and not on which parts of the boundary are called incoming.  The
cobordisms of the two rules are the same ones, between surfaces with different vectors at their
negative points.

The source uses the rule of `CGP.CobordismGraph` where it draws ribbons.  In its Figure 1 the
framings of the marked points match those of the graph, and the points of its spheres `S²_U`
(page 17) have the same vector for both signs, while the graphs that end there are read as flat
drawings.

## Main results

* `CGP.isProductEnd_oppositePoint_iff`: a ribbon ends at a marked point exactly when the same
  ribbon, with the drawing turned over, ends at the opposite point, with the same vector, of the
  opposite surface.
* `CGP.isSignedEnd_oppositePoint_iff`: the same for the rule with signs and the opposite point of
  the source.
* `CGP.ends_signed_iff`: the rule with signs for `S` is the rule of `CGP.CobordismGraph` for the
  surface `S.signed`, in which the vectors are multiplied by the signs.
* `CGP.exists_graph_bendOut`, `CGP.exists_graph_bendIn`: the ribbons of the identity cylinder of
  `S`, with the same framings, are also a ribbon graph from `-S ⊔ S` to the empty surface, and one
  from the empty surface to `S ⊔ -S`, where `-S` keeps the vectors.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB RibbonGraphB QuantumGroup.UnrolledSl2 Set Filter
open Published2.DecoratedSurface (opposite oppositePoint)

noncomputable section

namespace CGP

variable {r : ℕ}

/-! ### Turning the drawing over -/

/-- The half turn `(x, y, z) ↦ (1 - x, y, 1 - z)` of the cube, which exchanges its bottom face and
its top face. -/
def cubeTurn (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - q.1, q.2.1, 1 - q.2.2)

theorem cubeTurn_cubeTurn (q : ℝ × ℝ × ℝ) : cubeTurn (cubeTurn q) = q := by
  simp [cubeTurn]

/-- The end `a` of a ribbon in the drawing turned over by `CGP.cubeTurn`: its position and its
framing vector are turned, its colour stays, and it is directed upwards exactly when `a` is directed
downwards. -/
def cubeTurnEnd (a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool) :
    (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool :=
  ((1 - a.1.1, a.1.2), (-a.2.1.1, a.2.1.2), a.2.2.1, !a.2.2.2)

theorem cubeTurnEnd_cubeTurnEnd (a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool) :
    cubeTurnEnd (cubeTurnEnd a) = a := by
  simp [cubeTurnEnd]

/-- The half turn of the square, and its differential. -/
private theorem hasFDerivAt_turn (x : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (1 - q.1, q.2))
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
  (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd

/-- The differential of a map of the square into a surface, after the square is turned. -/
private theorem mfderiv_comp_turn {F : ClosedOrientedManifold 2} {g : ℝ × ℝ → F.carrier} {x : ℝ × ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g x) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q : ℝ × ℝ => g (1 - q.1, q.2)) (1 - x.1, x.2) v :
      EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g x (-v.1, v.2) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ × ℝ → ℝ × ℝ, t = fun q => (1 - q.1, q.2) := ⟨_, rfl⟩
  have htx : t (1 - x.1, x.2) = x := by simp [ht]
  have hr := ht ▸ hasFDerivAt_turn (1 - x.1, x.2)
  have h₁ := mfderiv_comp (1 - x.1, x.2) (htx.symm ▸ hg) hr.hasMFDerivAt.mdifferentiableAt
  rw [hr.hasMFDerivAt.mfderiv, htx] at h₁
  have h₂ : (fun q : ℝ × ℝ => g (1 - q.1, q.2)) = g ∘ t := by rw [ht]; rfl
  rw [h₂]
  exact DFunLike.congr_fun h₁ v

/-- Turning the drawing over takes an end at `p` to an end at a point `p'` at the same place, with
the same vector and colour and the opposite sign, on a surface with the same points. -/
private theorem isProductEnd_turn {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}
    (h : IsProductEnd c N φ top a p) :
    IsProductEnd (F := F.reverse) c (cubeTurn ⁻¹' N) (φ ∘ cubeTurn) (!top) (cubeTurnEnd a)
      (oppositePoint p) := by
  obtain ⟨hV, hs, g, k, U, δ, hU, hx, hδ, hk, hk01, hlim, hg, hd, hφ⟩ := h
  have hg' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := by
    by_contra hn
    rw [mfderiv_zero_of_not_mdifferentiableAt hn] at hd
    exact p.vec_ne_zero (neg_eq_zero.1 hd.symm)
  have hx1 : ((1 - (1 - a.1.1), a.1.2) : ℝ × ℝ) = a.1 := by simp
  refine ⟨hV, congrArg not hs, fun q => g (1 - q.1, q.2), fun u => 1 - k u,
    (fun q : ℝ × ℝ => (1 - q.1, q.2)) ⁻¹' U, δ, hU.preimage (by fun_prop),
    (congrArg (· ∈ U) hx1).mpr hx, hδ, continuousOn_const.sub hk, fun u hu => ?_, ?_,
    (congrArg g hx1).trans hg, ?_, fun q hq u hu => ?_⟩
  · exact ⟨sub_pos.2 (hk01 u hu).2, sub_lt_self 1 (hk01 u hu).1⟩
  · have e : level (!top) = 1 - level top := by cases top <;> simp [level]
    rw [e]
    exact hlim.const_sub 1
  · refine (mfderiv_comp_turn hg' (-a.2.1.1, a.2.1.2)).trans (Eq.trans ?_ hd)
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1) (Prod.ext (neg_neg a.2.1.1) rfl)
  · have h₁ := hφ _ hq u hu
    have e : cubeTurn (q.1, q.2, 1 - k u) = (1 - q.1, q.2, k u) := by simp [cubeTurn]
    exact ⟨by rw [mem_preimage, e]; exact h₁.1, by rw [Function.comp_apply, e]; exact h₁.2⟩

/-- **The condition on the ends of a ribbon graph depends only on the boundary.**  A ribbon that is
drawn with the end `a` on one face of the cube ends at the marked point `p` of the surface `F`, in
the sense of `CGP.IsProductEnd`, exactly when the same ribbon, with the drawing turned over and its
end on the other face, ends at the opposite of `p` on `F` with the opposite orientation.  The
collar `c` is the same, so this is one part of the boundary, called incoming on one side and
outgoing on the other. -/
theorem isProductEnd_oppositePoint_iff {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F} :
    IsProductEnd c N φ top a p ↔
      IsProductEnd (F := F.reverse) c (cubeTurn ⁻¹' N) (φ ∘ cubeTurn) (!top) (cubeTurnEnd a)
        (oppositePoint p) := by
  refine ⟨isProductEnd_turn, fun h => ?_⟩
  have h₁ := isProductEnd_turn h
  have hN : cubeTurn ⁻¹' (cubeTurn ⁻¹' N) = N := by
    ext q
    simp only [mem_preimage, cubeTurn_cubeTurn]
  have hφ : (φ ∘ cubeTurn) ∘ cubeTurn = φ := funext fun q => congrArg φ (cubeTurn_cubeTurn q)
  rw [hN, hφ, cubeTurnEnd_cubeTurnEnd, Bool.not_not] at h₁
  obtain ⟨hV, hs, h₂⟩ := h₁
  exact ⟨hV, hs.trans (Bool.not_not _), h₂⟩

/-! ### The rule with signs -/

/-- The rule for the end of a ribbon in which the vector of the marked point is multiplied by its
sign: `CGP.IsProductEnd`, but the framing vector of the drawn ribbon goes to minus the vector of
`p` when `p` is positive, and to the vector of `p` itself when `p` is negative. -/
def IsSignedEnd {F : ClosedOrientedManifold 2} {X : Type*}
    (c : EuclideanHalfSpace 1 × F.carrier → X) (N : Set (ℝ × ℝ × ℝ)) (φ : ℝ × ℝ × ℝ → X)
    (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool) (p : MarkedPoint r F) : Prop :=
  a.2.2.1 = p.colour ∧ a.2.2.2 = p.positive ∧
    ∃ (g : ℝ × ℝ → F.carrier) (k : ℝ → ℝ) (U : Set (ℝ × ℝ)) (δ : ℝ),
      IsOpen U ∧ a.1 ∈ U ∧ 0 < δ ∧ ContinuousOn k (Ioo 0 δ) ∧
      (∀ u ∈ Ioo (0 : ℝ) δ, k u ∈ Ioo (0 : ℝ) 1) ∧ Tendsto k (𝓝[>] 0) (𝓝 (level top)) ∧
      g a.1 = p.pt ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 a.2.1 = -(if p.positive then p.vec else -p.vec) ∧
      ∀ q ∈ U, ∀ u ∈ Ioo (0 : ℝ) δ,
        (q.1, q.2, k u) ∈ N ∧ φ (q.1, q.2, k u) = c (Manifold.halfLineMk u, g q)

/-- The marked point `p` with its vector multiplied by its sign. -/
def MarkedPoint.signed {F : ClosedOrientedManifold 2} (p : MarkedPoint r F) : MarkedPoint r F where
  pt := p.pt
  positive := p.positive
  vec := if p.positive then p.vec else -p.vec
  vec_ne_zero := by
    split_ifs
    · exact p.vec_ne_zero
    · exact (neg_ne_zero (a := (p.vec : EuclideanSpace ℝ (Fin 2)))).2 p.vec_ne_zero
  colour := p.colour
  degree := p.degree
  hasDegree := p.hasDegree

/-- Marked points with equal data are equal. -/
private theorem mk_vec {F : ClosedOrientedManifold 2} {x : F.carrier} {s : Bool}
    {v w : TangentSpace (𝓡 2) x} {hv : v ≠ 0} {hw : w ≠ 0} {V : WeightModuleB r}
    {d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {hd : WeightModuleB.hasDegree r d V} (h : v = w) :
    (⟨x, s, v, hv, V, d, hd⟩ : MarkedPoint r F) = ⟨x, s, w, hw, V, d, hd⟩ := by
  subst h
  rfl

/-- Multiplying the vector by the sign twice changes nothing. -/
theorem MarkedPoint.signed_signed {F : ClosedOrientedManifold 2} (p : MarkedPoint r F) :
    p.signed.signed = p := by
  obtain ⟨x, s, v, hv, V, d, hd⟩ := p
  cases s
  · exact mk_vec (neg_neg (v : EuclideanSpace ℝ (Fin 2)))
  · rfl

/-- The opposite of a marked point as the source has it, with the opposite vector, becomes the
opposite point with the same vector when the vectors are multiplied by the signs. -/
theorem signed_oppositePoint {F : ClosedOrientedManifold 2} (p : MarkedPoint r F) :
    (Checks.CGPState.oppositePoint p).signed = oppositePoint p.signed := by
  obtain ⟨x, s, v, hv, V, d, hd⟩ := p
  cases s
  · rfl
  · exact mk_vec (F := F.reverse) (neg_neg (v : EuclideanSpace ℝ (Fin 2)))

/-- The rule with signs is the rule of `CGP.CobordismGraph` for the vector multiplied by the sign.
-/
theorem isSignedEnd_iff {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F} :
    IsSignedEnd c N φ top a p ↔ IsProductEnd c N φ top a p.signed :=
  Iff.rfl

/-- **The rule with signs depends only on the boundary, with the opposite surface of the source.**
This is `CGP.isProductEnd_oppositePoint_iff` for the rule with signs and for the opposite of a
marked point with the opposite vector. -/
theorem isSignedEnd_oppositePoint_iff {F : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F} :
    IsSignedEnd c N φ top a p ↔
      IsSignedEnd (F := F.reverse) c (cubeTurn ⁻¹' N) (φ ∘ cubeTurn) (!top) (cubeTurnEnd a)
        (Checks.CGPState.oppositePoint p) := by
  exact isProductEnd_oppositePoint_iff.trans (Iff.of_eq (congrArg (fun q =>
    IsProductEnd (F := F.reverse) c (cubeTurn ⁻¹' N) (φ ∘ cubeTurn) (!top) (cubeTurnEnd a) q)
      (signed_oppositePoint p).symm))

/-- The marked points keep their places. -/
theorem pt_image_signed {F : ClosedOrientedManifold 2} (P : Set (MarkedPoint r F)) :
    MarkedPoint.pt '' (MarkedPoint.signed '' P) = MarkedPoint.pt '' P :=
  Set.image_image _ _ _

/-- The decorated surface `S` with the vectors of its marked points multiplied by their signs.
Everything else stays. -/
def DecoratedSurface.signed (S : DecoratedSurface r) : DecoratedSurface r where
  toExtendedSurface := S.toExtendedSurface
  numComponentsB := S.numComponentsB
  base := S.base
  existsUnique_base := S.existsUnique_base
  marks := MarkedPoint.signed '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]
  base_notMem i h := S.base_notMem i ((pt_image_signed S.marks).subset h)
  cohomologyClass := relativeCohomology.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
    (.inclusion (Set.compl_subset_compl.2 (pt_image_signed S.marks).superset))
    (by exact fun _ h => h) S.cohomologyClass
  exists_loop := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, γ, hγ, hval⟩ := S.exists_loop p hp
    have hPQ := pt_image_signed S.marks
    refine ⟨_, γ.map (ContinuousMap.inclusion (Set.compl_subset_compl.2 hPQ.subset)).continuous,
      hγ.map_of_eq hPQ.symm _ fun _ => rfl, ?_⟩
    exact (relativeCohomology.evalLoop_map _ _ _ _).trans hval

/-- **The two rules give the same graphs, up to the names of the surfaces.**  The conditions of
`CGP.CobordismGraph` on the ends on one side, for the surface `S.signed`, are those of the rule
with signs for the surface `S`.  No other condition of a ribbon graph speaks of the vectors.  So
the cobordisms from `S` to `S'` for the rule with signs are those from `S.signed` to `S'.signed`
here. -/
theorem ends_signed_iff (S : DecoratedSurface r) {X : Type*}
    (c : EuclideanHalfSpace 1 × S.surface.carrier → X) (N : Set (ℝ × ℝ × ℝ))
    (φ : N.Nonempty → ℝ × ℝ × ℝ → X) (top : Bool)
    (A : Set ((ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool)) :
    ((∀ a ∈ A, ∃ p ∈ S.signed.marks, ∃ h, IsProductEnd c N (φ h) top a p) ∧
      ∀ p ∈ S.signed.marks, ∃ a ∈ A, ∃ h, IsProductEnd c N (φ h) top a p) ↔
    ((∀ a ∈ A, ∃ p ∈ S.marks, ∃ h, IsSignedEnd c N (φ h) top a p) ∧
      ∀ p ∈ S.marks, ∃ a ∈ A, ∃ h, IsSignedEnd c N (φ h) top a p) := by
  refine and_congr (forall₂_congr fun a _ => ?_) ?_
  · exact exists_mem_image
  · exact forall_mem_image

/-! ### The ribbons of the identity cylinder, with both ends on one side -/

variable [NeZero r] {S : DecoratedSurface r}

namespace MarkDiscs

variable {n : ℕ} (D : MarkDiscs S n)

include D in
omit [NeZero r] in
private theorem nonempty_surface {top : Bool} (h : (BentTube.nhd n top).Nonempty) :
    Nonempty S.surface.carrier := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨i, -⟩ := BentTube.exists_piece_of_mem_nhd hq
  exact ⟨(D.mark i).pt⟩

private theorem mfderiv_inl (F F' : ClosedOrientedManifold 2) (x : F.carrier)
    (v : TangentSpace (𝓡 2) x) :
    (mfderiv (𝓡 2) (𝓡 2) (Sum.inl : F.carrier → (F.sum F').carrier) x v :
      EuclideanSpace ℝ (Fin 2)) = v :=
  (DFunLike.congr_fun (Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := F.carrier)
    (M' := F'.carrier) id x) v).trans (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (x := x)) v)

private theorem mfderiv_inr (F F' : ClosedOrientedManifold 2) (x : F'.carrier)
    (v : TangentSpace (𝓡 2) x) :
    (mfderiv (𝓡 2) (𝓡 2) (Sum.inr : F'.carrier → (F.sum F').carrier) x v :
      EuclideanSpace ℝ (Fin 2)) = v :=
  (DFunLike.congr_fun (Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := F.carrier)
    (M' := F'.carrier) id x) v).trans (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (x := x)) v)

/-- The ends of the bent ribbons on the top face are products with the collars of `S ⊔ -S`. -/
private theorem isProductEnd_in [Nonempty S.surface.carrier] (i : Fin n) :
    IsProductEnd (BordismB.cylinder S.surface).bendIn.outCollar (BentTube.nhd n true)
      (D.bentChart true) true (D.bentEnd true (i, true))
      ((D.mark i).inl (S' := S.surface.reverse)) ∧
    IsProductEnd (BordismB.cylinder S.surface).bendIn.outCollar (BentTube.nhd n true)
      (D.bentChart true) true (D.bentEnd true (i, false))
      ((oppositePoint (D.mark i)).inr (S := S.surface)) := by
  refine ⟨D.isProductEnd_bent (F := S.surface.sum S.surface.reverse) _ true (i, true) Sum.inl
      ContMDiff.inl _ rfl ?_ rfl (mfderiv_inl _ _ _ _)
      fun u hu y => cylinder_outCollar_eq S.surface hu y,
    D.isProductEnd_bent (F := S.surface.sum S.surface.reverse) _ true (i, false) Sum.inr
      ContMDiff.inr _ rfl ?_ rfl (mfderiv_inr _ _ _ _)
      fun u hu y => cylinder_inCollar_eq S.surface hu y⟩
  · show _ = (D.mark i).positive
    simp only [RibbonGraphB.upward, strands]
    cases (D.mark i).positive <;> rfl
  · show _ = !(D.mark i).positive
    simp only [RibbonGraphB.upward, strands]
    cases (D.mark i).positive <;> rfl

/-- The ends of the bent ribbons on the bottom face are products with the collars of `-S ⊔ S`. -/
private theorem isProductEnd_out [Nonempty S.surface.carrier] (i : Fin n) :
    IsProductEnd (BordismB.cylinder S.surface).bendOut.inCollar (BentTube.nhd n false)
      (D.bentChart false) false (D.bentEnd false (i, true))
      ((oppositePoint (D.mark i)).inl (S' := S.surface)) ∧
    IsProductEnd (BordismB.cylinder S.surface).bendOut.inCollar (BentTube.nhd n false)
      (D.bentChart false) false (D.bentEnd false (i, false))
      ((D.mark i).inr (S := S.surface.reverse)) := by
  refine ⟨D.isProductEnd_bent (F := S.surface.reverse.sum S.surface) _ false (i, true) Sum.inl
      ContMDiff.inl _ rfl ?_ rfl (mfderiv_inl _ _ _ _)
      fun u hu y => cylinder_outCollar_eq S.surface hu y,
    D.isProductEnd_bent (F := S.surface.reverse.sum S.surface) _ false (i, false) Sum.inr
      ContMDiff.inr _ rfl ?_ rfl (mfderiv_inr _ _ _ _)
      fun u hu y => cylinder_inCollar_eq S.surface hu y⟩
  · show _ = !(D.mark i).positive
    simp only [RibbonGraphB.upward, strands]
    cases (D.mark i).positive <;> rfl
  · show _ = (D.mark i).positive
    simp only [RibbonGraphB.upward, strands]
    cases (D.mark i).positive <;> rfl

/-- The vertical ribbons of the cylinder over `S`, as a graph from the empty surface to `S ⊔ -S`. -/
def bentInGraph : CobordismGraph (S := DecoratedSurface.empty r) (S' := S.sum (opposite S))
    (BordismB.cylinder S.surface).bendIn where
  bottom := D.bentBoundary true false
  top := D.bentBoundary true true
  diagram := D.bentDiagram true
  nhd := BentTube.nhd n true
  chart h := haveI := D.nonempty_surface h; D.bentChart true
  isOpen_nhd := BentTube.isOpen_nhd _ true
  support_subset_nhd := D.support_bentDiagram_subset true
  contMDiffOn_chart h := haveI := D.nonempty_surface h; D.contMDiffOn_bentChart true
  injOn_chart h := haveI := D.nonempty_surface h; D.injOn_bentChart true
  preservesAt_chart h _ hp := haveI := D.nonempty_surface h; D.preservesAt_bentChart true hp
  bottom_end a ha := Bool.noConfusion ha.1
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end := by
    rintro _ ⟨-, ⟨⟨i, e⟩, rfl⟩⟩
    haveI := D.nonempty_surface (bentNhd_nonempty n true i)
    cases e
    · exact ⟨_, Or.inr ⟨_, ⟨_, D.mark_mem i, rfl⟩, rfl⟩, bentNhd_nonempty n true i,
        (D.isProductEnd_in i).2⟩
    · exact ⟨_, Or.inl ⟨_, D.mark_mem i, rfl⟩, bentNhd_nonempty n true i, (D.isProductEnd_in i).1⟩
  marks_top := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) <;> obtain ⟨i, rfl⟩ := D.exists_mark p hp <;>
      haveI := D.nonempty_surface (bentNhd_nonempty n true i)
    · exact ⟨_, ⟨rfl, mem_range_self (i, true)⟩, bentNhd_nonempty n true i,
        (D.isProductEnd_in i).1⟩
    · exact ⟨_, ⟨rfl, mem_range_self (i, false)⟩, bentNhd_nonempty n true i,
        (D.isProductEnd_in i).2⟩

/-- The vertical ribbons of the cylinder over `S`, as a graph from `-S ⊔ S` to the empty surface. -/
def bentOutGraph : CobordismGraph (S := (opposite S).sum S) (S' := DecoratedSurface.empty r)
    (BordismB.cylinder S.surface).bendOut where
  bottom := D.bentBoundary false false
  top := D.bentBoundary false true
  diagram := D.bentDiagram false
  nhd := BentTube.nhd n false
  chart h := haveI := D.nonempty_surface h; D.bentChart false
  isOpen_nhd := BentTube.isOpen_nhd _ false
  support_subset_nhd := D.support_bentDiagram_subset false
  contMDiffOn_chart h := haveI := D.nonempty_surface h; D.contMDiffOn_bentChart false
  injOn_chart h := haveI := D.nonempty_surface h; D.injOn_bentChart false
  preservesAt_chart h _ hp := haveI := D.nonempty_surface h; D.preservesAt_bentChart false hp
  top_end a ha := Bool.noConfusion ha.1
  marks_top p hp := (Set.notMem_empty p hp).elim
  bottom_end := by
    rintro _ ⟨-, ⟨⟨i, e⟩, rfl⟩⟩
    haveI := D.nonempty_surface (bentNhd_nonempty n false i)
    cases e
    · exact ⟨_, Or.inr ⟨_, D.mark_mem i, rfl⟩, bentNhd_nonempty n false i,
        (D.isProductEnd_out i).2⟩
    · exact ⟨_, Or.inl ⟨_, ⟨_, D.mark_mem i, rfl⟩, rfl⟩, bentNhd_nonempty n false i,
        (D.isProductEnd_out i).1⟩
  marks_bottom := by
    rintro _ (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨p, hp, rfl⟩) <;> obtain ⟨i, rfl⟩ := D.exists_mark p hp <;>
      haveI := D.nonempty_surface (bentNhd_nonempty n false i)
    · exact ⟨_, ⟨rfl, mem_range_self (i, true)⟩, bentNhd_nonempty n false i,
        (D.isProductEnd_out i).1⟩
    · exact ⟨_, ⟨rfl, mem_range_self (i, false)⟩, bentNhd_nonempty n false i,
        (D.isProductEnd_out i).2⟩

/-- The drawn figure of the bent ribbons is that of the vertical ribbons. -/
private theorem iSup_ofChart (top : Bool) :
    (⨆ h : (BentTube.nhd n top).Nonempty, ManifoldFigure.ofChart
      (haveI := D.nonempty_surface h; D.bentChart top)
      ({z ∈ (D.bentDiagram top).figure.1 | z.1 ∈ openCube}, (D.bentDiagram top).figure.2) :
        ManifoldFigure r (BordismB.cylinder S.surface).carrier) =
      verticalFigure S (cylinderPoint S.surface) := by
  by_cases h : (BentTube.nhd n top).Nonempty
  · haveI := D.nonempty_surface h
    exact (iSup_pos h).trans (D.ofChart_bentFigure top)
  · refine (iSup_neg h).trans (Prod.ext ?_ rfl)
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro _ ⟨p, hp, -⟩
    obtain ⟨i, -⟩ := D.exists_mark p hp
    exact h (bentNhd_nonempty n top i)

end MarkDiscs

/-- **The identity cylinder read from `-S ⊔ S` to the empty surface.**  The vertical ribbons over
the marked points of `S`, with constant framings, which form the graph of the identity cylinder of
`S` (`CGP.DecoratedCobordism.IsMappingCylinder`), are also a ribbon graph in the same cylinder when
both of its ends are incoming.  No ribbon has to be twisted. -/
theorem exists_graph_bendOut (S : DecoratedSurface r) :
    ∃ T : CobordismGraph (S := (opposite S).sum S) (S' := DecoratedSurface.empty r)
      (BordismB.cylinder S.surface).bendOut,
      T.figure = verticalFigure S (cylinderPoint S.surface) := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markDiscs S
  exact ⟨D.bentOutGraph, D.iSup_ofChart false⟩

/-- **The identity cylinder read from the empty surface to `S ⊔ -S`.**  The ribbons of
`CGP.exists_graph_bendOut` are also a ribbon graph in the cylinder when both of its ends are
outgoing. -/
theorem exists_graph_bendIn (S : DecoratedSurface r) :
    ∃ T : CobordismGraph (S := DecoratedSurface.empty r) (S' := S.sum (opposite S))
      (BordismB.cylinder S.surface).bendIn,
      T.figure = verticalFigure S (cylinderPoint S.surface) := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markDiscs S
  exact ⟨D.bentInGraph, D.iSup_ofChart true⟩

end CGP

end

/-
Ribbons and coupons in a bordism along the dual of a triangulation.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.BordismRibbons
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Orientation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Strand

/-!
# Ribbons and coupons along the dual of a triangulation

Framed curves form the ribbon graph of the system of a triangulated bordism, with given squares as
coupons, if each runs near the line dual to its triangle, is attached to the squares and ends at
the marked points dual to the triangles of the ends.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.IsInPlace t f x`: the point `x` is near the line dual to the triangle `f`.
* `FieldTheoryResults.Orbifold.Dual.IsAttached P A e top x`: a framed curve is attached to a square.
* `FieldTheoryResults.Orbifold.Dual.RunsInto c A e x v`: a framed curve runs along a collar into a point.
* `FieldTheoryResults.Orbifold.Dual.IsDualRibbon Q r A`: a framed curve that can be the ribbon `r`.
* `FieldTheoryResults.Orbifold.Dual.dualRibbons`: these ribbons and coupons.

## Main results

* `FieldTheoryResults.Orbifold.Dual.fderiv_cellCoord_square`: the differential of a square in coordinates.
* `FieldTheoryResults.Orbifold.Dual.map_legs`, `FieldTheoryResults.Orbifold.Dual.mk_coupon_dualRibbons`: the triangles
  of the ribbons at a coupon, and its colour.
-/

open Set Filter Function RibbonGraphB BordismB Manifold AbstractSimplicialComplex DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Dual

section Square

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] {T : TriangulationB M}
  {s : T.Simplex 3} {e : ℝ}

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- The square is differentiable on the enlarged square. -/
theorem mdifferentiableAt_square (Q : CouponSquare s e) {q : ℝ × ℝ} (hq : q ∈ wideSquare) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) Q.square q := by
  obtain ⟨O, hO, hsub, hQ⟩ := Q.smooth
  exact (hQ.contMDiffAt (hO.mem_nhds (hsub hq))).mdifferentiableAt (by simp)

omit [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- The zero vector has the coordinates zero. -/
theorem cellVelocity_zero (x : M) :
    cellVelocity T s ⟨x, (0 : EuclideanSpace ℝ (Fin (2 + 1)))⟩ = 0 := by
  have h := cellVelocity_smul (T := T) s x 0 0
  rwa [zero_smul, zero_smul] at h

/-- The differential in coordinates of a map into an open tetrahedron. -/
theorem fderiv_cellCoord_comp (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {g : ℝ × ℝ → M} {q : ℝ × ℝ}
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) g q) (hx : g q ∈ cellInterior s) :
    DifferentiableAt ℝ (cellCoord T s ∘ g) q ∧ ∀ v, fderiv ℝ (cellCoord T s ∘ g) q v =
      cellVelocity T s ⟨g q,
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) g q v : EuclideanSpace ℝ (Fin (2 + 1)))⟩ := by
  have hS : g ⁻¹' cellInterior s ∈ 𝓝 q :=
    hd.continuousAt.preimage_mem_nhds ((isOpen_cellInterior s).mem_nhds hx)
  have h2 := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (HasMFDerivWithinAt.comp q
    (hasMFDerivWithinAt_coordinates hT s.2.1 (card_eq_finrank_add_one s)
      (cellInterior_subset s hx))
    (hd.hasMFDerivAt.hasMFDerivWithinAt (s := g ⁻¹' cellInterior s))
    fun w hw => cellInterior_subset s hw)
  have h3 := (lastThree.comp (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj
    (R := ℝ) (φ := fun _ => ℝ) (s.vertex j))).hasFDerivAt.comp_hasFDerivWithinAt q h2
  exact ⟨(h3.hasFDerivAt hS).differentiableAt, DFunLike.congr_fun (h3.hasFDerivAt hS).fderiv⟩

/-- The differential of the square in coordinates. -/
theorem fderiv_cellCoord_square (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (Q : CouponSquare s e)
    {q : ℝ × ℝ} (hq : q ∈ wideSquare) (v : ℝ × ℝ) :
    fderiv ℝ (cellCoord T s ∘ Q.square) q v =
      cellVelocity T s ⟨Q.square q,
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) Q.square q v : EuclideanSpace ℝ (Fin (2 + 1)))⟩ :=
  (fderiv_cellCoord_comp hT (mdifferentiableAt_square Q hq) (Q.mem_cellInterior q hq)).2 v

/-- The square is immersed. -/
theorem mfderiv_square_injective (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (Q : CouponSquare s e)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) Q.square q) := by
  refine (injective_iff_map_eq_zero _).2 fun (v : ℝ × ℝ) hv => ?_
  by_contra hne
  have h := Q.across q hq v hne
  have h0 : fderiv ℝ (cellCoord T s ∘ Q.square) q v = 0 :=
    (fderiv_cellCoord_square hT Q (unitSquare_subset_wideSquare hq) v).trans
      ((congrArg (fun y : EuclideanSpace ℝ (Fin (2 + 1)) => cellVelocity T s ⟨Q.square q, y⟩)
        hv).trans (cellVelocity_zero _))
  simp [h0] at h

end Square

section Ribbon

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}

variable (t) in
/-- The point `x` is where the ribbon dual to the triangle `f` may run: it is the centre of `f` or,
in a tetrahedron at `f`, inside the quarter at `f`. -/
def IsInPlace (f : t.toTriangulation.Simplex 2) (x : W.carrier) : Prop :=
  ∃ (s : t.toTriangulation.Simplex 3) (i : Fin 4), s.face i = f ∧
    (x = facePoint t.toTriangulation s i ∨
      x ∈ cellInterior s ∧ InQuarter i (bary (cellCoord t.toTriangulation s x)))

/-- The places of different triangles do not meet. -/
theorem IsInPlace.eq {f f' : t.toTriangulation.Simplex 2} {x : W.carrier} (h : IsInPlace t f x)
    (h' : IsInPlace t f' x) : f = f' := by
  obtain ⟨s, i, rfl, rfl | ⟨hx, hi⟩⟩ := h <;> obtain ⟨s', i', rfl, e | ⟨hx', hi'⟩⟩ := h'
  · exact face_eq_of_facePoint_eq e
  · exact absurd hx' (facePoint_notMem_cellInterior _ _ _)
  · exact absurd (e ▸ hx) (facePoint_notMem_cellInterior _ _ _)
  · obtain rfl := eq_of_mem_cellInterior hx (cellInterior_subset _ hx')
    rw [eq_of_inQuarter hi hi' (sum_bary _)]

/-- The framed curve `A` is attached by its end `e` to the base `top` of the square `P` at `x`: it
leaves the square across this base, framed on the front side. -/
def IsAttached (P : ℝ × ℝ → W.carrier) (A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier)
    (e top : Bool) (x : ℝ) : Prop :=
  (A (level e)).1 = P (x, level top) ∧
    ∃ (c : ℝ) (β : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin (2 + 1))),
      v₁ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) P (x, level top) ((1 : ℝ), (0 : ℝ)) ∧
      v₂ = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) P (x, level top) ((0 : ℝ), (1 : ℝ)) ∧
      0 < β ∧ (-outward e) •
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => (A u).1) (Icc 0 1) (level e) (1 : ℝ) :
          EuclideanSpace ℝ (Fin (2 + 1))) = c • v₁ + (β * outward top) • v₂ ∧
      ∃ φ : ℝ × ℝ × ℝ → W.carrier, φ 0 = (A (level e)).1 ∧
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          W.orientation φ 0 ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = v₁ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (1 : ℝ), (0 : ℝ)) = v₂ ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ 0 ((0 : ℝ), (0 : ℝ), (1 : ℝ)) =
          ((A (level e)).2 : EuclideanSpace ℝ (Fin (2 + 1)))

/-- The framed curve `A` runs by its end `e` evenly along the collar `c` into the point `x`, framed
by the vector `v`. -/
def RunsInto {Z : BordismB.ClosedOrientedManifold 2}
    (c : EuclideanHalfSpace 1 × Z.carrier → W.carrier)
    (A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier) (e : Bool) (x : Z.carrier)
    (v : TangentSpace (𝓡 2) x) : Prop :=
  (A (level e)).1 = c (halfLineMk 0, x) ∧
    ∃ δ > 0, ∃ k > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - level e| < δ →
      A s = tangentMap (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c (halfLineMk (k * |s - level e|), y)) ⟨x, v⟩

/-- The framed curve `A` can be the ribbon `r` of the graph dual to a triangulated bordism with the
squares `Q` as coupons. -/
structure IsDualRibbon
    (Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k))
    (r : (orbifoldSystem t).Arc) (A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier) : Prop where
  /-- It is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)).tangent ∞ A (Icc 0 1)
  /-- It is immersed, and nowhere tangent to the framing. -/
  independent : ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![(mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun w => (A w).1) (Icc 0 1) u (1 : ℝ) :
      EuclideanSpace ℝ (Fin (2 + 1))), (A u).2]
  /-- It is embedded. -/
  injOn : InjOn (fun u => (A u).1) (Icc 0 1)
  /-- It runs near the line dual to its triangle. -/
  place : ∀ u ∈ Icc (0 : ℝ) 1, IsInPlace t (arcFace t r.1) (A u).1
  /-- It meets a coupon only where it is attached. -/
  coupon : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (A u).1 = (Q c).square q →
    ∃ i, (orbifoldSystem t).arcOf (c, i) = r ∧ u = level (!(orbifoldSystem t).outgoing (c, i)) ∧
      q.2 = level ((orbifoldSystem t).outgoing (c, i))
  /-- It is attached to the coupons of the tetrahedra at its triangle. -/
  attached : ∀ a, (orbifoldSystem t).arcOf a = r → IsAttached (Q a.1).square A
    (!(orbifoldSystem t).outgoing a) ((orbifoldSystem t).outgoing a) (legPlace a.2.rev)
  /-- At a free face it ends at the point dual to its triangle. -/
  free : ∀ a, (orbifoldSystem t).arcOf a = r → (orbifoldSystem t).mate a = none →
    (∃ q : τ.toTriangulation.Simplex 2,
      ((orbifoldTet t a.1).face a.2.rev).1 = q.1.image t.inVertex ∧
      RunsInto W.inCollar A ((orbifoldSystem t).outgoing a) (triangleLine q 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine q) 0 (1 : ℝ))) ∨
    ∃ q : τ'.toTriangulation.Simplex 2,
      ((orbifoldTet t a.1).face a.2.rev).1 = q.1.image t.outVertex ∧
      RunsInto W.outCollar A ((orbifoldSystem t).outgoing a) (triangleLine q 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (triangleLine q) 0 (1 : ℝ))

end Ribbon

section Faces

variable {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- The triangles of the ribbons on a base of a coupon, from left to right. -/
theorem map_legs (t : BordismTriangulation W τ τ') (c : Fin (orbifoldSystem t).card) (top : Bool) :
    ((orbifoldSystem t).dualGraph.legs c top).map
      (fun b => arcFace t ((orbifoldSystem t).arcEquiv.symm b.1).1) =
        (legFaces (t.sign (orbifoldTet t c)) top).map (orbifoldTet t c).face := by
  have key : ∀ i, arcFace t ((orbifoldSystem t).arcEquiv.symm
      ((orbifoldSystem t).baseAt c top i).1).1 = arcFace t (c, (orbifoldSystem t).port c top i) :=
    fun i => by
    show arcFace t ((orbifoldSystem t).arcEquiv.symm ((orbifoldSystem t).arcEquiv
      ((orbifoldSystem t).arcOf (c, (orbifoldSystem t).port c top i)))).1 = _
    rw [Equiv.symm_apply_apply, arcFace_arcOf]
  refine (congrArg₂ (fun x y => [x, y]) (key 0) (key 1)).trans ?_
  have hpos : (orbifoldSystem t).positive c = (t.sign (orbifoldTet t c) == -1) := rfl
  simp only [arcFace, TetraSystem.port, legFaces]
  rcases Int.units_eq_one_or (t.sign (orbifoldTet t c)) with h | h <;> rw [h] at hpos ⊢ <;>
    cases top <;> simp [hpos, Fin.rev]

end Faces

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k)}
  {A : (orbifoldSystem t).Arc → ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}

/-- At a free face a ribbon ends at the centre. -/
theorem IsDualRibbon.end_eq {r : (orbifoldSystem t).Arc}
    {A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier} (h : IsDualRibbon Q r A)
    {a : Fin (orbifoldSystem t).card × Fin 4} (ha : (orbifoldSystem t).arcOf a = r)
    (hm : (orbifoldSystem t).mate a = none) :
    (A (level ((orbifoldSystem t).outgoing a))).1 =
      facePoint t.toTriangulation (orbifoldTet t a.1) a.2.rev := by
  rcases h.free a ha hm with ⟨q, hq, h1, -⟩ | ⟨q, hq, h1, -⟩ <;> rw [h1]
  · exact collar_triangleLine_zero t t.strictMono_inVertex
      (fun y y' h => t.inVertex_apply y y' _ (halfLineCoord_mk_of_nonneg le_rfl) h) hq
  · exact collar_triangleLine_zero t t.strictMono_outVertex
      (fun y y' h => t.outVertex_apply y y' _ (halfLineCoord_mk_of_nonneg le_rfl) h) hq

variable (hA : ∀ r, IsDualRibbon Q r (A r)) (w : Fin (orbifoldSystem t).card → Fin 4 → Fin 4 → ℕ)

/-- **The dual graph of a triangulated bordism**, as ribbons and coupons in it: the ribbons `A`,
the squares `Q` and the colours of the exponents `w`. -/
def dualRibbons : BordismRibbons (D.dualSurface S τ) (D.dualSurface S' τ') W where
  graph := (orbifoldSystem t).dualGraph
  colouring := (datumData D (orbifoldSystem t) w).colouring
  strand r s := (A ((orbifoldSystem t).arcEquiv.symm r) s).1
  framing r s := (A ((orbifoldSystem t).arcEquiv.symm r) s).2
  plaque c := (Q c).square
  annular_eq _ := rfl
  strand_contMDiffOn _ := contMDiffOn_proj (hA _).smooth
  framing_contMDiffOn _ := (hA _).smooth
  framing_independent _ := (hA _).independent
  plaque_contMDiffOn c := by
    obtain ⟨O, hO, hsub, hQ⟩ := (Q c).smooth
    exact ⟨O, hO, unitSquare_subset_wideSquare.trans hsub, hQ⟩
  plaque_immersion c q hq := mfderiv_square_injective t.isOfClass (Q c) hq
  plaque_interior c q hq := cellInterior_subset_interior t.isOfClass _
    ((Q c).mem_cellInterior q (unitSquare_subset_wideSquare hq))
  strand_interior r s hs hfree := by
    obtain ⟨σ, i, hi, h | ⟨h, -⟩⟩ := (hA ((orbifoldSystem t).arcEquiv.symm r)).place s hs
    swap
    · exact cellInterior_subset_interior t.isOfClass _ h
    obtain ⟨k, rfl⟩ := (orbifoldTet t).surjective σ
    obtain ⟨i, rfl⟩ := Fin.rev_surjective i
    have ha : (orbifoldSystem t).arcOf (k, i) = (orbifoldSystem t).arcEquiv.symm r :=
      ((arcOf_eq_of_arcFace_eq t (a := (k, i)) hi.symm).1.symm).trans
        ((orbifoldSystem t).arcOf_of_isArc (Subtype.prop _))
    rw [h]
    cases hm : (orbifoldSystem t).mate (k, i) with
    | none =>
      have hl : level ((orbifoldSystem t).outgoing (k, i)) ∈ Icc (0 : ℝ) 1 := level_mem_Icc _
      refine absurd ((hA _).injOn hs hl (h.trans ((hA _).end_eq ha hm).symm)) (hfree _ ?_)
      exact (orbifoldSystem t).isFree_iff.2 ⟨(k, i), hm, Prod.ext
        (((orbifoldSystem t).arcEquiv.apply_symm_apply r).symm.trans (congrArg _ ha.symm)) rfl⟩
    | some b => exact isInteriorPoint_facePoint (partner_of_mate t hm)
  strand_injective r r' s hs s' hs' h := by
    have e := ((hA _).place s hs).eq (h ▸ (hA _).place s' hs')
    obtain rfl := (orbifoldSystem t).arcEquiv.symm.injective ((bijective_arcFace t).injective e)
    exact ⟨rfl, (hA _).injOn hs hs' h⟩
  plaque_injective c c' q hq q' hq' h := by
    have hm := (Q c).mem_cellInterior q (unitSquare_subset_wideSquare hq)
    obtain rfl : c = c' := (orbifoldTet t).injective (eq_of_mem_cellInterior hm
      (h ▸ cellInterior_subset _ ((Q c').mem_cellInterior q' (unitSquare_subset_wideSquare hq'))))
    exact ⟨rfl, (Q c).injOn_shadow (unitSquare_subset_wideSquare hq)
      (unitSquare_subset_wideSquare hq')
      (congrArg (shadow ∘ cellCoord t.toTriangulation (orbifoldTet t c)) h)⟩
  strand_plaque r c s hs q hq h := by
    obtain ⟨j, hj, h1, h2⟩ := (hA _).coupon c s hs q hq h
    refine ⟨_, _, (orbifoldSystem t).mem_legs_iff.2 ?_, h1, h2⟩
    obtain ⟨i, hi⟩ := (orbifoldSystem t).exists_port (c, j)
    refine ⟨i, Prod.ext ?_ rfl⟩
    show r = (orbifoldSystem t).arcEquiv ((orbifoldSystem t).arcOf (c, _))
    rw [hi]
    exact ((orbifoldSystem t).arcEquiv.apply_symm_apply r).symm.trans (congrArg _ hj.symm)
  legs_attached c top := by
    refine ⟨[1 / 4, 3 / 4], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num, ?_⟩
    have key : ∀ i, IsAttached (Q c).square (A ((orbifoldSystem t).arcEquiv.symm
        ((orbifoldSystem t).baseAt c top i).1)) ((orbifoldSystem t).baseAt c top i).2 top
          (![1 / 4, 3 / 4] i) := fun i => by
      have h1 : legPlace ((orbifoldSystem t).port c top i).rev = ![(1 / 4 : ℝ), 3 / 4] i := by
        cases hp : (orbifoldSystem t).positive c <;> cases top <;> fin_cases i <;>
          simp [TetraSystem.port, hp, legPlace, Fin.rev]
      have h2 := (hA _).attached (c, (orbifoldSystem t).port c top i)
        ((orbifoldSystem t).arcEquiv.symm_apply_apply _).symm
      have h3 := (orbifoldSystem t).outgoing_port c top i
      simp only [h1, h3] at h2
      exact h2
    exact List.Forall₂.cons (key 0) (List.Forall₂.cons (key 1) List.Forall₂.nil)
  free_end b hb := by
    obtain ⟨a, hm, rfl⟩ := (orbifoldSystem t).isFree_iff.1 hb
    rcases (hA _).free a ((orbifoldSystem t).arcEquiv.symm_apply_apply _).symm hm with
      ⟨q, hq, h⟩ | ⟨q, hq, h⟩
    · refine ⟨false, D.dualMark τ q, ⟨q, rfl⟩, rfl, ?_, h⟩
      show decide (τ.sign q = -1) = _
      rw [outgoing_inVertex t hq]
      simp [upward, TetraSystem.dualGraph]
    · refine ⟨true, D.dualMark τ' q, ⟨q, rfl⟩, rfl, ?_, h⟩
      show decide (τ'.sign q = -1) = _
      rw [outgoing_outVertex t hq]
      simp [upward, TetraSystem.dualGraph]
  marks_bottom := by
    rintro p ⟨q, rfl⟩
    obtain ⟨a, ha, hq⟩ := exists_free_face t (q := q.1.image t.inVertex)
      (Or.inl ⟨q.1, q.2.1, rfl⟩)
      ((Finset.card_image_of_injective _ t.strictMono_inVertex.injective).trans q.2.2)
    refine ⟨((orbifoldSystem t).arcEquiv ((orbifoldSystem t).arcOf a),
      (orbifoldSystem t).outgoing a), (orbifoldSystem t).isFree_iff.2 ⟨a, ha, rfl⟩, ?_⟩
    exact ((hA _).end_eq ((orbifoldSystem t).arcEquiv.symm_apply_apply _).symm ha).trans
      (collar_triangleLine_zero t t.strictMono_inVertex
        (fun y y' h => t.inVertex_apply y y' _ (halfLineCoord_mk_of_nonneg le_rfl) h) hq).symm
  marks_top := by
    rintro p ⟨q, rfl⟩
    obtain ⟨a, ha, hq⟩ := exists_free_face t (q := q.1.image t.outVertex)
      (Or.inr ⟨q.1, q.2.1, rfl⟩)
      ((Finset.card_image_of_injective _ t.strictMono_outVertex.injective).trans q.2.2)
    refine ⟨((orbifoldSystem t).arcEquiv ((orbifoldSystem t).arcOf a),
      (orbifoldSystem t).outgoing a), (orbifoldSystem t).isFree_iff.2 ⟨a, ha, rfl⟩, ?_⟩
    exact ((hA _).end_eq ((orbifoldSystem t).arcEquiv.symm_apply_apply _).symm ha).trans
      (collar_triangleLine_zero t t.strictMono_outVertex
        (fun y y' h => t.outVertex_apply y y' _ (halfLineCoord_mk_of_nonneg le_rfl) h) hq).symm

/-- The colour of a coupon of the dual graph. -/
theorem mk_coupon_dualRibbons (c : Fin (orbifoldSystem t).card) :
    Arrow.mk ((dualRibbons D hA w).colouring.coupon c) =
      Arrow.mk (datumCoupon D (t.sign (orbifoldTet t c) == -1) (w c)) := by
  have key : ∀ {A B A' B' : C} (h : A' = A) (h' : B = B') (f : A ⟶ B),
      Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
    rintro A B A' B' rfl rfl f
    simp
  exact key _ _ _

end Graph

end FieldTheoryResults.Orbifold.Dual

end

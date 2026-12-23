import Canon.LinearAlgebra.Lagrangian.Sanity
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnique
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.LawsHold.UnionCongr
import Canon.Lemmas.FurtherNotions.SurfaceGluing.BallUnique
import Canon.Lemmas.FurtherNotions.SurfaceGluing.Conversion
import Canon.Lemmas.FurtherNotions.SurfaceGluing.CutTwiceExists
import Canon.Lemmas.FurtherNotions.SurfaceGluing.CutUnique
import Canon.Lemmas.FurtherNotions.SurfaceGluing.GluingWeight
import Canon.Lemmas.FurtherNotions.SurfaceGluing.SphereFillings
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.PartCohomology
import Canon.FurtherNotions.SurfaceGluing.ArcBalls.Sanity
import Canon.FurtherNotions.SurfaceGluing.CutTwice

/-!
# Tests for surfaces that are cut twice and for gluing cobordisms

* Real example: a round sphere, cut twice along its equator, is two round spheres beside a third
  one, which can be filled for every pairing; then there is a gluing cobordism.
* A surface can be cut twice exactly along finitely many disjoint circles with collars that avoid
  the marked points, and what is left is unique, with its marked points and Lagrangian subspace.
* Values: the marked points at the poles; there are two more of them for each circle.
* The spheres can be filled for every family of pairings `λ`, which determines the filling.  Its
  coupons `λ̄` satisfy `λ ∘ λ̄ = 1`, and for simple colours only they do.
* The gluing cobordism exists for every filling, and is unique.  Its value in a theory is the gluing
  map, its weight is zero, and it carries the Lagrangian subspaces into one another.  Its coupons are
  those of the filling.
* What fails: a surface as what is left of itself; other weights; a cobordism without coupons.
* Surfaces that are cut twice are those of `FurtherTheory.FRSGluing`.
-/

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CutTwiceTest

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere (S2 ofSpace)
open FurtherTheory.FRSGluing (TwiceCut halfTurn_mem_polarCap mem_polarCap_of_abs)
open FurtherNotions.SurfaceGluing
open scoped Manifold ContDiff Topology

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E E' S S' : DecoratedSurface C} {ι : Type} {ε : ℝ} {U U' : ι → C}

section Surfaces

/-- The notion is that of `FurtherTheory.FRSGluing`, field by field. -/
theorem toTwiceCut_bijective : Function.Bijective
    fun P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S =>
      (⟨P.circle, P.spheres, P.toTwiceCut⟩ : Σ f H, TwiceCut E f ε U U' S H) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun T => .ofTwiceCut T.2.2, fun _ => rfl, fun ⟨_, _, _⟩ => rfl⟩

/-- Real example: the round sphere with a marked point at each pole, cut twice along its equator.
What is left is two round spheres with new points `(U, +)` and `(U', +)`, beside a third sphere. -/
theorem exists_capPairs_poleSphere (s : Bool → Bool) (c : Bool → C) (U U' : C) {f : Unit → S2 → S2}
    (hf : ∀ u, |height u| < 1 / 2 → f () u = u) :
    ∃ P : CapPairs (E := poleSphere s c) (ε := 1 / 2) (U := fun _ => U) (U' := fun _ => U')
        (twoPoleSpheres s (fun _ => false) c fun b => if b then U else U'),
      P.circle = f ∧ P.rest = equatorRest ∧ P.cap = equatorCap ∧
        P.spheres = poleSphere (fun _ => true) (fun b => if b then U' else U) := by
  obtain ⟨T, h1, h2, -⟩ := exists_twiceCut_poleSphere s c hf (isSpheres_poleSphere U U')
  exact ⟨.ofTwiceCut T, rfl, h1, h2, rfl⟩

/-- A surface can be cut twice exactly along finitely many disjoint circles with collars that avoid
the marked points. -/
theorem exists_capPairs_iff {f : ι → S2 → E.surface.carrier} :
    (∃ S, ∃ P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S, P.circle = f) ↔
      Finite ι ∧ (0 < ε ∧ ε < 1) ∧ (∀ m ∈ E.marks, m.pt ∉ equators f) ∧
        (∀ i u, |height u| < ε →
          IsOrientedAt (M := ClosedOrientedManifold.sphere 2) (N := E.surface) (f i) u) ∧
        ∀ i j u v, |height u| < ε → |height v| < ε → f i u = f j v → i = j ∧ u = v := by
  constructor
  · rintro ⟨S, P, rfl⟩
    exact ⟨P.toTwiceCut.pieces.finite_index, P.first.width, P.first.marks_notMem,
      P.first.collar_oriented, P.first.collar_injective⟩
  · rintro ⟨_, hε, hm, ho, hi⟩
    obtain ⟨N, ⟨K⟩⟩ := exists_cutPieces hε ho hi
    obtain ⟨β, hβ⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing N
    obtain ⟨L, hL⟩ := LinearMap.BilinForm.exists_isLagrangian β
    obtain ⟨H, sphere, hs⟩ := exists_isSpheres U U'
    obtain ⟨S, T, -⟩ := exists_twiceCut_of_pieces K hm ⟨β, hβ, hL⟩ hs
    exact ⟨S, .ofTwiceCut T, rfl⟩

/-- Only the annuli about the circles matter. -/
def changeCircles {Γ : DecoratedSurface C} {f f' : ι → S2 → E.surface.carrier}
    (K : CutAlongCircles E f ε U Γ) (h : ∀ i u, |height u| < ε → f' i u = f i u) :
    CutAlongCircles E f' ε U Γ :=
  have he : equators f' = equators f := iUnion_congr fun i => image_congr fun u hu => h i u (by
    rw [show height u = 0 from hu, abs_zero]
    exact K.width.1)
  have hε : IsOpen {u : S2 | |height u| < ε} :=
    isOpen_lt FurtherTheory.FRSGluing.continuous_height.abs continuous_const
  { K with
    collar_oriented := fun i u hu => FurtherTheory.FRSGluing.IsOrientedAt.congr
      (K.collar_oriented i u hu) ((hε.eventually_mem hu).mono fun v hv => (h i v hv).symm)
    collar_injective := fun i j u v hu hv e =>
      K.collar_injective i j u v hu hv (by rwa [← h i u hu, ← h j v hv])
    marks_notMem := he ▸ K.marks_notMem
    rest_oriented := he ▸ K.rest_oriented
    rest_injOn := he ▸ K.rest_injOn
    overlap := fun x hx i b u hu => (K.overlap x (he ▸ hx) i b u hu).trans <|
      and_congr_right fun h0 => by
        rw [h i u (FurtherTheory.FRSGluing.abs_height_lt K.width.1 hu h0.le)]
    cover := he ▸ K.cover
    proj_top := he ▸ K.proj_top }

/-- What is left is unique: if a surface is cut twice along circles with the same annuli, there is a
diffeomorphism that matches the pieces, the marked points and the Lagrangian subspaces. -/
theorem exists_diffeomorph (P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S)
    (P' : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S')
    (h : ∀ i u, |height u| < ε → P.circle i u = P'.circle i u) :
    ∃ g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier,
      S.surface.orientation.Preserves S'.surface.orientation g ∧
      (∀ x ∉ equators P.circle, g (P.rest x) = P'.rest x) ∧
      (∀ i b, ∀ u ∈ polarCap ε b, g (P.cap i b u) = P'.cap i b u) ∧
      (∀ x s v V, HasMark S' (g x) s (mfderiv (𝓡 2) (𝓡 2) g x v) V ↔ HasMark S x s v V) ∧
      ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩ a ∈ S.lagrangian ↔
        a ∈ S'.lagrangian := by
  have he : equators P.circle = equators P'.circle :=
    iUnion_congr fun i => image_congr fun u hu => h i u (by
      rw [show height u = 0 from hu, abs_zero]
      exact P.first.width.1)
  let T : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S' :=
    { P' with
      circle := P.circle
      first := changeCircles P'.first h
      second_rest := fun x hx => P'.second_rest x (he ▸ hx) }
  exact exists_diffeomorph_twiceCut P.toTwiceCut T.toTwiceCut

/-- What is left of a cut surface keeps its marked points. -/
theorem hasMark_rest {Γ : DecoratedSurface C} {f : ι → S2 → E.surface.carrier}
    (K : CutAlongCircles E f ε U Γ) {x : E.surface.carrier} {s : Bool}
    {v : EuclideanSpace ℝ (Fin 2)} {V : C} (h : HasMark E x s v V) :
    HasMark Γ (K.rest x) s (mfderiv (𝓡 2) (𝓡 2) K.rest x v) V := by
  obtain ⟨m, hm, rfl, rfl, rfl, c, hc, hv⟩ := h
  have h := K.equivSurfaceCut.isMarked.old m hm
  rw [hv] at h
  refine (hasMark_smul_iff hc).1 ?_
  exact (congrArg (fun w => HasMark Γ (K.rest m.pt) m.positive w m.colour)
    (map_smul (mfderiv (𝓡 2) (𝓡 2) K.rest m.pt) c v)).mp h

/-- The marked points of a cut surface, as a cut of a diffeomorphic surface. -/
theorem isMarked_pullPieces {Γ Γ' : DecoratedSurface C} {f : ι → S2 → E.surface.carrier}
    {f' : ι → S2 → E'.surface.carrier} (K : CutAlongCircles E f ε U Γ)
    (K' : CutAlongCircles E' f' ε U Γ') (φ : E.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.surface.carrier)
    (ho : E.surface.orientation.Preserves E'.surface.orientation φ)
    (hm : ∀ x s v V, HasMark E' (φ x) s (mfderiv (𝓡 2) (𝓡 2) φ x v) V ↔ HasMark E x s v V)
    (hf : ∀ i u, |height u| < ε → φ (f i u) = f' i u) :
    (pullPieces K.equivSurfaceCut.toPieces K'.equivSurfaceCut.toPieces φ ho hf).IsMarked (! ·)
      fun i _ => U i where
  notMem := K.marks_notMem
  old m hmm := by
    have h0 := (hm m.pt m.positive m.vec m.colour).2
      ⟨m, hmm, rfl, rfl, rfl, 1, one_pos, (one_smul _ _).symm⟩
    have h1 : φ m.pt ∉ equators f' := by
      obtain ⟨m', hm', h, -⟩ := h0
      exact h ▸ K'.marks_notMem m' hm'
    have h2 := mfderiv_comp m.pt ((K'.rest_oriented _ h1).1.mdifferentiableAt (by simp))
      (φ.mdifferentiable (by simp) m.pt)
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      HasMark Γ' (K'.rest (φ m.pt)) m.positive (A m.vec) m.colour) h2).mpr (hasMark_rest K' h0)
  new := K'.equivSurfaceCut.isMarked.new
  only m hmm := by
    refine (K'.equivSurfaceCut.isMarked.only m hmm).imp_left ?_
    rintro ⟨m', hm', h⟩
    obtain ⟨x, hx⟩ := φ.surjective m'.pt
    obtain ⟨v, hv⟩ := (φ.mfderivToContinuousLinearEquiv (by simp) x).surjective m'.vec
    obtain ⟨n, hn, rfl, -⟩ := (hm x _ v _).1 ⟨m', hm', hx.symm, rfl, rfl, 1, one_pos,
      hv.symm.trans (one_smul ℝ (_ : EuclideanSpace ℝ (Fin 2))).symm⟩
    exact ⟨n, hn, h.trans (congrArg K'.rest hx.symm)⟩

/-- The source's notion: if the two cuts are made one after the other, in any way, the result is the
disjoint union of `S` and the spheres, up to a diffeomorphism that matches everything. -/
theorem exists_diffeomorph_sum (P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S)
    {M Γ : DecoratedSurface C} (K : CutAlongCircles E P.circle ε U M)
    (L : CutAlongCircles M (fun i u => K.cap i false (halfTurn u)) ε U' Γ) :
    ∃ g : Γ.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S.sum P.spheres).surface.carrier,
      Γ.surface.orientation.Preserves (S.sum P.spheres).surface.orientation g ∧
      (∀ x ∉ equators P.circle, g (L.rest (K.rest x)) = Sum.inl (P.rest x)) ∧
      (∀ x s v V, HasMark (S.sum P.spheres) (g x) s (mfderiv (𝓡 2) (𝓡 2) g x v) V ↔
        HasMark Γ x s v V) ∧
      ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩ a ∈ Γ.lagrangian ↔
        a ∈ (S.sum P.spheres).lagrangian := by
  obtain ⟨φ, ho, hr, hc, hm, hL⟩ := exists_diffeomorph_surfaceCut K.equivSurfaceCut
    P.first.equivSurfaceCut
  have hf : ∀ i u, |height u| < ε → φ (K.cap i false (halfTurn u)) =
      P.first.cap i false (halfTurn u) := fun i u hu =>
    hc i false _ (halfTurn_mem_polarCap (b := true) (mem_polarCap_of_abs hu))
  obtain ⟨g, hg, hgr, hgc, hgm⟩ := exists_diffeomorph_pieces L.equivSurfaceCut.isMarked
    (isMarked_pullPieces L P.second φ ho hm hf)
  have h0 : ∀ i u, height u = 0 → φ (K.cap i false (halfTurn u)) =
      P.first.cap i false (halfTurn u) := fun i u hu => hf i u (by
    rw [hu, abs_zero]
    exact K.width.1)
  have h1 : ∀ i u, height u = 0 → φ.symm (P.first.cap i false (halfTurn u)) =
      K.cap i false (halfTurn u) := fun i u hu => φ.symm_apply_eq.2 (h0 i u hu).symm
  have h2 (x) (hx : x ∉ equators fun i u => P.first.cap i false (halfTurn u)) :=
    map_notMem_equators φ.symm.injective h1 hx
  refine ⟨g, hg, fun x hx => ?_, hgm, map_mem_lagrangian_iff g (fun a ha => ?_) fun a ha => ?_⟩
  · refine (hgr _ fun h => ?_).trans ((congrArg P.second.rest (hr x hx)).trans (P.second_rest x hx))
    exact h2 _ (P.toTwiceCut.rest_notMem hx) (φ.symm_apply_eq.2 (hr x hx).symm ▸ h)
  · exact map_mem_lagrangian L.equivSurfaceCut P.second.equivSurfaceCut (φ := ⟨φ, φ.continuous⟩)
      (h := ⟨g, g.continuous⟩) h0 (fun x hx => map_notMem_equators φ.injective h0 hx) hgr hgc
      (fun a ha => (hL a).2 ha) ha
  · refine map_mem_lagrangian P.second.equivSurfaceCut L.equivSurfaceCut
      (φ := ⟨φ.symm, φ.symm.continuous⟩) (h := ⟨g.symm, g.symm.continuous⟩) h1 h2
      (fun x hx => g.symm_apply_eq.2 ((hgr _ (h2 x hx)).trans
        (congrArg P.second.rest (φ.apply_symm_apply x))).symm)
      (fun i b u hu => g.symm_apply_eq.2 (hgc i b u hu).symm) (fun a ha => (hL _).1 ?_) ha
    have e : (⟨φ.symm, φ.symm.continuous⟩ : C(_, _)).comp ⟨φ, φ.continuous⟩ = .id _ :=
      ContinuousMap.ext φ.symm_apply_apply
    rwa [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, e, singularCohomologyB.map_id]

variable (P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S)

/-- A value: what is left of `E` is embedded in `S`. -/
theorem injOn_rest : InjOn P.rest (equators P.circle)ᶜ :=
  P.toTwiceCut.pieces.rest_injOn

/-- A value: the poles of the hemispheres of `S` carry the points `(U i, +)` and `(U' i, +)`. -/
theorem hasMark_pole (i : ι) (b : Bool) : HasMark S (P.cap i b (ofSpace (pole b))) false
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.cap i b ∘ ofSpace) (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    (if b then U i else U' i) :=
  P.toTwiceCut.isMarked.new i b

/-- A value: the poles of the spheres carry the points `(U' i, -)` and `(U i, -)`. -/
theorem hasMark_sphere (i : ι) (b : Bool) : HasMark P.spheres (P.sphere i (ofSpace (pole b))) true
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (P.sphere i ∘ ofSpace) (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    (if b then U' i else U i) :=
  P.toTwiceCut.isSpheres.marks i b

/-- A value: there is one sphere for each circle. -/
theorem bijective_sphere : Function.Bijective fun p : ι × S2 => P.sphere p.1 p.2 :=
  ⟨fun _ _ h => Prod.ext (P.toTwiceCut.isSpheres.injective _ _ _ _ h).1
      (P.toTwiceCut.isSpheres.injective _ _ _ _ h).2, fun y => by
    obtain ⟨i, u, h⟩ := P.toTwiceCut.isSpheres.surjective y
    exact ⟨(i, u), h⟩⟩

include P in
/-- A value: there are two more marked points for each circle. -/
theorem card_marks : Nat.card S.marks = Nat.card E.marks + 2 * Nat.card ι :=
  card_marks_of_isMarked P.toTwiceCut.isMarked

/-- What fails: a surface is not left of itself. -/
theorem isEmpty_self [Nonempty ι] :
    IsEmpty (CapPairs (E := E) (ε := ε) (U := U) (U' := U') E) := ⟨fun P => by
  have := P.toTwiceCut.pieces.finite_index
  have h := card_marks P
  have := Nat.card_pos (α := ι)
  omega⟩

end Surfaces

section Cobordisms

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S} {B B' : P.Filling k θ}
  {N N' : DecoratedCobordism S E}

/-- The spheres can be filled for every family of pairings. -/
theorem exists_filling (P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S)
    (e : ∀ i, U i ≅ (U' i)ᘁ) : ∃ B : P.Filling k θ, B.pairing = e := by
  have := P.toTwiceCut.pieces.finite_index
  obtain ⟨B, hB⟩ := ArcBallsTest.exists_isOutwardArcBalls_of_isSpheres (k := k) (θ := θ)
    P.toTwiceCut.isSpheres e
  exact ⟨⟨e, B, hB⟩, rfl⟩

/-- The filling is determined by the pairings. -/
theorem isDiffeomorphic_balls (h : B.pairing = B'.pairing) :
    B.balls.IsDiffeomorphic B'.balls := by
  have := P.toTwiceCut.pieces.finite_index
  exact ArcBallsTest.isDiffeomorphic_of_isOutwardArcBalls P.toTwiceCut.isSpheres.surjective
    (h ▸ B'.isOutwardArcBalls) B.isOutwardArcBalls

/-- Laws: each ball has a coupon whose colour `λ̄` satisfies `λ ∘ λ̄ = 1` for its pairing `λ`. -/
theorem exists_coupon_comp_pairing (B : P.Filling k θ) (i : ι)
    (h0 : TensorCat.ribbonScalarDim k θ (U' i) ≠ 0) :
    ∃ w ∈ B.balls.graph.figure.2, ∃ g : 𝟙_ C ⟶ U i ⊗ U' i, w.2 = Arrow.mk g ∧
      g ≫ ((B.pairing i).hom ▷ U' i) ≫ ε_ (U' i) ((U' i)ᘁ : C) = 𝟙 (𝟙_ C) := by
  obtain ⟨w, hw, hwi, -⟩ := ArcBallsTest.exists_coupon_isOutwardArcBalls B.isOutwardArcBalls i
    (ofSpace (pole true))
  exact ⟨w, hw, _, hwi, CopairingTest.copairing_comp_pairing _ h0⟩

/-- The source's setting: for simple colours of a premodular category, `λ̄` is the only morphism
that satisfies this. -/
theorem exists_coupon_simple_iff [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k]
    (hθ : TensorCat.IsPremodular k θ) (B : P.Filling k θ) (i : ι) [Simple (U' i)] :
    ∃ w ∈ B.balls.graph.figure.2, ∀ g : 𝟙_ C ⟶ U i ⊗ U' i, w.2 = Arrow.mk g ↔
      g ≫ ((B.pairing i).hom ▷ U' i) ≫ ε_ (U' i) ((U' i)ᘁ : C) = 𝟙 (𝟙_ C) := by
  obtain ⟨w, hw, hwi, -⟩ := ArcBallsTest.exists_coupon_isOutwardArcBalls B.isOutwardArcBalls i
    (ofSpace (pole true))
  refine ⟨w, hw, fun g => ?_⟩
  rw [CopairingTest.comp_pairing_eq_one_iff hθ, hwi, eq_comm]
  exact Arrow.mk_inj _ _

/-- The gluing cobordism exists for every filling of the spheres. -/
theorem exists_isGluingCobordism (B : P.Filling k θ) : ∃ N, IsGluingCobordism P B N := by
  obtain ⟨L, I, F, G, M, N, hL, hI, hF, hG, hM, hN⟩ :=
    FurtherNotions.FRSGluing.exists_composite P.toTwiceCut B.balls
  exact ⟨N, M, I, F, L, G, hM, hI, hF, hL, hG, hN⟩

/-- Real example: the round sphere with a marked point at each pole, cut twice along its equator,
has a gluing cobordism for each pairing `e`. -/
theorem exists_isGluingCobordism_poleSphere (s : Bool → Bool) (c : Bool → C) {U U' : C}
    (e : U ≅ U'ᘁ) {f : Unit → S2 → S2} (hf : ∀ u, |height u| < 1 / 2 → f () u = u) :
    ∃ (P : CapPairs (E := poleSphere s c) (ε := 1 / 2) (U := fun _ => U) (U' := fun _ => U')
        (twoPoleSpheres s (fun _ => false) c fun b => if b then U else U')) (B : P.Filling k θ)
        (N : _), P.circle = f ∧ P.rest = equatorRest ∧ P.cap = equatorCap ∧
          B.pairing = (fun _ => e) ∧ IsGluingCobordism P B N := by
  obtain ⟨P, h1, h2, h3, -⟩ := exists_capPairs_poleSphere s c U U' hf
  obtain ⟨B, hB⟩ := exists_filling (k := k) (θ := θ) P fun _ => e
  obtain ⟨N, hN⟩ := exists_isGluingCobordism B
  exact ⟨P, B, N, h1, h2, h3, hB, hN⟩

/-- The gluing cobordism is determined by the two cuts and the pairings, up to diffeomorphism. -/
theorem isDiffeomorphic (hB : B.pairing = B'.pairing) (h : IsGluingCobordism P B N)
    (h' : IsGluingCobordism P B' N') : N.IsDiffeomorphic N' := by
  obtain ⟨M, I, F, L, G, hM, hI, hF, hL, hG, hN⟩ := h
  obtain ⟨M', I', F', L', G', hM', hI', hF', hL', hG', hN'⟩ := h'
  have hF := hF.isDiffeomorphic_congr (hI.isDiffeomorphic hI') (isDiffeomorphic_balls hB) hF'
  exact hN.isDiffeomorphic_congr (hG.isDiffeomorphic_congr (hL.isDiffeomorphic hL') hF hG')
    (hM.isDiffeomorphic hM') hN'

/-- A value: in every theory the gluing cobordism has the gluing map as its value.  The vector of the
filling is created beside `S`, and then the cobordisms of the two cuts are applied. -/
theorem map_eq {k : Type v} [Field k] [Linear k C] {d : k} (Z : RTTheory k θ d)
    {B : P.Filling k θ} (h : IsGluingCobordism P B N) :
    Z.map N = (ρ_ (Z.obj S)).inv ≫ (Z.obj S ◁ (Z.unit.hom ≫ Z.map B.balls)) ≫
      (Z.μ S P.spheres).hom ≫ Z.map P.second.cobordism ≫ Z.map P.first.cobordism := by
  obtain ⟨M, I, F, L, G, hM, hI, hF, hL, hG, hN⟩ := h
  exact FurtherNotions.FRSGluing.map_composite Z P.toTwiceCut hL hI hF hG hM hN

/-- A value: the weight of the gluing cobordism is zero. -/
theorem weight_eq_zero (h : IsGluingCobordism P B N) : N.weight = 0 := by
  obtain ⟨M, I, F, L, G, hM, hI, hF, hL, hG, hN⟩ := h
  have h := weight_composite P.toTwiceCut hL (pullLagrangian_of_isMappingCylinder hI) hF hG hM hN
  obtain ⟨_, _, -, hI⟩ := hI
  rw [h, hI, zero_add, B.isOutwardArcBalls.1]

/-- A value: the coupons of the gluing cobordism are those of the arcs, with the morphisms `λ̄`. -/
theorem exists_coupon_iff (h : IsGluingCobordism P B N) (a : Arrow C) :
    (∃ w ∈ N.graph.figure.2, w.2 = a) ↔ ∃ i, a = Arrow.mk (copairing k θ (B.pairing i)) := by
  have hmap {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
      [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : X → Y)
      (T : BordismFigure C X) : (∃ w ∈ (T.map j).2, w.2 = a) ↔ ∃ w ∈ T.2, w.2 = a :=
    ⟨fun ⟨_, ⟨w, hw, e⟩, hwa⟩ => ⟨w, hw, (congrArg Prod.snd e).trans hwa⟩,
      fun ⟨w, hw, hwa⟩ => ⟨_, ⟨w, hw, rfl⟩, hwa⟩⟩
  have hempty {X : Type} : ¬ ∃ w ∈ (∅ : Set ((RibbonGraphB.unitSquare → X) × Arrow C)), w.2 = a :=
    fun ⟨_, hw, _⟩ => hw
  have hB : (∃ w ∈ B.balls.graph.figure.2, w.2 = a) ↔
      ∃ i, a = Arrow.mk (copairing k θ (B.pairing i)) := by
    refine ⟨fun ⟨w, hw, hwa⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩
    · obtain ⟨-, Ψ, -, -, -, -, -, -, -, hc⟩ := B.isOutwardArcBalls
      obtain ⟨i, hi, -⟩ := hc.subset hw
      exact ⟨i, hwa.symm.trans hi⟩
    · obtain ⟨w, hw, hwi, -⟩ := ArcBallsTest.exists_coupon_isOutwardArcBalls B.isOutwardArcBalls i
        (ofSpace (pole true))
      exact ⟨w, hw, hwi.trans hi.symm⟩
  obtain ⟨M, I, F, L, G, ⟨_, _, -, -, -, hM, -⟩, ⟨_, -, hI, -⟩, ⟨_, -, -, hF, -⟩, ⟨_, -, hL, -⟩,
    ⟨_, _, -, -, -, hG, -⟩, _, _, -, -, -, hN, -⟩ := h
  rw [← hB]
  simp only [hN, hG, hF, hM, mem_union, or_and_right, exists_or, hmap, hI, hL,
    P.first.coupons, P.second.coupons, verticalFigure, hempty, or_false, false_or]

/-- A value: the gluing cobordism carries the Lagrangian subspace of `E` back to that of `S`. -/
theorem pullLagrangian_eq (h : IsGluingCobordism P B N) :
    N.toBordismB.pullLagrangian E.lagrangian = S.lagrangian := by
  obtain ⟨M, I, F, L, G, hM, hI, hF, hL, hG, hN⟩ := h
  exact pullLagrangian_composite P.toTwiceCut hL (pullLagrangian_of_isMappingCylinder hI) hF hG hM
    hN

/-- What fails: the same cobordism with another weight. -/
theorem not_isGluingCobordism_weight (h0 : N.weight ≠ 0) : ¬ IsGluingCobordism P B N :=
  fun h => h0 (weight_eq_zero h)

/-- What fails: a cobordism without coupons. -/
theorem not_isGluingCobordism_bare [Nonempty ι] (h0 : N.graph.figure.2 = ∅) :
    ¬ IsGluingCobordism P B N := fun h => by
  obtain ⟨w, hw, -⟩ := (exists_coupon_iff h _).2 ⟨Classical.arbitrary ι, rfl⟩
  simp [h0] at hw

end Cobordisms

end DefectTQFT.FRS.CutTwiceTest

end

import Canon.DefectTQFT.FRS.CutDoubles
import Canon.DefectTQFT.FRS.Isotopy.Sanity
import Canon.Lemmas.DefectTQFT.FRS.Covariance
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.Circle
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.Interval
import Canon.Lemmas.DefectTQFT.FRS.StandardCuts
import Canon.Lemmas.FurtherNotions.FRSGluing.GluingMapExists
import Canon.FurtherNotions.SurfaceGluing.CutTwice.Sanity

/-!
# Tests for the doubles that are cut twice

* Real examples: every sheet that is cut along a circle or an interval, with any double of the cut
  sheet up to its framings, for instance the sphere cut along the equator and the disc cut along a
  diameter.
* Choices: the double of the cut sheet is unique, up to diffeomorphisms over the sheet that keep the
  marked points with their framings and the Lagrangian subspace.  Every double of the cut sheet may
  be used: with other framings it is the double in the data, and the operators of lifts carry its
  correlators to those of this double.  The filling of the spheres does not matter for the gluing
  cobordism.
* Values: at the poles of the hemispheres lie the marked points over the new fields, with their
  colours; the colours `λ̄` of the coupons satisfy `λ ∘ λ̄ = 1` for the given pairings and, for
  simple labels of a premodular category as in the source, are determined by this.
* Laws: the maps of the pieces are determined.
* What fails: circles on the wrong sheet.
-/

noncomputable section

universe w v u

namespace Supplements.CutDoublesTest

open CategoryTheory DGGPR DefectTQFT.FRS DefectTQFT.RoundSphere MonoidalCategory
open FurtherNotions.SurfaceGluing

/-- Values: the ball in each sphere has one coupon, with the morphism `fillingCoupon`. -/
theorem exists_coupon {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {E S : DecoratedSurface C} {ι : Type} {ε : ℝ} {U U' : ι → C}
    {P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S} (B : P.Filling k θ) (i : ι) (u : S2) :
    ∃ w ∈ B.balls.graph.figure.2, w.2 = Arrow.mk (fillingCoupon B i) ∧
      ∀ q, w.1 q ∈ connectedComponent (B.balls.toBordismB.outEnd (P.sphere i u)) :=
  have ⟨w, hw, hi, hc, _⟩ := ArcBallsTest.exists_coupon_isOutwardArcBalls B.isOutwardArcBalls i u
  ⟨w, hw, hi, hc⟩

open AlgebraicTopology BordismB
open scoped ContDiff Manifold in
/-- There is a diffeomorphism of the doubles `D` and `D'` over the sheet that keeps the orientation,
the marked points with their framings, and the Lagrangian subspace. -/
def IsDiffeomorphicOver {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] {A : C} [MonObj A] {X : WorldSheet k A} (D D' : Double X) : Prop :=
  ∃ g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier,
    D.surface.surface.orientation.Preserves D'.surface.surface.orientation g ∧
    (∀ x, ∃ s σ, D.incl x = D.over s σ ∧ D'.incl (g x) = D'.over s σ) ∧
    (∀ x s v V, HasMark D'.surface (g x) s (mfderiv (𝓡 2) (𝓡 2) g x v) V ↔
      HasMark D.surface x s v V) ∧
    ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩ a ∈ D.surface.lagrangian ↔
      a ∈ D'.surface.lagrangian

end Supplements.CutDoublesTest

namespace DefectTQFT.FRS.CutDoublesTest

open AlgebraicTopology CategoryTheory MonoidalCategory DGGPR BordismB Set
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open Supplements.CutDoublesTest FurtherNotions.SurfaceGluing

section Exists

open FurtherTheory.FRSGluing (exists_isCirclePieces exists_isIntervalPieces)
open FurtherNotions.FRSGluing (exists_twiceCut)

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {ε : ℝ}

/-- Real examples: for every sheet that is cut along a circle, the double of the sheet, cut twice,
is a double of the cut sheet beside two spheres.  This is any given double `E` of the cut sheet,
with the same equation of the boundary, up to its framings: these come from the double of the sheet,
and a sheet determines only their half-planes. -/
theorem exists_isHandleData_circle {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} (Y : CircleCut X f ε i j i' j' φ φ')
    (θ : 𝟭 C ≅ 𝟭 C) (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) (D : Double X) (E : Double Y.sheet) :
    ∃ (D' : Double Y.sheet) (P : CapPairs D'.surface) (B : _),
      Y.IsHandleData θ e e' D D' P B ∧ D'.height = E.height := by
  obtain ⟨D', P₀, glue, hH, hF, hE⟩ := Y.exists_isFoldedData_height Y.collar θ e e' D E
  obtain ⟨W, hW⟩ := exists_isFoldedCobordism hF
  obtain ⟨F, K, hK⟩ := exists_isCirclePieces Y D D'
  obtain ⟨H, sphere, hs⟩ := exists_isSpheres ![i, j] ![i', j']
  obtain ⟨T, hr, hc, -⟩ := exists_twiceCut (E := D.surface) K (hK.isMarked hH hW) hs
    fun _ hy _ hx => hK.mem_lagrangian hy hx
  obtain ⟨B, hB⟩ := CutTwiceTest.exists_filling (k := k) (θ := θ) (.ofTwiceCut T)
    (fun | 0 => e | 1 => e')
  obtain ⟨h1, h2⟩ := And.intro hK.cap hK.rest
  rw [← hc] at h1
  rw [← hr] at h2
  exact ⟨D', .ofTwiceCut T, B,
    ⟨fun u hu => hK.collar u hu.2, h1, h2, congrArg (copairing k θ) (congrFun hB 0),
      congrArg (copairing k θ) (congrFun hB 1)⟩, hE⟩

/-- Real examples: the same for an interval, with one sphere. -/
theorem exists_isHandleData_interval {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C}
    {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    (Y : IntervalCut X f ε M N U U' ψ ψ') (θ : 𝟭 C ≅ 𝟭 C) (e : U ≅ U'ᘁ) (D : Double X)
    (E : Double Y.sheet) :
    ∃ (D' : Double Y.sheet) (P : CapPairs D'.surface) (B : _),
      Y.IsHandleData θ e D D' P B ∧ D'.height = E.height := by
  obtain ⟨D', P₀, glue, hH, hF, hE⟩ := Y.exists_isFoldedData_height Y.collar θ e D E
  obtain ⟨W, hW⟩ := exists_isFoldedCobordism hF
  obtain ⟨F, K, hK⟩ := exists_isIntervalPieces Y D D'
  obtain ⟨H, sphere, hs⟩ := exists_isSpheres (fun _ : Unit => U) fun _ => U'
  obtain ⟨T, hr, hc, -⟩ := exists_twiceCut (E := D.surface) K (hK.isMarked hH hW) hs
    fun _ hy _ hx => hK.mem_lagrangian hy hx
  obtain ⟨B, hB⟩ := CutTwiceTest.exists_filling (k := k) (θ := θ) (.ofTwiceCut T) fun _ => e
  obtain ⟨h1, h2⟩ := And.intro hK.cap hK.rest
  rw [← hc] at h1
  rw [← hr] at h2
  exact ⟨D', .ofTwiceCut T, B, ⟨fun i u hu => hK.collar i u hu.2, h1, h2,
    fun i => congrArg (copairing k θ) (congrFun hB i)⟩, hE⟩

/-- Real example: the sphere with two bulk insertions, cut along the equator. -/
theorem exists_isHandleData_roundCut {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
    (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) {i j i' j' : C} (φ₁ : bulkFields k A i j)
    (φ₂ : bulkFields k A i' j') (θ : 𝟭 C ≅ 𝟭 C) (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) :
    ∃ D' P B, (roundCut φ hφ φ₁ φ₂).IsHandleData θ e e' (sphereDouble φ hφ) D' P B :=
  have ⟨D', P, B, h, _⟩ := exists_isHandleData_circle (roundCut φ hφ φ₁ φ₂) θ e e'
    (sphereDouble φ hφ) (pairsDouble (cutField φ φ₁ φ₂) (cutField_mem φ hφ φ₁ φ₂))
  ⟨D', P, B, h⟩

/-- Real example: the disc with two boundary insertions, cut along the diameter. -/
theorem exists_isHandleData_flatCut {ms : Bool → Mod C A} {c : Bool → C}
    (ψ : ∀ b, (ms b).X ⊗ c b ⟶ (ms (!b)).X)
    (hψ : ∀ b, ψ b ∈ boundaryFields k (ms b) (ms (!b)) (c b)) {U U' : C}
    (ψ₁ : boundaryFields k (ms true) (ms false) U) (ψ₂ : boundaryFields k (ms false) (ms true) U')
    (θ : 𝟭 C ≅ 𝟭 C) (e : U ≅ U'ᘁ) :
    ∃ D' P B, (FlatDisc.flatCut ψ hψ ψ₁ ψ₂).IsHandleData θ e (FlatDisc.flatDouble ms ψ hψ) D' P B :=
  have ⟨D', P, B, h, _⟩ := exists_isHandleData_interval (FlatDisc.flatCut ψ hψ ψ₁ ψ₂) θ e
    (FlatDisc.flatDouble ms ψ hψ)
    (FlatDisc.flatsDouble ms (FlatDisc.discsField ψ ψ₁ ψ₂) (FlatDisc.discsField_mem ψ hψ ψ₁ ψ₂))
  ⟨D', P, B, h⟩

end Exists

section Laws

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {X : WorldSheet k A} {ε : ℝ} {θ : 𝟭 C ≅ 𝟭 C}
  {D : Double X}

section Circle

variable {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f ε i j i' j' φ φ'} {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ}
  {D' D₁ : Double Y.sheet} {P P' : CapPairs D'.surface} {P₁ : CapPairs D₁.surface}
  {B : P.Filling k θ} {B' : P'.Filling k θ} {B₁ : P₁.Filling k θ}

/-- The pole is in its cap. -/
theorem ofSpace_pole_mem_polarCap (hε : 0 < ε) (b : Bool) : ofSpace (pole b) ∈ polarCap ε b := by
  have h : (spacePoint (ofSpace (pole b))).2.2 = side b := by
    rw [FurtherTheory.FRSGluing.spacePoint_ofSpace_of_sqLength (by
      cases b <;> simp [pole, sqLength])]
    cases b <;> rfl
  show -ε < side b * (spacePoint (ofSpace (pole b))).2.2
  rw [h]
  cases b <;> norm_num [side] <;> linarith

/-- Values: at the poles of the hemispheres the double of the cut sheet has its marked points over
the new fields, coloured `i` and `i'` on the upper, `j` and `j'` on the lower sheet. -/
theorem exists_mark_cap (h : Y.IsHandleData θ e e' D D' P B) (n : Fin 2) (b : Bool) :
    ∃ m ∈ D'.surface.marks, m.pt = P.cap n b (ofSpace (pole b)) ∧
      (D'.incl m.pt).1 = Y.sheet.bulkPt (Y.bulkEquiv (Sum.inr b)) ∧
      m.colour = if b then ![i, j] n else ![i', j'] n := by
  have hp : spacePoint (ofSpace (pole b)) = pole b :=
    FurtherTheory.FRSGluing.spacePoint_ofSpace_of_sqLength (by cases b <;> simp [pole, sqLength])
  have hc := h.2.1 b _ (ofSpace_pole_mem_polarCap Y.collar.width.1 b)
  simp only [hp, Double.over] at hc
  have hu := Y.upper_field
  have hl := Y.lower_field
  fin_cases n
  · obtain ⟨m, hm, hi, -, hcol, -⟩ := D'.marks_bulk (Y.bulkEquiv (Sum.inr b)) true
    refine ⟨m, hm, D'.injective_incl (hi.trans (Eq.trans ?_ hc.1.symm)), congrArg Prod.fst hi, ?_⟩
    · simp [(Y.bulk_new b).1, Real.sign_one]
    · cases b
      · exact hcol.trans hl.1
      · exact hcol.trans hu.1
  · obtain ⟨m, hm, hi, -, hcol, -⟩ := D'.marks_bulk (Y.bulkEquiv (Sum.inr b)) false
    refine ⟨m, hm, D'.injective_incl (hi.trans (Eq.trans ?_ hc.2.symm)), congrArg Prod.fst hi, ?_⟩
    · have : ((pole b).1, -(pole b).2.1, (pole b).2.2) = pole b := by simp [pole]
      simp [(Y.bulk_new b).1, this, Real.sign_neg, Real.sign_one]
    · cases b
      · exact hcol.trans hl.2.1
      · exact hcol.trans hu.2.1

/-- Values: the first ball has a coupon whose colour `λ̄` satisfies `λ ∘ λ̄ = 1` for `e`. -/
theorem exists_coupon_comp_pairing (h : Y.IsHandleData θ e e' D D' P B)
    (h0 : TensorCat.ribbonScalarDim k θ i' ≠ 0) : ∃ w ∈ B.balls.graph.figure.2,
      ∃ g : 𝟙_ C ⟶ i ⊗ i', w.2 = Arrow.mk g ∧ g ≫ e.hom ▷ i' ≫ ε_ i' (i'ᘁ : C) = 𝟙 (𝟙_ C) := by
  obtain ⟨w, hw, hwi, -⟩ := exists_coupon B 0 (ofSpace (pole true))
  exact ⟨w, hw, _, hwi.trans (congrArg Arrow.mk h.2.2.2.1),
    CopairingTest.copairing_comp_pairing e h0⟩

/-- Values: the second ball has a coupon whose colour `λ̄` satisfies `λ ∘ λ̄ = 1` for `e'`. -/
theorem exists_coupon_comp_pairing_lower (h : Y.IsHandleData θ e e' D D' P B)
    (h0 : TensorCat.ribbonScalarDim k θ j' ≠ 0) : ∃ w ∈ B.balls.graph.figure.2,
      ∃ g : 𝟙_ C ⟶ j ⊗ j', w.2 = Arrow.mk g ∧ g ≫ e'.hom ▷ j' ≫ ε_ j' (j'ᘁ : C) = 𝟙 (𝟙_ C) := by
  obtain ⟨w, hw, hwj, -⟩ := exists_coupon B 1 (ofSpace (pole true))
  exact ⟨w, hw, _, hwj.trans (congrArg Arrow.mk h.2.2.2.2),
    CopairingTest.copairing_comp_pairing e' h0⟩

/-- The source's setting: for simple labels of a premodular category, `λ̄` is the only morphism that
satisfies this, and the first coupon has this colour. -/
theorem exists_coupon_iff [IsAlgClosed k] (hθ : TensorCat.IsPremodular k θ) [Simple i']
    (h : Y.IsHandleData θ e e' D D' P B) : ∃ w ∈ B.balls.graph.figure.2,
      ∀ g : 𝟙_ C ⟶ i ⊗ i', w.2 = Arrow.mk g ↔ g ≫ e.hom ▷ i' ≫ ε_ i' (i'ᘁ : C) = 𝟙 (𝟙_ C) := by
  obtain ⟨w, hw, hwi, -⟩ := exists_coupon B 0 (ofSpace (pole true))
  refine ⟨w, hw, fun g => ?_⟩
  rw [CopairingTest.comp_pairing_eq_one_iff hθ, hwi.trans (congrArg Arrow.mk h.2.2.2.1), eq_comm]
  exact Arrow.mk_inj _ _

/-- The source's setting: the same for the second coupon. -/
theorem exists_coupon_iff_lower [IsAlgClosed k] (hθ : TensorCat.IsPremodular k θ) [Simple j']
    (h : Y.IsHandleData θ e e' D D' P B) : ∃ w ∈ B.balls.graph.figure.2,
      ∀ g : 𝟙_ C ⟶ j ⊗ j', w.2 = Arrow.mk g ↔ g ≫ e'.hom ▷ j' ≫ ε_ j' (j'ᘁ : C) = 𝟙 (𝟙_ C) := by
  obtain ⟨w, hw, hwj, -⟩ := exists_coupon B 1 (ofSpace (pole true))
  refine ⟨w, hw, fun g => ?_⟩
  rw [CopairingTest.comp_pairing_eq_one_iff hθ, hwj.trans (congrArg Arrow.mk h.2.2.2.2), eq_comm]
  exact Arrow.mk_inj _ _

/-- Laws: the maps of the pieces are determined. -/
theorem eq_of_isHandleData (h : Y.IsHandleData θ e e' D D' P B)
    (h' : Y.IsHandleData θ e e' D D' P' B') :
    (∀ n u, spacePoint u ∈ equatorialAnnulus ε → P.circle n u = P'.circle n u) ∧
      (∀ n b, ∀ u ∈ polarCap ε b, P.cap n b u = P'.cap n b u) ∧
      ∀ s ∉ equators P.circle, P.rest s = P'.rest s := by
  have h1 : ∀ n u, spacePoint u ∈ equatorialAnnulus ε → P.circle n u = P'.circle n u := by
    refine fun n u hu => D.injective_incl ?_
    fin_cases n
    · exact (h.1 u hu).1.trans (h'.1 u hu).1.symm
    · exact (h.1 u hu).2.trans (h'.1 u hu).2.symm
  refine ⟨h1, fun n b u hu => D'.injective_incl ?_, fun s hs => D'.injective_incl ?_⟩
  · fin_cases n
    · exact (h.2.1 b u hu).1.trans (h'.2.1 b u hu).1.symm
    · exact (h.2.1 b u hu).2.trans (h'.2.1 b u hu).2.symm
  · refine (h.2.2.1 s hs).trans (h'.2.2.1 s fun hs' => hs ?_).symm
    obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.1 hs'
    refine mem_iUnion.2 ⟨n, u, hu, h1 n u ⟨sqLength_spacePoint u, ?_⟩⟩
    rw [show (spacePoint u).2.2 = 0 from hu, abs_zero]
    exact Y.collar.width.1

/-- Choices: the double of the cut sheet is unique, up to diffeomorphisms over the sheet. -/
theorem exists_diffeomorph (h : Y.IsHandleData θ e e' D D' P B)
    (h₁ : Y.IsHandleData θ e e' D D₁ P₁ B₁) : IsDiffeomorphicOver D' D₁ := by
  have hc : ∀ n u, |height u| < ε → P.circle n u = P₁.circle n u := fun n u hu => by
    have hu : spacePoint u ∈ equatorialAnnulus ε := ⟨sqLength_spacePoint u, hu⟩
    refine D.injective_incl ?_
    fin_cases n
    · exact (h.1 u hu).1.trans (h₁.1 u hu).1.symm
    · exact (h.1 u hu).2.trans (h₁.1 u hu).2.symm
  obtain ⟨g, ho, hr, hp, hm, hL⟩ := CutTwiceTest.exists_diffeomorph P P₁ hc
  refine ⟨g, ho, fun x => ?_, hm, hL⟩
  rcases P.toTwiceCut.pieces.cover x with ⟨s, hs, rfl⟩ | ⟨n, b, u, hu, rfl⟩
  · refine ⟨_, _, h.2.2.1 s hs, (congrArg D₁.incl (hr s hs)).trans (h₁.2.2.1 s fun hs' => hs ?_)⟩
    obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.1 hs'
    refine mem_iUnion.2 ⟨n, u, hu, hc n u ?_⟩
    rw [show height u = 0 from hu, abs_zero]
    exact Y.collar.width.1
  · have hg := congrArg D₁.incl (hp n b u hu)
    fin_cases n
    · exact ⟨_, _, (h.2.1 b u hu).1, hg.trans (h₁.2.1 b u hu).1⟩
    · exact ⟨_, _, (h.2.1 b u hu).2, hg.trans (h₁.2.1 b u hu).2⟩

/-- What fails: a first circle on the lower sheet. -/
theorem not_isHandleData_lower {u : S2} (hu : spacePoint u ∈ equatorialAnnulus ε)
    (h0 : (D.incl (P.circle 0 u)).2 < 0) : ¬ Y.IsHandleData θ e e' D D' P B := fun h => by
  rw [(h.1 u hu).1] at h0
  refine h0.not_ge (mul_nonneg ?_ (Real.sqrt_nonneg _))
  rw [Real.sign_one]
  exact zero_le_one

end Circle

section Interval

variable {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} {Y : IntervalCut X f ε M N U U' ψ ψ'} {e : U ≅ U'ᘁ}
  {D' D₁ : Double Y.sheet} {P P' : CapPairs D'.surface} {P₁ : CapPairs D₁.surface}
  {B : P.Filling k θ} {B' : P'.Filling k θ} {B₁ : P₁.Filling k θ}

/-- Values: at the poles of the hemispheres the double of the cut sheet has its marked points over
the new fields, coloured `U` and `U'`. -/
theorem exists_mark_cap_interval (h : Y.IsHandleData θ e D D' P B) (b : Bool) :
    ∃ m ∈ D'.surface.marks, m.pt = P.cap () b (ofSpace (pole b)) ∧
      (D'.incl m.pt).1 = Y.sheet.bdryPt (Y.bdryEquiv (Sum.inr b)) ∧
      m.colour = if b then U else U' := by
  have hp : spacePoint (ofSpace (pole b)) = pole b :=
    FurtherTheory.FRSGluing.spacePoint_ofSpace_of_sqLength (by cases b <;> simp [pole, sqLength])
  have hc := h.2.1 () b _ (ofSpace_pole_mem_polarCap Y.collar.width.1 b)
  simp only [hp, Double.over] at hc
  obtain ⟨m, hm, hi, -, hcol, -⟩ := D'.marks_bdry (Y.bdryEquiv (Sum.inr b))
  refine ⟨m, hm, D'.injective_incl (hi.trans (Eq.trans ?_ hc.symm)), congrArg Prod.fst hi, ?_⟩
  · rw [(Y.bdry_new b).1]
    cases b <;> simp [pole, side]
  · cases b
    · exact hcol.trans Y.lower_field.1
    · exact hcol.trans Y.upper_field.1

/-- Values: the ball has a coupon whose colour `λ̄` satisfies `λ ∘ λ̄ = 1`. -/
theorem exists_coupon_comp_pairing_interval (h : Y.IsHandleData θ e D D' P B)
    (h0 : TensorCat.ribbonScalarDim k θ U' ≠ 0) : ∃ w ∈ B.balls.graph.figure.2,
      ∃ g : 𝟙_ C ⟶ U ⊗ U', w.2 = Arrow.mk g ∧ g ≫ e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) = 𝟙 (𝟙_ C) := by
  obtain ⟨w, hw, hwi, -⟩ := exists_coupon B () (ofSpace (pole true))
  exact ⟨w, hw, _, hwi.trans (congrArg Arrow.mk (h.2.2.2 ())),
    CopairingTest.copairing_comp_pairing e h0⟩

/-- The source's setting: for simple labels of a premodular category, `λ̄` is the only morphism that
satisfies this, and the coupon has this colour. -/
theorem exists_coupon_iff_interval [IsAlgClosed k] (hθ : TensorCat.IsPremodular k θ) [Simple U']
    (h : Y.IsHandleData θ e D D' P B) : ∃ w ∈ B.balls.graph.figure.2,
      ∀ g : 𝟙_ C ⟶ U ⊗ U', w.2 = Arrow.mk g ↔ g ≫ e.hom ▷ U' ≫ ε_ U' (U'ᘁ : C) = 𝟙 (𝟙_ C) := by
  obtain ⟨w, hw, hwi, -⟩ := exists_coupon B () (ofSpace (pole true))
  refine ⟨w, hw, fun g => ?_⟩
  rw [CopairingTest.comp_pairing_eq_one_iff hθ, hwi.trans (congrArg Arrow.mk (h.2.2.2 ())), eq_comm]
  exact Arrow.mk_inj _ _

/-- Laws: the maps of the pieces are determined. -/
theorem eq_of_isHandleData_interval (h : Y.IsHandleData θ e D D' P B)
    (h' : Y.IsHandleData θ e D D' P' B') :
    (∀ n u, spacePoint u ∈ equatorialAnnulus ε → P.circle n u = P'.circle n u) ∧
      (∀ n b, ∀ u ∈ polarCap ε b, P.cap n b u = P'.cap n b u) ∧
      ∀ s ∉ equators P.circle, P.rest s = P'.rest s := by
  have h1 : ∀ n u, spacePoint u ∈ equatorialAnnulus ε → P.circle n u = P'.circle n u :=
    fun n u hu => D.injective_incl ((h.1 n u hu).trans (h'.1 n u hu).symm)
  refine ⟨h1, fun n b u hu => D'.injective_incl ((h.2.1 n b u hu).trans (h'.2.1 n b u hu).symm),
    fun s hs => D'.injective_incl ((h.2.2.1 s hs).trans (h'.2.2.1 s fun hs' => hs ?_).symm)⟩
  obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.1 hs'
  refine mem_iUnion.2 ⟨n, u, hu, h1 n u ⟨sqLength_spacePoint u, ?_⟩⟩
  rw [show (spacePoint u).2.2 = 0 from hu, abs_zero]
  exact Y.collar.width.1

/-- Choices: the double of the cut sheet is unique in the same sense. -/
theorem exists_diffeomorph_interval (h : Y.IsHandleData θ e D D' P B)
    (h₁ : Y.IsHandleData θ e D D₁ P₁ B₁) : IsDiffeomorphicOver D' D₁ := by
  have hc : ∀ n u, |height u| < ε → P.circle n u = P₁.circle n u := fun n u hu =>
    D.injective_incl ((h.1 n u ⟨sqLength_spacePoint u, hu⟩).trans
      (h₁.1 n u ⟨sqLength_spacePoint u, hu⟩).symm)
  obtain ⟨g, ho, hr, hp, hm, hL⟩ := CutTwiceTest.exists_diffeomorph P P₁ hc
  refine ⟨g, ho, fun x => ?_, hm, hL⟩
  rcases P.toTwiceCut.pieces.cover x with ⟨s, hs, rfl⟩ | ⟨n, b, u, hu, rfl⟩
  · refine ⟨_, _, h.2.2.1 s hs, (congrArg D₁.incl (hr s hs)).trans (h₁.2.2.1 s fun hs' => hs ?_)⟩
    obtain ⟨n, u, hu, rfl⟩ := mem_iUnion.1 hs'
    refine mem_iUnion.2 ⟨n, u, hu, hc n u ?_⟩
    rw [show height u = 0 from hu, abs_zero]
    exact Y.collar.width.1
  · exact ⟨_, _, h.2.1 n b u hu, (congrArg D₁.incl (hp n b u hu)).trans (h₁.2.1 n b u hu)⟩

/-- What fails: the front half of the circle on the lower sheet. -/
theorem not_isHandleData_lower_interval {u : S2} (hu : spacePoint u ∈ equatorialAnnulus ε)
    (hy : 0 < (spacePoint u).2.1) (h0 : (D.incl (P.circle () u)).2 < 0) :
    ¬ Y.IsHandleData θ e D D' P B := fun h => by
  rw [h.1 () u hu] at h0
  refine h0.not_ge (mul_nonneg ?_ (Real.sqrt_nonneg _))
  rw [Real.sign_of_pos hy]
  exact zero_le_one

end Interval

end Laws

end DefectTQFT.FRS.CutDoublesTest

namespace Supplements.CutDoublesTest

open CategoryTheory DGGPR DefectTQFT DefectTQFT.FRS MonoidalCategory FurtherNotions.SurfaceGluing

section Filling

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {ε : ℝ}

/-- The gluing cobordism is determined by the two cuts and the morphisms on the coupons. -/
theorem isDiffeomorphic_of_fillingCoupon {E S : DecoratedSurface C} {ι : Type} {U U' : ι → C}
    {P : CapPairs (E := E) (ε := ε) (U := U) (U' := U') S} {B B' : P.Filling k θ}
    {N N' : DecoratedCobordism S E} (h : ∀ i, fillingCoupon B i = fillingCoupon B' i)
    (hN : IsGluingCobordism P B N) (hN' : IsGluingCobordism P B' N') : N.IsDiffeomorphic N' := by
  have hB : IsOutwardArcBalls k θ P.sphere B.pairing B'.balls := by
    obtain ⟨hw, Ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := B'.isOutwardArcBalls
    refine ⟨hw, Ψ, h1, h2, h3, h4, h5, h6, h7, h8.trans (Set.ext fun w => exists_congr fun i => ?_)⟩
    rw [show copairing k θ (B'.pairing i) = copairing k θ (B.pairing i) from (h i).symm]
  exact CutTwiceTest.isDiffeomorphic (B := B) (B' := ⟨B.pairing, B'.balls, hB⟩) rfl hN hN'

variable [MonoidalPreadditive C] [MonoidalLinear k C] {A : C} [MonObj A] {X : WorldSheet k A}
  {D : Double X}

/-- Choices: the filling of the spheres does not matter.  The gluing cobordism is the same for all
handle data with the same cuts. -/
theorem isDiffeomorphic_of_isHandleData {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} {Y : CircleCut X f ε i j i' j' φ φ'}
    {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ} {D' : Double Y.sheet} {P : CapPairs D'.surface}
    {B B' : P.Filling k θ} {N N' : DecoratedCobordism D'.surface D.surface}
    (h : Y.IsHandleData θ e e' D D' P B) (h' : Y.IsHandleData θ e e' D D' P B')
    (hN : IsGluingCobordism P B N) (hN' : IsGluingCobordism P B' N') : N.IsDiffeomorphic N' :=
  isDiffeomorphic_of_fillingCoupon
    (Fin.forall_fin_two.2 ⟨h.2.2.2.1.trans h'.2.2.2.1.symm, h.2.2.2.2.trans h'.2.2.2.2.symm⟩) hN hN'

/-- Choices: the same for an interval. -/
theorem isDiffeomorphic_of_isHandleData_interval {f : ℝ × ℝ → X.carrier} {M M' : Mod C A}
    {U U' : C} {ψ : boundaryFields k M M' U} {ψ' : boundaryFields k M' M U'}
    {Y : IntervalCut X f ε M M' U U' ψ ψ'} {e : U ≅ U'ᘁ} {D' : Double Y.sheet}
    {P : CapPairs D'.surface} {B B' : P.Filling k θ}
    {N N' : DecoratedCobordism D'.surface D.surface} (h : Y.IsHandleData θ e D D' P B)
    (h' : Y.IsHandleData θ e D D' P B') (hN : IsGluingCobordism P B N)
    (hN' : IsGluingCobordism P B' N') : N.IsDiffeomorphic N' :=
  isDiffeomorphic_of_fillingCoupon (fun i => (h.2.2.2 i).trans (h'.2.2.2 i).symm) hN hN'

end Filling

section Framings

open AlgebraicTopology SymmetrySanity
open scoped ContDiff Manifold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {D D' : Double X}

/-- The double `D'` is `D` with other framings: a diffeomorphism that commutes with the maps to
`X × ℝ` keeps the orientation, the Lagrangian subspace, and the marked points with their signs and
colours. -/
def DiffersByFramings (D D' : Double X) : Prop :=
  ∃ g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier,
    (∀ s, D'.incl (g s) = D.incl s) ∧
    D.surface.surface.orientation.Preserves D'.surface.surface.orientation g ∧
    D'.surface.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) =
      D.surface.lagrangian ∧
    ∀ s ε V, (∃ m ∈ D'.surface.marks, m.pt = g s ∧ m.positive = ε ∧ m.colour = V) ↔
      ∃ m ∈ D.surface.marks, m.pt = s ∧ m.positive = ε ∧ m.colour = V

/-- Doubles with the same equation have the same marked points, with the same colours. -/
theorem exists_mark_of_height_eq (h : D'.height = D.height) {m : MarkedPoint C D.surface.surface}
    (hm : m ∈ D.surface.marks) : ∃ m' ∈ D'.surface.marks, D'.incl m'.pt = D.incl m.pt ∧
      m'.positive = m.positive ∧ m'.colour = m.colour := by
  have key {m₁} (h₁ : m₁ ∈ D.surface.marks) (e : D.incl m₁.pt = D.incl m.pt) : m₁ = m :=
    D.surface.injOn_pt h₁ hm (D.injective_incl e)
  rcases D.marks_over m hm with ⟨b, hb⟩ | ⟨b, hb⟩
  · obtain ⟨a, ha⟩ : ∃ a : Bool, D.incl m.pt =
        (X.bulkPt b, (if a then 1 else -1) * √(D.height (X.bulkPt b))) := by
      rcases abs_choice (D.incl m.pt).2 with h | h
      · exact ⟨true, Prod.ext hb.symm (by simp [hb, ← D.incl_level, Real.sqrt_sq_eq_abs, h])⟩
      · exact ⟨false, Prod.ext hb.symm (by simp [hb, ← D.incl_level, Real.sqrt_sq_eq_abs, h])⟩
    obtain ⟨m₁, h₁, hi₁, hp₁, hc₁, -⟩ := D.marks_bulk b a
    obtain ⟨m₂, h₂, hi₂, hp₂, hc₂, -⟩ := D'.marks_bulk b a
    obtain rfl := key h₁ (hi₁.trans ha.symm)
    exact ⟨m₂, h₂, by rw [hi₂, h, hi₁], hp₂.trans hp₁.symm, hc₂.trans hc₁.symm⟩
  · obtain ⟨m₁, h₁, hi₁, hp₁, hc₁, -⟩ := D.marks_bdry b
    obtain ⟨m₂, h₂, hi₂, hp₂, hc₂, -⟩ := D'.marks_bdry b
    have h0 := D.incl_level m₁.pt
    rw [hi₁, hb, ← D.incl_level, zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff] at h0
    obtain rfl := key h₁ (hi₁.trans (Prod.ext hb h0.symm))
    exact ⟨m₂, h₂, hi₂.trans hi₁.symm, hp₂.trans hp₁.symm, hc₂.trans hc₁.symm⟩

/-- Doubles with the same equation differ by their framings only. -/
theorem differsByFramings (h : D'.height = D.height) : DiffersByFramings D D' := by
  obtain ⟨g, hg, hi⟩ := Double.exists_isLift (D := D) (D' := D') (f := idIso X) (r := 1)
    (Φ := Diffeomorph.refl _ _ _) (fun _ => one_pos) (fun p => by simp [idIso])
    fun x => by simp [idIso, h]
  refine ⟨g, hi, hg.1, Double.map_lagrangian hg, fun s ε V => ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm, hs, rfl, rfl⟩
    obtain ⟨m', hm', e, h1, h2⟩ := exists_mark_of_height_eq h.symm hm
    exact ⟨m', hm', D.injective_incl (by rw [e, hs, hi]; rfl), h1, h2⟩
  · rintro ⟨m, hm, rfl, rfl, rfl⟩
    obtain ⟨m', hm', e, h1, h2⟩ := exists_mark_of_height_eq h hm
    exact ⟨m', hm', D'.injective_incl (e.trans (hi _).symm), h1, h2⟩

end Framings

section Choice

open DefectTQFT.FRS.CutDoublesTest (exists_isHandleData_circle exists_isHandleData_interval)
open SymmetrySanity (idIso)

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {ε : ℝ} {θ : 𝟭 C ≅ 𝟭 C}
  {d : k} (Z : RTTheory k θ d)

/-- The doubles `D` and `D'` of a sheet differ by the lift of an automorphism of the sheet that is
isotopic to the identity, and in `Z` the operator of this lift carries correlators to
correlators. -/
def CarriesCorrelators (D D' : Double X) : Prop :=
  ∃ (r : WorldSheet.Iso X X) (g : _) (T : Z.obj D.surface ⟶ Z.obj D'.surface),
    (idIso X).IsIsotopic r ∧ D.IsLift D' r g ∧ IsCylinderOperator Z.map g T ∧
      ∀ x, IsCorrelator Z D x → IsCorrelator Z D' (T x)

/-- Any two doubles of a sheet differ by such a lift. -/
theorem carriesCorrelators (D D' : Double X) : CarriesCorrelators Z D D' := by
  obtain ⟨F, g, T, h0, hF, hg, hT⟩ := exists_isCylinderOperator (map := Z.map) D D' (idIso X)
  exact ⟨F 1, g, T, ⟨F, h0, rfl, hF⟩, hg, hT,
    fun x hx => isCorrelator_of_isCylinderOperator Z.isGraphTQFT.1 hg hT hx⟩

/-- Choices: every double `E` of the cut sheet may be used.  The double `D'` of the data is `E` with
other framings, and the lift of an automorphism of the cut sheet that is isotopic to the identity
carries the correlators of `E` to those of `D'`. -/
theorem exists_isHandleData_isCorrelator {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C}
    {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} (Y : CircleCut X f ε i j i' j' φ φ')
    (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) (D : Double X) (E : Double Y.sheet) :
    ∃ D' P B, Y.IsHandleData θ e e' D D' P B ∧ DiffersByFramings E D' ∧
      CarriesCorrelators Z E D' :=
  have ⟨D', P, B, h, hE⟩ := exists_isHandleData_circle Y θ e e' D E
  ⟨D', P, B, h, differsByFramings hE, carriesCorrelators Z E D'⟩

/-- Choices: the same for an interval. -/
theorem exists_isHandleData_isCorrelator_interval {f : ℝ × ℝ → X.carrier} {M N : Mod C A}
    {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
    (Y : IntervalCut X f ε M N U U' ψ ψ') (e : U ≅ U'ᘁ) (D : Double X) (E : Double Y.sheet) :
    ∃ D' P B, Y.IsHandleData θ e D D' P B ∧ DiffersByFramings E D' ∧ CarriesCorrelators Z E D' :=
  have ⟨D', P, B, h, hE⟩ := exists_isHandleData_interval Y θ e D E
  ⟨D', P, B, h, differsByFramings hE, carriesCorrelators Z E D'⟩

end Choice

end Supplements.CutDoublesTest

end

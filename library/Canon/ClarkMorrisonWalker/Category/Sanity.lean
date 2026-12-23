/-
Tests for the category of disoriented cobordisms modulo the local relations.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.ClarkMorrisonWalker.Smoothing.Sanity
import Canon.ClarkMorrisonWalker.Surface.Sanity
import Canon.Lemmas.ClarkMorrisonWalker.BesideSurface
import Canon.Lemmas.ClarkMorrisonWalker.CircleClassification
import Canon.Lemmas.ClarkMorrisonWalker.CircleMorphisms
import Canon.Lemmas.ClarkMorrisonWalker.ClosedSpan
import Canon.Lemmas.ClarkMorrisonWalker.ClosedValue
import Canon.Lemmas.ClarkMorrisonWalker.ColourSum
import Canon.Lemmas.ClarkMorrisonWalker.ConnectedSurfaces
import Canon.Lemmas.ClarkMorrisonWalker.CurlMerge
import Canon.Lemmas.ClarkMorrisonWalker.DegreePart
import Canon.Lemmas.ClarkMorrisonWalker.DeloopBeside
import Canon.Lemmas.ClarkMorrisonWalker.Delooping
import Canon.Lemmas.ClarkMorrisonWalker.DiscClosing
import Canon.Lemmas.ClarkMorrisonWalker.DisorientationChange
import Canon.Lemmas.ClarkMorrisonWalker.Discs
import Canon.Lemmas.ClarkMorrisonWalker.DisorientationNumber
import Canon.Lemmas.ClarkMorrisonWalker.DotReplacement
import Canon.Lemmas.ClarkMorrisonWalker.DotSeparation
import Canon.Lemmas.ClarkMorrisonWalker.Halves
import Canon.Lemmas.ClarkMorrisonWalker.Handle
import Canon.Lemmas.ClarkMorrisonWalker.HalvedHandles
import Canon.Lemmas.ClarkMorrisonWalker.RegionCutting
import Canon.Lemmas.ClarkMorrisonWalker.SeamParity
import Canon.Lemmas.ClarkMorrisonWalker.SplitSlide
import Canon.Lemmas.ClarkMorrisonWalker.UncolourableSurfaces
import Canon.Lemmas.ClarkMorrisonWalker.WindingObstruction
import Canon.Lemmas.FurtherTheory.UnevaluatedGenusThree.ClosedDegrees
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.AlternatingCobordisms
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.ClosedTangles
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.DotCrossing
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.SeamReversal
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.TangleSaddles
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.TorusSeams
import Mathlib.Tactic

/-!
# Tests for the local relations and the linear category

Each relation holds in the category wherever its ball lies, with the coefficients `i`, `-i` and `-1`
at `ω = i`; a dot crosses every seam of a surface at the price that is listed for a small one.
Khovanov's evaluation, twisted by the heights of the regions along the fringes, kills every
relation, which fixes signs and exponents.  Each relation is homogeneous and degrees add under
composition, so a morphism is in one way a sum of parts of single degrees.  A seam formed by gluing
keeps the fringe.  Over the Gaussian integers the empty surface and the dotted sphere are not killed
by `1 + i`, so the parameter is not forgotten.  An evaluation in which a dot squares to `t` kills
every relation but that of two dots, a disc and a dotted disc are independent, and the four tube
relation follows.  In characteristic seventeen at `ω = 1` every non-zero scalar multiple of the
empty surface is non-zero.  At `ω = i` over the Gaussian integers this holds too, so do the
classifications of the connected surfaces that vanish, and fringes that wind around a circle are an
obstruction to removing them.  Without the relation of two dots they are the relations of Clark,
Morrison and Walker before genus three is evaluated, under which all of their Lemma 2.1 (1) and (2)
holds and circles deloop; with it, which says that closed surfaces vanish unless their degree is
zero, oriented circles give back the original theory tensored with the Gaussian integers.

The surfaces that respect the directions of the disc give the category of smoothings in the disc:
its circles are classified by their disorientation numbers, signs included, between smoothings of
link diagrams it has the same morphisms, and its alternately oriented circles are the original
theory.  Tangles with boundary points have such a category too, which is this one if there are no
boundary points.

Seams can be exchanged for others by moves of the fringes exactly if their classes in the cohomology
of the surface relative to its boundary agree.
-/

namespace ClarkMorrisonWalker.CategoryTest

open CategoryTheory Sum LocalPicture

open scoped Classical in
/-- The height of a region above the outer boundary: one more where a fringe points in. -/
noncomputable def height {M : DisorientedSmoothing}
    (Y : DisorientedSurface M DisorientedSmoothing.empty) (r : Y.Region) : ℤ :=
  (if ∃ z, Y.regionOf (inr (inr (z, true))) = r then 1 else 0) -
    if ∃ c z, Y.regionOf (inr (inr (z, true))) = Y.regionOf (inl c) then 1 else 0

open scoped Classical in
/-- Khovanov's value of a picture whose circles are capped by discs with `d` dots, each sphere
needing one dot, times `ω` to the Euler characteristic less twice the dots of each region, weighted
by its height. -/
noncomputable def value {R : Type} [CommRing R] (ω : Rˣ) {M : DisorientedSmoothing}
    (d : M.Circle → ℕ) (Y : DisorientedSurface M DisorientedSmoothing.empty) : R :=
  if (if IsEmpty Y.Seam then
      ∀ r, Y.dots r + ∑ᶠ c, (if Y.regionOf (inl c) = r then d c else 0) = 1
    else ∑ᶠ r, Y.dots r + ∑ᶠ c, d c = Nat.card M.Circle)
  then ((ω ^ ∑ᶠ r, height Y r * (Y.euler r - 2 * (Y.dots r : ℤ)) : Rˣ) : R) else 0

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The value of a disc with a small seam and dots. -/
theorem value_seamDisc (b : Bool) (e : Bool → ℕ) (d : Unit → ℕ) :
    value ω (M := DisorientedSmoothing.ofCircles Unit) d ((seamDisc b).withDots e) =
      if e true + e false + d () = 1 then
        ((ω ^ (if b then 1 - 2 * (e true : ℤ) else 2 * (e true : ℤ) - 1) : Rˣ) : R) else 0 := by
  classical
  cases b <;>
    simp [value, height, seamDisc, seamDiscPiece, DisorientedSurface.withDots,
      finsum_eq_sum_of_fintype, DisorientedSmoothing.ofCircles]

/-- The values of the two seam pictures on four marks. -/
theorem value_twoSeams (d : fourMarks.Circle → ℕ) :
    value ω d facingSeams = (ω : R) ∧ value ω d turnedSeams = ((ω ^ (2 : ℤ) : Rˣ) : R) := by
  classical
  constructor <;>
    simp [value, height, facingSeams, turnedSeams, twoSeams, twoSeamPiece, finsum_eq_sum_of_fintype]
  exact congrArg _ (by decide)

/-- The values of spheres, the empty picture, discs and the tube. -/
theorem value_pictures (e : ℕ) (f : Bool → ℕ) (d₀ : PEmpty → ℕ) (d₁ : Unit → ℕ) (d₂ : Bool → ℕ) :
    value ω (M := DisorientedSmoothing.empty) d₀ (sphere.withDots fun _ => e) =
        (if e = 1 then 1 else 0) ∧
      value ω (M := DisorientedSmoothing.empty) d₀
        (DisorientedSurface.product DisorientedSmoothing.empty) = 1 ∧
      value ω (M := DisorientedSmoothing.ofCircles Unit) d₁ (disc.withDots fun _ => e) =
        (if e + d₁ () = 1 then 1 else 0) ∧
      value ω (M := DisorientedSmoothing.ofCircles Bool) d₂ (discPair.withDots f) =
        (if f true + d₂ true = 1 ∧ f false + d₂ false = 1 then 1 else 0) ∧
      value ω (M := DisorientedSmoothing.ofCircles Bool) d₂ tube =
        (if d₂ true + d₂ false = 1 then 1 else 0) := by
  classical
  have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Region :=
    inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
  have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Seam :=
    inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))
  have hE : IsEmpty PEmpty.{1} := inferInstance
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [value, height, sphere, hE, DisorientedSurface.withDots, DisorientedSmoothing.empty,
      DisorientedSmoothing.ofCircles, finsum_eq_sum_of_fintype]
  · unfold value
    rw [if_pos, finsum_of_isEmpty, zpow_zero, Units.val_one]
    rw [if_pos this]
    exact fun r => isEmptyElim r
  · simp [value, height, disc, discs, hE, DisorientedSurface.withDots,
      DisorientedSmoothing.ofCircles, circlePiece, finsum_eq_sum_of_fintype]
  · simp [value, height, discPair, discs, hE, DisorientedSurface.withDots,
      DisorientedSmoothing.ofCircles, circlePiece, finsum_eq_sum_of_fintype, Bool.forall_bool,
      and_comm]
  · simp [value, height, tube, hE, DisorientedSmoothing.ofCircles, finsum_eq_sum_of_fintype]

/-- The relations are consistent with Khovanov's evaluation twisted by the heights along the
fringes: every relation has value zero, whatever dotted discs cap it. -/
theorem localRelations_evaluate {r : LocalCombination R} (hr : r ∈ localRelations R ω)
    (d : r.1.Circle → ℕ) : (r.2.sum fun Y a => a * value ω d Y) = 0 := by
  classical
  have hsub : ∀ {M : DisorientedSmoothing} (e : M.Circle → ℕ)
      (u v : DisorientedSurface M DisorientedSmoothing.empty →₀ R),
      ((u - v).sum fun Y a => a * value ω e Y) =
        (u.sum fun Y a => a * value ω e Y) - v.sum fun Y a => a * value ω e Y :=
    fun _ _ _ => Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _
  have one : ∀ {M : DisorientedSmoothing} (e : M.Circle → ℕ)
      (Y : DisorientedSurface M DisorientedSmoothing.empty) (a : R),
      ((Finsupp.single Y a).sum fun Y a => a * value ω e Y) = a * value ω e Y :=
    fun _ _ _ => Finsupp.sum_single_index (zero_mul _)
  have hs : ∀ b e, value ω (M := DisorientedSmoothing.ofCircles Unit) e (seamDisc b) =
      value ω (M := DisorientedSmoothing.ofCircles Unit) e ((seamDisc b).withDots fun _ => 0) :=
    fun _ _ => rfl
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hsub, one]
  · rw [show value ω d sphere = _ from (value_pictures 0 0 d (fun _ => 0) fun _ => 0).1]
    simp
  · rw [(value_pictures 1 0 d (fun _ => 0) fun _ => 0).1,
      (value_pictures 0 0 d (fun _ => 0) fun _ => 0).2.1]
    simp
  · rw [(value_pictures 2 0 PEmpty.elim d fun _ => 0).2.2.1, if_neg (by omega), mul_zero]
  · erw [(value_pictures 0 _ PEmpty.elim (fun _ => 0) d).2.2.2.1,
      (value_pictures 0 _ PEmpty.elim (fun _ => 0) d).2.2.2.1,
      (value_pictures 0 0 PEmpty.elim (fun _ => 0) d).2.2.2.2]
    rcases d true with _ | _ | a <;> rcases d false with _ | _ | b <;> norm_num
    intro h
    omega
  · erw [hs, value_seamDisc true _ d,
      show value ω d disc = _ from (value_pictures 0 0 PEmpty.elim d fun _ => 0).2.2.1]
    simp
  · erw [hs, value_seamDisc false _ d,
      show value ω d disc = _ from (value_pictures 0 0 PEmpty.elim d fun _ => 0).2.2.1]
    simp
  · rw [(value_twoSeams d).1, (value_twoSeams d).2]
    simp [zpow_ofNat, pow_two, ← mul_assoc]
  · erw [value_seamDisc true _ d, value_seamDisc true _ d]
    simp [pow_two, mul_assoc]
  · erw [value_seamDisc false _ d, value_seamDisc false _ d]
    simp [pow_two, mul_assoc]

/-- A relation holds wherever its ball lies. -/
theorem map_glueRelation (T : DisorientedSmoothing) {r : LocalCombination R}
    (hr : r ∈ localRelations R ω) : (DisCob.classFunctor R ω).map (glueRelation T r) = 0 := by
  rw [← Functor.map_zero (DisCob.classFunctor R ω)]
  apply CategoryTheory.Quotient.sound
  show glueRelation T r - 0 ∈ _
  rw [sub_zero]
  exact Submodule.subset_span ⟨r, hr, T, 𝟙 _, 𝟙 _, by simp⟩

/-- The class of a combination of pictures in their balls. -/
theorem map_glue_sub (T : DisorientedSmoothing) {M : DisorientedSmoothing}
    (P Q : DisorientedSurface M DisorientedSmoothing.empty) (a : R) :
    (DisCob.classFunctor R ω).map (glueRelation T ⟨M, Finsupp.single P 1 - Finsupp.single Q a⟩) =
      DisCob.ofSurface (P.insertPicture T) - a • DisCob.ofSurface (Q.insertPicture T) := by
  have h : glueRelation T (⟨M, Finsupp.single P 1 - Finsupp.single Q a⟩ : LocalCombination R) =
      Finsupp.single (DisorientedCobordism.mk (P.insertPicture T)) (1 : R) -
        a • Finsupp.single (DisorientedCobordism.mk (Q.insertPicture T)) (1 : R) := by
    simp only [glueRelation, sub_eq_add_neg, Finsupp.smul_single', mul_one, ← Finsupp.single_neg]
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    rfl
  rw [h]
  erw [(DisCob.classFunctor R ω).map_sub]
  refine congrArg₂ (· - ·) rfl ?_
  rfl

/-- A seamless sphere vanishes. -/
theorem sphere_eq_zero (T : DisorientedSmoothing) :
    (DisCob.ofSurface (sphere.insertPicture T) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of T) = 0 := by
  have h : glueRelation T (⟨DisorientedSmoothing.empty, Finsupp.single sphere 1⟩ :
      LocalCombination R) = Finsupp.single (DisorientedCobordism.mk (sphere.insertPicture T)) 1 :=
    Finsupp.mapDomain_single
  have := map_glueRelation (R := R) (ω := ω) T
    (r := ⟨_, Finsupp.single sphere 1⟩) (Set.mem_insert _ _)
  rwa [h] at this

/-- A seamless sphere with one dot can be deleted. -/
theorem dotted_sphere_eq (T : DisorientedSmoothing) :
    (DisCob.ofSurface ((sphere.withDots fun _ => 1).insertPicture T) :
        (DisCob.of _ : DisCob R ω) ⟶ DisCob.of T) =
      DisCob.ofSurface ((DisorientedSurface.product _).insertPicture T) := by
  have := map_glue_sub (ω := ω) T (sphere.withDots fun _ => 1) (DisorientedSurface.product _)
    (1 : R)
  rw [map_glueRelation T (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), one_smul] at this
  exact sub_eq_zero.1 this.symm

/-- At `ω = i` a seam circle costs `i` with the fringe inwards and `-i` outwards. -/
theorem seamDisc_eq (T : DisorientedSmoothing) :
    (DisCob.ofSurface ((seamDisc true).insertPicture T) :
        (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of T) =
        (⟨0, 1⟩ : GaussianInt) • DisCob.ofSurface (disc.insertPicture T) ∧
      (DisCob.ofSurface ((seamDisc false).insertPicture T) :
        (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of T) =
        (⟨0, -1⟩ : GaussianInt) • DisCob.ofSurface (disc.insertPicture T) := by
  constructor
  · have := map_glue_sub (ω := gaussianI) T (seamDisc true) disc ((gaussianI : GaussianInt))
    rw [map_glueRelation T (by simp [localRelations])] at this
    exact sub_eq_zero.1 this.symm
  · have := map_glue_sub (ω := gaussianI) T (seamDisc false) disc
      (((gaussianI⁻¹ : GaussianIntˣ) : GaussianInt))
    rw [map_glueRelation T (by simp [localRelations])] at this
    exact sub_eq_zero.1 this.symm

/-- At `ω = i` facing seams are `-i` times their reconnection. -/
theorem facingSeams_eq (T : DisorientedSmoothing) :
    (DisCob.ofSurface (facingSeams.insertPicture T) :
        (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of T) =
      (⟨0, -1⟩ : GaussianInt) • DisCob.ofSurface (turnedSeams.insertPicture T) := by
  have := map_glue_sub (ω := gaussianI) T facingSeams turnedSeams
    (((gaussianI⁻¹ : GaussianIntˣ) : GaussianInt))
  rw [map_glueRelation T (by simp [localRelations])] at this
  exact sub_eq_zero.1 this.symm

/-- At `ω = i` a dot changes the sign when it crosses a seam. -/
theorem dotSlide_eq (T : DisorientedSmoothing) :
    (DisCob.ofSurface
          (((seamDisc true).withDots fun r : Bool => if r then 1 else 0).insertPicture T) :
        (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of T) =
      (-1 : GaussianInt) • DisCob.ofSurface
        (((seamDisc true).withDots fun r : Bool => if r then 0 else 1).insertPicture T) := by
  have := map_glue_sub (ω := gaussianI) T
    ((seamDisc true).withDots fun r : Bool => if r then 1 else 0)
    ((seamDisc true).withDots fun r : Bool => if r then 0 else 1)
    (((gaussianI⁻¹ : GaussianIntˣ) : GaussianInt) ^ 2)
  rw [map_glueRelation T (by simp [localRelations])] at this
  have hi : (((gaussianI⁻¹ : GaussianIntˣ) : GaussianInt) ^ 2) = -1 := by decide
  rw [hi] at this
  exact sub_eq_zero.1 this.symm

/-- A sphere with a dot has degree zero, a sphere degree two. -/
theorem degree_sphere :
    (DisorientedCobordism.mk sphere).degree = 2 ∧
      (DisorientedCobordism.mk (sphere.withDots fun _ => 1)).degree = 0 := by
  have h : sphere.eulerChar = 2 := by
    rw [DisorientedSurface.eulerChar, Nat.card_eq_zero.2 (.inl inferInstance)]
    simp [sphere, finsum_eq_sum_of_fintype]
  constructor <;> show DisorientedSurface.degree _ = _ <;> rw [DisorientedSurface.degree]
  · rw [h]
    simp [sphere, finsum_eq_sum_of_fintype]
  · show sphere.eulerChar - _ = _
    rw [h]
    simp [sphere, DisorientedSurface.withDots, finsum_eq_sum_of_fintype]

/-- Identities have degree zero and degrees add when cobordisms are composed. -/
theorem degree_category {S T U : DisorientedSmoothing} (f : S ⟶ T) (g : T ⟶ U) :
    DisorientedCobordism.degree (𝟙 S) = 0 ∧
      DisorientedCobordism.degree (f ≫ g) =
        DisorientedCobordism.degree f + DisorientedCobordism.degree g := by
  refine ⟨?_, Discs.degree_comp f g⟩
  show DisorientedSurface.degree _ = 0
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar_product]
  show (0 : ℤ) - 2 * ∑ᶠ _r : (DisorientedSurface.product S).Region, ((0 : ℕ) : ℤ) = 0
  simp

/-- The identity has degree zero. -/
theorem id_mem_ofDegree_zero :
    𝟙 (DisCob.of (DisorientedSmoothing.empty) : DisCob R ω) ∈
      DisCob.ofDegree R ω 0 DisorientedSmoothing.empty DisorientedSmoothing.empty := by
  refine Submodule.subset_span ⟨DisorientedCobordism.mk (DisorientedSurface.product _), ?_,
    DisCob.ofSurface_product.symm⟩
  show DisorientedSurface.degree _ = 0
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar,
    Nat.card_eq_zero.2 (.inl inferInstance)]
  have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Region :=
    inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
  rw [finsum_of_isEmpty, finsum_of_isEmpty]
  simp

/-- The empty surface is of no other degree. -/
theorem id_notMem_ofDegree {n : ℤ} (hn : n ≠ 0) :
    𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob (ZMod 2) 1) ∉
      DisCob.ofDegree (ZMod 2) 1 n DisorientedSmoothing.empty DisorientedSmoothing.empty :=
  DisCob.id_empty_notMem_ofDegree 1 hn

/-- A disc on a circle has degree one, one with a dot degree minus one, and neither the other. -/
theorem cupClass_degrees :
    (Discs.cupClass 0 : (DisCob.of DisorientedSmoothing.empty : DisCob (ZMod 2) 1) ⟶ _) ∈
        DisCob.ofDegree (ZMod 2) 1 1 DisorientedSmoothing.empty Discs.circle ∧
      (Discs.cupClass 1 : (DisCob.of DisorientedSmoothing.empty : DisCob (ZMod 2) 1) ⟶ _) ∈
        DisCob.ofDegree (ZMod 2) 1 (-1) DisorientedSmoothing.empty Discs.circle ∧
      (Discs.cupClass 0 : (DisCob.of DisorientedSmoothing.empty : DisCob (ZMod 2) 1) ⟶ _) ∉
        DisCob.ofDegree (ZMod 2) 1 (-1) DisorientedSmoothing.empty Discs.circle := by
  refine ⟨?_, ?_, Discs.cupClass_notMem zero_le_one (by norm_num)⟩
  · exact (show (1 : ℤ) - 2 * ((0 : ℕ) : ℤ) = 1 by norm_num) ▸
      Discs.cupClass_mem (R := ZMod 2) (ω := 1) 0
  · exact (show (1 : ℤ) - 2 * ((1 : ℕ) : ℤ) = -1 by norm_num) ▸
      Discs.cupClass_mem (R := ZMod 2) (ω := 1) 1

/-- Classes compose as the surfaces are glued, and the product is the identity. -/
theorem ofSurface_comp_product (S : DisorientedSmoothing)
    (Y : DisorientedSurface S S) :
    (DisCob.ofSurface Y : (DisCob.of S : DisCob R ω) ⟶ DisCob.of S) ≫
      DisCob.ofSurface (DisorientedSurface.product S) = DisCob.ofSurface Y := by
  rw [DisCob.ofSurface_product, Category.comp_id]

/-- The unit `i` squares to `-1` and is `i`, not `-i`. -/
theorem gaussianI_sq :
    (gaussianI : GaussianInt) ^ 2 = -1 ∧ (gaussianI : GaussianInt).im = 1 ∧
      ((gaussianI⁻¹ : GaussianIntˣ) : GaussianInt) = ⟨0, -1⟩ := by decide

/-- The unit `i` is Mathlib's square root of `-1` in the Gaussian integers. -/
theorem coe_gaussianI : (gaussianI : GaussianInt) = Zsqrtd.sqrtd :=
  rfl

/-- A relation put anywhere is equal to zero modulo the relations. -/
theorem relationRel_glue {ω : Rˣ} {r : LocalCombination R} (hr : r ∈ localRelations R ω)
    (T : DisorientedSmoothing) {X Y : Free R DisorientedSmoothing}
    (f : X ⟶ Free.of R (T.disjointUnion r.1)) (g : Free.of R T ⟶ Y) :
    relationRel ω (f ≫ glueRelation T r ≫ g) 0 := by
  show _ - 0 ∈ _
  rw [sub_zero]
  exact Submodule.subset_span ⟨r, hr, T, f, g, rfl⟩

/-- Being equal modulo the relations is the least linear congruence in which every relation in
every ball is zero. -/
theorem relationRel_least {ω : Rˣ} (N : ∀ X Y : Free R DisorientedSmoothing, Submodule R (X ⟶ Y))
    (hl : ∀ {X Y Z : Free R DisorientedSmoothing} (f : X ⟶ Y) {z : Y ⟶ Z},
      z ∈ N Y Z → f ≫ z ∈ N X Z)
    (hr : ∀ {X Y Z : Free R DisorientedSmoothing} {z : X ⟶ Y},
      z ∈ N X Y → ∀ g : Y ⟶ Z, z ≫ g ∈ N X Z)
    (hrel : ∀ T, ∀ r ∈ localRelations R ω, glueRelation T r ∈ N _ _)
    {X Y : Free R DisorientedSmoothing} {f g : X ⟶ Y} (h : relationRel ω f g) :
    f - g ∈ N X Y := by
  refine Submodule.span_le.2 ?_ h
  rintro z ⟨r, hmem, T, a, b, rfl⟩
  exact hl a (hr (hrel T r hmem) b)

/-- Two dots and three generate one congruence: with a disc with three dots in place of the disc
with two, what vanishes is unchanged, for every ring and unit. -/
theorem relationRel_iff_threeDots (ω : Rˣ) {X Y : Free R DisorientedSmoothing} (f g : X ⟶ Y) :
    relationRel ω f g ↔ f - g ∈ relationSpan
      {r | (r ∈ localRelations R ω ∧ r ≠ ⟨DisorientedSmoothing.ofCircles Unit,
          Finsupp.single (disc.withDots fun _ => 2) 1⟩) ∨
        r = ⟨DisorientedSmoothing.ofCircles Unit, Finsupp.single (disc.withDots fun _ => 3) 1⟩}
      X Y := by
  exact (iff_of_eq (congrArg (f - g ∈ ·) (DotReplacement.relationSpan_eq (L := localRelations R ω)
    (by simp [localRelations]) (by simp [localRelations]) (by simp [localRelations])
    (fun _ => Iff.rfl) X Y))).symm

/-- Modulo the relations the empty surface is not zero. -/
theorem not_relationRel_id_zero :
    ¬ relationRel (1 : (ZMod 2)ˣ) (𝟙 (Free.of (ZMod 2) DisorientedSmoothing.empty))
      0 := by
  intro h
  refine DisCob.id_empty_ne_zero (R := ZMod 2) 1 ?_
  have h' := CategoryTheory.Quotient.sound (relationRel (1 : (ZMod 2)ˣ)) h
  exact ((DisCob.classFunctor (ZMod 2) 1).map_id _).symm.trans
    (h'.trans ((DisCob.classFunctor (ZMod 2) 1).map_zero _ _))

/-- A disc glued on a disc is a sphere with the dots of both. -/
theorem cup_comp_cap (d e : ℕ) :
    CategoryStruct.comp (obj := DisorientedSmoothing) (DisorientedCobordism.mk (Discs.cup d))
        (DisorientedCobordism.mk (Discs.cap e)) =
      DisorientedCobordism.mk (sphere.withDots fun _ => d + e) := by
  apply Quotient.sound
  let Y := (Discs.cup d).comp (Discs.cap e)
  have hR : ∀ x : Y.Region, x = Quot.mk _ (inl ()) := fun x => Quot.inductionOn x fun r => by
    rcases r with r | r
    · rfl
    · exact (Quot.sound (.inl ⟨(), rfl, rfl⟩)).symm
  have hZ : IsEmpty Y.Seam := ⟨fun z => Quot.inductionOn z fun z => z.elim PEmpty.elim PEmpty.elim⟩
  have hf : ∀ {M : Type} [AddCommMonoid M] (f : (Discs.cup d).Region ⊕ (Discs.cap e).Region → M)
      (x : Y.Region), fiberSum f (Quot.mk _) x = f (inl ()) + f (inr ()) := by
    intro M _ f x
    classical
    have : ∀ a, (Quot.mk _ a : Y.Region) = x := fun a => (hR _).trans (hR x).symm
    simp only [fiberSum, if_pos (this _)]
    let g : Unit ⊕ Unit → M := f
    show ∑ᶠ a : Unit ⊕ Unit, g a = g (inl ()) + g (inr ())
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp
  refine ⟨@Equiv.equivOfIsEmpty Y.Seam PEmpty hZ _,
    ⟨fun _ => (), fun _ => Quot.mk _ (inl ()), fun x => (hR x).symm, fun _ => rfl⟩,
    fun m => isEmptyElim m, fun _ => rfl, fun x => ?_, fun x =>
      ((hf (Sum.elim (Discs.cup d).dots (Discs.cap e).dots) x).trans rfl).symm⟩
  show (2 : ℤ) = fiberSum (Sum.elim _ _) (Quot.mk _) x - fiberSum (fun _ => (1 : ℤ)) _ x
  have h0 : ∀ (g : Discs.circle.Source × Bool → Y.Region),
      fiberSum (fun _ => (1 : ℤ)) g x = 0 := fun g =>
    finsum_eq_zero_of_forall_eq_zero fun a => a.1.elim
  erw [hf, h0, sub_zero]
  rfl

/-- Two halves glued along their marks are a sphere whose closed seam keeps their fringe, which is
another cobordism than the sphere with the opposite fringe. -/
theorem comp_fringe :
    CategoryStruct.comp (obj := DisorientedSmoothing)
        (DisorientedCobordism.mk (Halves.lower fun b => if b then 1 else 0))
        (DisorientedCobordism.mk Halves.upper) =
      DisorientedCobordism.mk (Halves.seamedSphere fun b => if b then 1 else 0) ∧
    DisorientedCobordism.mk (Halves.seamedSphere fun b => if b then 1 else 0) ≠
      DisorientedCobordism.mk (Halves.seamedSphere fun b => if b then 0 else 1) :=
  ⟨Quotient.sound (Halves.isHomeomorphic_comp _),
    fun h => Halves.not_isHomeomorphic_flip (Quotient.exact h)⟩

/-- A fringe pointing into a small disc and one pointing out give different cobordisms. -/
theorem seamDisc_ne :
    DisorientedCobordism.mk (seamDisc true) ≠ DisorientedCobordism.mk (seamDisc false) := by
  intro h
  obtain ⟨eZ, eR, -, hp, he, -⟩ := Quotient.exact h
  have h₁ := hp (inr (inr ((), true)))
  have h₂ := he true
  change eR true = false at h₁
  rw [h₁] at h₂
  exact zero_ne_one (α := ℤ) h₂

/-- The product has degree zero at every smoothing, with marks or without. -/
theorem id_mem_ofDegree (S : DisorientedSmoothing) :
    𝟙 (DisCob.of S : DisCob R ω) ∈ DisCob.ofDegree R ω 0 S S := by
  refine Submodule.subset_span ⟨DisorientedCobordism.mk (DisorientedSurface.product S), ?_,
    DisCob.ofSurface_product.symm⟩
  show DisorientedSurface.degree _ = 0
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar_product]
  show (0 : ℤ) - 2 * ∑ᶠ _r : (DisorientedSurface.product S).Region, ((0 : ℕ) : ℤ) = 0
  simp

/-- Degrees add when morphisms are composed. -/
theorem comp_mem_ofDegree {S T U : DisorientedSmoothing} {m n : ℤ}
    {x : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T} {y : (DisCob.of T : DisCob R ω) ⟶ DisCob.of U}
    (hx : x ∈ DisCob.ofDegree R ω m S T) (hy : y ∈ DisCob.ofDegree R ω n T U) :
    x ≫ y ∈ DisCob.ofDegree R ω (m + n) S U := by
  induction hx using Submodule.span_induction with
  | zero => rw [Limits.zero_comp]; exact zero_mem _
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact add_mem ha hb
  | smul c a _ ha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨f, rfl, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | zero => rw [Limits.comp_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [Preadditive.comp_add]; exact add_mem ha hb
    | smul c a _ ha => rw [Linear.comp_smul]; exact Submodule.smul_mem _ c ha
    | mem b hb =>
      obtain ⟨g, rfl, rfl⟩ := hb
      exact Submodule.subset_span ⟨_, Discs.degree_comp f g, DisCob.ofCobordism_comp f g⟩

/-- The pictures of each local relation have one degree. -/
theorem localRelations_homogeneous {r : LocalCombination R} (hr : r ∈ localRelations R ω) :
    ∃ n : ℤ, ∀ P ∈ r.2.support, P.degree = n := by
  classical
  have he : ∀ M : DisorientedSmoothing, Nat.card {m : EndMark M DisorientedSmoothing.empty //
      m.isEntry = true} = Nat.card M.Sink := fun M => by
    rw [DisorientedSurface.natCard_entry]
    exact (congrArg (Nat.card M.Sink + ·) (Nat.card_of_isEmpty (α := PEmpty))).trans (add_zero _)
  have hsphere : ∀ d : ℕ, (sphere.withDots fun _ => d).degree = 2 - 2 * (d : ℤ) := fun d => by
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, sphere,
      DisorientedSurface.withDots, finsum_eq_sum_of_fintype]
  have hprod : (DisorientedSurface.product DisorientedSmoothing.empty).degree = 0 := by
    rw [DisorientedSurface.degree, DisorientedSurface.eulerChar_product]
    show (0 : ℤ) - 2 * ∑ᶠ _r : (DisorientedSurface.product DisorientedSmoothing.empty).Region,
      ((0 : ℕ) : ℤ) = 0
    simp
  have hdisc : ∀ d : ℕ, (disc.withDots fun _ => d).degree = 1 - 2 * (d : ℤ) := fun d => by
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, disc, discs,
      DisorientedSurface.withDots, finsum_eq_sum_of_fintype]
  have htube : tube.degree = 0 := by
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, tube,
      finsum_eq_sum_of_fintype]
  have hpair : ∀ d : Bool → ℕ,
      (discPair.withDots d).degree = 2 - 2 * ((d true : ℤ) + d false) := fun d => by
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, discPair, discs,
      DisorientedSurface.withDots, finsum_eq_sum_of_fintype]
  have hseam : ∀ (b : Bool) (d : Bool → ℕ),
      ((seamDisc b).withDots d).degree = 1 - 2 * ((d true : ℤ) + d false) := fun b d => by
    simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, seamDisc,
      DisorientedSurface.withDots, finsum_eq_sum_of_fintype]
  have htwo : facingSeams.degree = 1 ∧ turnedSeams.degree = 1 := by
    constructor <;>
      simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, facingSeams, turnedSeams,
        twoSeams, finsum_eq_sum_of_fintype, he]
  have one : ∀ {M : DisorientedSmoothing} {P : DisorientedSurface M DisorientedSmoothing.empty}
      {a : R} (n : ℤ), P.degree = n → ∀ Q ∈ (Finsupp.single P a).support, Q.degree = n :=
    fun n h Q hQ => Finset.mem_singleton.1 (Finsupp.support_single_subset hQ) ▸ h
  have sub : ∀ {M : DisorientedSmoothing}
      {u v : DisorientedSurface M DisorientedSmoothing.empty →₀ R} {n : ℤ},
      (∀ Q ∈ u.support, Q.degree = n) → (∀ Q ∈ v.support, Q.degree = n) →
        ∀ Q ∈ (u - v).support, Q.degree = n :=
    fun hu hv Q hQ => (Finset.mem_union.1 (Finsupp.support_sub hQ)).elim (hu Q) (hv Q)
  have hd0 : disc.degree = 1 := hdisc 0
  have hs0 : ∀ b, (seamDisc b).degree = 1 := fun b => hseam b fun _ => 0
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, one 2 (hsphere 0)⟩
  · exact ⟨0, sub (one 0 (by simp [hsphere])) (one 0 hprod)⟩
  · exact ⟨-3, one _ (by simp [hdisc])⟩
  · exact ⟨0, sub (sub (one 0 htube) (one 0 (by simp [hpair]))) (one 0 (by simp [hpair]))⟩
  · exact ⟨1, sub (one 1 (hs0 true)) (one 1 hd0)⟩
  · exact ⟨1, sub (one 1 (hs0 false)) (one 1 hd0)⟩
  · exact ⟨1, sub (one 1 htwo.1) (one 1 htwo.2)⟩
  · exact ⟨-1, sub (one _ (by simp [hseam])) (one _ (by simp [hseam]))⟩
  · exact ⟨-1, sub (one _ (by simp [hseam])) (one _ (by simp [hseam]))⟩

/-- Over the Gaussian integers at `ω = i` the empty surface is not killed by `1 + i`: the category
is not that of the parameter one. -/
theorem one_add_i_smul_id_ne_zero :
    (⟨1, 1⟩ : GaussianInt) •
      𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ≠ 0 :=
  DisCob.one_add_gaussianI_smul_id_ne_zero

/-- Over the Gaussian integers at `ω = i` a disc glued on a dotted disc is not killed by `1 + i`,
so neither disc is. -/
theorem one_add_i_smul_cup_cap_ne_zero :
    (⟨1, 1⟩ : GaussianInt) •
      ((Discs.cupClass 0 : (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶
          DisCob.of Discs.circle) ≫ DisCob.ofSurface (Discs.cap 1)) ≠ 0 := by
  rw [show Discs.cupClass 0 = DisCob.ofCobordism (DisorientedCobordism.mk (Discs.cup 0)) from rfl,
    show DisCob.ofSurface (Discs.cap 1) = DisCob.ofCobordism (DisorientedCobordism.mk (Discs.cap 1))
      from rfl, DisCob.ofCobordism_comp]
  exact DisCob.one_add_gaussianI_smul_ne_zero (Discs.value_sphere (d := 0) (e := 1) rfl)

/-- Over the Gaussian integers at `ω = i` a small seam circle cannot be deleted: the category is
not the one with parameter one. -/
theorem seam_not_forgotten :
    (DisCob.ofSurface ((seamDisc true).insertPicture DisorientedSmoothing.empty) :
        (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of DisorientedSmoothing.empty) ≠
      DisCob.ofSurface (disc.insertPicture DisorientedSmoothing.empty) := fun h => by
  have : IsEmpty (EndMark DisorientedSmoothing.empty
      (DisorientedSmoothing.empty.disjointUnion Discs.circle)) :=
    inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty))))
  let cupInto : DisorientedSurface DisorientedSmoothing.empty
      (DisorientedSmoothing.empty.disjointUnion Discs.circle) :=
    { Seam := PEmpty
      Region := Unit
      seamOf := isEmptyElim
      regionOf := fun _ => ()
      regionOf_step := fun _ _ _ => rfl
      euler := fun _ => 1
      dots := fun _ => 1
      seam_ends := fun z => z.elim
      exists_genus := fun r => by
        refine ⟨0, ?_⟩
        rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty,
          Nat.card_eq_one_iff_exists.2 ⟨⟨inr (inl (inr ())), rfl⟩, ?_⟩]
        · norm_num
        · rintro ⟨c | (c | c) | ⟨z, -⟩, h⟩
          exacts [c.elim, c.elim, rfl, z.elim] }
  let D := disc.insertPicture DisorientedSmoothing.empty
  let Y := cupInto.comp D
  have hz : ∀ p : Y.Component, p = Y.compOf (Quot.mk _ (inl ())) := fun p =>
    Quot.inductionOn p fun r => Quot.inductionOn r fun x => by
      rcases x with x | (x | x) | x
      · rfl
      · exact x.elim
      · exact x.1.elim
      · exact congrArg Y.compOf (Quot.sound (.inl ⟨inr (), rfl, rfl⟩)).symm
  have hcard : Nat.card Y.Component = 1 := Nat.card_eq_one_iff_exists.2 ⟨_, hz⟩
  have hv : ClosedValue.cobordismValue
      ((DisorientedCobordism.mk cupInto).comp (DisorientedCobordism.mk D)) = 1 := by
    refine if_pos ⟨?_, fun c => ?_⟩
    · show Y.eulerChar = 2 * (Nat.card Y.Component : ℤ)
      rw [hcard, DisorientedSurface.eulerChar_comp, DisorientedSurface.eulerChar,
        DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry,
        DisorientedSurface.natCard_entry]
      simp [finsum_eq_sum_of_fintype, cupInto, D, DisorientedSurface.insertPicture,
        DisorientedSurface.product, DisorientedSmoothing.empty, DisorientedSmoothing.ofCircles,
        DisorientedSmoothing.disjointUnion, disc, discs]
    · show Y.dotsOn c = 1
      have hall : ∀ r, Y.compOf r = c := fun r => (hz _).trans (hz c).symm
      have : Y.dotsOn c = ∑ᶠ r, Y.dots r := by
        simp only [DisorientedSurface.dotsOn, fiberSum, hall, if_true]
      rw [this]
      refine (DisorientedSurface.finsum_fiberSum (Sum.elim cupInto.dots D.dots)
        (Quot.mk (cupInto.RegionJoined D))).trans ?_
      refine (finsum_eq_single _ (inl ()) fun x hx => ?_).trans rfl
      rcases x with x | (x | x) | x
      exacts [absurd rfl hx, x.elim, x.1.elim, rfl]
  refine DisCob.one_add_gaussianI_smul_ne_zero hv ?_
  rw [(seamDisc_eq DisorientedSmoothing.empty).1] at h
  have e : (1 + (gaussianI : GaussianInt)) • DisCob.ofSurface D =
      (0 : (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶
        DisCob.of DisorientedSmoothing.empty) := by
    have e1 := congrArg (fun x => (gaussianI : GaussianInt) • x) h
    simp only [smul_smul] at e1
    rw [add_smul, one_smul, ← e1, show (gaussianI : GaussianInt) * ⟨0, 1⟩ = -1 by decide,
      neg_one_smul, add_neg_cancel]
  rw [← DisCob.ofCobordism_comp, ← Linear.comp_smul]
  exact (congrArg (_ ≫ ·) e).trans Limits.comp_zero

section source

variable {R : Type} [CommRing R] {ω : Rˣ}

local instance (C : Type) [Finite C] : IsEmpty (DisorientedSmoothing.ofCircles C).Source :=
  inferInstanceAs (IsEmpty PEmpty)

local instance (C : Type) [Finite C] : IsEmpty (DisorientedSmoothing.ofCircles C).Sink :=
  inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)

local instance : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)

local instance (C : Type) [Finite C] :
    IsEmpty (EndMark (DisorientedSmoothing.ofCircles C) DisorientedSmoothing.empty) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

/-- The relations without dots follow: a seamless sphere is zero, a torus is two and a closed
surface of genus three is zero. -/
theorem torus_eq_two :
    (DisCob.ofSurface (Handle.connected DisorientedSmoothing.empty DisorientedSmoothing.empty 1 0) :
        (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = (2 : R) • 𝟙 _ ∧
      (DisCob.ofSurface
          (Handle.connected DisorientedSmoothing.empty DisorientedSmoothing.empty 3 0) :
        (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 0 :=
  ⟨Handle.ofSurface_torus, Handle.ofSurface_genusThree⟩

/-- A handle on a disc is twice a dot, so the relation of neck cutting with halved handles is the
one with dots. -/
theorem handle_eq_two_dots (g : ℕ) :
    (DisCob.ofSurface (Handle.connected Discs.circle DisorientedSmoothing.empty (g + 1) 0) :
        (DisCob.of Discs.circle : DisCob R ω) ⟶ _) =
      (2 : R) • DisCob.ofSurface
        (Handle.connected Discs.circle DisorientedSmoothing.empty g 1) :=
  (Handle.ofSurface_handle _ _ g 0).trans (two_smul R _).symm

/-- A handle with a dot vanishes twice over: two dots in a region are zero. -/
theorem handle_dot_eq_zero :
    (DisCob.ofSurface (Handle.connected Discs.circle DisorientedSmoothing.empty 1 1) :
        (DisCob.of Discs.circle : DisCob R ω) ⟶ _) = 0 := by
  rw [Handle.ofSurface_handle, Handle.ofSurface_twoDots, add_zero]

/-- **The source's relations give this congruence back.**  With two invertible, what the local
relations span is what is spanned by a sphere, a torus less two, the neck with halved handles,
genus three, the fringe relations and a dot as half a handle that crosses a seam at `ω⁻²`: dots
add nothing to the original theory, in which genus three is zero. -/
theorem relationRel_iff_halvedHandles [Invertible (2 : R)] {X Y : Free R DisorientedSmoothing}
    (f g : X ⟶ Y) :
    relationRel ω f g ↔ f - g ∈ relationSpan (HalvedHandles.relations ω) X Y := by
  rw [HalvedHandles.relationSpan_eq]
  rfl

/-- With parameter one the fringes are forgotten: a small seam circle can be deleted and a dot
crosses a seam freely, as in the theory without disorientations. -/
theorem parameter_one (T : DisorientedSmoothing) (b : Bool) :
    (DisCob.ofSurface ((seamDisc b).insertPicture T) :
        (DisCob.of _ : DisCob R (1 : Rˣ)) ⟶ DisCob.of T) =
        DisCob.ofSurface (disc.insertPicture T) ∧
      (DisCob.ofSurface
          (((seamDisc true).withDots fun r : Bool => if r then 1 else 0).insertPicture T) :
        (DisCob.of _ : DisCob R (1 : Rˣ)) ⟶ DisCob.of T) =
        DisCob.ofSurface
          (((seamDisc true).withDots fun r : Bool => if r then 0 else 1).insertPicture T) := by
  constructor
  · rw [SplitSlide.ofSurface_insertPicture_eq (Q := disc) (a := (1 : R))
      (by cases b <;> simp [localRelations]), one_smul]
  · rw [SplitSlide.ofSurface_insertPicture_eq
      (Q := (seamDisc true).withDots fun r : Bool => if r then 0 else 1) (a := (1 : R))
      (by simp [localRelations]), one_smul]

/-- The unit `i` is a primitive fourth root of unity, which neither `1` nor `-1` is. -/
theorem gaussianI_primitive :
    gaussianI ^ 4 = 1 ∧ gaussianI ^ 2 ≠ 1 ∧
      (gaussianI : GaussianInt) ^ 2 = -1 := by decide

/-- Every morphism is a sum of morphisms of single degrees. -/
theorem iSup_ofDegree (S T : DisorientedSmoothing) :
    ⨆ n : ℤ, DisCob.ofDegree R ω n S T = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have : (DisCob.classFunctor R ω).Full := CategoryTheory.Quotient.full_functor _
  obtain ⟨f, rfl⟩ := (DisCob.classFunctor R ω).map_surjective x
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [show (DisCob.classFunctor R ω).map
      (0 : Free.of R S ⟶ Free.of R T) = 0 from Functor.map_zero _ _ _]
    exact Submodule.zero_mem _
  | add a b ha hb =>
    erw [(DisCob.classFunctor R ω).map_add]
    exact Submodule.add_mem _ (ha trivial) (hb trivial)
  | single c a =>
    refine Submodule.mem_iSup_of_mem c.degree ?_
    have : (Finsupp.single c a : Free.of R S ⟶ Free.of R T) = a • Finsupp.single c (1 : R) := by
      rw [Finsupp.smul_single', mul_one]
    rw [this]
    rw [show (DisCob.classFunctor R ω).map
        (a • Finsupp.single c (1 : R) : Free.of R S ⟶ Free.of R T) =
        a • (DisCob.ofCobordism c : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) from rfl]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨c, rfl, rfl⟩)

/-- The parts of different degrees are independent: every morphism is in one way a sum of morphisms
of single degrees. -/
theorem iSupIndep_ofDegree (S T : DisorientedSmoothing) :
    iSupIndep fun n => DisCob.ofDegree R ω n S T := fun n => by
  rw [disjoint_iff_inf_le]
  rintro x ⟨hx, hx'⟩
  have h : ⨆ m, ⨆ (_ : m ≠ n), DisCob.ofDegree R ω m S T ≤
      LinearMap.ker (DisCob.degreePart R ω S T n) :=
    iSup₂_le fun m hm y hy => (DisCob.degreePart_of_mem hy).trans (if_neg hm)
  have h' := (DisCob.degreePart_of_mem hx).symm.trans (h hx')
  rwa [if_pos rfl] at h'

end source

/-- **Delooping**: in formal sums a circle is two empty smoothings, the discs that do it having
degrees `1` and `-1`, opposite to the shifts of the two summands. -/
theorem delooping {R : Type} [CommRing R] {ω : Rˣ} :
    ∃ e : DisCob.circleSum R ω ≅ DisCob.twoEmpty R ω, ∀ b,
      e.hom () b ∈ DisCob.ofDegree R ω (if b then -1 else 1) Discs.circle
          DisorientedSmoothing.empty ∧
        e.inv b () ∈ DisCob.ofDegree R ω (if b then 1 else -1) DisorientedSmoothing.empty
          Discs.circle :=
  ⟨DisCob.deloopIso R ω, DisCob.deloopIso_mem_ofDegree⟩

/-- Delooping happens wherever the circle lies: beside any smoothing, with marks or without, a
circle turns it into two copies. -/
theorem delooping_beside {R : Type} [CommRing R] {ω : Rˣ} (T : DisorientedSmoothing) :
    Nonempty ((⟨Unit, fun _ => DisCob.of (T.disjointUnion (DisorientedSmoothing.ofCircles Unit))⟩ :
      Mat_ (DisCob R ω)) ≅ ⟨Bool, fun _ => DisCob.of T⟩) :=
  ⟨DisCob.deloopBesideIso R ω T⟩

section gaussian

local instance (C : Type) [Finite C] :
    IsEmpty (EndMark DisorientedSmoothing.empty
      (DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles C))) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty))))

/-- **The scalars of the category at `ω = i`**: over the Gaussian integers no scalar but zero kills
the empty surface, so neither two nor a power of two is set to zero. -/
theorem smul_id_empty_gaussian (c : GaussianInt) :
    c • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) = 0 ↔ c = 0 :=
  DisCob.smul_id_empty_eq_zero_iff c

/-- A connected surface without seams with a circle of boundary is free if it has at most one handle
or dot and vanishes if it has more, whatever the number of its circles. -/
theorem connected_surface_free_or_zero (C : Type) [Finite C] [Nonempty C] (g d : ℕ) :
    (g + d ≤ 1 → ∀ c : GaussianInt, c • (DisCob.ofSurface (Handle.connected
        DisorientedSmoothing.empty
        (DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles C)) g d) :
          (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0 ↔
        c = 0) ∧
      (2 ≤ g + d → (DisCob.ofSurface (Handle.connected DisorientedSmoothing.empty
        (DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles C)) g d) :
          (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0) := by
  have hS : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)
  have hK : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)
  have hS' : IsEmpty (DisorientedSmoothing.empty.disjointUnion
      (DisorientedSmoothing.ofCircles C)).Source := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))
  have hK' : IsEmpty (DisorientedSmoothing.empty.disjointUnion
      (DisorientedSmoothing.ofCircles C)).Sink := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))
  exact ⟨fun h c => DisCob.smul_ofSurface_connected_eq_zero_iff C g d h c,
    fun h => DisCob.ofSurface_connected_eq_zero _ _ g d h⟩

/-- A disc in a ball is free: the two directions of a fringe stay apart, as no multiple of it but
zero vanishes. -/
theorem disc_free (c : GaussianInt) :
    c • (DisCob.ofSurface (disc.insertPicture DisorientedSmoothing.empty) :
      (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of DisorientedSmoothing.empty) = 0 ↔
      c = 0 := by
  refine ⟨fun hc => (smul_id_empty_gaussian c).1 ?_, fun hc => by rw [hc, zero_smul]⟩
  have hS : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)
  have hK : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)
  let _ : Fintype disc.Region := (inferInstance : Fintype Unit)
  have : IsEmpty disc.Seam := inferInstanceAs (IsEmpty PEmpty)
  have hglue := Handle.glue_isHomeomorphic (S := DisorientedSmoothing.empty)
    (T := DisorientedSmoothing.empty) disc (fun r => ⟨r, rfl⟩) 0 0 1 1
    (by show 2 * (0 : ℤ) + Nat.card Unit = 2 * 0 + ∑ _r : Unit, (1 : ℤ)
        simp)
    (by show 1 = 1 + ∑ _r : Unit, 0
        simp)
  have key := congrArg (fun z => DisCob.ofSurface (R := GaussianInt) (ω := gaussianI)
    (Handle.connected DisorientedSmoothing.empty
      (DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles Unit)) 0 1) ≫ z) hc
  rw [Linear.comp_smul, Limits.comp_zero, SplitSlide.ofSurface_comp hglue,
    Handle.ofSurface_dottedSphere] at key
  exact key

/-- A closed surface of another degree than zero vanishes, whatever its seams: without dots, one
of Euler characteristic other than zero. -/
theorem closed_surface_eq_zero {R : Type} [CommRing R] {ω : Rˣ}
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    (h : Y.degree ≠ 0) :
    (DisCob.ofSurface Y : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 0 :=
  DisCob.ofSurface_eq_zero_of_degree_ne_zero h

/-- **The closed cobordisms at `ω = i` are exactly the Gaussian integers**: each is one multiple
of the empty surface and of no other. -/
theorem end_empty_bijective :
    Function.Bijective fun c : GaussianInt =>
      c • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) := by
  refine ⟨fun a b h => sub_eq_zero.1 ((smul_id_empty_gaussian _).1 ?_), fun x => ?_⟩
  · rw [sub_smul]
    exact sub_eq_zero.2 h
  · obtain ⟨c, hc⟩ := DisCob.exists_eq_smul_id x
    exact ⟨c, hc.symm⟩

/-- A closed connected surface of degree zero is free, whatever its seams, if two colours opposite
across every seam fit on it. -/
theorem closed_surface_free
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] (hdeg : Y.degree = 0) (col : Y.Colouring)
    (c : GaussianInt) :
    c • (DisCob.ofSurface Y :
      (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0 ↔ c = 0 :=
  DisCob.smul_ofSurface_closed_eq_zero_iff Y hdeg col c

/-- In particular a sphere cut by a seam, with one dot, is not zero. -/
theorem seamedSphere_free (c : GaussianInt) :
    c • (DisCob.ofSurface (Halves.seamedSphere fun b => if b then 1 else 0) :
      (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0 ↔ c = 0 := by
  let Y := Halves.seamedSphere fun b => if b then 1 else 0
  have : Nonempty Y.Component := ⟨Y.compOf true⟩
  have hsame : ∀ r : Bool, Y.compOf r = Y.compOf true := fun r => by
    cases r
    · exact (Y.compOf_side () false).trans (Y.compOf_side () true).symm
    · rfl
  have : Subsingleton Y.Component := ⟨fun p q => Quot.inductionOn p fun a =>
    Quot.inductionOn q fun b => (hsame a).trans (hsame b).symm⟩
  refine closed_surface_free Y ?_ ⟨fun r : Bool => r, fun _ => rfl⟩ c
  have he : IsEmpty (EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty) :=
    inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar,
    Nat.card_eq_zero.2 (.inl inferInstance)]
  simp [Y, Halves.seamedSphere, finsum_eq_sum_of_fintype]

/-- **Winding fringes cannot be removed**: a circle with two fringes pointing into different
intervals is isomorphic neither to a circle without marks nor to the empty smoothing. -/
theorem not_iso_windingMarks :
    IsEmpty ((DisCob.of (SmoothingTest.twoMarks true) : DisCob GaussianInt gaussianI) ≅
        DisCob.of Discs.circle) ∧
      IsEmpty ((DisCob.of (SmoothingTest.twoMarks true) : DisCob GaussianInt gaussianI) ≅
        DisCob.of DisorientedSmoothing.empty) := by
  have hS : ∀ A : DisorientedSurface DisorientedSmoothing.empty (SmoothingTest.twoMarks true),
      IsEmpty A.Colouring :=
    DisorientedSurface.isEmpty_colouring_of_winding fun β hm hi => by
      have h : β (inl (), true) = !β (inr (), true) := (hi ((), true)).trans (hm (inr ()))
      cases hs : β (inr (), true) <;> rw [hs] at h <;>
        simp [Nat.card_eq_fintype_card, Fintype.card_subtype, h, hs]
  constructor <;> refine ⟨fun e => one_ne_zero (α := GaussianInt) ?_⟩
  · refine DisCob.eq_zero_of_factor hS (Discs.cupClass 1 ≫ e.inv)
      (e.hom ≫ DisCob.ofSurface (Discs.cap 0)) ?_
    rw [Category.assoc, e.inv_hom_id_assoc, Discs.cupClass_comp_cap, if_pos rfl, one_smul]
  · refine DisCob.eq_zero_of_factor hS e.inv e.hom ?_
    rw [e.inv_hom_id, one_smul]

/-- Lemma 2.1 (2): two disorientations of one closed connected surface differ by a power of
`i`. -/
theorem disorientations_eq_up_to_pow
    (Y Y' : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] [Subsingleton Y'.Component]
    [Nonempty Y'.Component] (col : Y.Colouring) (col' : Y'.Colouring)
    (hχ : Y.eulerChar = Y'.eulerChar) (hd : ∑ᶠ r, Y.dots r = ∑ᶠ r, Y'.dots r) :
    ∃ k : ℕ, (DisCob.ofSurface Y :
      (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) =
        (gaussianI : GaussianInt) ^ k • DisCob.ofSurface Y' :=
  DisCob.exists_ofSurface_eq_pow_smul Y Y' col col' hχ hd

/-- Regions piecewise oriented and opposite across each seam do not make a surface orientable: if
no two colours opposite across every seam fit on it, it is a disoriented surface all the same, and
from the empty smoothing into circles it vanishes at `ω = i`. -/
theorem uncolourable_surface_eq_zero {S : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink]
    (Y : DisorientedSurface DisorientedSmoothing.empty S) [IsEmpty Y.Colouring] :
    (DisCob.ofSurface Y :
      (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ DisCob.of S) = 0 :=
  DisCob.ofSurface_eq_zero_of_isEmpty_colouring Y

section orientable

open DisorientationNumber

/-- **Lemma 4.4 for the circle without marks**: at `ω = i` a disoriented circle is isomorphic to an
oriented circle exactly if its disorientation number is zero, in either orientation. -/
theorem nonempty_iso_circle_iff {S : DisorientedSmoothing} (hS : IsCircle S)
    {β : S.Mark × Bool → Bool} (hβ : DisorientationNumber.IsColouring β) :
    Nonempty ((DisCob.of S : DisCob GaussianInt gaussianI) ≅ DisCob.of Discs.circle) ↔
      windingDifference β = 0 := by
  refine ⟨fun ⟨e⟩ => by_contra fun hn => ?_, fun h => nonempty_iso_circle hS hβ h⟩
  have hA : ∀ A : DisorientedSurface DisorientedSmoothing.empty S, IsEmpty A.Colouring :=
    DisorientedSurface.isEmpty_colouring_of_winding fun γ hm hi heq => hn (by
      have h := natAbs_windingDifference_eq hS hβ (β' := γ) ⟨hm, hi⟩
      rw [windingDifference, heq, sub_self, Int.natAbs_zero, eq_comm, Int.natAbs_eq_zero] at h
      exact h)
  refine one_ne_zero (α := GaussianInt) (DisCob.eq_zero_of_factor hA (Discs.cupClass 1 ≫ e.inv)
    (e.hom ≫ DisCob.ofSurface (Discs.cap 0)) ?_)
  rw [Category.assoc, e.inv_hom_id_assoc, Discs.cupClass_comp_cap, if_pos rfl, one_smul]

/-- **Lemma 4.4** for abstract circles, whose number is read in either orientation: at `ω = i`
two disoriented circles are isomorphic exactly if, read in suitable orientations, their
disorientation numbers agree. -/
theorem nonempty_iso_iff_numbers_agree {S T : DisorientedSmoothing} (hS : IsCircle S)
    (hT : IsCircle T) {β : S.Mark × Bool → Bool} (hβ : DisorientationNumber.IsColouring β) :
    Nonempty ((DisCob.of S : DisCob GaussianInt gaussianI) ≅ DisCob.of T) ↔
      ∃ β' : T.Mark × Bool → Bool, DisorientationNumber.IsColouring β' ∧
        windingDifference β' = windingDifference β := by
  obtain ⟨γ, hγ⟩ := exists_isColouring (S := T) hT
  constructor
  · rintro ⟨e⟩
    have h : (windingDifference β).natAbs = (windingDifference γ).natAbs := by_contra fun h =>
      (DisCob.isEmpty_iso_of_natAbs_windingDifference_ne hS hT hβ hγ h).false e
    rcases Int.natAbs_eq_natAbs_iff.1 h with h | h
    · exact ⟨γ, hγ, h.symm⟩
    · exact ⟨fun q => !γ q, ⟨fun m => congrArg not (hγ.1 m), fun x => congrArg not (hγ.2 x)⟩,
        by rw [windingDifference_flip, h]⟩
  · rintro ⟨β', hβ', h⟩
    exact nonempty_iso_of_natAbs_eq hS hT hβ hβ' (by rw [h])

/-- Circles of different numbers are different objects: those of numbers `2 (k + 1)` and
`2 (l + 1)` are isomorphic only if `k = l`. -/
theorem eq_of_iso_windingCircle {k l : ℕ}
    (e : (DisCob.of (SmoothingTest.windingCircle k) : DisCob GaussianInt gaussianI) ≅
      DisCob.of (SmoothingTest.windingCircle l)) : k = l := by
  obtain ⟨hS, β, hβ, h⟩ := SmoothingTest.disorientationNumber_windingCircle k
  obtain ⟨hT, β', hβ', h'⟩ := SmoothingTest.disorientationNumber_windingCircle l
  rw [facingCount_eq] at h h'
  obtain ⟨γ, hγ, hn⟩ := (nonempty_iso_iff_numbers_agree hS hT hβ).1 ⟨e⟩
  have := DisorientationNumber.natAbs_windingDifference_eq hT hβ' hγ
  omega

/-- A circle has no preferred direction when the disc is forgotten: one circle has the numbers
`k + 1` and `-(k + 1)`, by its two orientations, so no invariant of it tells the sign. -/
theorem windingCircle_both_signs (k : ℕ) :
    ∃ β β' : (SmoothingTest.windingCircle k).Mark × Bool → Bool,
      DisorientationNumber.IsColouring β ∧ DisorientationNumber.IsColouring β' ∧
        windingDifference β = k + 1 ∧ windingDifference β' = -(k + 1) := by
  obtain ⟨-, β, hβ, h⟩ := SmoothingTest.disorientationNumber_windingCircle k
  rw [facingCount_eq] at h
  refine ⟨β, fun q => !β q, hβ, ⟨fun m => congrArg not (hβ.1 m), fun x => congrArg not (hβ.2 x)⟩,
    by omega, ?_⟩
  rw [windingDifference_flip]
  omega

/-- A circle of disorientation number other than zero, as those of Figure 21, is isomorphic to no
oriented circle. -/
theorem isEmpty_iso_windingCircle (k : ℕ) :
    IsEmpty ((DisCob.of (SmoothingTest.windingCircle k) : DisCob GaussianInt gaussianI) ≅
      DisCob.of Discs.circle) := by
  obtain ⟨hS, β, hβ, h⟩ := SmoothingTest.disorientationNumber_windingCircle k
  rw [facingCount_eq] at h
  exact ⟨fun e => by
    have := (nonempty_iso_circle_iff hS hβ).1 ⟨e⟩
    omega⟩

/-- An isomorphism by surfaces is one modulo the relations. -/
noncomputable def classIso {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}
    (e : S ≅ T) : (DisCob.of S : DisCob R ω) ≅ DisCob.of T where
  hom := DisCob.ofCobordism e.hom
  inv := DisCob.ofCobordism e.inv
  hom_inv_id := (DisCob.ofCobordism_comp _ _).trans
    ((congrArg DisCob.ofCobordism e.hom_inv_id).trans DisCob.ofSurface_product)
  inv_hom_id := (DisCob.ofCobordism_comp _ _).trans
    ((congrArg DisCob.ofCobordism e.inv_hom_id).trans DisCob.ofSurface_product)

/-- By surfaces alone circles whose fringes all face one way are isomorphic only if they have
equally many, and none is isomorphic to an oriented circle. -/
theorem cobordism_iso_windingCircle (k l : ℕ) :
    (Nonempty (SmoothingTest.windingCircle k ≅ SmoothingTest.windingCircle l) ↔ k = l) ∧
      IsEmpty (SmoothingTest.windingCircle k ≅ Discs.circle) :=
  ⟨⟨fun ⟨e⟩ => eq_of_iso_windingCircle (classIso e), fun h => by subst h; exact ⟨Iso.refl _⟩⟩,
    ⟨fun e => (isEmpty_iso_windingCircle k).false (classIso e)⟩⟩

/-- **Piecewise oriented surfaces need no orientation**: the Möbius band is a morphism from its
winding circle to nothing, and no colours of its regions are opposite across its seam. -/
theorem moebiusBand_isEmpty_colouring :
    IsEmpty SurfaceTest.moebiusBand.Colouring ∧
      DisorientedCobordism.degree (DisorientedCobordism.mk SurfaceTest.moebiusBand) = 0 := by
  refine ⟨⟨fun col => ?_⟩, ?_⟩
  · have h : col.1 () = !col.1 () := col.2 ()
    exact (Bool.eq_not_self _).1 h
  · show SurfaceTest.moebiusBand.degree = 0
    rw [DisorientedSurface.degree, SurfaceTest.moebiusBand_spec.1]
    simp [SurfaceTest.moebiusBand]

/-- **Gluing can lose orientability**: the seamed tube and the plain tube are orientable, oriented
against each other along the seam, their composite is a disoriented Klein bottle, with no such
colours, and at `ω = i` it is zero. -/
theorem klein_bottle_eq_zero :
    Nonempty SurfaceTest.seamedTube.Colouring ∧ Nonempty LocalPicture.tube.Colouring ∧
      IsEmpty (SurfaceTest.seamedTube.comp LocalPicture.tube).Colouring ∧
      (DisCob.ofSurface (SurfaceTest.seamedTube.comp LocalPicture.tube) :
        (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0 := by
  have hK : IsEmpty (SurfaceTest.seamedTube.comp LocalPicture.tube).Colouring := ⟨fun col => by
    have h := col.2 (Quot.mk _ (inl ()))
    rw [SurfaceTest.comp_tube_sides.2 (Quot.mk _ (inl ()))] at h
    exact (Bool.eq_not_self _).1 h⟩
  exact ⟨⟨⟨fun r : Bool => r, fun _ => rfl⟩⟩, ⟨⟨fun _ => true, fun z => z.elim⟩⟩, hK,
    DisCob.ofSurface_closed_eq_zero_of_isEmpty_colouring _⟩

/-- **The Klein bottle cut by three seams**: a closed disoriented surface, each seam between two
annuli oriented against each other, that is not orientable, so that Lemma 2.1 (4), as we formalise it, differs here; it has
degree zero and at `ω = i` it is zero. -/
theorem three_seamed_klein_bottle :
    (∀ z, SurfaceTest.kleinBottle.regionOf (inr (inr (z, true))) ≠
        SurfaceTest.kleinBottle.regionOf (inr (inr (z, false)))) ∧
      IsEmpty SurfaceTest.kleinBottle.Colouring ∧ SurfaceTest.kleinBottle.degree = 0 ∧
      (DisCob.ofSurface SurfaceTest.kleinBottle :
        (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0 := by
  have hK : IsEmpty SurfaceTest.kleinBottle.Colouring :=
    ⟨fun col => SurfaceTest.kleinBottle_spec.2.2 ⟨col.1, col.2⟩⟩
  refine ⟨SurfaceTest.kleinBottle_spec.2.1, hK, ?_,
    DisCob.ofSurface_closed_eq_zero_of_isEmpty_colouring _⟩
  rw [DisorientedSurface.degree, SurfaceTest.kleinBottle_spec.1]
  simp [SurfaceTest.kleinBottle]

/-- **No surface that cannot be oriented against itself along the seams counts in closed
cobordisms**: whatever is glued to one from nothing makes zero at `ω = i`. -/
theorem uncolourable_comp_eq_zero {S : DisorientedSmoothing}
    (Y : DisorientedSurface DisorientedSmoothing.empty S) [IsEmpty Y.Colouring]
    (Z : DisorientedSurface S DisorientedSmoothing.empty) :
    (DisCob.ofSurface Y ≫ DisCob.ofSurface Z :
      (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0 := by
  have := DisorientedSurface.isEmpty_colouring_comp Y Z
  exact (DisCob.ofCobordism_comp _ _).trans
    (DisCob.ofSurface_closed_eq_zero_of_isEmpty_colouring (Y.comp Z))

/-- A surface between circles without marks that has no orientations opposite across its seams
is zero at `ω = i`, on whichever ends it lies. -/
theorem uncolourable_circles_eq_zero {S T : DisorientedSmoothing} [IsEmpty S.Source]
    [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink] (Y : DisorientedSurface S T)
    [IsEmpty Y.Colouring] :
    (DisCob.ofSurface Y : (DisCob.of S : DisCob GaussianInt gaussianI) ⟶ DisCob.of T) = 0 :=
  DisCob.ofSurface_eq_zero_of_isEmpty_colouring_of_circles Y

/-- **Lemma 4.2**: at `ω = i` reversing the fringe of a closed seam gives a sign. -/
theorem reverseSeam_eq_neg {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) (z : Y.Seam)
    (hz : ∀ m, Y.seamOf m ≠ z) :
    (DisCob.ofSurface (FurtherTheory.reverseSeam Y z hz) :
      (DisCob.of S : DisCob GaussianInt gaussianI) ⟶ DisCob.of T) = -DisCob.ofSurface Y :=
  FurtherTheory.ofSurface_reverseSeam Y z hz gaussianI_sq.1

/-- **Corollary 4.3**: a connected surface between circles whose seams are closed and whose
regions along the circles have the colours of the homeomorphic surface without seams, all
positive, is a power of `i` times that surface. -/
theorem alternately_oriented_eq_pow_smul {S T : DisorientedSmoothing} [IsEmpty S.Source]
    [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink] (Y Y' : DisorientedSurface S T)
    [Subsingleton Y.Component] [Nonempty Y.Component] [Subsingleton Y'.Component]
    [Nonempty Y'.Component] [IsEmpty Y'.Seam] (col : Y.Colouring)
    (hlow : ∀ c, col.1 (Y.regionOf (inl c)) = true)
    (hup : ∀ c, col.1 (Y.regionOf (inr (inl c))) = true)
    (hχ : Y.eulerChar = Y'.eulerChar) (hd : ∑ᶠ r, Y.dots r = ∑ᶠ r, Y'.dots r) :
    ∃ k : ℕ, (DisCob.ofSurface Y : (DisCob.of S : DisCob GaussianInt gaussianI) ⟶ DisCob.of T) =
      (gaussianI : GaussianInt) ^ k • DisCob.ofSurface Y' :=
  DisCob.exists_ofSurface_eq_pow_smul_of_boundary Y Y' col
    ⟨fun _ => true, fun z => isEmptyElim z⟩ hlow hup hχ hd

/-- **Lemma 2.1 (1)**, for one handle or dot at most: a connected surface with circles of boundary,
whatever its closed seams, is free if colours opposite across them are positive along the
boundary. -/
theorem seamed_surface_free (C : Type) [Finite C] [Nonempty C]
    (Y : DisorientedSurface DisorientedSmoothing.empty
      (DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles C)))
    [Subsingleton Y.Component] [Nonempty Y.Component] (col : Y.Colouring)
    (hup : ∀ c, col.1 (Y.regionOf (inr (inl c))) = true) (g d : ℕ) (hgd : g + d ≤ 1)
    (hχ : Y.eulerChar = 2 - 2 * (g : ℤ) - Nat.card C) (hd : ∑ᶠ r, Y.dots r = d) (c : GaussianInt) :
    c • (DisCob.ofSurface Y :
      (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0 ↔ c = 0 := by
  let U := DisorientedSmoothing.empty.disjointUnion (DisorientedSmoothing.ofCircles C)
  have hS : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)
  have hK : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)
  have hS' : IsEmpty U.Source := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))
  have hK' : IsEmpty U.Sink := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))
  let Y' := Handle.connected DisorientedSmoothing.empty U g d
  have : IsEmpty Y'.Seam := inferInstanceAs (IsEmpty PEmpty)
  have : Nonempty Y'.Component := ⟨Y'.compOf ()⟩
  have : Subsingleton Y'.Component := ⟨fun p q => Quot.inductionOn p fun a =>
    Quot.inductionOn q fun b => congrArg Y'.compOf (Subsingleton.elim (α := Unit) a b)⟩
  have hχ' : Y.eulerChar = Y'.eulerChar := by
    rw [hχ, DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry]
    show _ = (∑ᶠ _r : Unit, (2 - 2 * (g : ℤ) -
      (Nat.card PEmpty.{1} + Nat.card (PEmpty.{1} ⊕ C) : ℕ))) -
        ((Nat.card PEmpty.{1} + Nat.card (PEmpty.{1} ⊕ PEmpty.{1}) : ℕ) : ℤ)
    simp [finsum_unique, Nat.card_sum]
  obtain ⟨n, hn⟩ := alternately_oriented_eq_pow_smul Y Y' col (fun z => z.elim) hup hχ'
    (by rw [hd]; exact (finsum_unique (α := Unit) fun _ => d).symm)
  rw [hn, smul_smul]
  refine ((connected_surface_free_or_zero C g d).1 hgd _).trans ⟨fun h => ?_, fun h => by simp [h]⟩
  exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero n (Units.ne_zero gaussianI))

end orientable

section disc

open DisorientationNumber FurtherTheory

/-- **Lemma 4.4**: in the disc two disoriented circles are isomorphic exactly if their
disorientation numbers agree, the marks facing counterclockwise less those facing clockwise. -/
theorem disc_nonempty_iso_iff {P Q : DiscSmoothing} (hP : IsCircle P.smoothing)
    (hQ : IsCircle Q.smoothing) :
    Nonempty (DiscCob.of GaussianInt gaussianI P ≅ DiscCob.of GaussianInt gaussianI Q) ↔
      P.disorientationNumber = Q.disorientationNumber :=
  DiscCob.nonempty_iso_iff hP hQ

/-- **The sign of the number is seen in the disc**: the two ways to put a circle whose fringes all
face one way into it are not isomorphic there. -/
theorem disc_windingCircle (k : ℕ) :
    ∃ P Q : DiscSmoothing, P.smoothing = SmoothingTest.windingCircle k ∧
      Q.smoothing = SmoothingTest.windingCircle k ∧ P.disorientationNumber = 2 * (k + 1) ∧
        Q.disorientationNumber = -(2 * (k + 1)) ∧
          IsEmpty (DiscCob.of GaussianInt gaussianI P ≅ DiscCob.of GaussianInt gaussianI Q) := by
  obtain ⟨hS, -⟩ := SmoothingTest.disorientationNumber_windingCircle k
  obtain ⟨β, β', hβ, hβ', h, h'⟩ := windingCircle_both_signs k
  let P : DiscSmoothing := ⟨SmoothingTest.windingCircle k, Sum.elim (fun _ => true) β, hβ.1, hβ.2⟩
  let Q : DiscSmoothing :=
    ⟨SmoothingTest.windingCircle k, Sum.elim (fun _ => true) β', hβ'.1, hβ'.2⟩
  have hP : P.disorientationNumber = 2 * (k + 1) := (facingCount_eq β).trans (by rw [h])
  have hQ : Q.disorientationNumber = -(2 * (k + 1)) := (facingCount_eq β').trans (by rw [h']; ring)
  refine ⟨P, Q, rfl, rfl, hP, hQ, ⟨fun e => ?_⟩⟩
  have := (disc_nonempty_iso_iff (P := P) (Q := Q) hS hS).1 ⟨e⟩
  omega

/-- **Between smoothings of link diagrams the disc makes no difference**: there the category of the
disc is a full subcategory, and every smoothing lies in the disc. -/
theorem disc_forget {R : Type} [CommRing R] {ω : Rˣ} :
    (∀ S : DisorientedSmoothing, ∃ P : DiscSmoothing, P.smoothing = S) ∧
      ∀ {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State} {s' : D'.State}
        {P Q : DiscSmoothing}, P.smoothing = D.disorientedSmoothing o s →
          Q.smoothing = D'.disorientedSmoothing o' s' → Function.Bijective
            fun f : DiscCob.of R ω P ⟶ DiscCob.of R ω Q => (DiscCob.forget R ω).map f :=
  ⟨DiscCob.exists_smoothing_eq, DiscCob.map_forget_bijective⟩

end disc

end gaussian

section halves

variable {R : Type} [CommRing R] [Invertible (2 : R)] {ω : Rˣ}

/-- Lemma 4.4 (if) in the least case: a circle with two marks whose fringes point opposite ways
along it is isomorphic to a circle without marks, over every ring and for every unit `ω`.  Compare
`not_iso_windingMarks`. -/
theorem iso_straightMarks {R : Type} [CommRing R] (ω : Rˣ) :
    Nonempty ((DisCob.of (SmoothingTest.twoMarks false) : DisCob R ω) ≅
      DisCob.of (DisorientedSmoothing.ofCircles Unit)) := by
  have he : SmoothingTest.twoMarks false = CurlPictures.marked :=
    congrArg (fun e : Unit × Bool ≃ Unit × Bool => DisorientedSmoothing.mk PEmpty Unit Unit e)
      (Equiv.ext fun x => by simp)
  rw [he]
  refine ⟨⟨((CurlMerge.seamUnit true ω)⁻¹ : Rˣ) • DisCob.ofSurface (CurlMerge.ofMarkedAt true),
    DisCob.ofSurface (CurlMerge.toMarkedAt true), ?_, ?_⟩⟩
  · rw [Units.smul_def, Linear.smul_comp, CurlMerge.ofMarkedAt_comp_toMarkedAt, smul_smul,
      Units.inv_mul, one_smul]
  · rw [Units.smul_def, Linear.comp_smul, CurlMerge.toMarkedAt_comp_ofMarkedAt, smul_smul,
      Units.inv_mul, one_smul]

/-- Where two is invertible a dot on any region is half a handle on it. -/
theorem dot_eq_half_handle {S T : DisorientedSmoothing} (X : DisorientedSurface S T)
    (a : X.Region) :
    (DisCob.ofSurface (X.addDot a) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      ⅟(2 : R) • DisCob.ofSurface (addHandle X a) :=
  ofSurface_addDot_eq_half X a

/-- **Where two is invertible dots add nothing**: every morphism between two smoothings is a
combination of surfaces without dots. -/
theorem span_undotted_eq_top (S T : DisorientedSmoothing) :
    Submodule.span R {z : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T |
      ∃ Y : DisorientedSurface S T, (∀ r, Y.dots r = 0) ∧ z = DisCob.ofSurface Y} = ⊤ := by
  classical
  set U := Submodule.span R {z : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T |
      ∃ Y : DisorientedSurface S T, (∀ r, Y.dots r = 0) ∧ z = DisCob.ofSurface Y} with hU
  have key : ∀ (N : ℕ) (Y : DisorientedSurface S T), ∑ᶠ r, Y.dots r = N →
      (DisCob.ofSurface Y : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) ∈ U := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro Y hN
      have := Fintype.ofFinite Y.Region
      by_cases h : ∀ r, Y.dots r = 0
      · exact Submodule.subset_span ⟨Y, h, rfl⟩
      obtain ⟨a, ha⟩ := not_forall.1 h
      let X := Y.withDots (Function.update Y.dots a (Y.dots a - 1))
      have hY : Y = X.addDot a := by
        have hd : (fun r : Y.Region =>
            Function.update Y.dots a (Y.dots a - 1) r + if r = a then 1 else 0) = Y.dots := by
          funext r
          by_cases hr : r = a
          · subst hr
            simp
            omega
          · simp [hr]
        show Y = { Y with
          dots := fun r : Y.Region =>
            Function.update Y.dots a (Y.dots a - 1) r + if r = a then 1 else 0 }
        rw [hd]
      have hmem : ⅟(2 : R) • (DisCob.ofSurface (addHandle X a) :
          (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) ∈ U := by
        refine Submodule.smul_mem _ _ (ih _ ?_ _ rfl)
        subst hN
        rw [finsum_eq_sum_of_fintype (f := Y.dots)]
        show ∑ᶠ r : Y.Region, Function.update Y.dots a (Y.dots a - 1) r < _
        rw [finsum_eq_sum_of_fintype]
        refine Finset.sum_lt_sum (fun r _ => ?_) ⟨a, Finset.mem_univ _, by simp; omega⟩
        by_cases hr : r = a
        · subst hr
          simp
        · simp [Function.update_of_ne hr]
      rw [hY]
      exact (dot_eq_half_handle (ω := ω) X a).symm ▸ hmem
  refine eq_top_iff.2 fun x _ => ?_
  have htop := iSup_ofDegree (R := R) (ω := ω) S T
  have : ⨆ n : ℤ, DisCob.ofDegree R ω n S T ≤ U := iSup_le fun n => Submodule.span_le.2 <| by
    rintro _ ⟨f, -, rfl⟩
    obtain ⟨Y, rfl⟩ := Quotient.exists_rep f
    exact key _ Y rfl
  exact this (htop ▸ Submodule.mem_top)

/-- Where two is invertible a tube is half the sum of the two pairs of discs with a handle on one
disc: the neck relation of the theory without dots. -/
theorem tube_eq_half_handles :
    (DisCob.ofSurface tube : (DisCob.of _ : DisCob R ω) ⟶ _) =
      ⅟(2 : R) • (DisCob.ofSurface (addHandle discPair true) +
        DisCob.ofSurface (addHandle discPair false)) := by
  let _ : Fintype discPair.Region := (inferInstance : Fintype Bool)
  refine ofSurface_neck_half (X := discPair) (M := tube) true false (Equiv.refl PEmpty)
    (fun m => rfl) (fun _ => ()) (fun _ => true) (fun _ => rfl)
    (fun p => rfl) rfl (fun x => ?_) (fun r => ?_) fun r => ?_
  · cases x
    · exact .inr ⟨.inr rfl, .inl rfl⟩
    · exact .inl rfl
  · obtain rfl : r = () := rfl
    simp [tube, discPair, discs]
  · obtain rfl : r = () := rfl
    simp [tube, discPair, discs]

end halves

section turnOver

local instance : IsEmpty (EndMark (DisorientedSmoothing.ofCircles Unit)
    (DisorientedSmoothing.ofCircles Unit)) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

/-- A cylinder over a circle with a seam along its middle. -/
noncomputable def seamedCylinder :
    DisorientedSurface (DisorientedSmoothing.ofCircles Unit)
      (DisorientedSmoothing.ofCircles Unit) where
  Seam := Unit
  Region := Bool
  seamOf := isEmptyElim
  regionOf p := Sum.elim (fun _ => false) (Sum.elim (fun _ => true) Prod.snd) p
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim
  euler _ := 0
  dots _ := 0
  seam_ends z := .inl fun m => isEmptyElim m
  exists_genus r := by
    refine ⟨0, ?_⟩
    let e : Bool ≃ {p : BoundaryPiece (DisorientedSmoothing.ofCircles Unit)
        (DisorientedSmoothing.ofCircles Unit) Unit //
          Sum.elim (fun _ => false) (Sum.elim (fun _ => true) Prod.snd) p = r} :=
      ⟨fun b => bif b then (match r with
          | false => ⟨inl (), rfl⟩
          | true => ⟨inr (inl ()), rfl⟩) else ⟨inr (inr ((), r)), rfl⟩,
        fun p => Sum.elim (fun _ => true) (Sum.elim (fun _ => true) fun _ => false) p.1,
        fun b => by cases b <;> cases r <;> rfl, by
          rintro ⟨c | c | ⟨z, b⟩, h⟩
          · obtain rfl : r = false := h.symm
            rfl
          · obtain rfl : r = true := h.symm
            rfl
          · obtain rfl : b = r := h
            cases b <;> rfl⟩
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty, ← Nat.card_congr e]
    simp

/-- **An oriented circle is turned over by a seam**: whatever colours opposite across the seam are
given to the two halves of the seamed cylinder, they differ at its two ends, where on the product
they agree, so it is another endomorphism of the circle, with the orientations read from the
ends. -/
theorem seamedCylinder_turns_over :
    (∀ col : seamedCylinder.Colouring,
        col.1 (seamedCylinder.regionOf (inr (inl ()))) =
          !col.1 (seamedCylinder.regionOf (inl ()))) ∧
      (∀ col : (DisorientedSurface.product (DisorientedSmoothing.ofCircles Unit)).Colouring,
        col.1 ((DisorientedSurface.product _).regionOf (inr (inl ()))) =
          col.1 ((DisorientedSurface.product _).regionOf (inl ()))) ∧
      seamedCylinder.degree = 0 ∧ Nonempty seamedCylinder.Colouring ∧
      ¬ seamedCylinder.IsHomeomorphic (DisorientedSurface.product _) := by
  refine ⟨fun col => ?_, fun col => rfl, ?_, ⟨⟨fun r : Bool => r, fun _ => rfl⟩⟩, fun ⟨eZ, _⟩ => ?_⟩
  · have h : col.1 false = !col.1 true := col.2 ()
    show col.1 true = !col.1 false
    rw [h, Bool.not_not]
  · simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, seamedCylinder]
  · exact ((eZ ()).elim PEmpty.elim PEmpty.elim)

end turnOver

/-- In the category of surfaces the composite is the gluing and the product the identity, and a
cylinder with a seam along its middle is not the identity. -/
theorem category_comp_id {S T U : DisorientedSmoothing} (Y : DisorientedSurface S T)
    (Z : DisorientedSurface T U) :
    CategoryStruct.comp (X := S) (Y := T) (Z := U) (DisorientedCobordism.mk Y)
        (DisorientedCobordism.mk Z) = DisorientedCobordism.mk (Y.comp Z) ∧
      (𝟙 S : S ⟶ S) = DisorientedCobordism.mk (DisorientedSurface.product S) ∧
      (DisorientedCobordism.mk seamedCylinder :
        DisorientedSmoothing.ofCircles Unit ⟶ DisorientedSmoothing.ofCircles Unit) ≠
          𝟙 (DisorientedSmoothing.ofCircles Unit) :=
  ⟨rfl, rfl, fun h => seamedCylinder_turns_over.2.2.2.2 (Quotient.exact h)⟩

/-- Shifts translate degrees, additively: morphisms of degrees `d` and `e` between smoothings
shifted by `a`, `b` and `c` compose to one of degree `d + e`. -/
theorem comp_mem_ofDegree_shifted {R : Type} [CommRing R] {ω : Rˣ}
    {S T U : DisorientedSmoothing} {d e a b c : ℤ}
    {f : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T}
    {g : (DisCob.of T : DisCob R ω) ⟶ DisCob.of U}
    (hf : f ∈ DisCob.ofDegree R ω (d + a - b) S T) (hg : g ∈ DisCob.ofDegree R ω (e + b - c) T U) :
    f ≫ g ∈ DisCob.ofDegree R ω ((d + e) + a - c) S U := by
  have h := comp_mem_ofDegree hf hg
  rwa [show d + a - b + (e + b - c) = d + e + a - c by ring] at h

section planar

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}

/-- **The planar operation without boundary points**: setting everything beside one smoothing,
which is placing circles of a disc next to or inside each other, as a functor modulo the
relations. -/
noncomputable def besideFunctor (W : DisorientedSmoothing) : DisCob R ω ⥤ DisCob R ω where
  obj X := DisCob.of (X.smoothing.disjointUnion W)
  map {X Y} f := Quot.liftOn f (fun g => (DisCob.classFunctor R ω).map
      (besideMap W (g : Free.of R X.smoothing ⟶ Free.of R Y.smoothing))) fun a b h => by
    refine CategoryTheory.Quotient.sound _ ?_
    rw [HomRel.compClosure_eq_self (relationRel ω)] at h
    show _ - _ ∈ _
    exact (map_sub (besideMap W) (a : Free.of R X.smoothing ⟶ Free.of R Y.smoothing)
      (b : Free.of R X.smoothing ⟶ Free.of R Y.smoothing)) ▸ besideMap_mem_relationSpan W h
  map_id X := (congrArg _ (besideMap_id W)).trans ((DisCob.classFunctor R ω).map_id _)
  map_comp {X Y Z} f g := Quot.induction_on₂ f g fun a b =>
    (congrArg _ (besideMap_comp W a b)).trans ((DisCob.classFunctor R ω).map_comp _ _)

/-- On surfaces it is the surface beside the product. -/
theorem besideFunctor_ofSurface (W : DisorientedSmoothing) (Y : DisorientedSurface S T) :
    (besideFunctor W).map (DisCob.ofSurface Y : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      DisCob.ofSurface (Y.beside W) :=
  congrArg (DisCob.classFunctor R ω).map Finsupp.mapDomain_single

/-- It keeps degrees: Euler characteristics add beside a product, which has none. -/
theorem degree_beside (W : DisorientedSmoothing) (Y : DisorientedSurface S T) :
    (Y.beside W).degree = Y.degree := by
  classical
  have hp := (SurfaceTest.degree_product W).1
  have := Fintype.ofFinite (DisorientedSurface.product W).Region
  have := Fintype.ofFinite Y.Region
  let : Fintype (Y.beside W).Region :=
    (inferInstance : Fintype (Y.Region ⊕ (DisorientedSurface.product W).Region))
  have he : (Y.beside W).eulerChar = Y.eulerChar + (DisorientedSurface.product W).eulerChar := by
    simp only [DisorientedSurface.eulerChar, finsum_eq_sum_of_fintype, SurfaceTest.natCard_entry]
    show (∑ r : Y.Region ⊕ (DisorientedSurface.product W).Region, Sum.elim _ _ r) -
      ((Nat.card (S.Sink ⊕ W.Sink) + Nat.card (T.Source ⊕ W.Source) : ℕ) : ℤ) = _
    rw [Fintype.sum_sum_type, Nat.card_sum, Nat.card_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, DisorientedSurface.product]
    push_cast
    ring
  have hd : ∑ᶠ r, ((Y.beside W).dots r : ℤ) = ∑ᶠ r, (Y.dots r : ℤ) := by
    simp only [finsum_eq_sum_of_fintype]
    show ∑ r : Y.Region ⊕ (DisorientedSurface.product W).Region, ((Sum.elim _ _ r : ℕ) : ℤ) = _
    rw [Fintype.sum_sum_type]
    simp [DisorientedSurface.product]
  rw [DisorientedSurface.degree, DisorientedSurface.degree, he, hp, add_zero, hd]

/-- So it carries morphisms of one degree to morphisms of that degree. -/
theorem besideFunctor_mem_ofDegree (W : DisorientedSmoothing) {n : ℤ}
    (Y : DisorientedSurface S T) (h : Y.degree = n) :
    (besideFunctor W).map (DisCob.ofSurface Y) ∈
      DisCob.ofDegree R ω n (S.disjointUnion W) (T.disjointUnion W) := by
  rw [besideFunctor_ofSurface]
  exact Submodule.subset_span
    ⟨DisorientedCobordism.mk (Y.beside W), (degree_beside W Y).trans h, rfl⟩

end planar

section disorientationNumber

open DisorientationNumber

/-- Lemma 4.4 (if): disoriented circles whose fringes wind equally often are isomorphic, over
every ring and for every unit `ω`.  Compare `not_iso_windingMarks`. -/
theorem iso_of_natAbs_eq {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}
    (hS : IsCircle S) (hT : IsCircle T) {β : S.Mark × Bool → Bool} {β' : T.Mark × Bool → Bool}
    (hβ : IsColouring β) (hβ' : IsColouring β')
    (h : (windingDifference β).natAbs = (windingDifference β').natAbs) :
    Nonempty ((DisCob.of S : DisCob R ω) ≅ DisCob.of T) :=
  nonempty_iso_of_natAbs_eq hS hT hβ hβ' h

end disorientationNumber

section scalars

open ColourSum

open scoped Classical in
/-- In characteristic seventeen at `ω = 1` the scalars act faithfully on the empty surface. -/
theorem smul_id_empty_eq_zero_iff (c : Seventeen) :
    c • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob Seventeen 1) = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  by_contra hc
  let Y := DisorientedSurface.product DisorientedSmoothing.empty
  have hY : Y.gradedSum = 1 := by
    have hR : IsEmpty Y.Region := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
    have hC : IsEmpty Y.Component := ⟨fun k => Quot.inductionOn k fun r => hR.elim r⟩
    have := Fintype.ofFinite Y.Component
    have hd : Y.degree = 0 := by
      simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, finsum_of_isEmpty]
    rw [DisorientedSurface.gradedSum, if_pos hd]
    simp [DisorientedSurface.colourSum, DisorientedSurface.colourWeight, finsum_eq_sum_of_fintype,
      finprod_of_isEmpty]
  refine smul_ofSurface_ne_zero Y c (by rw [hY, mul_one]; exact hc) ?_
  rw [DisCob.ofSurface_product]
  exact h

/-- The empty surface is not killed by two in characteristic seventeen. -/
theorem two_smul_id_empty_ne_zero :
    (2 : Seventeen) • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob Seventeen 1) ≠ 0 :=
  fun h => absurd ((smul_id_empty_eq_zero_iff 2).1 h) (by decide)

end scalars

section twoDots

open DotSeparation

/-- **Only the relation of two dots sets two dots to zero**: the evaluation in which a dot squares
to `t`, with values in `ℤ[t]`, kills every other relation and not that one, so it follows from none
of them; at `t = 1` this is Lee's deformation, which the relations are not. -/
theorem exists_squareValue_ne_zero :
    ∃ r ∈ localRelations (Polynomial ℤ) 1, ∃ d : r.1.Circle → ℕ,
      (r.2.sum fun Y a => a * squareValue (Polynomial.X : Polynomial ℤ) d Y) ≠ 0 := by
  refine ⟨⟨_, Finsupp.single (disc.withDots fun _ => 2) 1⟩, .inr (.inr (.inl rfl)),
    fun _ => 1, ?_⟩
  rw [Finsupp.sum_single_index (zero_mul _), one_mul]
  exact squareValue_twoDots_ne_zero

/-- The evaluation in which a dot squares to any `t` kills the other relations. -/
theorem squareValue_others {R : Type} [CommRing R] (t : R) {r : LocalCombination R}
    (hr : r ∈ localRelations R 1)
    (hne : r ≠ ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single (disc.withDots fun _ => 2) 1⟩) (d : r.1.Circle → ℕ) :
    (r.2.sum fun Y a => a * squareValue t d Y) = 0 :=
  squareValue_relation t hr hne d

/-- **One dot is not zero**: at `ω = i` the disc and the disc with one dot are independent. -/
theorem disc_dottedDisc_independent (a b : GaussianInt) :
    a • (DisCob.ofSurface ((disc.withDots fun _ => 0).insertPicture DisorientedSmoothing.empty) :
        (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of DisorientedSmoothing.empty) +
      b • DisCob.ofSurface ((disc.withDots fun _ => 1).insertPicture DisorientedSmoothing.empty) =
        0 ↔ a = 0 ∧ b = 0 :=
  smul_disc_add_smul_dottedDisc_eq_zero_iff a b

end twoDots

section fourTubes

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Where a circle of four goes when the circle `j` is joined to the circle `i`. -/
def joined {i j : Fin 4} (h : i ≠ j) (k : Fin 4) : {k : Fin 4 // k ≠ j} :=
  ⟨if k = j then i else k, by split_ifs with hk; exacts [h, hk]⟩

/-- The number of circles that go to one place. -/
theorem card_joined : ∀ {i j : Fin 4} (h : i ≠ j) (r : {k : Fin 4 // k ≠ j}),
    (Finset.univ.filter fun k => joined h k = r).card = if r.1 = i then 2 else 1 := by decide

/-- A tube between the circles `i` and `j` of four and discs on the other two. -/
noncomputable def tubeBetween {i j : Fin 4} (h : i ≠ j) :
    DisorientedSurface (DisorientedSmoothing.ofCircles (Fin 4)) DisorientedSmoothing.empty where
  Seam := PEmpty
  Region := {k : Fin 4 // k ≠ j}
  seamOf := isEmptyElim
  regionOf p := joined h (circlePiece (Fin 4) p)
  regionOf_step := fun _ _ hs => by
    rcases hs with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim
  euler r := if r.1 = i then 0 else 1
  dots _ := 0
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty]
    let e : {p : BoundaryPiece (DisorientedSmoothing.ofCircles (Fin 4)) DisorientedSmoothing.empty
          PEmpty // joined h (circlePiece (Fin 4) p) = r} ≃ {k : Fin 4 // joined h k = r} :=
      { toFun := fun p => ⟨circlePiece (Fin 4) p.1, p.2⟩
        invFun := fun k => ⟨inl k.1, k.2⟩
        left_inv := by
          rintro ⟨c | c | ⟨z, -⟩, hp⟩
          exacts [rfl, c.elim, z.elim]
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
    show (if r.1 = i then (0 : ℤ) else 1) = _
    rw [card_joined h r]
    split_ifs <;> norm_num

/-- A tube is a dot on each of its two discs. -/
theorem tubeBetween_eq {i j : Fin 4} (h : i ≠ j) :
    (DisCob.ofSurface (tubeBetween h) : (DisCob.of _ : DisCob R ω) ⟶ _) =
      DisCob.ofSurface ((discs (Fin 4)).addDot i) +
        DisCob.ofSurface ((discs (Fin 4)).addDot j) := by
  classical
  let _ : Fintype (discs (Fin 4)).Region := (inferInstance : Fintype (Fin 4))
  refine ofSurface_neck (X := discs (Fin 4)) (M := tubeBetween h) i j (Equiv.refl _)
    (fun m => isEmptyElim m) (joined h)
    Subtype.val (fun r => Subtype.ext (if_neg r.2)) (fun p => ?_) ?_ (fun x => ?_) (fun r => ?_)
    fun r => ?_
  · rcases p with c | c | ⟨z, -⟩
    exacts [rfl, c.elim, z.elim]
  · exact Subtype.ext ((if_neg h).trans (if_pos rfl).symm)
  · by_cases hx : x = j
    · exact .inr ⟨.inr hx, .inl (if_pos hx)⟩
    · exact .inl (if_neg hx)
  · show (if r.1 = i then (0 : ℤ) else 1) = (∑ x : Fin 4, if joined h x = r then (1 : ℤ) else 0) -
      if joined h i = r then 2 else 0
    have hi : joined h i = r ↔ r.1 = i := by
      exact ⟨fun e => by rw [← e]; exact if_neg h, fun e => Subtype.ext ((if_neg h).trans e.symm)⟩
    rw [Finset.sum_boole, if_congr hi rfl rfl]
    have := card_joined h r
    split_ifs at this ⊢ <;> simp_all
  · exact ((Finset.sum_eq_zero fun x _ => ite_self 0)).symm

/-- The four tube relation follows, over every ring: with four discs in a ball, the two ways of
tubing two pairs agree. -/
theorem four_tubes :
    (DisCob.ofSurface (tubeBetween (i := 0) (j := 1) (by decide)) :
        (DisCob.of _ : DisCob R ω) ⟶ _) +
        DisCob.ofSurface (tubeBetween (i := 2) (j := 3) (by decide)) =
      DisCob.ofSurface (tubeBetween (i := 0) (j := 2) (by decide)) +
        DisCob.ofSurface (tubeBetween (i := 1) (j := 3) (by decide)) := by
  simp only [tubeBetween_eq]
  abel

end fourTubes

/-- **Lemma 2.1 (2), (3)** with genus three set to zero: at `ω = i` a closed connected surface
without dots whose seams can be coloured is zero exactly if it is no torus, whatever its seams. -/
theorem closed_undotted_eq_zero_iff
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] (col : Y.Colouring)
    (hd : ∀ r, Y.dots r = 0) :
    (DisCob.ofSurface Y :
      (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0 ↔
      Y.eulerChar ≠ 0 := by
  have h : Y.degree = Y.eulerChar := by simp [DisorientedSurface.degree, hd]
  refine ⟨fun h0 hχ => one_ne_zero (α := GaussianInt)
    ((closed_surface_free Y (h.trans hχ) col 1).1 (by rw [one_smul, h0])), fun hne => ?_⟩
  exact closed_surface_eq_zero Y (by rwa [h])

section unevaluated

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The local relations but that of two dots. -/
abbrev withoutTwoDots (R : Type) [CommRing R] (ω : Rˣ) : Set (LocalCombination R) :=
  localRelations R ω \ {⟨DisorientedSmoothing.ofCircles Unit,
    Finsupp.single (disc.withDots fun _ => 2) 1⟩}

local instance (C : Type) [Finite C] : IsEmpty (DisorientedSmoothing.ofCircles C).Source :=
  inferInstanceAs (IsEmpty PEmpty)

local instance (C : Type) [Finite C] : IsEmpty (DisorientedSmoothing.ofCircles C).Sink :=
  inferInstanceAs (IsEmpty PEmpty)

/-- **Lemma 2.1 (1) before genus three is evaluated**: a connected surface with a boundary circle
whose seams can be coloured is killed by no scalar but zero, whatever its genus, dots and seams. -/
theorem boundary_free_of_unevaluated {S T : DisorientedSmoothing} [IsEmpty S.Source]
    [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink] (Y : DisorientedSurface S T)
    [Subsingleton Y.Component] [Nonempty Y.Component] [Nonempty (S.Circle ⊕ T.Circle)]
    (col : Y.Colouring) (c : GaussianInt) :
    c • (Finsupp.single (DisorientedCobordism.mk Y) 1 :
        Free.of GaussianInt S ⟶ Free.of GaussianInt T) ∈
      relationSpan (withoutTwoDots GaussianInt gaussianI) _ _ ↔ c = 0 :=
  FurtherTheory.UnevaluatedGenusThree.smul_single_mem_iff Y col c

/-- In particular two dots on a disc, or two handles, are killed by no scalar but zero. -/
theorem twoDots_free_of_unevaluated (g d : ℕ) (c : GaussianInt) :
    c • (Finsupp.single (DisorientedCobordism.mk
          (Handle.connected Discs.circle DisorientedSmoothing.empty g d)) 1 :
        Free.of GaussianInt Discs.circle ⟶ Free.of GaussianInt DisorientedSmoothing.empty) ∈
      relationSpan (withoutTwoDots GaussianInt gaussianI) _ _ ↔ c = 0 := by
  have : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)
  let Y := Handle.connected Discs.circle DisorientedSmoothing.empty g d
  have : Subsingleton Y.Component := ⟨fun a b => Quot.inductionOn a fun _ =>
    Quot.inductionOn b fun _ => rfl⟩
  have : Nonempty Y.Component := ⟨Y.compOf ()⟩
  have : Nonempty (Discs.circle.Circle ⊕ DisorientedSmoothing.empty.Circle) := ⟨inl ()⟩
  exact boundary_free_of_unevaluated Y ⟨fun _ => true, fun z => z.elim⟩ c

/-- **Lemma 2.1 (2) before genus three is evaluated**: a closed connected surface whose seams can be
coloured and whose degree is a multiple of four, as for odd genus, is killed by no scalar but
zero. -/
theorem closed_free_of_unevaluated
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] {m : ℤ} (hdeg : Y.degree = 4 * m)
    (col : Y.Colouring) (c : GaussianInt) :
    c • (Finsupp.single (DisorientedCobordism.mk Y) 1 :
        Free.of GaussianInt DisorientedSmoothing.empty ⟶
          Free.of GaussianInt DisorientedSmoothing.empty) ∈
      relationSpan (withoutTwoDots GaussianInt gaussianI) _ _ ↔ c = 0 :=
  FurtherTheory.UnevaluatedGenusThree.smul_single_closed_mem_iff Y hdeg col c

/-- In particular every surface of odd genus, that of genus three among them, is free: the other
relations leave genus three unevaluated. -/
theorem oddGenus_free_of_unevaluated (k : ℕ) (c : GaussianInt) :
    c • (Finsupp.single (DisorientedCobordism.mk (Handle.connected DisorientedSmoothing.empty
          DisorientedSmoothing.empty (2 * k + 1) 0)) 1 :
        Free.of GaussianInt DisorientedSmoothing.empty ⟶
          Free.of GaussianInt DisorientedSmoothing.empty) ∈
      relationSpan (withoutTwoDots GaussianInt gaussianI) _ _ ↔ c = 0 := by
  let Y := Handle.connected DisorientedSmoothing.empty DisorientedSmoothing.empty (2 * k + 1) 0
  have : Subsingleton Y.Component := ⟨fun a b => Quot.inductionOn a fun _ =>
    Quot.inductionOn b fun _ => rfl⟩
  have : Nonempty Y.Component := ⟨Y.compOf ()⟩
  have hK : Nat.card DisorientedSmoothing.empty.Source = 0 ∧
      Nat.card DisorientedSmoothing.empty.Sink = 0 :=
    ⟨Nat.card_of_isEmpty (α := PEmpty), Nat.card_of_isEmpty (α := PEmpty)⟩
  refine closed_free_of_unevaluated Y (m := -(k : ℤ)) ?_ ⟨fun _ => true, fun z => z.elim⟩ c
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry,
    hK.1, hK.2]
  simp [Y, Handle.connected, finsum_eq_sum_of_fintype]
  ring

/-- **Lemma 2.1 (3), least cases**: a sphere and a double torus vanish before genus three is
evaluated. -/
theorem doubleTorus_zero_of_unevaluated :
    (Finsupp.single (DisorientedCobordism.mk
        (Handle.connected DisorientedSmoothing.empty DisorientedSmoothing.empty 2 0)) 1 :
      Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) ∈
      relationSpan (withoutTwoDots R ω) _ _ ∧
    ∀ T : DisorientedSmoothing,
      (Finsupp.single (DisorientedCobordism.mk (sphere.insertPicture T)) 1 :
      Free.of R (T.disjointUnion DisorientedSmoothing.empty) ⟶ Free.of R T) ∈
      relationSpan (withoutTwoDots R ω) _ _ := by
  refine ⟨?_, fun T => ?_⟩
  · have hh : (addHandle (addHandle sphere ()) ()).IsHomeomorphic
        (Handle.connected DisorientedSmoothing.empty DisorientedSmoothing.empty 2 0) :=
      ⟨Equiv.refl _, Equiv.refl Unit, fun m => isEmptyElim (α := EndMark DisorientedSmoothing.empty
          DisorientedSmoothing.empty) m, fun _ => rfl,
        fun r => by cases r; simp [addHandle, sphere, Handle.connected],
        fun r => by cases r; rfl⟩
    have h := FurtherTheory.UnevaluatedGenusThree.doubleTorus_mem (R := R) (ω := ω)
    have e : (DotReplacement.single (addHandle (addHandle sphere ()) ()) :
        Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) =
        DotReplacement.single
          (Handle.connected DisorientedSmoothing.empty DisorientedSmoothing.empty 2 0) :=
      congrArg (Finsupp.single · (1 : R)) (Quotient.sound hh)
    rw [e] at h
    exact h
  · refine Submodule.subset_span ⟨(⟨_, Finsupp.single sphere 1⟩ : LocalCombination R),
      FurtherTheory.UnevaluatedGenusThree.mem_relations_sphere, T, 𝟙 _, 𝟙 _, ?_⟩
    rw [Category.id_comp, Category.comp_id]
    exact (Finsupp.mapDomain_single (b := (1 : R))
      (f := fun P : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty =>
        DisorientedCobordism.mk (P.insertPicture T))).symm

/-- **The sphere relation is redundant**: where two is invertible and `ω ^ 2 = -1`, the fringe
relations alone kill a sphere, as a seam circle on it costs `ω` from one side and `-ω` from the
other. -/
theorem sphere_of_fringe [Invertible (2 : R)] (hω : (ω : R) ^ 2 = -1) (T : DisorientedSmoothing) :
    (Finsupp.single (DisorientedCobordism.mk (sphere.insertPicture T)) 1 :
      Free.of R (T.disjointUnion DisorientedSmoothing.empty) ⟶ Free.of R T) ∈
      relationSpan ({⟨DisorientedSmoothing.ofCircles Unit,
          Finsupp.single (seamDisc true) 1 - Finsupp.single disc (ω : R)⟩,
        ⟨DisorientedSmoothing.ofCircles Unit,
          Finsupp.single (seamDisc false) 1 - Finsupp.single disc ((ω⁻¹ : Rˣ) : R)⟩} :
        Set (LocalCombination R)) _ _ := by
  have h := Submodule.smul_mem _ (⅟2 * ((ω⁻¹ : Rˣ) : R))
    (FurtherTheory.UnevaluatedGenusThree.sphere_mem_fringe ω T)
  rw [smul_smul] at h
  have e : ⅟2 * ((ω⁻¹ : Rˣ) : R) * ((ω : R) - ((ω⁻¹ : Rˣ) : R)) = 1 := by
    have h1 : ((ω⁻¹ : Rˣ) : R) * ω = 1 := ω.inv_mul
    have h2 : ((ω⁻¹ : Rˣ) : R) * ((ω⁻¹ : Rˣ) : R) = -1 := by
      linear_combination (((ω⁻¹ : Rˣ) : R) * ((ω⁻¹ : Rˣ) : R)) * hω -
        (((ω⁻¹ : Rˣ) : R) * ω + 1) * h1
    linear_combination ⅟2 * h1 - ⅟2 * h2 + invOf_mul_self (2 : R)
  rwa [e, one_smul] at h

/-- **The source's relations are those without two dots**: where two is invertible they span what a
sphere, a torus less two, the neck with halved handles and the fringe relations do, a dot being
half a handle.  Genus three put to zero adds exactly the relation of two dots. -/
theorem withoutTwoDots_iff_undotted [Invertible (2 : R)] {X Y : Free R DisorientedSmoothing}
    (f g : X ⟶ Y) :
    (f - g ∈ relationSpan (withoutTwoDots R ω) X Y ↔
      f - g ∈ relationSpan (FurtherTheory.UnevaluatedGenusThree.undotted R ω) X Y) ∧
    (relationRel ω f g ↔ f - g ∈ relationSpan
      (insert ⟨DisorientedSmoothing.empty, Finsupp.single HalvedHandles.genusThree 1⟩
        (withoutTwoDots R ω)) X Y) :=
  ⟨iff_of_eq (congrArg (f - g ∈ ·)
      (FurtherTheory.UnevaluatedGenusThree.relationSpan_eq_halved ω X Y)),
    iff_of_eq (congrArg (f - g ∈ ·)
      (FurtherTheory.UnevaluatedGenusThree.relationSpan_insert_genusThree ω X Y).symm)⟩

/-- **The relation of two dots is the vanishing of closed surfaces by their degree**: over every
ring the local relations are the others together with the closed surfaces, seams and dots allowed,
of degree other than zero. -/
theorem relationRel_iff_closedDegrees {X Y : Free R DisorientedSmoothing} (f g : X ⟶ Y) :
    relationRel ω f g ↔ f - g ∈ relationSpan (withoutTwoDots R ω ∪
      {r | ∃ Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty,
        Y.degree ≠ 0 ∧ r = ⟨DisorientedSmoothing.empty, Finsupp.single Y 1⟩}) X Y :=
  iff_of_eq (congrArg (f - g ∈ ·)
    (FurtherTheory.UnevaluatedGenusThree.relationSpan_union_closed ω X Y).symm)

/-- **Delooping does not use two dots**: the four products of the discs that deloop a circle and
their sum over the cylinder are as they should be modulo the other relations, so complexes are
simplified identically before genus three is evaluated. -/
theorem deloop_of_unevaluated (T : DisorientedSmoothing) :
    (∀ p q : Bool, (DotReplacement.single (DeloopBeside.cupBeside T (if p then 1 else 0)) :
          Free.of R T ⟶ _) ≫
          DotReplacement.single (DeloopBeside.capBeside T (if q then 1 else 0)) -
        (if p = q then 0 else 𝟙 _) ∈ relationSpan (withoutTwoDots R ω) _ _) ∧
      (DotReplacement.cylinder T : Free.of R (DeloopBeside.withCircle T) ⟶ _) ∈
        relationSpan (withoutTwoDots R ω) _ _ :=
  FurtherTheory.UnevaluatedGenusThree.deloop_mem T

end unevaluated

section oriented

open scoped Classical

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing} [IsEmpty S.Source]
  [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink] [Fintype S.Circle] [Fintype T.Circle]

/-- **The alternating example**: between smoothings of circles without fringes every morphism,
whatever its seams, is a combination of surfaces without seams, discs with at most one dot under
the lower circles and over the upper ones. -/
theorem circles_hom_spanned (x : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) :
    ∃ a : (S.Circle → Bool) → (T.Circle → Bool) → R, x = ∑ d, ∑ e, a d e •
      ((DisCob.ofSurface (DottedDiscs.caps (DisCob.dotsOf fun c => !d c)) :
          (DisCob.of S : DisCob R ω) ⟶ DisCob.of DisorientedSmoothing.empty) ≫
        DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf e))) := by
  choose a ha using fun d : S.Circle → Bool => DisCob.exists_eq_sum_smul_cups (S := T)
    ((DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf d)) :
      (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of S) ≫ x)
  refine ⟨a, ?_⟩
  conv_lhs => rw [← Category.id_comp x, DisCob.id_eq_sum_caps_cups (S := S), Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Category.assoc, ha d, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun e _ => Linear.comp_smul _ _ _ _ _ _

/-- At `ω = i` these are independent, as in the original theory tensored with the Gaussian
integers: `k` circles below and `l` above carry exactly `2 ^ (k + l)` free morphisms. -/
theorem circles_hom_unique (a : (S.Circle → Bool) → (T.Circle → Bool) → GaussianInt) :
    ∑ d, ∑ e, a d e •
      ((DisCob.ofSurface (DottedDiscs.caps (DisCob.dotsOf fun c => !d c)) :
          (DisCob.of S : DisCob GaussianInt gaussianI) ⟶ DisCob.of DisorientedSmoothing.empty) ≫
        DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf e))) = 0 ↔ a = 0 := by
  refine ⟨fun h => funext fun d₀ => funext fun e₀ => ?_, fun h => by simp [h]⟩
  refine (smul_id_empty_gaussian (a d₀ e₀)).1 ?_
  have h' := congrArg (fun z =>
    (DisCob.ofSurface (DottedDiscs.cups (DisCob.dotsOf d₀)) :
        (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ DisCob.of S) ≫ z ≫
      DisCob.ofSurface (DottedDiscs.caps (DisCob.dotsOf fun c => !e₀ c))) h
  simp only [Limits.zero_comp, Limits.comp_zero] at h'
  rw [← h', Preadditive.sum_comp, Preadditive.comp_sum]
  symm
  refine (Finset.sum_eq_single d₀ (fun d _ hd => ?_) (by simp)).trans ?_
  · rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, ← Category.assoc,
      DisCob.cups_comp_caps_not, if_neg (Ne.symm hd), Limits.zero_comp, smul_zero]
  · rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine (Finset.sum_eq_single e₀ (fun e _ he => ?_) (by simp)).trans ?_
    · rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, DisCob.cups_comp_caps_not,
        if_neg he, Limits.comp_zero, Limits.comp_zero, smul_zero]
    · rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, DisCob.cups_comp_caps_not,
        if_pos rfl, Category.comp_id, DisCob.cups_comp_caps_not, if_pos rfl]

end oriented

section alternating

open FurtherTheory

/-- **Theorem 4.1 without end points**: the cobordisms of the disc between alternately oriented
circles, seams and all, are the original theory, over every ring with `ω ^ 2 = -1`. -/
theorem alternating_isEquivalence {R : Type} [CommRing R] {ω : Rˣ} (hω : (ω : R) ^ 2 = -1) :
    (AltCob.functor R ω).IsEquivalence :=
  AltCob.isEquivalence_functor hω

/-- Every smoothing of a link diagram is isomorphic in the disc to an alternately oriented one. -/
theorem alternating_of_link {R : Type} [CommRing R] {ω : Rˣ} {D : Diagram.PD} {o : D.Orientation}
    {s : D.State} {P : DiscSmoothing} (hP : P.smoothing = D.disorientedSmoothing o s) :
    ∃ Q : DiscSmoothing, Q.IsAlternating ∧ Nonempty (DiscCob.of R ω P ≅ DiscCob.of R ω Q) :=
  AltCob.exists_iso_of_link R ω hP

end alternating

section boundaryPoints

open FurtherTheory

/-- **Without boundary points** tangles and the surfaces between them, with a strip over each such
point, are disoriented smoothings and cobordisms. -/
theorem closedTangles_isEquivalence {I O : Type} [IsEmpty I] [IsEmpty O] :
    (closedFunctor I O).IsEquivalence :=
  isEquivalence_closedFunctor

/-- So are they modulo the local relations. -/
theorem tangleCob_isEquivalence {R : Type} [CommRing R] (ω : Rˣ) {I O : Type} [IsEmpty I]
    [IsEmpty O] : (TangleCob.closed I O ω).IsEquivalence :=
  TangleCob.isEquivalence_closed I O ω

/-- **With four boundary points** a saddle and its reverse are the sum of the two ways of putting a
dot on a strip. -/
theorem saddle_comp_saddle {R : Type} [CommRing R] {ω : Rˣ} {σ τ : Bool ≃ Bool} (h : σ ≠ τ) :
    (TangleCob.ofSurface (saddle h) : (TangleCob.of (arcs σ) : TangleCob Bool Bool ω) ⟶ _) ≫
        TangleCob.ofSurface (saddle h.symm) =
      TangleCob.ofSurface (dottedStrips σ true) + TangleCob.ofSurface (dottedStrips σ false) :=
  FurtherTheory.saddle_comp_saddle h

end boundaryPoints

section fringeMoves

open FurtherTheory.Fringe

variable {S T : DisorientedSmoothing} {Y Y' : DisorientedSurface S T}

/-- **Cohomology decides fringe moves**, as the proof of Lemma 2.1 states.  A move removes a small
closed seam or reconnects two seams with fringes facing each other.  Moves lead from one connected
surface with seams to another exactly if these have the same Euler characteristic and, with values
in every cyclic group, the same heights along the boundary: functions on the regions that rise by
one across each seam towards its fringe, so that the seams are their coboundary.  The products over
the ends have heights: as many fringes point one way round each circle as the other. -/
theorem fringeMoves_iff {k : (DisorientedSurface.product S).Region → ℤ} (hk : IsHeight _ k)
    {l : (DisorientedSurface.product T).Region → ℤ} (hl : IsHeight _ l)
    (hY : Nat.card Y.Component = 1) (hY' : Nat.card Y'.Component = 1) (hd : ∀ r, Y.dots r = 0)
    (hd' : ∀ r, Y'.dots r = 0) :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Y') ↔
      Y.eulerChar = Y'.eulerChar ∧
        ∀ (n : ℕ) a b, HasHeight (A := ZMod n) Y a b ↔ HasHeight Y' a b :=
  related_iff hk hl hY hY' hd hd'

/-- So the ends may be smoothings of link diagrams. -/
theorem link_isHeight (D : Diagram.PD) (o : D.Orientation) (s : D.State) :
    ∃ k : (DisorientedSurface.product (D.disorientedSmoothing o s)).Region → ℤ, IsHeight _ k :=
  exists_isHeight (FurtherTheory.exists_markPotential D o s)

/-- Moves remove all seams exactly if the seams are the coboundary of an integral height that is
zero on the boundary. -/
theorem fringeMoves_remove_iff [IsEmpty Y'.Seam] (hY : Nat.card Y.Component = 1)
    (hY' : Nat.card Y'.Component = 1) (hd : ∀ r, Y.dots r = 0) (hd' : ∀ r, Y'.dots r = 0) :
    Related (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Y') ↔
      Y.eulerChar = Y'.eulerChar ∧ HasHeight (A := ℤ) Y (fun _ => 0) fun _ => 0 :=
  related_iff_of_isEmpty hY hY' hd hd'

/-- Two parallel seams around a torus can be removed exactly if their fringes do not point the same
way round. -/
theorem parallel_seams_iff (around : Bool) :
    Related (DisorientedCobordism.mk (seamedTorus around)) (DisorientedCobordism.mk torus) ↔
      around = false :=
  related_torus_iff around

/-- **Moves cost powers of `ω`** modulo the local relations. -/
theorem fringeMoves_cost {R : Type} [CommRing R] {ω : Rˣ} {f g : DisorientedCobordism S T}
    (h : Related f g) :
    ∃ k : ℤ, (DisCob.ofCobordism f : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      ((ω ^ k : Rˣ) : R) • DisCob.ofCobordism g :=
  h.exists_zpow

open scoped Classical in
/-- **A dot crosses every seam** of every surface, closed or not, from the side of its fringe at
`ω⁻²`. -/
theorem dot_across_seam {R : Type} [CommRing R] {ω : Rˣ} (Y : DisorientedSurface S T)
    (z : Y.Seam) :
    (DisCob.ofSurface (Y.withDots (Y.dots + Pi.single (Y.regionOf (inr (inr (z, true)))) 1)) :
        (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      ((ω⁻¹ : Rˣ) : R) ^ 2 • DisCob.ofSurface
        (Y.withDots (Y.dots + Pi.single (Y.regionOf (inr (inr (z, false)))) 1)) := by
  have h (r : Y.Region) : Y.withDots (Y.dots + Pi.single r 1) = Y.addDot r :=
    congrArg Y.withDots (funext fun x => congrArg (Y.dots x + ·) (Pi.single_apply r 1 x))
  rw [h, h]
  exact FurtherTheory.ofSurface_addDot_eq Y z

end fringeMoves

end ClarkMorrisonWalker.CategoryTest

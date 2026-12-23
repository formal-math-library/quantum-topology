/-
Curves of a junction which meet each arc between the legs once.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.EndsFixedIsotopy
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HalvedIsotopy
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.JunctionCurve
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.JunctionPush
import Canon.Lemmas.BordismPresentation.Model.Rigidity.GlueHalves
import Canon.Lemmas.Surface.Intersection

/-!
# The isotopy class of the curve of a junction

The junction `glue W W.reverse` of a standard pair of pants is made of two discs, the doubles of
the halves of the pants.  A curve off the ends which meets their common part in one point of each
doubled arc between the legs, and each disc in an arc, is isotopic to the curve of the junction:
the two points are pushed to the origins, and then the two chords to those of the junction's
curve.

## Main definitions

* `BordismPresentation.Generation.junctionHalf W ι b`: the two discs.

## Main results

* `BordismPresentation.Generation.isBallPair_junctionHalf`: they are discs.
* `BordismPresentation.Generation.isotopic_junctionCurve`: the isotopy, fixing the ends.
-/

open Set Topology Surface BallCut
open scoped Manifold ContDiff unitInterval
open Manifold (halfLineMk)
open Jordan (IsArc)
open BordismPresentation.Model (IsRealSet glueSet glueL_mem_glueSet glueR_mem_glueSet)
open BordismPresentation.Rigidity

noncomputable section

namespace BordismPresentation.Generation

open BordismB

variable (W : BordismB (circle.sum circle) circle)

/-- The double of a half of the pants in the junction. -/
def junctionHalf (ι : W.carrier → ℂ) (b : Bool) : Set (glue W W.reverse).carrier :=
  glueSet (f := W) (g := W.reverse) (pantsHalf ι b) (pantsHalf ι b)

variable {W} {ι : W.carrier → ℂ}

/-- The halves of the reversed pants are real sets. -/
theorem isRealSet_pantsHalf_reverse (hW : IsStandardPants W ι) (b : Bool) :
    IsRealSet (halfCircle b) (halfCircles b) W.reverse (pantsHalf ι b) :=
  ⟨(isRealSet_pantsHalf hW b).outCollar_mem, (isRealSet_pantsHalf hW b).inCollar_mem⟩

/-- The reversed pants have the same ends. -/
theorem endsSet_reverse {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N) :
    endsSet S.reverse = endsSet S :=
  union_comm _ _

/-- A point of the pants lies in the double of a half exactly when it lies in the half. -/
theorem glueL_mem_junctionHalf (hW : IsStandardPants W ι) (b : Bool) (p : W.carrier) :
    glueL W W.reverse p ∈ junctionHalf W ι b ↔ p ∈ pantsHalf ι b :=
  glueL_mem_glueSet (isRealSet_pantsHalf hW b) (isRealSet_pantsHalf_reverse hW b) p

/-- The same in the reversed pants. -/
theorem glueR_mem_junctionHalf (hW : IsStandardPants W ι) (b : Bool) (p : W.carrier) :
    glueR W W.reverse p ∈ junctionHalf W ι b ↔ p ∈ pantsHalf ι b :=
  glueR_mem_glueSet (isRealSet_pantsHalf hW b) (isRealSet_pantsHalf_reverse hW b) p

/-- **The two halves of a junction are discs**, with the rim made of the ends and of the other
half. -/
theorem isBallPair_junctionHalf (hW : IsStandardPants W ι) (b : Bool) :
    IsBallPair ℂ (junctionHalf W ι b)
      (endsSet (glue W W.reverse) ∪ junctionHalf W ι (!b)) := by
  set T := endsSet (glue W W.reverse) ∪ junctionHalf W ι (!b)
  have hg := isGluing_glueL_glueR W W.reverse
  let f : circle.carrier → (glue W W.reverse).carrier := fun y =>
    glueL W W.reverse (W.outCollar (halfLineMk 0, y))
  have hfc : Continuous f := hg.continuous_left.comp
    (W.isOpenEmbedding_outCollar.continuous.comp (continuous_const.prodMk continuous_id))
  have hfi : Function.Injective f := fun y y' e =>
    congrArg Prod.snd (W.injective_outCollar (hg.injective_left e))
  have hA := isBallPair_glueL (isRealSet_pantsHalf hW (!b))
    (isRealSet_pantsHalf_reverse hW (!b)) (isBallPair_pantsHalf hW b)
  have hB := isBallPair_glueR (isRealSet_pantsHalf hW (!b))
    (isRealSet_pantsHalf_reverse hW (!b)) (A := pantsHalf ι b)
    ((endsSet_reverse W).symm ▸ isBallPair_pantsHalf hW b)
  have hD : IsBallPair ℝ (f '' halfCircle b) T := by
    refine isBallPair_congr (Model.Fill.isBallPair_image_of_injOn (isBallPair_halfCircle b)
      hfc.continuousOn hfi.injOn) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine hfi.mem_set_image.trans ?_
    have hT : f y ∈ T ↔ y ∈ halfCircle (!b) := by
      refine ⟨?_, fun h => Or.inr ((glueL_mem_junctionHalf hW _ _).2
        (((isRealSet_pantsHalf hW (!b)).outCollar_mem _ y).2 h))⟩
      rintro (h | h)
      · have hint := (isInteriorPoint_iff_notMem _ (f y)).1 (isInteriorPoint_glueL W W.reverse
          fun x e => W.inCollar_ne_outCollar _ _ e.symm)
        rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
        exacts [absurd hx.symm (hint.1 x), absurd hx.symm (hint.2 x)]
      · exact ((isRealSet_pantsHalf hW (!b)).outCollar_mem _ y).1
          ((glueL_mem_junctionHalf hW _ _).1 h)
    rw [hT]
    exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  refine isBallPair_union_seam (isBallPair_congr hA ?_) (isBallPair_congr hB ?_) hD ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine or_congr Iff.rfl ⟨?_, fun ⟨y, _, hy⟩ => ⟨y, hy⟩⟩
    rintro ⟨y, hy⟩
    refine ⟨y, ?_, hy⟩
    have e := hg.injective_left hy
    exact ((isRealSet_pantsHalf hW b).outCollar_mem _ y).1 (e ▸ hp)
  · rintro _ ⟨p, hp, rfl⟩
    refine or_congr Iff.rfl ⟨?_, fun ⟨y, _, hy⟩ => ⟨y, hy⟩⟩
    rintro ⟨y, hy⟩
    refine ⟨y, ?_, hy⟩
    obtain ⟨z, hz, hz'⟩ := (hg.eq_iff _ _).1 hy
    cases congrArg Prod.snd (W.injective_outCollar hz)
    exact ((isRealSet_pantsHalf hW b).outCollar_mem _ y).1 (hz' ▸ hp :)
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨p, hp, rfl⟩, q, hq, e⟩
      obtain ⟨y, rfl, -⟩ := (hg.eq_iff p q).1 e.symm
      exact ⟨y, ((isRealSet_pantsHalf hW b).outCollar_mem _ y).1 hp, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      have h := ((isRealSet_pantsHalf hW b).outCollar_mem (halfLineMk 0) y).2 hy
      exact ⟨⟨_, h, rfl⟩, _, h, ((hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm⟩

/-- The halves of a junction cover it. -/
theorem junctionHalf_union : junctionHalf W ι true ∪ junctionHalf W ι false = univ := by
  show glueL W W.reverse '' pantsHalf ι true ∪ glueR W W.reverse '' pantsHalf ι true ∪
    (glueL W W.reverse '' pantsHalf ι false ∪ glueR W W.reverse '' pantsHalf ι false) = univ
  rw [union_union_union_comm, ← image_union]
  refine (congrArg₂ (· ∪ ·) ?_ ?_).trans (isGluing_glueL_glueR W W.reverse).range_union
  · rw [pantsHalf_union, image_univ]
  · exact (image_union _ _ _).symm.trans
      ((congrArg _ pantsHalf_union).trans image_univ)

/-- A point lies in both halves of the pants exactly when its model is real. -/
theorem mem_pantsHalf_both {p : W.carrier} :
    p ∈ pantsHalf ι true ∧ p ∈ pantsHalf ι false ↔ (ι p).im = 0 :=
  ⟨fun ⟨h, h'⟩ => le_antisymm h' h, fun h => ⟨h.ge, h.le⟩⟩

/-- Membership in both halves, for either sign. -/
theorem mem_inter_of_mem {α : Type*} {H : Bool → Set α} {b : Bool} {x : α} (h : x ∈ H b)
    (h' : x ∈ H (!b)) : x ∈ H true ∩ H false := by
  cases b
  exacts [⟨h', h⟩, ⟨h, h'⟩]

/-- The origin of the model. -/
theorem exists_origin (hW : IsStandardPants W ι) : ∃ o : W.carrier, ι o = 0 := by
  rw [← mem_range, hW.2.1]
  norm_num

/-- The half of the imaginary axis in a half of the pants is an arc from the origin to the
waist. -/
theorem exists_isArc_imagArc (hW : IsStandardPants W ι) (b : Bool) :
    ∃ o y, ι o = 0 ∧ y ∈ halfCircle b ∧ IsArc (imagArc ι ∩ pantsHalf ι b) o
        (W.outCollar (halfLineMk 0, y)) ∧
      ∀ z, W.outCollar (halfLineMk 0, z) ∈ imagArc ι ∩ pantsHalf ι b → z = y := by
  set sg : ℝ := if b then 1 else -1 with hsg
  have hsg2 : sg * sg = 1 := by cases b <;> simp [hsg]
  have hhalf : ∀ z : ℂ, z ∈ halfPlane b ↔ 0 ≤ sg * z.im := fun z => by
    cases b <;> simp [hsg, halfPlane]
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (⟨0, sg * t⟩ : ℂ) ∈ range ι := fun t ht => by
    have hq : (sg * t) ^ 2 ≤ 1 := by
      rw [mul_pow, sq sg, hsg2, one_mul]
      nlinarith [ht.1, ht.2]
    rw [hW.2.1]
    refine ⟨(sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_, ?_, ?_⟩
    · rw [hn]; simpa using hq
    · refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 ?_
      rw [hn, Complex.add_re, Complex.add_im]
      norm_num
      nlinarith [sq_nonneg (sg * t)]
    · refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 ?_
      rw [hn, Complex.sub_re, Complex.sub_im]
      norm_num
      nlinarith [sq_nonneg (sg * t)]
  have : Nonempty W.carrier := ⟨(exists_origin hW).choose⟩
  let γ : ℝ → W.carrier := fun t => Function.invFun ι ⟨0, sg * t⟩
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, ι (γ t) = ⟨0, sg * t⟩ := fun t ht =>
    Function.invFun_eq (hpt t ht)
  have hγc : ContinuousOn γ (Icc 0 1) := by
    rw [((hW.1.2.1.continuous.isClosedEmbedding hW.1.1).isEmbedding).isInducing.continuousOn_iff]
    refine (Continuous.continuousOn ?_).congr hγ
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))
  have hγi : InjOn γ (Icc 0 1) := fun s hs t ht e => by
    have h := congrArg (fun p => sg * (ι p).im) e
    simp only [hγ s hs, hγ t ht, ← mul_assoc, hsg2, one_mul] at h
    exact h
  have hL : γ '' Icc 0 1 = imagArc ι ∩ pantsHalf ι b := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · show (ι (γ t)).re = 0
        rw [hγ t ht]
      · show ι (γ t) ∈ halfPlane b
        rw [hhalf, hγ t ht, ← mul_assoc, hsg2, one_mul]
        exact ht.1
    · rintro p ⟨hp, hp'⟩
      have hr : ι p ∈ range ι := ⟨p, rfl⟩
      rw [hW.2.1] at hr
      have h := abs_le.1 ((Complex.abs_im_le_norm _).trans hr.1)
      have hs : sg * (ι p).im ∈ Icc (0 : ℝ) 1 :=
        ⟨(hhalf _).1 hp', by cases b <;> simp [hsg] <;> linarith⟩
      refine ⟨_, hs, hW.1.1 ?_⟩
      rw [hγ _ hs, ← mul_assoc, hsg2, one_mul]
      exact Complex.ext hp.symm rfl
  have hout : ∀ w : Circle, ι (W.outCollar (halfLineMk 0, w)) = w := fun w => by
    refine (hW.2.2.2.2 (halfLineMk 0, w)).trans ?_
    rw [show (halfLineMk 0).1 0 = (0 : ℝ) from Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp
  let w : Circle := ⟨⟨0, sg⟩, mem_sphere_zero_iff_norm.2
    ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hn]; nlinarith))⟩
  have h1 : γ 1 = W.outCollar (halfLineMk 0, w) := hW.1.1 (by
    rw [hγ 1 (by simp), mul_one]
    exact (hout w).symm)
  have h0 : ι (γ 0) = 0 := by rw [hγ 0 (by simp), mul_zero]; rfl
  refine ⟨γ 0, w, h0, (hhalf (w : ℂ)).2 (by show 0 ≤ sg * sg; linarith), ?_, fun z hz => ?_⟩
  · have h := IsArc.of_Icc zero_lt_one hγc hγi
    rwa [hL, h1] at h
  · obtain ⟨v, rfl⟩ : ∃ v : Circle, v = z := ⟨z, rfl⟩
    obtain ⟨t, ht, e⟩ := hL.symm.subset hz
    have h2 := hγ t ht
    rw [e, hout v] at h2
    have hv := Circle.normSq_coe v
    rw [h2, Complex.normSq_apply] at hv
    have ht1 : t = 1 := by
      simp only [mul_zero, zero_add] at hv
      have ht2 : t * t = 1 := by linear_combination hv - t * t * hsg2
      nlinarith [ht.1, ht.2]
    subst ht1
    exact Subtype.ext (h2.trans (by rw [mul_one]))

/-- The curve of the junction is an arc in each half, between the two doubled origins. -/
theorem exists_isArc_junctionCurve (hW : IsStandardPants W ι) (b : Bool) :
    ∃ o, ι o = 0 ∧ IsArc (junctionCurve W ι ∩ junctionHalf W ι b) (glueL W W.reverse o)
      (glueR W W.reverse o) := by
  have hg := isGluing_glueL_glueR W W.reverse
  obtain ⟨o, y, ho, hy, harc, huniq⟩ := exists_isArc_imagArc hW b
  have hj : glueL W W.reverse (W.outCollar (halfLineMk 0, y)) =
      glueR W W.reverse (W.outCollar (halfLineMk 0, y)) := (hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have h1 := harc.image hg.continuous_left.continuousOn hg.injective_left.injOn
  have h2 := (harc.image hg.continuous_right.continuousOn hg.injective_right.injOn).symm
  rw [← hj] at h2
  have hU : junctionCurve W ι ∩ junctionHalf W ι b =
      glueL W W.reverse '' (imagArc ι ∩ pantsHalf ι b) ∪
        glueR W W.reverse '' (imagArc ι ∩ pantsHalf ι b) := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, hx⟩
      · exact Or.inl ⟨p, ⟨hp, (glueL_mem_junctionHalf hW b p).1 hx⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨hp, (glueR_mem_junctionHalf hW b p).1 hx⟩, rfl⟩
    · rintro (⟨p, ⟨hp, hp'⟩, rfl⟩ | ⟨p, ⟨hp, hp'⟩, rfl⟩)
      exacts [⟨Or.inl ⟨p, hp, rfl⟩, (glueL_mem_junctionHalf hW b p).2 hp'⟩,
        ⟨Or.inr ⟨p, hp, rfl⟩, (glueR_mem_junctionHalf hW b p).2 hp'⟩]
  refine ⟨o, ho, hU ▸ h1.union h2 (subset_antisymm ?_ ?_)⟩
  · rintro _ ⟨⟨p, hp, rfl⟩, q, -, e⟩
    obtain ⟨z, rfl, -⟩ := (hg.eq_iff p q).1 e.symm
    rw [huniq z hp]
    rfl
  · rintro _ rfl
    exact ⟨h1.right_mem, h2.left_mem⟩

/-- A point of the arc between the legs on a set off the ends of the junction is on no end. -/
theorem notMem_endsSet_of_glueL (hW : IsStandardPants W ι)
    {c : Set (glue W W.reverse).carrier} (hc : Disjoint c (endsSet (glue W W.reverse)))
    {a : W.carrier} (ha : a ∈ legArc ι) (hac : glueL W W.reverse a ∈ c) : a ∉ endsSet W := by
  intro h
  rcases (glueL_mem_endsSet_iff (g := W.reverse) a).2 h with h' | ⟨y, hy⟩
  · exact disjoint_left.1 hc hac h'
  · exact ne_outEnd_of_mem_legArc hW ha y
      ((isGluing_glueL_glueR W W.reverse).injective_left hy).symm

/-- The same in the reversed pants. -/
theorem notMem_endsSet_of_glueR (hW : IsStandardPants W ι)
    {c : Set (glue W W.reverse).carrier} (hc : Disjoint c (endsSet (glue W W.reverse)))
    {a : W.carrier} (ha : a ∈ legArc ι) (hac : glueR W W.reverse a ∈ c) : a ∉ endsSet W := by
  intro h
  rcases (glueR_mem_endsSet_iff (f := W) (g := W.reverse) a).2
      ((endsSet_reverse W).symm ▸ h :) with h' | ⟨y, hy⟩
  · exact disjoint_left.1 hc hac h'
  · obtain ⟨z, -, hz⟩ := ((isGluing_glueL_glueR W W.reverse).eq_iff _ _).1 hy
    exact ne_outEnd_of_mem_legArc hW ha z hz

/-- **The isotopy class of the curve of a junction**: a set off the ends which meets the common
part of the two halves in one point of each doubled arc between the legs, and each half in an arc
with its ends there, is isotopic to the curve of the junction by an isotopy fixing the ends. -/
theorem isotopic_junctionCurve (hW : IsStandardPants W ι)
    {c : Set (glue W W.reverse).carrier} (hc : Disjoint c (endsSet (glue W W.reverse)))
    {a a' : W.carrier} (ha : a ∈ legArc ι) (ha' : a' ∈ legArc ι)
    (hreal : c ∩ (junctionHalf W ι true ∩ junctionHalf W ι false) =
      {glueL W W.reverse a, glueR W W.reverse a'})
    (harc : ∀ b, IsBallPair ℝ (c ∩ junctionHalf W ι b) (c ∩ junctionHalf W ι (!b))) :
    IsotopicFixingEnds (glue W W.reverse) c (junctionCurve W ι) := by
  set H := junctionHalf W ι with hH
  have hg := isGluing_glueL_glueR W W.reverse
  have hcl : glueL W W.reverse a ∈ c := (hreal.symm.subset (Or.inl rfl)).1
  have hcr : glueR W W.reverse a' ∈ c := (hreal.symm.subset (Or.inr rfl)).1
  obtain ⟨P, hPc, hP0, hPfix, hPhalf, hPa⟩ :=
    exists_pants_push hW ha (notMem_endsSet_of_glueL hW hc ha hcl)
  obtain ⟨Q, hQc, hQ0, hQfix, hQhalf, hQa⟩ :=
    exists_pants_push hW ha' (notMem_endsSet_of_glueR hW hc ha' hcr)
  have : CompactSpace W.reverse.carrier := inferInstanceAs (CompactSpace W.carrier)
  obtain ⟨h₁, h₁c, h₁0, h₁l, h₁r⟩ := exists_isotopy_of_pieces hg.continuous_left
    hg.continuous_right hg.injective_left hg.injective_right hg.range_union
    (fun s x => P s x) (fun s x => Q s x) hPc hQc (fun s => (P s).bijective)
    (fun s => (Q s).bijective) (DFunLike.congr_fun hP0) (DFunLike.congr_fun hQ0)
    fun s x z e => by
      obtain ⟨y, hx, hz⟩ := (hg.eq_iff x z).1 e
      exact ⟨hPfix s x (hx ▸ Or.inr ⟨y, rfl⟩), hQfix s z (hz ▸ Or.inr ⟨y, rfl⟩)⟩
  -- the first isotopy keeps halves and ends
  have hcover : ∀ x : (glue W W.reverse).carrier,
      x ∈ range (glueL W W.reverse) ∪ range (glueR W W.reverse) :=
    fun x => hg.range_union.symm.subset (mem_univ x)
  have hkeep : ∀ b x, h₁ 1 x ∈ H b ↔ x ∈ H b := fun b x => by
    rcases hcover x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [h₁l, glueL_mem_junctionHalf hW, glueL_mem_junctionHalf hW]
      exact hPhalf 1 b p
    · exact (Iff.of_eq (congrArg (· ∈ H b) (h₁r 1 p))).trans ((glueR_mem_junctionHalf hW b _).trans
        ((hQhalf 1 b p).trans (glueR_mem_junctionHalf hW b p).symm))
  have hend : ∀ s, ∀ x ∈ endsSet (glue W W.reverse), h₁ s x = x := fun s x hx => by
    rcases hcover x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [h₁l, hPfix s p ((glueL_mem_endsSet_iff p).1 (Or.inl hx))]
    · rw [h₁r, hQfix s p (endsSet_reverse W ▸ (glueR_mem_endsSet_iff p).1 (Or.inl hx) :)]
  set c₁ := h₁ 1 '' c with hc₁
  have hstep : IsotopicFixingEnds (glue W W.reverse) c c₁ := ⟨h₁, h₁c, h₁0, hend, rfl⟩
  obtain ⟨o, ho⟩ := exists_origin hW
  have hreal₁ : c₁ ∩ (H true ∩ H false) = {glueL W W.reverse o, glueR W W.reverse o} := by
    have e : c₁ ∩ (H true ∩ H false) = h₁ 1 '' (c ∩ (H true ∩ H false)) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨x, hx, rfl⟩, h⟩
        exact ⟨x, ⟨hx, (hkeep _ x).1 h.1, (hkeep _ x).1 h.2⟩, rfl⟩
      · rintro _ ⟨x, ⟨hx, h⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, (hkeep _ x).2 h.1, (hkeep _ x).2 h.2⟩
    rw [e, hreal, image_pair, h₁l, hW.1.1 (hPa.trans ho.symm)]
    exact congrArg (fun z => ({glueL W W.reverse o, z} : Set (glue W W.reverse).carrier))
      ((h₁r 1 a').trans (congrArg _ (hW.1.1 (hQa.trans ho.symm))))
  have hoff₁ : Disjoint c₁ (endsSet (glue W W.reverse)) :=
    disjoint_left.2 fun _ ⟨x, hx, hxe⟩ he => by
    subst hxe
    have := (h₁ 1).injective (hend 1 _ he)
    exact disjoint_left.1 hc hx (this ▸ he)
  have himage : ∀ b, h₁ 1 '' H b = H b := fun b => by
    refine subset_antisymm ?_ fun y hy => ⟨(h₁ 1).symm y, ?_, (h₁ 1).apply_symm_apply y⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hkeep b x).2 hx
    · rw [← hkeep, (h₁ 1).apply_symm_apply]
      exact hy
  have harc₁ : ∀ b, IsArc (c₁ ∩ H b) (glueL W W.reverse o) (glueR W W.reverse o) := fun b => by
    have h := (isBallPair_congr (harc b) fun x hx =>
      and_iff_right hx.1 : IsBallPair ℝ (c ∩ H b) (H (!b))).image (h₁ 1)
    rw [image_inter (h₁ 1).injective, ← hc₁, himage, himage] at h
    refine isArc_of_isBallPair h ?_
    rw [inter_assoc, ← hreal₁]
    cases b
    · rw [Bool.not_false, inter_comm (H false)]
    · rfl
  -- the curve of the junction
  have hcurve : ∀ b, IsArc (junctionCurve W ι ∩ H b) (glueL W W.reverse o)
      (glueR W W.reverse o) := fun b => by
    obtain ⟨o', ho', h⟩ := exists_isArc_junctionCurve hW b
    rwa [hW.1.1 (ho'.trans ho.symm)] at h
  have hoffv : Disjoint (junctionCurve W ι) (endsSet (glue W W.reverse)) :=
    disjoint_left.2 fun x hx he => by
    have h := (isInteriorPoint_iff_notMem (glue W W.reverse) x).1
      (isInteriorPoint_junctionCurve hW x hx)
    rcases he with ⟨y, hy⟩ | ⟨y, hy⟩
    exacts [h.1 y hy.symm, h.2 y hy.symm]
  have hrealv : junctionCurve W ι ∩ (H true ∩ H false) ⊆
      {glueL W W.reverse o, glueR W W.reverse o} := by
    rintro x ⟨⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, ht, hf⟩
    · refine Or.inl (congrArg _ (hW.1.1
        ((Complex.ext (show (ι p).re = (0 : ℂ).re from hp) ?_).trans ho.symm)))
      exact mem_pantsHalf_both.1 ⟨(glueL_mem_junctionHalf hW _ p).1 ht,
        (glueL_mem_junctionHalf hW _ p).1 hf⟩
    · refine Or.inr (congrArg _ (hW.1.1
        ((Complex.ext (show (ι p).re = (0 : ℂ).re from hp) ?_).trans ho.symm)))
      exact mem_pantsHalf_both.1 ⟨(glueR_mem_junctionHalf hW _ p).1 ht,
        (glueR_mem_junctionHalf hW _ p).1 hf⟩
  have hrim : ∀ {K : Set (glue W W.reverse).carrier}, Disjoint K (endsSet (glue W W.reverse)) →
      K ∩ (H true ∩ H false) ⊆ {glueL W W.reverse o, glueR W W.reverse o} → ∀ b,
      (K ∩ H b) ∩ (endsSet (glue W W.reverse) ∪ H (!b)) ⊆
        {glueL W W.reverse o, glueR W W.reverse o} := by
    rintro K hK hK' b x ⟨⟨hx, hxb⟩, he | hn⟩
    · exact absurd he (disjoint_left.1 hK hx)
    · exact hK' ⟨hx, mem_inter_of_mem hxb hn⟩
  have hends : ∀ b, glueL W W.reverse o ∈ H b ∧ glueR W W.reverse o ∈ H b := fun b => by
    refine ⟨(glueL_mem_junctionHalf hW b o).2 ?_, (glueR_mem_junctionHalf hW b o).2 ?_⟩ <;>
    · show ι o ∈ halfPlane b
      rw [ho]
      cases b <;> simp [halfPlane]
  choose Φ hΦc hΦb hΦ0 hΦfix hΦim using fun b => exists_chord_isotopy
    (isBallPair_junctionHalf hW b) (harc₁ b) (hcurve b) inter_subset_right inter_subset_right
    (Or.inr (hends (!b)).1) (Or.inr (hends (!b)).2) (hrim hoff₁ hreal₁.subset b)
    (hrim hoffv hrealv b)
  have : ∀ b, CompactSpace (H b) :=
    fun b => isCompact_iff_compactSpace.1 (isBallPair_junctionHalf hW b).isCompact
  obtain ⟨h₂, h₂c, h₂0, h₂t, h₂f⟩ := exists_isotopy_of_pieces
    (f := (Subtype.val : H true → (glue W W.reverse).carrier))
    (g := (Subtype.val : H false → (glue W W.reverse).carrier))
    continuous_subtype_val continuous_subtype_val Subtype.val_injective Subtype.val_injective
    (by rw [Subtype.range_coe, Subtype.range_coe]; exact junctionHalf_union) (Φ true) (Φ false)
    (hΦc true) (hΦc false) (hΦb true) (hΦb false) (hΦ0 true) (hΦ0 false)
    fun s x y e => ⟨hΦfix true s x (Or.inr (e ▸ y.2)), hΦfix false s y (Or.inr (e ▸ x.2))⟩
  have hfinal : h₂ 1 '' c₁ = junctionCurve W ι := by
    have hall : ∀ x : (glue W W.reverse).carrier, x ∈ H true ∪ H false := fun x =>
      junctionHalf_union.symm.subset (mem_univ x)
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases hall x with h | h
      · rw [h₂t 1 ⟨x, h⟩]
        exact ((hΦim true).subset ⟨⟨x, h⟩, ⟨hx, h⟩, rfl⟩).1
      · rw [h₂f 1 ⟨x, h⟩]
        exact ((hΦim false).subset ⟨⟨x, h⟩, ⟨hx, h⟩, rfl⟩).1
    · rcases hall y with h | h
      · obtain ⟨z, hz, e⟩ := (hΦim true).symm.subset ⟨hy, h⟩
        exact ⟨z, hz.1, (h₂t 1 z).trans e⟩
      · obtain ⟨z, hz, e⟩ := (hΦim false).symm.subset ⟨hy, h⟩
        exact ⟨z, hz.1, (h₂f 1 z).trans e⟩
  refine hstep.trans ⟨h₂, h₂c, h₂0, fun s x hx => ?_, hfinal⟩
  rcases junctionHalf_union.symm.subset (mem_univ x) with h | h
  · exact (h₂t s ⟨x, h⟩).trans (congrArg Subtype.val (hΦfix true s ⟨x, h⟩ (Or.inl hx)))
  · exact (h₂f s ⟨x, h⟩).trans (congrArg Subtype.val (hΦfix false s ⟨x, h⟩ (Or.inl hx)))

end BordismPresentation.Generation

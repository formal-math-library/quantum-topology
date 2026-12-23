/-
Sets of real points of bordisms and the classes of isomorphisms which keep them.
-/
import Canon.Bordism.BordismBicat
import Canon.Lemmas.Bordism.Oriented.CompanionCell

/-!
# Real points

A set of real points of a bordism is a set which meets each collar in the segments over given
sets of real points of the two ends.  Gluings and disjoint unions of bordisms with real points
have them, and so has a cylinder.  A class keeps the real points when it is the class of the
mapping cylinder of an isomorphism which carries real points to real points and no other point to
one.  Such classes are closed under composition, inversion, gluing and disjoint union, and the
associators and unitors of the bordism bicategory keep the real points.

## Main definitions

* `BordismPresentation.Model.IsRealSet RM RN f R`: `R` is a set of real points of `f`.
* `BordismPresentation.Model.glueSet`, `sumSet`, `segmentSet`: real points of gluings, disjoint
  unions and cylinders.
* `BordismPresentation.Model.Keeps R R' a`: the class `a` keeps the real points.

## Main results

* `Keeps.vcomp`, `Keeps.hglue`, `Keeps.sum`: the closure.
* `keeps_assoc`, `keeps_leftUnit`: the structure isomorphisms.
* `Keeps.eq_of_rigid`: two classes which keep the real points of a rigid target are equal.
-/

open scoped Manifold ContDiff
open Set Function
open BordismB BordismB.TwoBordism
open Manifold (shrunkCollar collarTwist collarTwist_apply collarTwist_of_notMem_range halfLineMk
  injective_shrunkCollar)
open Unoriented.BordismB (stdShift stdReparam)

noncomputable section

namespace BordismPresentation.Model

variable {m : ℕ} {M N P Q M' N' : ClosedOrientedManifold m}

/-- The set `R` of points of `f` is a set of real points over the sets `RM` and `RN` of real
points of its ends: it meets the collars in the segments over them. -/
structure IsRealSet (RM : Set M.carrier) (RN : Set N.carrier) (f : BordismB M N)
    (R : Set f.carrier) : Prop where
  inCollar_mem : ∀ t x, f.inCollar (t, x) ∈ R ↔ x ∈ RM
  outCollar_mem : ∀ t y, f.outCollar (t, y) ∈ R ↔ y ∈ RN

/-- The real points of a cylinder: the segments over the real points. -/
def segmentSet (RM : Set M.carrier) : Set (cylinder M).carrier :=
  {c | (cylinderDiffeomorph M c).2 ∈ RM}

/-- The real points of a gluing. -/
def glueSet {f : BordismB M N} {g : BordismB N P} (Rf : Set f.carrier) (Rg : Set g.carrier) :
    Set (glue f g).carrier :=
  glueL f g '' Rf ∪ glueR f g '' Rg

/-- The real points of a disjoint union. -/
def sumSet {f : BordismB M N} {g : BordismB M' N'} (Rf : Set f.carrier) (Rg : Set g.carrier) :
    Set (f.sum g).carrier :=
  {p | Sum.elim (· ∈ Rf) (· ∈ Rg) p}

section Glue

variable {RM : Set M.carrier} {RN : Set N.carrier} {RP : Set P.carrier} {f : BordismB M N}
  {g : BordismB N P} {Rf : Set f.carrier} {Rg : Set g.carrier}

theorem glueL_mem_glueSet (hf : IsRealSet RM RN f Rf) (hg : IsRealSet RN RP g Rg) (p : f.carrier) :
    glueL f g p ∈ glueSet Rf Rg ↔ p ∈ Rf := by
  refine ⟨?_, fun hp => Or.inl (mem_image_of_mem _ hp)⟩
  rintro (⟨p', hp', e⟩ | ⟨q, hq, e⟩)
  · rwa [injective_glueInl f g e] at hp'
  · obtain ⟨y, rfl, rfl⟩ := (glueInl_eq_glueInr_iff f g p q).1 e.symm
    exact (hf.outCollar_mem _ y).2 ((hg.inCollar_mem _ y).1 hq)

theorem glueR_mem_glueSet (hf : IsRealSet RM RN f Rf) (hg : IsRealSet RN RP g Rg) (q : g.carrier) :
    glueR f g q ∈ glueSet Rf Rg ↔ q ∈ Rg := by
  refine ⟨?_, fun hq => Or.inr (mem_image_of_mem _ hq)⟩
  rintro (⟨p, hp, e⟩ | ⟨q', hq', e⟩)
  · obtain ⟨y, rfl, rfl⟩ := (glueInl_eq_glueInr_iff f g p q).1 e
    exact (hg.inCollar_mem _ y).2 ((hf.outCollar_mem _ y).1 hp)
  · rwa [injective_glueInr f g e] at hq'

/-- A gluing of bordisms with real points has real points. -/
theorem IsRealSet.glue (hf : IsRealSet RM RN f Rf) (hg : IsRealSet RN RP g Rg) :
    IsRealSet RM RP (BordismB.glue f g) (glueSet Rf Rg) where
  inCollar_mem t x := (glueL_mem_glueSet hf hg _).trans (hf.inCollar_mem t x)
  outCollar_mem t y := (glueR_mem_glueSet hf hg _).trans (hg.outCollar_mem t y)

end Glue

/-- A cylinder has real points. -/
theorem isRealSet_segmentSet (RM : Set M.carrier) :
    IsRealSet RM RM (cylinder M) (segmentSet RM) where
  inCollar_mem _ _ := Iff.rfl
  outCollar_mem _ _ := Iff.rfl

/-- A cylinder read through a diffeomorphism which keeps the real points has real points. -/
theorem isRealSet_ofDiffeo {RM : Set M.carrier} {RN : Set N.carrier}
    (φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hφ : M.orientation.Preserves N.orientation φ) (h : ∀ x, φ x ∈ RN ↔ x ∈ RM) :
    IsRealSet RM RN (BordismB.ofDiffeo φ hφ) (segmentSet RM) where
  inCollar_mem _ _ := Iff.rfl
  outCollar_mem _ y := by
    refine Iff.trans (Iff.of_eq (congrArg (· ∈ RM) ?_)) ((h (φ.symm y)).symm.trans
      (Iff.of_eq (congrArg (· ∈ RN) (φ.apply_symm_apply y))))
    rfl

/-- A disjoint union of bordisms with real points has real points. -/
theorem IsRealSet.sum {RM : Set M.carrier} {RN : Set N.carrier} {RM' : Set M'.carrier}
    {RN' : Set N'.carrier} {f : BordismB M N} {g : BordismB M' N'} {Rf : Set f.carrier}
    {Rg : Set g.carrier} (hf : IsRealSet RM RN f Rf) (hg : IsRealSet RM' RN' g Rg) :
    IsRealSet (M := M.sum M') (N := N.sum N') {x | Sum.elim (· ∈ RM) (· ∈ RM') x}
      {y | Sum.elim (· ∈ RN) (· ∈ RN') y} (f.sum g) (sumSet Rf Rg) where
  inCollar_mem t x := by
    rcases x with x | x
    · exact hf.inCollar_mem t x
    · exact hg.inCollar_mem t x
  outCollar_mem t y := by
    rcases y with y | y
    · exact hf.outCollar_mem t y
    · exact hg.outCollar_mem t y

/-- The class `a` keeps the real points: it is the class of the mapping cylinder of an isomorphism
which carries exactly the real points to real points. -/
def Keeps {S T : BordismB M N} (R : Set S.carrier) (R' : Set T.carrier) (a : Class S T) : Prop :=
  ∃ p : CollarDiffeo S T, a = Class.ofDiffeo p ∧ ∀ x, p x ∈ R' ↔ x ∈ R

section Closure

variable {S T U : BordismB M N} {R : Set S.carrier} {R' : Set T.carrier} {R'' : Set U.carrier}

theorem keeps_ofDiffeo (p : CollarDiffeo S T) (h : ∀ x, p x ∈ R' ↔ x ∈ R) :
    Keeps R R' (Class.ofDiffeo p) :=
  ⟨p, rfl, h⟩

theorem keeps_id (R : Set S.carrier) : Keeps R R (Class.id S) :=
  ⟨CollarDiffeo.refl S, (Class.ofDiffeo_refl S).symm, fun _ => Iff.rfl⟩

theorem Keeps.vcomp {a : Class S T} {b : Class T U} (ha : Keeps R R' a) (hb : Keeps R' R'' b) :
    Keeps R R'' (Class.vcomp a b) := by
  obtain ⟨p, rfl, hp⟩ := ha
  obtain ⟨q, rfl, hq⟩ := hb
  exact ⟨p.trans q, Class.vcomp_ofDiffeo p q, fun x => (hq _).trans (hp x)⟩

/-- A class inverse to one which keeps the real points keeps them. -/
theorem Keeps.inverse {a : Class S T} {b : Class T S} (ha : Keeps R R' a)
    (hab : Class.vcomp a b = Class.id S) : Keeps R' R b := by
  obtain ⟨p, rfl, hp⟩ := ha
  refine ⟨p.symm, ?_, fun y => ?_⟩
  · conv_lhs => rw [← Class.id_vcomp b, ← Class.vcomp_ofDiffeo_symm' p, Class.vcomp_assoc, hab,
      Class.vcomp_id]
  · have h := hp (p.symm y)
    rw [p.apply_symm_apply] at h
    exact h.symm

/-- Two classes which keep the real points are equal when the target is, by a class which keeps
them, a bordism on which only the class of the cylinder keeps them. -/
theorem Keeps.eq_of_rigid {T' : BordismB M N} {R₁ : Set T'.carrier} {e : Class T T'}
    (he : Keeps R' R₁ e)
    (hrigid : ∀ p : CollarDiffeo T' T', (∀ x, p x ∈ R₁ ↔ x ∈ R₁) →
      Class.ofDiffeo p = Class.id T')
    {a b : Class S T} (ha : Keeps R R' a) (hb : Keeps R R' b) : a = b := by
  obtain ⟨g, rfl, hg⟩ := he
  obtain ⟨p, rfl, hp⟩ := ha
  obtain ⟨q, rfl, hq⟩ := hb
  have hd : ∀ x, ((g.symm.trans (p.symm.trans q)).trans g) x ∈ R₁ ↔ x ∈ R₁ := fun x => by
    rw [CollarDiffeo.trans_apply, CollarDiffeo.trans_apply, CollarDiffeo.trans_apply, hg, hq, ← hp,
      ← hg, p.apply_symm_apply, g.apply_symm_apply]
  have e : q = (p.trans g).trans (((g.symm.trans (p.symm.trans q)).trans g).trans g.symm) :=
    CollarDiffeo.ext fun x => by simp
  conv_rhs => rw [e, ← Class.vcomp_ofDiffeo, ← Class.vcomp_ofDiffeo _ g.symm, hrigid _ hd,
    Class.id_vcomp, Class.vcomp_ofDiffeo]
  exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => by simp)

end Closure

section Horizontal

variable {RM : Set M.carrier} {RN : Set N.carrier} {RP : Set P.carrier} {S T : BordismB M N}
  {S' T' : BordismB N P} {R : Set S.carrier} {RT : Set T.carrier} {R' : Set S'.carrier}
  {RT' : Set T'.carrier}

theorem Keeps.hglue {a : Class S T} {b : Class S' T'} (hS : IsRealSet RM RN S R)
    (hT : IsRealSet RM RN T RT) (hS' : IsRealSet RN RP S' R') (hT' : IsRealSet RN RP T' RT')
    (ha : Keeps R RT a) (hb : Keeps R' RT' b) :
    Keeps (glueSet R R') (glueSet RT RT') (Class.hglue a b) := by
  obtain ⟨p, rfl, hp⟩ := ha
  obtain ⟨q, rfl, hq⟩ := hb
  refine ⟨glueDiffeo p q, Class.hglue_ofDiffeo p q, fun x => ?_⟩
  rcases glue_cases S S' x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [glueDiffeo_glueL, glueL_mem_glueSet hT hT', glueL_mem_glueSet hS hS', hp]
  · rw [glueDiffeo_glueR, glueR_mem_glueSet hT hT', glueR_mem_glueSet hS hS', hq]

end Horizontal

theorem Keeps.sum {S T : BordismB M N} {S' T' : BordismB M' N'} {R : Set S.carrier}
    {RT : Set T.carrier} {R' : Set S'.carrier} {RT' : Set T'.carrier} {a : Class S T}
    {b : Class S' T'} (ha : Keeps R RT a) (hb : Keeps R' RT' b) :
    Keeps (sumSet R R') (sumSet RT RT') (Class.sum a b) := by
  obtain ⟨p, rfl, hp⟩ := ha
  obtain ⟨q, rfl, hq⟩ := hb
  refine ⟨p.sum q, Class.sum_ofDiffeo p q, fun x => ?_⟩
  rcases x with x | x
  · exact hp x
  · exact hq x

/-- The associators keep the real points. -/
theorem keeps_assoc {RM : Set M.carrier} {RN : Set N.carrier} {RP : Set P.carrier}
    {RQ : Set Q.carrier} {f : BordismB M N} {g : BordismB N P} {h : BordismB P Q}
    {Rf : Set f.carrier} {Rg : Set g.carrier} {Rh : Set h.carrier}
    (hf : IsRealSet RM RN f Rf) (hg : IsRealSet RN RP g Rg) (hh : IsRealSet RP RQ h Rh) :
    Keeps (glueSet (glueSet Rf Rg) Rh) (glueSet Rf (glueSet Rg Rh))
      (Class.ofDiffeo (assocDiffeo f g h)) := by
  refine keeps_ofDiffeo _ fun x => ?_
  rcases glue_cases (glue f g) h x with ⟨v, rfl⟩ | ⟨w, rfl⟩
  · rcases glue_cases f g v with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [assocDiffeo_left, glueL_mem_glueSet hf (hg.glue hh),
        glueL_mem_glueSet (hf.glue hg) hh, glueL_mem_glueSet hf hg]
    · rw [assocDiffeo_middle, glueR_mem_glueSet hf (hg.glue hh), glueL_mem_glueSet hg hh,
        glueL_mem_glueSet (hf.glue hg) hh, glueR_mem_glueSet hf hg]
  · rw [assocDiffeo_right, glueR_mem_glueSet hf (hg.glue hh), glueR_mem_glueSet hg hh,
      glueR_mem_glueSet (hf.glue hg) hh]

/-- A collar twist along the incoming collar keeps the real points. -/
theorem collarTwist_inCollar_mem {RM : Set M.carrier} {RN : Set N.carrier} {f : BordismB M N}
    {R : Set f.carrier} (hf : IsRealSet RM RN f R) (σ : ℝ → ℝ) (q : f.carrier) :
    collarTwist (shrunkCollar f.inCollar 1) σ q ∈ R ↔ q ∈ R := by
  by_cases hq : q ∈ range (shrunkCollar f.inCollar 1)
  · obtain ⟨⟨s, x⟩, rfl⟩ := hq
    rw [collarTwist_apply (injective_shrunkCollar f.injective_inCollar one_pos)]
    exact (hf.inCollar_mem _ x).trans (hf.inCollar_mem _ x).symm
  · rw [collarTwist_of_notMem_range hq]

/-- A collar twist along the outgoing collar keeps the real points. -/
theorem collarTwist_outCollar_mem {RM : Set M.carrier} {RN : Set N.carrier} {f : BordismB M N}
    {R : Set f.carrier} (hf : IsRealSet RM RN f R) (σ : ℝ → ℝ) (q : f.carrier) :
    collarTwist (shrunkCollar f.outCollar 1) σ q ∈ R ↔ q ∈ R := by
  by_cases hq : q ∈ range (shrunkCollar f.outCollar 1)
  · obtain ⟨⟨s, x⟩, rfl⟩ := hq
    rw [collarTwist_apply (injective_shrunkCollar f.injective_outCollar one_pos)]
    exact (hf.outCollar_mem _ x).trans (hf.outCollar_mem _ x).symm
  · rw [collarTwist_of_notMem_range hq]

section Units

variable {RM : Set M.carrier} {RN : Set N.carrier} {f : BordismB M N} {R : Set f.carrier}

/-- The left unitor carries real points exactly to real points. -/
theorem leftUnitDiffeo_mem_iff (hf : IsRealSet RM RN f R) (x : (glue (cylinder M) f).carrier) :
    leftUnitDiffeo f 1 one_pos x ∈ R ↔ x ∈ glueSet (segmentSet RM) R := by
  rcases glue_cases (cylinder M) f x with ⟨c, rfl⟩ | ⟨q, rfl⟩
  · rw [leftUnitDiffeo_glueL, glueL_mem_glueSet (isRealSet_segmentSet RM) hf]
    exact hf.inCollar_mem _ _
  · rw [leftUnitDiffeo_glueR, glueR_mem_glueSet (isRealSet_segmentSet RM) hf]
    exact collarTwist_inCollar_mem hf _ q

/-- The right unitor carries real points exactly to real points. -/
theorem rightUnitDiffeo_mem_iff (hf : IsRealSet RM RN f R) (x : (glue f (cylinder N)).carrier) :
    rightUnitDiffeo f 1 one_pos x ∈ R ↔ x ∈ glueSet R (segmentSet RN) := by
  rcases glue_cases f (cylinder N) x with ⟨q, rfl⟩ | ⟨c, rfl⟩
  · rw [rightUnitDiffeo_glueL, glueL_mem_glueSet hf (isRealSet_segmentSet RN)]
    exact collarTwist_outCollar_mem hf _ q
  · rw [rightUnitDiffeo_glueR, glueR_mem_glueSet hf (isRealSet_segmentSet RN)]
    exact hf.outCollar_mem _ _

/-- The left unitor keeps the real points. -/
theorem keeps_leftUnit (hf : IsRealSet RM RN f R) :
    Keeps (glueSet (segmentSet RM) R) R (Class.ofDiffeo (leftUnitDiffeo f 1 one_pos)) :=
  keeps_ofDiffeo _ (leftUnitDiffeo_mem_iff hf)

end Units

end BordismPresentation.Model

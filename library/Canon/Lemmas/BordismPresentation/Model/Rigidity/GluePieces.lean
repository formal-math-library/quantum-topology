/-
Pieces of gluings of disjoint unions, and the source of a mate over a companion.
-/
import Canon.Lemmas.BordismPresentation.Model.RealCells
import Canon.Lemmas.BordismPresentation.Model.Rigidity.Chain

/-!
# Pieces of gluings

The pieces of a gluing meet in the seam.  The source `(R ≫ (φ ≫ W)) ≫ 1` of a mate is isomorphic
to `R` followed by `W` read in through `φ`, by an isomorphism which keeps sets of real points, so
it is halved when that gluing is.

## Main results

* `exists_seam_of_mem_images`: the pieces meet in the seam.
* `exists_isHalved_source`: halvings of the source of a mate over a companion.
-/

open scoped Manifold ContDiff
open Set Function BordismB Oriented Oriented.CobBicat
open Manifold (halfLineMk shrunkCollar collarTwist collarTwist_of_notMem_range)
open BordismPresentation.Model (IsRealSet glueSet sumSet segmentSet glueL_mem_glueSet
  glueR_mem_glueSet isRealSet_segmentSet isRealSet_companion companionSet absorbDiffeo_mem_iff
  rightUnitDiffeo_mem_iff)

noncomputable section

namespace BordismPresentation.Rigidity

section Seam

variable {m : ℕ} {M N P M' N' : ClosedOrientedManifold m} {f : BordismB M N} {g : BordismB N P}

/-- A point of the seam, seen from both sides. -/
theorem glue_seam (f : BordismB M N) (g : BordismB N P) (y : N.carrier) :
    glueL f g (f.outCollar (halfLineMk 0, y)) = glueR f g (g.inCollar (halfLineMk 0, y)) :=
  (glueInl_eq_glueInr_iff f g _ _).2 ⟨y, rfl, rfl⟩

/-- A common point of images of the two sides is on the seam. -/
theorem exists_seam_of_mem_images {A : Set f.carrier} {B : Set g.carrier} {x : (glue f g).carrier}
    (hA : x ∈ glueL f g '' A) (hB : x ∈ glueR f g '' B) :
    ∃ y, f.outCollar (halfLineMk 0, y) ∈ A ∧ g.inCollar (halfLineMk 0, y) ∈ B ∧
      x = glueL f g (f.outCollar (halfLineMk 0, y)) := by
  obtain ⟨p, hp, rfl⟩ := hA
  obtain ⟨q, hq, e⟩ := hB
  obtain ⟨y, rfl, rfl⟩ := (glueInl_eq_glueInr_iff f g p q).1 e.symm
  exact ⟨y, hp, hq, rfl⟩

/-- The point of the seam over a point of the middle, as a map. -/
theorem continuous_seam (f : BordismB M N) (g : BordismB N P) :
    Continuous fun y => glueL f g (f.outCollar (halfLineMk 0, y)) :=
  (isGluing_glueL_glueR f g).continuous_left.comp
    ((BordismB.continuous_outCollar f).comp (continuous_const.prodMk continuous_id))

/-- The seam is embedded. -/
theorem injective_seam (f : BordismB M N) (g : BordismB N P) :
    Injective fun y => glueL f g (f.outCollar (halfLineMk 0, y)) := fun _ _ h =>
  congrArg Prod.snd (f.injective_outCollar (injective_glueInl f g h))

/-- Which points of the seam lie in an image of the second side. -/
theorem seam_mem_image_glueR_iff {B : Set g.carrier} (y : N.carrier) :
    glueL f g (f.outCollar (halfLineMk 0, y)) ∈ glueR f g '' B ↔
      g.inCollar (halfLineMk 0, y) ∈ B := by
  rw [glue_seam]
  exact (injective_glueInr f g).mem_set_image

/-- A set of real points of a disjoint union, as images. -/
theorem sumSet_eq {f₁ : BordismB M N} {f₂ : BordismB M' N'} (A : Set f₁.carrier)
    (B : Set f₂.carrier) :
    sumSet A B = ((Sum.inl '' A ∪ Sum.inr '' B : Set (f₁.carrier ⊕ f₂.carrier)) :
      Set (f₁.sum f₂).carrier) := by
  ext (p | p)
  · exact ⟨fun h => .inl ⟨p, h, rfl⟩, fun h => h.elim (fun ⟨_, h, e⟩ => Sum.inl.inj e ▸ h)
      fun ⟨_, _, e⟩ => absurd e Sum.inr_ne_inl⟩
  · exact ⟨fun h => .inr ⟨p, h, rfl⟩, fun h => h.elim (fun ⟨_, _, e⟩ => absurd e Sum.inl_ne_inr)
      fun ⟨_, h, e⟩ => Sum.inr.inj e ▸ h⟩

end Seam

section Source

variable {X X' Y : CobBicat 1}

/-- Reading the incoming end through a diffeomorphism does not change the ends. -/
theorem mem_endsSet_readIn_iff (W : BordismB X.as Y.as) (φ : Tight X' X) (p : W.carrier) :
    p ∈ endsSet (BordismB.readIn W φ) ↔ p ∈ endsSet W := by
  constructor
  · rintro (⟨x, rfl⟩ | h)
    exacts [.inl ⟨φ.1 x, rfl⟩, .inr h]
  · rintro (⟨x, rfl⟩ | h)
    exacts [.inl ⟨φ.1.symm x,
      congrArg (fun y => W.inCollar (halfLineMk 0, y)) (φ.1.apply_symm_apply x)⟩, .inr h]

/-- A halved piece is one after reading in. -/
theorem IsHalvedIn.readIn {W : BordismB X.as Y.as} (φ : Tight X' X) {H : Bool → Set W.carrier}
    {κ : Type*} {e : κ → Set W.carrier} (h : IsHalvedIn (endsSet W) H e) :
    IsHalvedIn (endsSet (BordismB.readIn W φ)) H e :=
  h.congr fun _ p _ => (mem_endsSet_readIn_iff W φ p).symm

/-- **Halvings of the source of a mate over a companion**: a halving of `R` followed by `W` read
in gives one of `(R ≫ (φ ≫ W)) ≫ 1`, with the anchors on the arcs of the same names. -/
theorem exists_isHalved_source (φ : Tight X' X) (W : X ⟶ Y) {R : BordismB Y.as X'.as}
    {RM : Bool → Set X.as.carrier} {RM' : Bool → Set X'.as.carrier} {RA : Bool → Set Y.as.carrier}
    (hφ : ∀ b x, φ.1 x ∈ RM b ↔ x ∈ RM' b) {HR : Bool → Set R.carrier}
    {HW : Bool → Set (BordismB.carrier W)} (hR : ∀ b, IsRealSet (RA b) (RM' b) R (HR b))
    (hW : ∀ b, IsRealSet (RM b) (RA b) W (HW b)) {κ : Type*} [Finite κ]
    {e : κ → Set (glue R (BordismB.readIn W φ)).carrier}
    (h : IsHalved (glue R (BordismB.readIn W φ)) (fun b => glueSet (HR b) (HW b)) e)
    (x : κ → X'.as.carrier)
    (hx : ∀ k, glueL R (BordismB.readIn W φ) (R.outCollar (halfLineMk 0, x k)) ∈ e k) :
    ∃ e' : κ → Set (glue (glue R (glue (BordismB.ofDiffeo φ.1 φ.2) W)) (cylinder Y.as)).carrier,
      IsHalved (glue (glue R (glue (BordismB.ofDiffeo φ.1 φ.2) W)) (cylinder Y.as))
        (fun b => glueSet (glueSet (HR b) (glueSet (companionSet φ (RM' b)) (HW b)))
          (segmentSet (RA b))) e' ∧
      ∀ k, glueL _ (cylinder Y.as) (glueL R (glue (BordismB.ofDiffeo φ.1 φ.2) W)
        (R.outCollar (halfLineMk 0, x k))) ∈ e' k := by
  let f' : BordismB X'.as Y.as := glue (BordismB.ofDiffeo φ.1 φ.2) W
  let q := glueDiffeo (CollarDiffeo.refl R) (absorbDiffeo φ W)
  let p := (rightUnitDiffeo (glue R f') 1 one_pos).trans q
  have hW' : ∀ b, IsRealSet (RM' b) (RA b) (BordismB.readIn W φ) (HW b) := fun b =>
    ⟨fun t y => ((hW b).inCollar_mem t _).trans (hφ b y), (hW b).outCollar_mem⟩
  have hf' : ∀ b, IsRealSet (RM' b) (RA b) f' (glueSet (companionSet φ (RM' b)) (HW b)) :=
    fun b => (isRealSet_companion φ (hφ b)).glue (hW b)
  have hq : ∀ b z, q z ∈ glueSet (HR b) (HW b) ↔
      z ∈ glueSet (HR b) (glueSet (companionSet φ (RM' b)) (HW b)) := fun b z => by
    rcases glue_cases R f' z with ⟨r, rfl⟩ | ⟨w, rfl⟩
    · rw [glueDiffeo_glueL]
      exact (glueL_mem_glueSet (hR b) (hW' b) r).trans (glueL_mem_glueSet (hR b) (hf' b) r).symm
    · rw [glueDiffeo_glueR]
      exact ((glueR_mem_glueSet (hR b) (hW' b) _).trans
        (absorbDiffeo_mem_iff φ (hφ b) (hW b) w)).trans (glueR_mem_glueSet (hR b) (hf' b) w).symm
  have hp : ∀ b, (p ⁻¹' glueSet (HR b) (HW b)) =
      glueSet (glueSet (HR b) (glueSet (companionSet φ (RM' b)) (HW b))) (segmentSet (RA b)) :=
    fun b => Set.ext fun z => by
      have key := (hq b (rightUnitDiffeo (glue R f') 1 one_pos z)).trans
        (rightUnitDiffeo_mem_iff ((hR b).glue (hf' b)) z)
      rw [← CollarDiffeo.trans_apply] at key
      exact key
  have h' := h.of_collarDiffeo p
  simp only [hp] at h'
  refine ⟨_, h', fun k => ?_⟩
  show p _ ∈ e k
  have hnot : glueL R f' (R.outCollar (halfLineMk 0, x k)) ∉
      range (shrunkCollar (glue R f').outCollar 1) := by
    rintro ⟨⟨s, y⟩, hy⟩
    obtain ⟨w, -, hw⟩ := (glueInl_eq_glueInr_iff R f' _ _).1 hy.symm
    exact f'.inCollar_ne_outCollar _ _ hw.symm
  rw [CollarDiffeo.trans_apply, rightUnitDiffeo_glueL, collarTwist_of_notMem_range hnot,
    glueDiffeo_glueL, CollarDiffeo.refl_apply]
  exact hx k

end Source

end BordismPresentation.Rigidity

/-
The counit of the disc whiskered between two surfaces is a slab with a solid cylinder.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Planes
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Slab
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.SplitPieces
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.CGP.GluingExists.Seam

/-!
# The cell which joins two components

A cofold of a disc with its reverse is the product of the disc with a segment, as nothing is
pinched.  Its two ends are the two discs of the source, the outer quarters over the rim are the
sides: so it is the slab on the two discs with the solid cylinder between them, the middle circle
of whose side is the middle circle of the cylinder in the target.  Whiskered between two surfaces it
attaches a handle of index one to the two discs, continued to planes across their rims.

## Main results

* `BordismPresentation.Generation.hasMarkedCell_cofoldDisc`: the cofold is a slab with a cell.
* `BordismPresentation.Generation.hasMarkedCell_mu`, `hasCell_mu`: the whiskered counit of the
  disc, with its feet and, in the first, its belt.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Generation

variable {D : BordismB (ClosedOrientedManifold.empty 1) circle}

/-- The middle circle of the cylinder on the circle. -/
def middleCircle : Set (BordismB.cylinder circle).carrier :=
  (cylinderDiffeomorph circle).symm '' {p | (p.1 : ℝ) = 1 / 2}

/-- A point of the segment lies in one of the three arms. -/
private theorem arms_cases (θ : I) : (∃ u, θ = Fold.lowArm u) ∨ (∃ u, θ = Fold.highArm u) ∨
    ∃ u, θ = Fold.bottomArm u := by
  obtain ⟨h0, h1⟩ := θ.2
  rcases le_or_gt (θ : ℝ) (1 / 4) with h | h
  · exact .inl ⟨⟨4 * θ, by linarith, by linarith⟩, Subtype.ext (by simp [Fold.lowArm])⟩
  rcases le_or_gt (3 / 4) (θ : ℝ) with h' | h'
  · exact .inr (.inl ⟨⟨4 * (1 - θ), by linarith, by linarith⟩,
      Subtype.ext (by simp [Fold.highArm])⟩)
  · exact .inr (.inr ⟨⟨2 * θ - 1 / 2, by linarith, by linarith⟩,
      Subtype.ext (by simp [Fold.bottomArm]; ring)⟩)

/-- A cofold of a disc with its reverse is a slab on the two discs with a solid cylinder between
them, whose middle circle is that of the target; the parametrisation `ψ` of the disc by the closed
unit disc may be any which carries the circle to the rim. -/
theorem hasMarkedCell_cofoldDisc
    {W : TwoBordism (glue (BordismB.reverse D) D) (BordismB.cylinder circle)}
    {q : I × D.carrier → W.carrier} (hq : Fold.IsCofoldMap (Model.BuildInput.reversePoint D) W q)
    (ψ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D.carrier)
    (hψ : ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∃ y, ψ z = D.outCollar (halfLineMk 0, y)) ↔ ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1) :
    HasMarkedCell (Class.mk W) handleEnds (fun x =>
      if x.1.1 = 1 then glueR (BordismB.reverse D) D (ψ x.1.2)
      else glueL (BordismB.reverse D) D (ψ x.1.2)) beltSet middleCircle := by
  have hqi : Injective q := fun a b e =>
    ((hq.eq_iff a b).1 e).elim id fun ⟨x, _⟩ => isEmptyElim x
  have hlow : Injective Fold.lowArm := fun u v e => Subtype.ext (by
    have := congrArg Subtype.val e; simp [Fold.lowArm] at this; linarith)
  have hhigh : Injective Fold.highArm := fun u v e => Subtype.ext (by
    have := congrArg Subtype.val e; simp [Fold.highArm] at this; linarith)
  have hne : ∀ u v, Fold.lowArm u ≠ Fold.highArm v := fun u v e => by
    have := congrArg Subtype.val e
    simp [Fold.lowArm, Fold.highArm] at this
    linarith [u.2.2, v.2.2]
  have hlc : Continuous Fold.lowArm := Continuous.subtype_mk (by fun_prop) _
  have hhc : Continuous Fold.highArm := Continuous.subtype_mk (by fun_prop) _
  have hbc : Continuous Fold.bottomArm := Continuous.subtype_mk (by fun_prop) _
  have hG := isGluing_glueL_glueR (BordismB.reverse D) D
  let f : (D.carrier × I) ⊕ (D.carrier × I) →
      (glue (BordismB.reverse D) D).carrier × I :=
    Sum.elim (fun a => (glueL (BordismB.reverse D) D a.1, a.2))
      fun a => (glueR (BordismB.reverse D) D a.1, a.2)
  let g : (D.carrier × I) ⊕ (D.carrier × I) → W.carrier :=
    Sum.elim (fun a => q (Fold.lowArm a.2, a.1)) fun a => q (Fold.highArm a.2, a.1)
  have hfc : Continuous f :=
    ((hG.continuous_left.comp continuous_fst).prodMk continuous_snd).sumElim
      ((hG.continuous_right.comp continuous_fst).prodMk continuous_snd)
  have hfs : Surjective f := fun ⟨x, τ⟩ => by
    rcases hG.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [⟨.inl (w, τ), rfl⟩, ⟨.inr (w, τ), rfl⟩]
  have hfi : Injective f := by
    rintro (⟨p, τ⟩ | ⟨p, τ⟩) (⟨p', τ'⟩ | ⟨p', τ'⟩) e <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    · exact congrArg Sum.inl (Prod.ext (hG.injective_left h₁) h₂)
    · exact absurd h₁ (glueL_ne_glueR (BordismB.reverse D) D p p')
    · exact absurd h₁.symm (glueL_ne_glueR (BordismB.reverse D) D p' p)
    · exact congrArg Sum.inr (Prod.ext (hG.injective_right h₁) h₂)
  have hgi : Injective g := by
    rintro (⟨p, τ⟩ | ⟨p, τ⟩) (⟨p', τ'⟩ | ⟨p', τ'⟩) e <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hqi e)
    · exact congrArg Sum.inl (Prod.ext h₂ (hlow h₁))
    · exact absurd h₁ (hne _ _)
    · exact absurd h₁.symm (hne _ _)
    · exact congrArg Sum.inr (Prod.ext h₂ (hhigh h₁))
  obtain ⟨c, hci, hc, hcr⟩ := exists_descend hfc hfs
    ((hq.continuous.comp ((hlc.comp continuous_snd).prodMk continuous_fst)).sumElim
      (hq.continuous.comp ((hhc.comp continuous_snd).prodMk continuous_fst)))
    (fun s t => hfi.eq_iff.trans hgi.eq_iff.symm)
  have hL : ∀ p τ, c (glueL (BordismB.reverse D) D p, τ) = q (Fold.lowArm τ, p) := fun p τ =>
    hc (.inl (p, τ))
  have hR : ∀ p τ, c (glueR (BordismB.reverse D) D p, τ) = q (Fold.highArm τ, p) := fun p τ =>
    hc (.inr (p, τ))
  refine ⟨W, c, fun x => q (Fold.bottomArm x.1, ψ x.2), rfl,
    ⟨c.continuous, hci, fun x => ?_, fun u y => ?_, fun u y => ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases hG.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hL, show Fold.lowArm 0 = Fold.left from Subtype.ext (by simp [Fold.lowArm])]
      exact hq.source_left w
    · rw [hR, show Fold.highArm 0 = Fold.right from Subtype.ext (by simp [Fold.highArm])]
      exact hq.source_right w
  · exact (hL _ u).trans (hq.inSide u y)
  · exact (hR _ u).trans (hq.outSide u y)
  · exact hq.continuous.comp
      ((hbc.comp continuous_fst).prodMk (ψ.continuous.comp continuous_snd))
  · intro x x' e
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hqi e)
    refine Prod.ext (Subtype.ext ?_) (ψ.injective h₂)
    have := congrArg Subtype.val h₁
    simp [Fold.bottomArm] at this
    linarith
  · refine eq_univ_of_forall fun w => ?_
    obtain ⟨⟨θ, p⟩, rfl⟩ := hq.surjective w
    rcases arms_cases θ with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact .inl ⟨_, hL p u⟩
    · exact .inl ⟨_, hR p u⟩
    · exact .inr ⟨(u, ψ.symm p), congrArg (fun z => q (Fold.bottomArm u, z)) (ψ.apply_symm_apply p)⟩
  · rintro ⟨⟨u, z⟩, hu⟩
    obtain rfl | rfl : u = 0 ∨ u = 1 := hu
    · simp only [zero_ne_one, if_false]
      exact (congrArg (fun θ => q (θ, ψ z))
        (Subtype.ext (by simp [Fold.bottomArm, Fold.lowArm]))).trans (hL (ψ z) 1).symm
    · simp only [if_true]
      exact (congrArg (fun θ => q (θ, ψ z))
        (Subtype.ext (by norm_num [Fold.bottomArm, Fold.highArm]))).trans (hR (ψ z) 1).symm
  · rintro x ⟨⟨y, τ⟩, e⟩
    rcases hG.exists_eq y with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hL] at e
      have := congrArg Subtype.val (Prod.mk.inj (hqi e)).1
      simp [Fold.bottomArm, Fold.lowArm] at this
      exact .inl (Subtype.ext (by show (x.1 : ℝ) = 0; linarith [x.1.2.1, τ.2.2]))
    · rw [hR] at e
      have := congrArg Subtype.val (Prod.mk.inj (hqi e)).1
      simp [Fold.bottomArm, Fold.highArm] at this
      exact .inr (Subtype.ext (by show (x.1 : ℝ) = 1; linarith [x.1.2.2, τ.2.2]))
  · ext w
    simp only [middleCircle, beltSet, mem_image, mem_ofPred_eq, exists_exists_and_eq_and]
    constructor
    · rintro ⟨⟨u, z⟩, ⟨hu, hz⟩, rfl⟩
      obtain ⟨y, hy⟩ := (hψ z).2 hz
      exact ⟨(u, y), hu, ((congrArg (fun x => q (Fold.bottomArm u, x)) hy).trans
        (hq.target u y)).symm⟩
    · rintro ⟨⟨u, y⟩, hu, rfl⟩
      refine ⟨(u, ψ.symm (D.outCollar (halfLineMk 0, y))),
        ⟨hu, (hψ _).1 ⟨y, ψ.apply_symm_apply _⟩⟩, ?_⟩
      exact (congrArg (fun x => q (Fold.bottomArm u, x)) (ψ.apply_symm_apply _)).trans
        (hq.target u y)

/-- Reversing the parameter of a two-sided collar. -/
private theorem isLocalDiffeomorph_flip {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {β : ℝ × Circle → X}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞ β) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ 2) ∞
      (fun p : ℝ × Circle => β (-p.1, p.2)) := fun p =>
  (((Diffeomorph.mk (Equiv.neg ℝ) contDiff_neg.contMDiff contDiff_neg.contMDiff :
      ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ).prodCongr
    (Diffeomorph.refl (𝓡 1) Circle ∞)).isLocalDiffeomorph p).comp _ _ (hβ (-p.1, p.2))

/-- The whiskered cofold of a disc is a slab with a solid cylinder whose feet are the closed unit
discs of two disjoint planes, one around each disc, the middle circle going to that of the whiskered
cylinder. -/
theorem hasMarkedCell_whisker_cofoldDisc {κ : D.carrier → ℂ} (hD : IsStandardDisc D κ)
    {W : TwoBordism (glue (BordismB.reverse D) D) (BordismB.cylinder circle)}
    {q : I × D.carrier → W.carrier} (hq : Fold.IsCofoldMap (Model.BuildInput.reversePoint D) W q)
    {M P : ClosedOrientedManifold 1} (h : BordismB M circle) (l : BordismB circle P) :
    ∃ d : Bool → EuclideanSpace ℝ (Fin 2) →
        (glue (glue h (glue (BordismB.reverse D) D)) l).carrier,
      HasMarkedCell (Class.hglue (Class.hglue (Class.id h) (Class.mk W)) (Class.id l)) handleEnds
          (footMap d) beltSet
          (glueL _ l '' (glueR h (BordismB.cylinder circle) '' middleCircle)) ∧
        (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ (d i)) ∧ Injective (uncurry d) ∧
        (∃ v, d false 0 = glueL _ l (glueR h _ (glueL _ _ v))) ∧
        ∃ v, d true 0 = glueL _ l (glueR h _ (glueR _ _ v)) := by
  let Dr := BordismB.reverse D
  let S := glue Dr D
  let A := glue h S
  have hh0 : (halfLineMk 0).1 0 = (0 : ℝ) := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hS := isGluing_glueL_glueR Dr D
  have hA := isGluing_glueL_glueR h S
  have hX := isGluing_glueL_glueR A l
  obtain ⟨ψ, hψr, hψ⟩ := exists_plane_of_bicollar hD
  let F₀ : D.carrier → A.carrier := fun x => glueR h S (glueL Dr D x)
  let β₀ : ℝ × Circle → A.carrier := fun p => bicollar h S (glueL h S) (glueR h S) (-p.1, p.2)
  have hF₀ : Injective F₀ := hA.injective_right.comp hS.injective_left
  obtain ⟨d₀, hd₀, hd₀i, hd₀ψ, hd₀r⟩ := hψ F₀ β₀ hF₀
    (fun x hx => (isLocalDiffeomorph_glueL Dr D x).comp _ _
      (hA.isLocalDiffeomorphAt_right _ fun ⟨p, hp, e⟩ =>
        hx ⟨p, hp, hS.injective_left e⟩))
    (isLocalDiffeomorph_flip hA.isLocalDiffeomorph_bicollar)
    (fun p p' e => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hA.injective_bicollar e)
      exact Prod.ext (neg_injective h₁) h₂)
    (fun t ht y => by
      show bicollar h S (glueL h S) (glueR h S) (-(-t), y) = _
      rw [neg_neg]
      exact hA.bicollar_of_nonneg ht y)
    (fun s hs y ⟨x, e⟩ => by
      have h1 := (hA.bicollar_mem_range_right_iff (-s, y)).1 ⟨_, e⟩
      exact absurd h1 (by simp; linarith))
  let F₁ : D.carrier → (glue A l).carrier := fun x => glueL A l (glueR h S (glueR Dr D x))
  let β₁ : ℝ × Circle → (glue A l).carrier := bicollar A l (glueL A l) (glueR A l)
  obtain ⟨d₁, hd₁, hd₁i, hd₁ψ, hd₁r⟩ := hψ F₁ β₁
    (hX.injective_left.comp (hA.injective_right.comp hS.injective_right))
    (fun x hx => ((isLocalDiffeomorph_glueR Dr D x).comp _ _
      (hA.isLocalDiffeomorphAt_right _ fun ⟨p, _, e⟩ =>
        glueL_ne_glueR Dr D (D.outCollar p) x e)).comp _ _
      (hX.isLocalDiffeomorphAt_left _ fun ⟨p, hp, e⟩ =>
        hx ⟨p, hp, hS.injective_right (hA.injective_right e)⟩))
    hX.isLocalDiffeomorph_bicollar hX.injective_bicollar
    (fun t ht y => by
      show bicollar A l (glueL A l) (glueR A l) (-t, y) = _
      exact (bicollar_of_nonpos (W₁ := A) (W₂ := l) (j₁ := glueL A l) (j₂ := glueR A l)
        (neg_nonpos.2 ht) (y : circle.carrier)).trans (congrArg
        (fun r => glueL A l (A.outCollar (halfLineMk r, y))) (neg_neg t)))
    (fun s hs y ⟨x, e⟩ => by
      have h1 := (hX.bicollar_mem_range_left_iff (s, y)).1 ⟨_, e⟩
      exact absurd h1 (not_le.2 hs))
  have hd₀A : ∀ z, d₀ z ∉ A.outCollar '' {p | p.1.1 0 = 0} := fun z => by
    rintro ⟨⟨t, y⟩, ht, e⟩
    rcases hd₀r z with ⟨x, hx⟩ | ⟨s, y', hs, hz⟩
    · exact glueL_ne_glueR Dr D x (D.outCollar (t, y)) (hA.injective_right (hx.trans e.symm))
    · have h1 : β₀ (s, y') ∈ range (glueR h S) := ⟨_, e.trans hz⟩
      exact absurd ((hA.bicollar_mem_range_right_iff (-s, y')).1 h1) (by simp; linarith)
  let d : Bool → EuclideanSpace ℝ (Fin 2) → (glue A l).carrier := fun i =>
    bif i then d₁ else fun z => glueL A l (d₀ z)
  refine ⟨d, ?_, Bool.rec (fun z => (hd₀ z).comp _ _ (hX.isLocalDiffeomorphAt_left _ (hd₀A z)))
    hd₁, ?_, ⟨ψ ⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩,
    ⟨ψ ⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩⟩
  · have hc := ((hasMarkedCell_cofoldDisc hq ψ hψr).hglue_id_left h).hglue_id_right l
    refine (congrArg (fun g => HasMarkedCell _ handleEnds g _ _) (funext fun x => ?_)).mp hc
    obtain ⟨⟨u, z⟩, hu⟩ := x
    obtain rfl | rfl : u = 0 ∨ u = 1 := hu
    · simp only [footMap, zero_ne_one, if_false, decide_false]
      exact (congrArg (glueL A l) (hd₀ψ z)).symm
    · simp only [footMap, if_true, decide_true]
      exact (hd₁ψ z).symm
  · have hne : ∀ z z', glueL A l (d₀ z) ≠ d₁ z' := fun z z' e => by
      rcases hd₁r z' with ⟨x, hx⟩ | ⟨s, y, hs, hz⟩
      · have e' := hX.injective_left (e.trans hx.symm)
        rcases hd₀r z with ⟨x', hx'⟩ | ⟨s, y, hs, hz⟩
        · exact glueL_ne_glueR Dr D x' x (hA.injective_right (hx'.trans e'))
        · exact absurd ((hA.bicollar_mem_range_right_iff (-s, y)).1
            ⟨_, (hz.symm.trans e').symm⟩) (by simp; linarith)
      · exact absurd ((hX.bicollar_mem_range_left_iff (s, y)).1 ⟨_, e.trans hz⟩) (not_le.2 hs)
    rintro ⟨(_ | _), z⟩ ⟨(_ | _), z'⟩ e
    · exact congrArg (Prod.mk false) (hd₀i (hX.injective_left e))
    · exact absurd e (hne z z')
    · exact absurd e.symm (hne z' z)
    · exact congrArg (Prod.mk true) (hd₁i e)
  · exact congrArg (glueL A l) (hd₀ψ ⟨0, mem_closedBall_self zero_le_one⟩)
  · exact hd₁ψ ⟨0, mem_closedBall_self zero_le_one⟩

/-- **The counit of the disc whiskered between two surfaces is a slab with a solid cylinder**,
attached along two planes, the first around the cap and the second around the cup, whose middle
circle is the middle circle of the whiskered cylinder. -/
theorem hasMarkedCell_mu {J : Model.BuildInput} (hJ : J.IsCircleInput)
    {M P : ClosedOrientedManifold 1} (h : BordismB M circle) (l : BordismB circle P) :
    ∃ d : Bool → EuclideanSpace ℝ (Fin 2) → (glue (glue h (glue (BordismB.reverse J.unit) J.unit :
        BordismB circle circle)) l).carrier,
      HasMarkedCell (Class.hglue (Class.hglue (Class.id h) J.mu) (Class.id l)) handleEnds
          (footMap d) beltSet
          (glueL _ l '' (glueR h (BordismB.cylinder circle) '' middleCircle)) ∧
        (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ (d i)) ∧ Injective (uncurry d) ∧
        (∃ v, d false 0 = glueL _ l (glueR h _ (glueL _ _ v))) ∧
        ∃ v, d true 0 = glueL _ l (glueR h _ (glueR _ _ v)) := by
  obtain ⟨W, q, hW, hq⟩ := hJ.mu
  obtain ⟨ι, κ, -, ⟨-, -, D, κ₀, hD, hDD, -⟩, -⟩ := hJ.circleCells
  obtain rfl := eq_of_heq hDD
  rw [← hW]
  exact hasMarkedCell_whisker_cofoldDisc hD hq h l

/-- The counit of the disc whiskered between two surfaces is a slab with a solid cylinder. -/
theorem hasCell_mu {J : Model.BuildInput} (hJ : J.IsCircleInput) {M P : ClosedOrientedManifold 1}
    (h : BordismB M circle) (l : BordismB circle P) :
    ∃ d : Bool → EuclideanSpace ℝ (Fin 2) → (glue (glue h (glue (BordismB.reverse J.unit) J.unit :
        BordismB circle circle)) l).carrier,
      HasCell (Class.hglue (Class.hglue (Class.id h) J.mu) (Class.id l)) handleEnds (footMap d) ∧
        (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡∂ 2) ∞ (d i)) ∧ Injective (uncurry d) ∧
        (∃ v, d false 0 = glueL _ l (glueR h _ (glueL _ _ v))) ∧
        ∃ v, d true 0 = glueL _ l (glueR h _ (glueR _ _ v)) :=
  let ⟨d, hd, hrest⟩ := hasMarkedCell_mu hJ h l
  ⟨d, hd.hasCell, hrest⟩

end BordismPresentation.Generation

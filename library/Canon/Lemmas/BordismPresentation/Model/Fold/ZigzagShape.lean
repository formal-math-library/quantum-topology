/-
The shape of the zigzag of a fold and a cofold.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.ZigzagEdges
import Canon.Lemmas.BordismPresentation.Model.ShapeGlue

/-!
# The shape of a zigzag

Let `W` be a fold of `S` and `S'` and `W'` a cofold.  The whiskered fold fills the lower
cylinder and the fold of the tiling of `[0, 1] × S`, the whiskered cofold the other two tiles, and
the two meet exactly in the three copies of `S`.  So the composite of the zigzag has the shape of
the product `[0, 1] × S` read through the two unit isomorphisms of the gluing.

## Main results

* `BordismPresentation.Model.exists_hglue_shape`: a horizontal composite inside a space.
* `BordismPresentation.Fold.hasShape_zigzag`: the shape of the zigzag.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation

open Model

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

namespace Model

/-- Shapes of two classes inside a space, meeting exactly in their common side, span a shape of
the horizontal composite inside that space, as soon as they agree at the seams of the two
faces. -/
theorem exists_hglue_shape {S T : BordismB M N} {S' T' : BordismB N P} {a : Class S T}
    {b : Class S' T'} {Q₁ : CellShape S T} {Q₂ : CellShape S' T'} (ha : HasShape a Q₁)
    (hb : HasShape b Q₂) {R : Type} [TopologicalSpace R] [T2Space R] (j₁ : Q₁.carrier → R)
    (j₂ : Q₂.carrier → R) (hj₁ : Continuous j₁) (hj₂ : Continuous j₂) (hji₁ : Injective j₁)
    (hji₂ : Injective j₂)
    (hmeet : ∀ x y, j₁ x = j₂ y ↔ ∃ c, x = Q₁.outSide c ∧ y = Q₂.inSide c)
    (hsrc : ∀ y, j₁ (Q₁.src (S.outCollar (halfLineMk 0, y))) =
      j₂ (Q₂.src (S'.inCollar (halfLineMk 0, y))))
    (htgt : ∀ y, j₁ (Q₁.tgt (T.outCollar (halfLineMk 0, y))) =
      j₂ (Q₂.tgt (T'.inCollar (halfLineMk 0, y)))) :
    ∃ Q : CellShape (glue S S') (glue T T'), HasShape (Class.hglue a b) Q ∧
      ∃ j : Q.carrier → R, Continuous j ∧ Injective j ∧ range j = range j₁ ∪ range j₂ ∧
        (∀ p, j (Q.src (glueL S S' p)) = j₁ (Q₁.src p)) ∧
        (∀ p, j (Q.src (glueR S S' p)) = j₂ (Q₂.src p)) ∧
        (∀ q, j (Q.tgt (glueL T T' q)) = j₁ (Q₁.tgt q)) ∧
        (∀ q, j (Q.tgt (glueR T T' q)) = j₂ (Q₂.tgt q)) ∧
        (∀ c, j (Q.inSide c) = j₁ (Q₁.inSide c)) ∧
        ∀ c, j (Q.outSide c) = j₂ (Q₂.outSide c) := by
  let i₁ : Q₁.carrier → ↥(range j₁ ∪ range j₂) := fun x => ⟨j₁ x, .inl ⟨x, rfl⟩⟩
  let i₂ : Q₂.carrier → ↥(range j₁ ∪ range j₂) := fun y => ⟨j₂ y, .inr ⟨y, rfl⟩⟩
  let Q : CellShape (glue S S') (glue T T') :=
    { carrier := ↥(range j₁ ∪ range j₂)
      src := GluedSpace.desc (fun p => i₁ (Q₁.src p)) (fun p => i₂ (Q₂.src p))
        fun y => Subtype.ext (hsrc y)
      tgt := GluedSpace.desc (fun q => i₁ (Q₁.tgt q)) (fun q => i₂ (Q₂.tgt q))
        fun y => Subtype.ext (htgt y)
      inSide := fun c => i₁ (Q₁.inSide c)
      outSide := fun c => i₂ (Q₂.outSide c) }
  have : T2Space Q.carrier := inferInstanceAs (T2Space ↥(range j₁ ∪ range j₂))
  refine ⟨Q, ha.hglue hb Q i₁ i₂ (hj₁.subtype_mk _) (hj₂.subtype_mk _)
      (fun x x' h => hji₁ (congrArg Subtype.val h)) (fun y y' h => hji₂ (congrArg Subtype.val h))
      (eq_univ_of_forall fun r => ?_) (fun x y => Subtype.ext_iff.trans (hmeet x y))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    Subtype.val, continuous_subtype_val, Subtype.val_injective, Subtype.range_coe,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨r, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩ := r
  exacts [.inl ⟨x, rfl⟩, .inr ⟨y, rfl⟩]

end Model

namespace Fold

/-- A map with the fibres of a continuous surjection from a compact space onto a Hausdorff space
descends along it to a continuous injection. -/
theorem exists_descend {A W Z : Type*} [TopologicalSpace A] [TopologicalSpace W]
    [TopologicalSpace Z] [CompactSpace A] [T2Space W] {q : A → W} (hc : Continuous q)
    (hs : Surjective q) {F : A → Z} (hF : Continuous F) (h : ∀ a b, q a = q b ↔ F a = F b) :
    ∃ ψ : W → Z, Continuous ψ ∧ Injective ψ ∧ range ψ = range F ∧ ∀ a, ψ (q a) = F a := by
  let ψ : W → Z := fun w => F (surjInv hs w)
  have hψ : ∀ a, ψ (q a) = F a := fun a => (h _ _).1 (surjInv_eq hs _)
  refine ⟨ψ, ?_, ?_, ?_, hψ⟩
  · rw [(hc.isClosedMap.isQuotientMap hc hs).continuous_iff]
    exact hF.congr fun a => (hψ a).symm
  · intro w w' he
    obtain ⟨a, rfl⟩ := hs w
    obtain ⟨b, rfl⟩ := hs w'
    rw [hψ, hψ] at he
    exact (h a b).2 he
  · rw [← hs.range_comp ψ]
    exact congrArg range (funext hψ)

variable {S : BordismB M N} {S' : BordismB N M} {r : S.carrier → S'.carrier}

/-- The whiskered fold fills the lower cylinder and the fold of the tiling. -/
theorem IsFoldMap.exists_lower {W : TwoBordism (BordismB.cylinder M) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hW : IsFoldMap r W q) :
    ∃ Q : CellShape (glue (BordismB.cylinder M) S) (glue (glue S S') S),
      HasShape (Class.hglue (Class.mk W) (Class.id S)) Q ∧
      ∃ j : Q.carrier → Icc (0 : ℝ) 1 × S.carrier, Continuous j ∧ Injective j ∧
        range j = range (tileFold S) ∪ range (tileBottom S) ∧
        (∀ u x, j (Q.src (glueL (BordismB.cylinder M) S ((cylinderDiffeomorph M).symm (u, x)))) =
          tileFold S (bottomArm u, colIn S (left, x))) ∧
        (∀ p, j (Q.src (glueR (BordismB.cylinder M) S p)) = tileBottom S (left, p)) ∧
        (∀ p, j (Q.tgt (glueL (glue S S') S (glueL S S' p))) = tileFold S (left, p)) ∧
        (∀ p, j (Q.tgt (glueL (glue S S') S (glueR S S' (r p)))) = tileFold S (right, p)) ∧
        (∀ p, j (Q.tgt (glueR (glue S S') S p)) = tileBottom S (right, p)) ∧
        (∀ u x, j (Q.inSide (u, x)) = tileFold S (downArm u, colIn S (left, x))) ∧
        ∀ u y, j (Q.outSide (u, y)) = tileBottom S (u, colOut S (left, y)) := by
  obtain ⟨ψ, hψc, hψi, hψr, hψ⟩ := exists_descend hW.continuous hW.surjective
    (continuous_tiles S).2.1 fun a b => (hW.eq_iff a b).trans (tileFold_eq_iff a b).symm
  have side : ∀ u x, ψ ((shapeOf W).outSide (u, x)) =
      tileFold S (upArm u, S.inCollar (halfLineMk 0, x)) := fun u x =>
    (congrArg ψ (hW.outSide u x).symm).trans (hψ _)
  have seam : ∀ u x, ψ ((shapeOf W).outSide (u, x)) =
      tileBottom S (u, S.inCollar (halfLineMk 0, x)) := fun u x =>
    (side u x).trans ((tileFold_eq_tileBottom_iff _ _).2 ⟨u, x, rfl, rfl⟩)
  obtain ⟨Q, hQ, j, hjc, hji, hjr, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_hglue_shape
    (a := Class.mk W) (Q₁ := shapeOf W) ⟨W, rfl, isShapeOf_shapeOf W⟩ (hasShape_id S) ψ
    (tileBottom S) hψc (continuous_tiles S).1 hψi injective_tileBottom
    (fun w b => by
      obtain ⟨a, rfl⟩ := hW.surjective w
      constructor
      · intro h
        obtain ⟨u, x, rfl, rfl⟩ := (tileFold_eq_tileBottom_iff a b).1 ((hψ a).symm.trans h)
        exact ⟨(u, x), hW.outSide u x, rfl⟩
      · rintro ⟨⟨u, x⟩, hw, rfl⟩
        exact (congrArg ψ hw).trans (seam u x))
    (fun y => (congrArg ψ (shapeOf_outSide_zero W y).symm).trans (seam 0 y))
    (fun y => (congrArg ψ (shapeOf_outSide_one W y).symm).trans (seam 1 y))
  refine ⟨Q, hQ, j, hjc, hji, hjr.trans (congrArg (· ∪ range (tileBottom S)) hψr),
    fun u x => ?_, h₂, fun p => ?_,
    fun p => ?_, h₄, fun u x => ?_, fun u y => h₆ (u, y)⟩
  · rw [h₁]
    exact (congrArg ψ (hW.source u x).symm).trans (hψ _)
  · rw [h₃]
    exact (congrArg ψ (hW.target_left p).symm).trans (hψ _)
  · rw [h₃]
    exact (congrArg ψ (hW.target_right p).symm).trans (hψ _)
  · rw [h₅]
    exact (congrArg ψ (hW.inSide u x).symm).trans (hψ _)

/-- The whiskered cofold fills the upper cylinder and the cofold of the tiling. -/
theorem IsCofoldMap.exists_upper {W : TwoBordism (glue S' S) (BordismB.cylinder N)}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hW : IsCofoldMap r W q) :
    ∃ Q : CellShape (glue S (glue S' S)) (glue S (BordismB.cylinder N)),
      HasShape (Class.hglue (Class.id S) (Class.mk W)) Q ∧
      ∃ j : Q.carrier → Icc (0 : ℝ) 1 × S.carrier, Continuous j ∧ Injective j ∧
        range j = range (tileTop S) ∪ range (tileCofold S) ∧
        (∀ p, j (Q.src (glueL S (glue S' S) p)) = tileTop S (left, p)) ∧
        (∀ p, j (Q.src (glueR S (glue S' S) (glueL S' S (r p)))) = tileCofold S (left, p)) ∧
        (∀ p, j (Q.src (glueR S (glue S' S) (glueR S' S p))) = tileCofold S (right, p)) ∧
        (∀ p, j (Q.tgt (glueL S (BordismB.cylinder N) p)) = tileTop S (right, p)) ∧
        (∀ u y, j (Q.tgt (glueR S (BordismB.cylinder N) ((cylinderDiffeomorph N).symm (u, y)))) =
          tileCofold S (bottomArm u, colOut S (left, y))) ∧
        (∀ u x, j (Q.inSide (u, x)) = tileTop S (u, colIn S (left, x))) ∧
        ∀ u y, j (Q.outSide (u, y)) = tileCofold S (highArm u, colOut S (left, y)) := by
  obtain ⟨ψ, hψc, hψi, hψr, hψ⟩ := exists_descend hW.continuous hW.surjective
    (continuous_tiles S).2.2.1 fun a b => (hW.eq_iff a b).trans (tileCofold_eq_iff a b).symm
  have side : ∀ u y, ψ ((shapeOf W).inSide (u, y)) =
      tileCofold S (lowArm u, S.outCollar (halfLineMk 0, y)) := fun u y =>
    (congrArg ψ (hW.inSide u y).symm).trans (hψ _)
  have seam : ∀ u y, tileTop S (u, S.outCollar (halfLineMk 0, y)) =
      ψ ((shapeOf W).inSide (u, y)) := fun u y =>
    (((tileCofold_eq_tileTop_iff _ _).2 ⟨u, y, rfl, rfl⟩).symm).trans (side u y).symm
  obtain ⟨Q, hQ, j, hjc, hji, hjr, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_hglue_shape
    (b := Class.mk W) (Q₂ := shapeOf W) (hasShape_id S) ⟨W, rfl, isShapeOf_shapeOf W⟩
    (tileTop S) ψ (continuous_tiles S).2.2.2 hψc injective_tileTop hψi
    (fun b w => by
      obtain ⟨a, rfl⟩ := hW.surjective w
      constructor
      · intro h
        obtain ⟨u, y, rfl, rfl⟩ := (tileCofold_eq_tileTop_iff a b).1 ((hψ a).symm.trans h.symm)
        exact ⟨(u, y), rfl, hW.inSide u y⟩
      · rintro ⟨⟨u, y⟩, rfl, hw⟩
        exact (seam u y).trans (congrArg ψ hw.symm))
    (fun y => (seam 0 y).trans (congrArg ψ (shapeOf_inSide_zero W y)))
    (fun y => (seam 1 y).trans (congrArg ψ (shapeOf_inSide_one W y)))
  refine ⟨Q, hQ, j, hjc, hji, hjr.trans (congrArg (range (tileTop S) ∪ ·) hψr), h₁,
    fun p => ?_, fun p => ?_, h₃,
    fun u y => ?_, fun u x => h₅ (u, x), fun u y => ?_⟩
  · rw [h₂]
    exact (congrArg ψ (hW.source_left p).symm).trans (hψ _)
  · rw [h₂]
    exact (congrArg ψ (hW.source_right p).symm).trans (hψ _)
  · rw [h₄]
    exact (congrArg ψ (hW.target u y).symm).trans (hψ _)
  · rw [h₆]
    exact (congrArg ψ (hW.outSide u y).symm).trans (hψ _)

variable (S) in
/-- The product `[0, 1] × S` with the source and the target read through the two unit
isomorphisms of the gluing. -/
def unitShape : CellShape (glue (BordismB.cylinder M) S) (glue S (BordismB.cylinder N)) :=
  ((cylinderShape (S := S) id).relabelSrc (leftUnitDiffeo S 1 one_pos)).relabelTgt
    (rightUnitDiffeo S 1 one_pos)

/-- The composite of the left unit isomorphism and the inverse of the right one has the shape of
the product read through the two. -/
theorem hasShape_unitShape :
    HasShape (Class.vcomp (Class.ofDiffeo (leftUnitDiffeo S 1 one_pos))
      (Class.ofDiffeo (rightUnitDiffeo S 1 one_pos).symm)) (unitShape S) := by
  have h := ((hasShape_id S).ofDiffeo_vcomp (leftUnitDiffeo S 1 one_pos)).vcomp_ofDiffeo
    (rightUnitDiffeo S 1 one_pos).symm
  rw [Class.vcomp_id] at h
  exact h

/-- **The shape of a zigzag.**  The zigzag of a fold and a cofold has the shape of the product
`[0, 1] × S` read through the two unit isomorphisms of the gluing. -/
theorem hasShape_zigzag (hr : Surjective r)
    {W : TwoBordism (BordismB.cylinder M) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (hW : IsFoldMap r W q)
    {W' : TwoBordism (glue S' S) (BordismB.cylinder N)}
    {q' : Icc (0 : ℝ) 1 × S.carrier → W'.carrier} (hW' : IsCofoldMap r W' q') :
    HasShape (Class.vcomp (Class.hglue (Class.mk W) (Class.id S))
      (Class.vcomp (Class.ofDiffeo (assocDiffeo S S' S))
        (Class.hglue (Class.id S) (Class.mk W')))) (unitShape S) := by
  obtain ⟨Q₁, hQ₁, j₁, hc₁, hi₁, hr₁, sL, sR, tL, tM, tR, in₁, out₁⟩ := hW.exists_lower
  obtain ⟨Q₂, hQ₂, j₂, hc₂, hi₂, hr₂, s'L, s'M, s'R, t'L, t'R, in₂, out₂⟩ := hW'.exists_upper
  obtain ⟨G, gsL, gsR, gtL, gtR, gin₁, gin₂, gout₁, gout₂⟩ := exists_straighten S
  have : T2Space (unitShape S).carrier :=
    inferInstanceAs (T2Space (Icc (0 : ℝ) 1 × S.carrier))
  have mid : ∀ t, j₁ (Q₁.tgt t) = j₂ (Q₂.src (assocDiffeo S S' S t)) := fun t => by
    rcases glue_cases (glue S S') S t with ⟨t, rfl⟩ | ⟨p, rfl⟩
    · rcases glue_cases S S' t with ⟨p, rfl⟩ | ⟨p', rfl⟩
      · rw [tL, assocDiffeo_left, s'L]
        exact (tileFold_eq_tileTop_iff _ _).2 ⟨p, rfl, rfl⟩
      · obtain ⟨p, rfl⟩ := hr p'
        rw [tM, assocDiffeo_middle, s'M]
        exact (tileFold_eq_tileCofold_iff _ _).2 ⟨p, rfl, rfl⟩
    · rw [tR, assocDiffeo_right, s'R]
      exact (tileBottom_eq_tileCofold_iff _ _).2 ⟨p, rfl, rfl⟩
  refine HasShape.vcomp hQ₁ (hQ₂.ofDiffeo_vcomp (assocDiffeo S S' S)) (unitShape S)
    (G ∘ j₁) (G ∘ j₂) (G.continuous.comp hc₁) (G.continuous.comp hc₂) (G.injective.comp hi₁)
    (G.injective.comp hi₂) ?_ (fun a b => ⟨fun h => ?_, ?_⟩) (fun p => ?_) (fun p => ?_)
    (fun u x => ?_) (fun u x => ?_) (fun u y => ?_) (fun u y => ?_)
  · refine eq_univ_of_forall fun c => ?_
    obtain ⟨d, rfl⟩ := G.surjective c
    rcases tile_cover d with (h | h) | (h | h)
    · obtain ⟨a, ha⟩ := (Set.ext_iff.1 hr₁ d).2 (Or.inr h)
      exact .inl ⟨a, congrArg G ha⟩
    · obtain ⟨a, ha⟩ := (Set.ext_iff.1 hr₁ d).2 (Or.inl h)
      exact .inl ⟨a, congrArg G ha⟩
    · obtain ⟨b, hb⟩ := (Set.ext_iff.1 hr₂ d).2 (Or.inr h)
      exact .inr ⟨b, congrArg G hb⟩
    · obtain ⟨b, hb⟩ := (Set.ext_iff.1 hr₂ d).2 (Or.inl h)
      exact .inr ⟨b, congrArg G hb⟩
  · have h' : j₁ a = j₂ b := G.injective h
    suffices ∃ t, j₁ a = j₁ (Q₁.tgt t) from
      this.imp fun t ht => ⟨hi₁ ht, hi₂ (h'.symm.trans (ht.trans (mid t)))⟩
    rcases (hr₁ ▸ ⟨a, rfl⟩ : j₁ a ∈ range (tileFold S) ∪ range (tileBottom S)) with
        ⟨a', ha⟩ | ⟨a', ha⟩ <;>
      rcases (hr₂ ▸ ⟨b, rfl⟩ : j₂ b ∈ range (tileTop S) ∪ range (tileCofold S)) with
        ⟨b', hb⟩ | ⟨b', hb⟩
    · obtain ⟨p, hp, -⟩ := (tileFold_eq_tileTop_iff a' b').1 (ha.trans (h'.trans hb.symm))
      exact ⟨_, ha.symm.trans (hp.trans (tL p).symm)⟩
    · obtain ⟨p, hp, -⟩ := (tileFold_eq_tileCofold_iff a' b').1 (ha.trans (h'.trans hb.symm))
      exact ⟨_, ha.symm.trans (hp.trans (tM p).symm)⟩
    · exact absurd (ha.trans (h'.trans hb.symm)) (tileBottom_ne_tileTop a' b')
    · obtain ⟨p, rfl, -⟩ := (tileBottom_eq_tileCofold_iff a' b').1 (ha.trans (h'.trans hb.symm))
      exact ⟨_, ha.symm.trans (tR p).symm⟩
  · rintro ⟨t, rfl, rfl⟩
    exact congrArg G (mid t)
  · show (left, leftUnitDiffeo S 1 one_pos p) = G (j₁ (Q₁.src p))
    rcases glue_cases (BordismB.cylinder M) S p with ⟨c, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨⟨u, x⟩, rfl⟩ : ∃ v, (cylinderDiffeomorph M).symm v = c :=
        ⟨_, (cylinderDiffeomorph M).symm_apply_apply c⟩
      rw [sL, gsL]
    · rw [sR, gsR]
  · show (right, rightUnitDiffeo S 1 one_pos p) = G (j₂ (Q₂.tgt p))
    rcases glue_cases S (BordismB.cylinder N) p with ⟨p, rfl⟩ | ⟨c, rfl⟩
    · rw [t'L, gtL]
    · obtain ⟨⟨u, y⟩, rfl⟩ : ∃ v, (cylinderDiffeomorph N).symm v = c :=
        ⟨_, (cylinderDiffeomorph N).symm_apply_apply c⟩
      rw [t'R, gtR]
  · show (lowerHalf u, colIn S (left, x)) = G (j₁ (Q₁.inSide (u, x)))
    rw [in₁, gin₁]
  · show (upperHalf u, colIn S (left, x)) = G (j₂ (Q₂.inSide (u, x)))
    rw [in₂, gin₂]
  · show (lowerHalf u, colOut S (left, y)) = G (j₁ (Q₁.outSide (u, y)))
    rw [out₁, gout₁]
  · show (upperHalf u, colOut S (left, y)) = G (j₂ (Q₂.outSide (u, y)))
    rw [out₂, gout₂]

end Fold

end BordismPresentation

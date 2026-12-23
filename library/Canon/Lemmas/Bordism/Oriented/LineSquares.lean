/-
Cells of squares in the oriented bordism bicategory follow the lines.
-/
import Canon.Lemmas.Bordism.Oriented.LineMarks

/-!
# Cells of squares follow the lines

The 2-morphism of a diffeomorphism of bordisms which carries the collars to the collars is the
class of a mapping cylinder which follows the collar lines, continued through the cylinders at the
two ends, and which is the diffeomorphism away from the collars.

## Main statements

* `Oriented.CobBicat.exists_lineMap_squareCell`: this description of `squareCell`.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB BordismB.TwoBordism

noncomputable section

namespace Oriented.CobBicat

variable {m : ℕ} {X X' Y Y' : CobBicat m}

/-- No point lies on an incoming and on an outgoing collar line. -/
theorem not_collarLines_inl_inr {M N : ClosedOrientedManifold m} (S : BordismB M N)
    (p : S.carrier) (x : M.carrier) (y : N.carrier) :
    ¬ (collarLines (S := S) p (Sum.inl x) ∧ collarLines (S := S) p (Sum.inr y)) :=
  fun ⟨⟨_, ht⟩, _, ht'⟩ =>
    Set.disjoint_left.1 S.disjoint_range ⟨_, ht.symm⟩ ⟨_, ht'.symm⟩

/-- **The cell of a square follows the lines.**  Let `e` carry the manifold of `f` to that of `g`
and the collars to the collars, over `φ` and `ψ`.  The cell of `e` is the class of the mapping
cylinder of a map which follows the lines of the two composites and carries the point `w` of `f` to
the point `e w` of `g` whenever `w` is outside the outgoing collar of width 1 of `f` and `e w`
outside the incoming collar of width 1 of `g`. -/
theorem exists_lineMap_squareCell {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (e : CoreDiffeo f g) (h : BordismB.IsOver φ.1 ψ.1 e)
    (hin : ∀ t x, e (BordismB.inCollar (M := X.as) (N := Y.as) f (t, x)) =
      BordismB.inCollar (M := X'.as) (N := Y'.as) g (t, φ.1 x))
    (hout : ∀ t y, e (BordismB.outCollar (M := X.as) (N := Y.as) f (t, y)) =
      BordismB.outCollar (M := X'.as) (N := Y'.as) g (t, ψ.1 y)) :
    ∃ Θ : BordismB.carrier (f ≫ companion ψ) → BordismB.carrier (companion φ ≫ g),
      TwoBordism.Class.IsMappingCylinder (M := X.as) (N := Y'.as) (squareCell e h).hom Θ ∧
      IsLineMap ((bicategoryCells m).compLines (f := f) (g := companion ψ) (collarLines (S := f))
          (productLines (S := companion ψ)))
        ((bicategoryCells m).compLines (f := companion φ) (g := g) (productLines (S := companion φ))
          (collarLines (S := g))) Θ ∧
      ∀ w, w ∉ BordismB.outCollar (M := X.as) (N := Y.as) f '' {q | q.1.1 0 < 1} →
        e w ∉ BordismB.inCollar (M := X'.as) (N := Y'.as) g '' {q | q.1.1 0 < 1} →
        Θ (glueL f (companion ψ) w) = glueR (companion φ) g (e w) := by
  obtain ⟨σ, β, a₁, a₂, a₃⟩ := exists_rightUnitDiffeo_form (M := X.as) (N := Y.as) f one_pos
  obtain ⟨σ', β', b₁, b₂, b₃⟩ := exists_leftUnitDiffeo_form (M := X'.as) (N := Y'.as) g one_pos
  let sq := squareDiffeo (isCellMap_of_isOver h)
  let P := (rightUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos).relabelOut ψ
  let Q := (glueDiffeo (companionDiffeo φ) (CollarDiffeo.refl g)).trans
    ((leftUnitDiffeo (M := X'.as) (N := Y'.as) g 1 one_pos).relabelIn φ)
  have he : ∀ x, sq x = e x := fun x => squareDiffeo_apply (isCellMap_of_isOver h) x
  -- the values of the two squeezes
  have hQl : ∀ c, Q (glueL (companion φ) g c) = BordismB.inCollar (M := X'.as) (N := Y'.as) g
      (β' (cylinderDiffeomorph X.as c).1, φ.1 (foot φ c)) := fun c => by
    refine ((congrArg (leftUnitDiffeo (M := X'.as) (N := Y'.as) g 1 one_pos).toDiffeomorph
      (glueDiffeo_glueL (companionDiffeo φ) (CollarDiffeo.refl g) c)).trans (b₁ _)).trans ?_
    refine congrArg (BordismB.inCollar (M := X'.as) (N := Y'.as) g) ?_
    have hc : cylinderDiffeomorph X'.as (companionDiffeo φ c) =
        ((cylinderDiffeomorph X.as c).1, φ.1 (cylinderDiffeomorph X.as c).2) := by
      obtain ⟨⟨u, x⟩, rfl⟩ := (cylinderDiffeomorph X.as).symm.surjective c
      change cylinderDiffeomorph X'.as (cylinderCongrDiffeomorph φ.1
        ((cylinderDiffeomorph X.as).symm (u, x))) = _
      rw [cylinderCongrDiffeomorph_apply]
      exact ((cylinderDiffeomorph X'.as).apply_symm_apply _).trans
        (congrArg (fun q : Set.Icc (0 : ℝ) 1 × X.as.carrier => (q.1, φ.1 q.2))
          ((cylinderDiffeomorph X.as).apply_symm_apply (u, x)).symm)
    exact Prod.ext (congrArg (fun q : Set.Icc (0 : ℝ) 1 × X'.as.carrier => β' q.1) hc)
      (congrArg Prod.snd hc :)
  have hQr : ∀ q, Q (glueR (companion φ) g q) =
      leftUnitDiffeo (M := X'.as) (N := Y'.as) g 1 one_pos
        (glueR (BordismB.cylinder X'.as) g q) := fun q =>
    congrArg (leftUnitDiffeo (M := X'.as) (N := Y'.as) g 1 one_pos).toDiffeomorph
      (glueDiffeo_glueR (companionDiffeo φ) (CollarDiffeo.refl g) q)
  refine ⟨fun r => Q.symm (sq (P r)), ?_, ?_, ?_⟩
  · have hinv : (inUnit φ g).inv = Class.ofDiffeo Q.symm :=
      inv_eq_ofDiffeo (X := X) (Y := Y') _ Q (inUnit_hom_eq_mapCyl φ g)
    have hs : (squareCell e h).hom = Class.ofDiffeo (P.trans (sq.trans Q.symm)) := by
      change (outUnit ψ f).hom ≫ (mapCyl (X := X) (Y := Y') sq).hom ≫ (inUnit φ g).inv = _
      rw [hinv]
      exact (congrArg (Class.vcomp (Class.ofDiffeo P)) (Class.vcomp_ofDiffeo sq Q.symm)).trans
        (Class.vcomp_ofDiffeo _ _)
    exact hs ▸ isMappingCylinder_ofDiffeo (P.trans (sq.trans Q.symm))
  · intro r z hr
    have key : ∀ s : BordismB.carrier g, collarLines (S := BordismB.readIn g φ) s z →
        (bicategoryCells m).compLines (f := companion φ) (g := g) (productLines (S := companion φ)) (collarLines (S := g))
          (Q.symm s) z := by
      intro s hs
      obtain ⟨r', rfl⟩ := Q.toDiffeomorph.surjective s
      rw [show Q.symm (Q.toDiffeomorph.toEquiv r') = r' from Q.symm_apply_apply r']
      rcases z with x | y
      · obtain ⟨t, ht⟩ := hs
        replace ht : Q r' = BordismB.inCollar (M := X'.as) (N := Y'.as) g (t, φ.1 x) := ht
        rcases glue_cases (companion φ) g r' with ⟨c, rfl⟩ | ⟨q, rfl⟩
        · refine Or.inl ⟨c, rfl, (productLines_companion _ _ _).2 (Or.inl (congrArg Sum.inl ?_))⟩
          exact φ.1.injective (congrArg Prod.snd
            (BordismB.injective_inCollar (M := X'.as) (N := Y'.as) g ((hQl c).symm.trans ht))).symm
        · obtain ⟨c, hc⟩ := exists_foot φ x
          suffices ∃ t', q = BordismB.inCollar (M := X'.as) (N := Y'.as) g (t', φ.1 x) from
            Or.inr ⟨q, φ.1 x, rfl, this, c,
              (productLines_companion _ _ _).2 (Or.inl (congrArg Sum.inl hc.symm)),
              (productLines_companion _ _ _).2 (Or.inr (congrArg Sum.inr (congrArg φ.1 hc.symm)))⟩
          by_cases hq : q ∈ BordismB.inCollar (M := X'.as) (N := Y'.as) g '' {q | q.1.1 0 < 1}
          · obtain ⟨⟨t₀, y₀⟩, -, rfl⟩ := hq
            refine ⟨t₀, ?_⟩
            have h1 := BordismB.injective_inCollar (M := X'.as) (N := Y'.as) g
              ((b₂ t₀ y₀).symm.trans ((hQr _).symm.trans ht))
            exact congrArg (fun v => BordismB.inCollar (M := X'.as) (N := Y'.as) g (t₀, v))
              (congrArg Prod.snd h1)
          · exact ⟨t, (b₃ q hq).symm.trans ((hQr q).symm.trans ht)⟩
      · obtain ⟨t, ht⟩ := hs
        replace ht : Q r' = BordismB.outCollar (M := X'.as) (N := Y'.as) g (t, y) := ht
        have dis : ∀ a, BordismB.inCollar (M := X'.as) (N := Y'.as) g a ≠
            BordismB.outCollar (M := X'.as) (N := Y'.as) g (t, y) := fun a ha =>
          Set.disjoint_left.1 (BordismB.disjoint_range (M := X'.as) (N := Y'.as) g) ⟨a, rfl⟩
            ⟨_, ha.symm⟩
        rcases glue_cases (companion φ) g r' with ⟨c, rfl⟩ | ⟨q, rfl⟩
        · exact absurd ((hQl c).symm.trans ht) (dis _)
        · by_cases hq : q ∈ BordismB.inCollar (M := X'.as) (N := Y'.as) g '' {q | q.1.1 0 < 1}
          · obtain ⟨⟨t₀, y₀⟩, -, rfl⟩ := hq
            exact absurd ((b₂ t₀ y₀).symm.trans ((hQr _).symm.trans ht)) (dis _)
          · exact Or.inl ⟨q, rfl, t, (b₃ q hq).symm.trans ((hQr q).symm.trans ht)⟩
    refine key _ ?_
    rcases z with x | z
    · rcases hr with ⟨p, rfl, t, rfl⟩ | ⟨q, y, rfl, -, p, hp, hp'⟩
      · refine ⟨t, (he _).trans ?_⟩
        have hP : P (glueL f (companion ψ) (BordismB.inCollar (M := X.as) (N := Y.as) f (t, x))) =
            BordismB.inCollar (M := X.as) (N := Y.as) f (t, x) :=
          a₃ _ fun ⟨b, _, hb⟩ => Set.disjoint_left.1
            (BordismB.disjoint_range (M := X.as) (N := Y.as) f) ⟨_, rfl⟩ ⟨b, hb⟩
        exact (congrArg e hP).trans (hin t x)
      · exact absurd ⟨hp, hp'⟩ (not_collarLines_inl_inr _ _ _ _)
    · rcases hr with ⟨q, rfl, hq⟩ | ⟨p, y, rfl, hp, q, hq, hq'⟩
      · replace hq := (productLines_companion _ _ _).1 hq
        refine ⟨β (cylinderDiffeomorph Y.as q).1, (he _).trans ?_⟩
        refine ((congrArg e (a₁ q)).trans (hout _ _)).trans ?_
        exact congrArg (fun v => BordismB.outCollar (M := X'.as) (N := Y'.as) g (_, v))
          (Sum.inr.inj (hq.resolve_left Sum.inr_ne_inl)).symm
      · obtain ⟨t, rfl⟩ := hp
        replace hq := (productLines_companion _ _ _).1 hq
        replace hq' := (productLines_companion _ _ _).1 hq'
        refine ⟨σ t, (he _).trans (((congrArg e (a₂ t y)).trans (hout _ _)).trans ?_)⟩
        refine congrArg (fun v => BordismB.outCollar (M := X'.as) (N := Y'.as) g (σ t, v)) ?_
        exact (congrArg ψ.1 (Sum.inl.inj (hq.resolve_right Sum.inl_ne_inr))).trans
          (Sum.inr.inj (hq'.resolve_left Sum.inr_ne_inl)).symm
  · intro w hw hew
    refine (congrArg Q.symm.toDiffeomorph ((congrArg sq.toDiffeomorph (a₃ w hw)).trans (he w))).trans ?_
    exact (congrArg Q.symm.toDiffeomorph ((hQr (e w)).trans (b₃ _ hew))).symm.trans
      (Q.symm_apply_apply _)

end Oriented.CobBicat

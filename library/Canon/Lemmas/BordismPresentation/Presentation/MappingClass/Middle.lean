/-
The middle curve of three neighbouring tori.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.SlidePair

/-!
# The middle curve

In three tori in a row the lantern at the middle handle defines the middle curve.  Two tori placed
behind the first pants and ahead of the last copants carry their stars to the one star of the
middle handle, so the middle curve is their crossing in either placement: it crosses the loops of
both outer tori and misses what the chain of the middle handle misses.

## Main definitions

* `BordismPresentation.MappingClass.middleTwist`: the middle curve.

## Main results

* `behindHom_star`, `behindHom_beforeHom_rightTube`: the star of the middle handle and its
  seventh curve.
* `middleTwist_commute`, `middleTwist_braid`, `middleTwist_braid'`, `middleTwist_lantern`.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Algebra

variable {G : Type*} [Group G] {b p u v x y X : G}

/-- The fourth curve of a lantern at a handle is a chain over the seventh curve of its star. -/
theorem lantern_solve (hx : x * b * x = b * x * b) (hy : y * b * y = b * y * b)
    (hv : v * b * v = b * v * b) (hxy : Commute x y) (hxv : Commute x v) (hyv : Commute y v)
    (hpu : Commute p u) (hp : Commute (p * u) (x * y))
    (hS : (x * y * v * b) ^ 3 = p * u * X) :
    (v * (b * (x * y) * b * (y * x) * v * (b * (x * y) * b * (y * x))⁻¹))⁻¹ *
      (u * p * x * y) = (x * b * y) ^ 4 * X⁻¹ := by
  have hs := star_eq hx hy hv hxy hxv hyv
  have hu : Commute (x * y) v := hxv.mul_left hyv
  have hJ : b * (x * y) * b * (y * x) * v * (b * (x * y) * b * (y * x))⁻¹ =
      b * (x * y) * b * v * (b * (x * y) * b)⁻¹ := by
    rw [← hxy.eq]
    calc _ = b * (x * y) * b * (x * y * v * (x * y)⁻¹) * (b * (x * y) * b)⁻¹ := by group
      _ = _ := by rw [hu.eq, mul_inv_cancel_right]
  rw [hJ, pow_four_chain hx hy hxy, mul_assoc _ x y, ← hpu.eq]
  rw [hS, ← eq_mul_inv_iff_mul_eq] at hs
  rw [hs, ← mul_assoc (x * y), ← hp.eq]
  group

end Algebra

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.IsRibbon)

/-- The middle curve of three tori, defined by the lantern at the middle handle. -/
def middleTwist (b : Aut (torus D)) : Aut ((torus D ≫ torus D) ≫ torus D) :=
  (afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) (leftTube D)) *
      (afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) b) *
          (afterHom (torus D ≫ torus D) (torus D) (joinTube D h) *
            carryHom (α_ (torus D) (torus D) (torus D)).symm
              (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h))) *
          afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) b) *
          (carryHom (α_ (torus D) (torus D) (torus D)).symm
              (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h)) *
            afterHom (torus D ≫ torus D) (torus D) (joinTube D h)) *
        afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) (leftTube D)) *
        (afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) b) *
          (afterHom (torus D ≫ torus D) (torus D) (joinTube D h) *
            carryHom (α_ (torus D) (torus D) (torus D)).symm
              (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h))) *
          afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) b) *
          (carryHom (α_ (torus D) (torus D) (torus D)).symm
              (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h)) *
            afterHom (torus D ≫ torus D) (torus D) (joinTube D h)))⁻¹))⁻¹ *
    (beforeHom (torus D ≫ torus D) (torus D) (leftTube D) *
        afterHom (torus D ≫ torus D) (torus D) (afterHom (torus D) (torus D) (leftTube D)) *
        afterHom (torus D ≫ torus D) (torus D) (joinTube D h) *
      carryHom (α_ (torus D) (torus D) (torus D)).symm
        (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h)))

variable {b : Aut (torus D)} (hbR : b ∈ carriedRight h) (hbL : b ∈ carriedLeft h)
  (hd : rightTube D * b * rightTube D = b * rightTube D * b)
  (hhalf : b * (rightTube D * leftTube D) * b * (leftTube D * rightTube D) *
    (b * (rightTube D * leftTube D) * b * (leftTube D * rightTube D)) =
      sourceHom (torus D) D.twist * targetHom (torus D) D.twist)
  (hlantern : insertHom (torus D) (torus D) D.twist * joinTube D h *
      (afterHom (torus D) (torus D) (b * (rightTube D * leftTube D) * b *
          (leftTube D * rightTube D)) * joinTube D h *
        (afterHom (torus D) (torus D) (b * (rightTube D * leftTube D) * b *
          (leftTube D * rightTube D)))⁻¹) =
    afterHom (torus D) (torus D) (leftTube D * rightTube D) *
      beforeHom (torus D) (torus D) (rightTube D * leftTube D))
  (h' : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)

include hbL hd hhalf hlantern in
/-- The middle curve is the chain of the middle handle over the right tube behind the pants. -/
theorem middleTwist_eq :
    middleTwist h b = behindHom h ((afterHom (torus D) (torus D) (rightTube D) *
      afterHom (torus D) (torus D) b * joinTube D h) ^ 4 *
        (beforeHom (torus D) (torus D) (rightTube D))⁻¹) := by
  let A := afterHom (torus D) (torus D)
  let Θ := behindHom h
  have he := leftTube_braid h hbL hd
  have hde : Commute (A (leftTube D)) (beforeHom (torus D) (torus D) (leftTube D)) :=
    commute_afterHom_beforeHom _ _ _ _
  have hS := congrArg Θ (first_star h hbL hd hhalf hlantern)
  have hx := braid_map Θ (braid_map A hd)
  have hy := braid_map Θ (joinTube_braid h hbL hd)
  have hv := braid_map Θ (braid_map A he)
  have hxy : Commute (Θ (A (rightTube D))) (Θ (joinTube D h)) :=
    (commute_afterHom_insert_joinTube h _).map Θ
  have hxv : Commute (Θ (A (rightTube D))) (Θ (A (leftTube D))) :=
    (((commute_leftTube_rightTube D).symm).map A).map Θ
  have hyv : Commute (Θ (joinTube D h)) (Θ (A (leftTube D))) :=
    (commute_afterHom_insert_joinTube h _).symm.map Θ
  have hpu : Commute (Θ (A (sourceHom (torus D) D.twist)))
      (Θ (beforeHom (torus D) (torus D) (leftTube D))) :=
    (commute_afterHom_sourceHom _ _).map Θ
  have hp : Commute (Θ (A (sourceHom (torus D) D.twist) *
      beforeHom (torus D) (torus D) (leftTube D))) (Θ (A (rightTube D) * joinTube D h)) :=
    (((commute_afterHom_sourceHom _ _).mul_right (commute_afterHom_sourceHom _ _)).mul_left
      ((commute_afterHom_beforeHom _ _ _ _).symm.mul_right
        (commute_beforeHom_insert_joinTube h _))).map Θ
  rw [map_mul, map_mul] at hp
  simp only [map_pow, map_mul] at hS
  have key := lantern_solve hx hy hv hxy hxv hyv hpu hp hS
  have he' := leftTube_mem_carriedLeft h
  simp only [Θ, A, behindHom_afterHom_of_mem h hbL, behindHom_afterHom_of_mem h he',
    behindHom_beforeHom_of_mem h he', behindHom_afterHom_rightTube, behindHom_joinTube,
    behindHom_sourceHom] at key
  rw [map_mul, map_pow, map_mul, map_mul, map_inv, behindHom_afterHom_of_mem h hbL,
    behindHom_afterHom_rightTube, behindHom_joinTube]
  exact key

include hbL hd hhalf hlantern in
/-- **The middle curve misses** the middle loop, the outer left tubes and the joining tubes. -/
theorem middleTwist_commute :
    Commute (middleTwist h b)
        (afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) b)) ∧
      Commute (middleTwist h b) (beforeHom (torus D ≫ torus D) (torus D) (leftTube D)) ∧
      Commute (middleTwist h b)
        (afterHom (torus D ≫ torus D) (torus D) (afterHom (torus D) (torus D) (leftTube D))) ∧
      Commute (middleTwist h b) (afterHom (torus D ≫ torus D) (torus D) (joinTube D h)) ∧
      Commute (middleTwist h b) (carryHom (α_ (torus D) (torus D) (torus D)).symm
        (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h))) := by
  let A := afterHom (torus D) (torus D)
  have hda : Commute (A (rightTube D)) (joinTube D h) := commute_afterHom_insert_joinTube h _
  have hd₁ := braid_map A hd
  have ha := joinTube_braid h hbL hd
  obtain ⟨c₁, c₂, c₃⟩ := half_sq_commute hd₁ ha hda
  rw [← pow_four_chain hd₁ ha hda] at c₁ c₂ c₃
  let X := beforeHom (torus D) (torus D) (rightTube D)
  have hX : ∀ x : Aut (torus D), Commute X⁻¹ (A x) :=
    fun x => (commute_afterHom_beforeHom _ _ _ _).symm.inv_left
  have hXe : Commute X⁻¹ (beforeHom (torus D) (torus D) (leftTube D)) :=
    ((commute_leftTube_rightTube D).symm.map _).inv_left
  have hc : Commute ((A (rightTube D) * A b * joinTube D h) ^ 4)
      (beforeHom (torus D) (torus D) (leftTube D)) :=
    (((commute_afterHom_beforeHom _ _ _ _).mul_left (commute_afterHom_beforeHom _ _ _ _)).mul_left
      (commute_beforeHom_insert_joinTube h _).symm).pow_left 4
  have m₁ := (c₂.mul_left (hX b)).map (behindHom h)
  have m₂ := (hc.mul_left hXe).map (behindHom h)
  have m₃ := (commute_afterHom_sourceHom D.twist
    ((A (rightTube D) * A b * joinTube D h) ^ 4 * X⁻¹)).symm.map (behindHom h)
  have m₄ := (c₁.mul_left (hX _)).map (behindHom h)
  have hXa : Commute X (joinTube D h) := commute_beforeHom_insert_joinTube h _
  have m₅ := (c₃.mul_left hXa.inv_left).map (behindHom h)
  have hb := middleTwist_eq h hbL hd hhalf hlantern
  simp only [A, X] at m₁ m₂ m₃ m₄ m₅
  rw [← hb] at m₁ m₂ m₃ m₄ m₅
  rw [behindHom_afterHom_of_mem h hbL] at m₁
  rw [behindHom_beforeHom_of_mem h (leftTube_mem_carriedLeft h)] at m₂
  rw [behindHom_sourceHom] at m₃
  rw [behindHom_afterHom_rightTube] at m₄
  rw [behindHom_joinTube] at m₅
  exact ⟨m₁, m₂, m₃, m₄, m₅⟩

include hbR hbL hd hhalf hlantern h' in
/-- **The middle curve crosses the loop of the last torus.** -/
theorem middleTwist_braid' :
    middleTwist h b * beforeHom (torus D ≫ torus D) (torus D) b * middleTwist h b =
      beforeHom (torus D ≫ torus D) (torus D) b * middleTwist h b *
        beforeHom (torus D ≫ torus D) (torus D) b := by
  rw [middleTwist_eq h hbL hd hhalf hlantern, ← behindHom_beforeHom_of_mem h hbL]
  exact braid_map (behindHom h) (chainRight_braid h hbR hbL hd hhalf hlantern h')

include hbL hd hhalf hlantern in
/-- **The star of the middle handle**, with the right tube of the pair behind for its seventh
curve. -/
theorem behindHom_star :
    (afterHom (torus D ≫ torus D) (torus D) (joinTube D h) *
        carryHom (α_ (torus D) (torus D) (torus D)).symm
          (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h)) *
        afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) (leftTube D)) *
        afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) b)) ^ 3 =
      afterHom (torus D ≫ torus D) (torus D) (afterHom (torus D) (torus D) (leftTube D)) *
        beforeHom (torus D ≫ torus D) (torus D) (leftTube D) *
          behindHom h (beforeHom (torus D) (torus D) (rightTube D)) := by
  have he' := leftTube_mem_carriedLeft h
  have S₁ := congrArg (behindHom h) (first_star h hbL hd hhalf hlantern)
  simpa only [map_pow, map_mul, behindHom_afterHom_of_mem h hbL, behindHom_afterHom_of_mem h he',
    behindHom_beforeHom_of_mem h he', behindHom_afterHom_rightTube, behindHom_joinTube,
    behindHom_sourceHom] using S₁

include hbR hbL hd hhalf hlantern h' in
/-- **The curve behind the middle torus**: the right tube of the last torus behind is that of the
first torus ahead. -/
theorem behindHom_beforeHom_rightTube :
    behindHom h (beforeHom (torus D) (torus D) (rightTube D)) =
      aheadHom h (afterHom (torus D) (torus D) (rightTube D)) := by
  have he' := leftTube_mem_carriedLeft h
  have S₁ := behindHom_star h hbL hd hhalf hlantern
  have S₂ := congrArg (aheadHom h) (second_star h hbR hbL hd hhalf h')
  simp only [map_pow, map_mul, aheadHom_of_fixed h (pairHom_beforeHom_of_mem h hbL),
    aheadHom_of_fixed h (pairHom_beforeHom_of_mem h he'),
    aheadHom_of_fixed h (pairHom_afterHom_of_mem h he'),
    aheadHom_of_fixed h (pairHom_joinTube h), aheadHom_beforeHom_rightTube,
    aheadHom_targetHom] at S₂
  have hxy : Commute (afterHom (torus D ≫ torus D) (torus D) (joinTube D h))
      (carryHom (α_ (torus D) (torus D) (torus D)).symm
        (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h))) := by
    rw [← behindHom_afterHom_rightTube, ← behindHom_joinTube]
    exact (commute_afterHom_insert_joinTube h _).map _
  rw [← hxy.eq] at S₂
  rw [S₁, (commute_afterHom_beforeHom _ _ _ _).eq] at S₂
  exact mul_left_cancel S₂

include hbR hbL hd hhalf hlantern h' in
/-- **The middle curve crosses the loop of the first torus.** -/
theorem middleTwist_braid :
    middleTwist h b *
        afterHom (torus D ≫ torus D) (torus D) (afterHom (torus D) (torus D) b) *
      middleTwist h b =
      afterHom (torus D ≫ torus D) (torus D) (afterHom (torus D) (torus D) b) * middleTwist h b *
        afterHom (torus D ≫ torus D) (torus D) (afterHom (torus D) (torus D) b) := by
  let A := afterHom (torus D) (torus D)
  have hX := behindHom_beforeHom_rightTube h hbR hbL hd hhalf hlantern h'
  have hd₁ := braid_map A hd
  have hp := pow_four_comm (braid_map (behindHom h) hd₁)
    (braid_map (behindHom h) (joinTube_braid h hbL hd))
    ((commute_afterHom_insert_joinTube h _).map _)
  simp only [A, behindHom_afterHom_of_mem h hbL, behindHom_afterHom_rightTube,
    behindHom_joinTube] at hp
  have Q := braid_map (aheadHom h) (chainLeft_braid h hbR hbL hd hhalf hlantern h')
  simp only [map_mul, map_pow, map_inv, aheadHom_of_fixed h (pairHom_beforeHom_of_mem h hbL),
    aheadHom_of_fixed h (pairHom_afterHom_of_mem h hbL),
    aheadHom_of_fixed h (pairHom_joinTube h), aheadHom_beforeHom_rightTube] at Q
  rw [← hp, ← hX] at Q
  rw [middleTwist_eq h hbL hd hhalf hlantern]
  simp only [map_mul, map_pow, map_inv, behindHom_afterHom_of_mem h hbL,
    behindHom_afterHom_rightTube, behindHom_joinTube]
  exact Q

/-- **The lantern at a handle.** -/
theorem middleTwist_lantern :
    afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) (leftTube D)) *
      (afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) b) *
          (afterHom (torus D ≫ torus D) (torus D) (joinTube D h) *
            carryHom (α_ (torus D) (torus D) (torus D)).symm
              (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h))) *
          afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) b) *
          (carryHom (α_ (torus D) (torus D) (torus D)).symm
              (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h)) *
            afterHom (torus D ≫ torus D) (torus D) (joinTube D h)) *
        afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) (leftTube D)) *
        (afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) b) *
          (afterHom (torus D ≫ torus D) (torus D) (joinTube D h) *
            carryHom (α_ (torus D) (torus D) (torus D)).symm
              (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h))) *
          afterHom (torus D ≫ torus D) (torus D) (beforeHom (torus D) (torus D) b) *
          (carryHom (α_ (torus D) (torus D) (torus D)).symm
              (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h)) *
            afterHom (torus D ≫ torus D) (torus D) (joinTube D h)))⁻¹) * middleTwist h b =
      beforeHom (torus D ≫ torus D) (torus D) (leftTube D) *
        afterHom (torus D ≫ torus D) (torus D) (afterHom (torus D) (torus D) (leftTube D)) *
        afterHom (torus D ≫ torus D) (torus D) (joinTube D h) *
      carryHom (α_ (torus D) (torus D) (torus D)).symm
        (beforeHom (torus D) (torus D ≫ torus D) (joinTube D h)) :=
  mul_inv_cancel_left _ _

end BordismPresentation.MappingClass

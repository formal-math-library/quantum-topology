/-
The twists of a row of tori in a modular object satisfy the relations of handle twists.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Crossed
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Ends
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopBraid
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Middle
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.NeckJoin
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Placement
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Torus
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LinearLeft
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LinearRight
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Proofs.Reduction
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The twists of a row of tori

The twists of the two tubes and of the loop of each torus, of the tubes joining neighbours and of
the necks form a row of tori in the automorphisms of the closed surface.  Parts without a common
torus commute and the ends are those of a closed row, so the relations of handle twists follow
from relations in the automorphisms of one, two and three neighbouring tori, which hold in an
anomaly-free modular object with both hexagons.

## Main definitions

* `MappingClass.torusRow`: the elements in the automorphisms of the closed surface.

## Main results

* `MappingClass.torusRow_isLocal`: the relations of a row hold.
* `MappingClass.torusRow_isClosedHandleTwists`: so do those of handle twists.
-/

universe w v u₁

open CategoryTheory Bicategory
open Braid Lyubashenko.MappingClass

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (h : D.IsRibbon)
  (b : Aut (torus D))
  (middle : Aut ((torus D ≫ torus D) ≫ torus D))

/-- The twists along the row of `g` tori of the closed surface. -/
def torusRow (g : ℕ) : TorusRow (Aut (surface D g)) where
  d k := surfaceHom D g (torusAt D g k (rightTube D))
  b k := surfaceHom D g (torusAt D g k b)
  e k := surfaceHom D g (torusAt D g k (leftTube D))
  a k := surfaceHom D g (joinAt D g k (joinTube D h))
  z k := surfaceHom D g (neckAt D g k D.twist)
  crossed k := surfaceHom D g (joinAt D g k (crossedTwist h b))
  middle k := surfaceHom D g (tripleAt D g (k - 1) middle)

/-- The third of three tori is the second of the last pair. -/
theorem beforeHom_pair (x : Aut (torus D)) :
    beforeHom (torus D ≫ torus D) (torus D) x = carryHom (α_ (torus D) (torus D) (torus D)).symm
      (beforeHom (torus D) (torus D ≫ torus D) (beforeHom (torus D) (torus D) x)) := by
  rw [← carryHom_beforeHom]
  exact Iso.ext (by simp)

variable {D h b}

/-- **The twists along a row of tori satisfy the relations of a row.** -/
theorem torusRow_isLocal (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    (hb : b.hom = D.dehnTwistA)
    (g : ℕ) : (torusRow D h b (middleTwist h b) g).IsLocal g := by
  have hu := twistUnit_of_isRibbon h
  have hL := ribbonLaw_of_isRibbon h
  have hB := biadjointLaw_of_isRibbon h
  have hl := loop_mem_carriedLeft h hb (isLinearRight_dehnTwistIIInv h)
  have hr := loop_mem_carriedRight h hb (isLinearLeft_dehnTwistIIInv h)
  have hd : Braids (rightTube D) b := rightTube_braid_loop hD hH hb
  have he : Braids (leftTube D) b := leftTube_braid h hl hd
  have ha : Braids (joinTube D h) (afterHom (torus D) (torus D) b) :=
    joinTube_braid h hl hd
  have ha' : Braids (joinTube D h) (beforeHom (torus D) (torus D) b) :=
    joinTube_braid' h hr he
  have hhalf := torus_half_sq hD hH hb hd
  have hlantern := join_lantern hD hH hb
  have tt : ∀ (x y : Aut (torus D)) (i j : ℕ), (i = j → Commute x y) →
      Commute (surfaceHom D g (torusAt D g i x)) (surfaceHom D g (torusAt D g j y)) := by
    intro x y i j hxy
    rcases eq_or_ne i j with rfl | hij
    · exact ((hxy rfl).map (torusAt D g i)).map (surfaceHom D g)
    · exact (commute_torusAt_torusAt D x y g i j hij).map (surfaceHom D g)
  have tube_join : ∀ (x : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj))) (i j : ℕ),
      Commute (surfaceHom D g (torusAt D g i (insertHom D.comul D.mul x)))
        (surfaceHom D g (joinAt D g j (joinTube D h))) := by
    intro x i j
    refine Commute.map ?_ (surfaceHom D g)
    rcases eq_or_ne i j with rfl | hij
    · exact commute_insert_join D x _ g i
    rcases eq_or_ne i (j + 1) with rfl | hij'
    · exact commute_insert_join' D x _ g j
    · exact commute_torusAt_joinAt D _ _ g i j hij hij'
  have tube_neck : ∀ (x : Aut (torus D)) (i j : ℕ),
      Commute (surfaceHom D g (torusAt D g i x)) (surfaceHom D g (neckAt D g j D.twist)) :=
    fun x i j => (commute_torusAt_neckAt D x D.twist g i j).map (surfaceHom D g)
  exact
  { e_one := surfaceHom_leftTube_first D hL hB g
    e_last := surfaceHom_leftTube_last D hL g
    z_zero := surfaceHom_twist_first D hu g
    z_last := surfaceHom_twist_last D hu hB g
    d_d := fun {i j} _ _ _ _ => tt _ _ i j fun _ => Commute.refl _
    d_e := fun {i j} _ _ _ _ => tt _ _ i j fun _ => (commute_leftTube_rightTube D).symm
    d_a := fun {i j} _ _ _ _ => tube_join _ i j
    d_z := fun {i j} _ _ _ => tube_neck _ i j
    e_e := fun {i j} _ _ _ _ => tt _ _ i j fun _ => Commute.refl _
    e_a := fun {i j} _ _ _ _ => tube_join _ i j
    e_z := fun {i j} _ _ _ => tube_neck _ i j
    a_a := fun {i j} _ _ _ _ => by
      refine Commute.map ?_ (surfaceHom D g)
      rcases lt_trichotomy i j with hij | rfl | hij
      · rcases eq_or_ne j (i + 1) with rfl | hij'
        · exact commute_join_join D _ _ g i
        · exact commute_joinAt_joinAt D _ _ g i j (by omega)
      · exact Commute.refl _
      · rcases eq_or_ne i (j + 1) with rfl | hij'
        · exact (commute_join_join D _ _ g j).symm
        · exact (commute_joinAt_joinAt D _ _ g j i (by omega)).symm
    a_z := fun {i j} _ _ _ hij =>
      (commute_neckAt_joinAt D _ _ g j i (Ne.symm hij)).symm.map (surfaceHom D g)
    b_b := fun {i j} _ _ _ _ hij => (commute_torusAt_torusAt D _ _ g i j hij).map (surfaceHom D g)
    b_d := fun {i j} _ _ _ _ hij => (commute_torusAt_torusAt D _ _ g i j hij).map (surfaceHom D g)
    b_e := fun {i j} _ _ _ _ hij => (commute_torusAt_torusAt D _ _ g i j hij).map (surfaceHom D g)
    b_a := fun {i j} _ _ _ _ hij hij' =>
      (commute_torusAt_joinAt D _ _ g i j hij hij').map (surfaceHom D g)
    b_z := fun {i j} _ _ _ => tube_neck _ i j
    d_braid := fun {k} _ _ => hd.map ((surfaceHom D g).comp (torusAt D g k))
    e_braid := fun {k} _ _ => he.map ((surfaceHom D g).comp (torusAt D g k))
    a_braid := fun {k} _ hk' => by
      have e := ha.map ((surfaceHom D g).comp (joinAt D g k))
      simp only [MonoidHom.comp_apply, joinAt_afterHom D _ g k hk'] at e
      exact e
    a_braid' := fun {k} hk hk' => by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      have e := ha'.map ((surfaceHom D g).comp (joinAt D g (n + 1)))
      simp only [MonoidHom.comp_apply, joinAt_beforeHom D _ g n hk'] at e
      exact e
    half_sq := fun {k} hk hk' => by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      have e := congrArg ((surfaceHom D g).comp (torusAt D g (n + 1))) hhalf
      simp only [MonoidHom.comp_apply, map_mul, torusAt_sourceHom D D.twist g n hk',
        torusAt_targetHom D D.twist g n hk'] at e
      exact e
    lantern := fun {k} hk hk' => by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      have e := congrArg ((surfaceHom D g).comp (joinAt D g (n + 1))) hlantern
      simp only [MonoidHom.comp_apply, map_mul, map_inv,
        joinAt_afterHom D _ g (n + 1) hk', joinAt_beforeHom D _ g n hk',
        joinAt_insertHom D D.twist g n hk'] at e
      exact e
    crossed_commute := fun {k} hk hk' => by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      obtain ⟨c₁, c₂, c₃, c₄⟩ := crossedTwist_commute h hl hd
      let f := (surfaceHom D g).comp (joinAt D g (n + 1))
      have e₁ := c₁.map f
      have e₂ := c₂.map f
      have e₃ := c₃.map f
      have e₄ := c₄.map f
      simp only [f, MonoidHom.comp_apply, joinAt_afterHom D _ g (n + 1) hk',
        joinAt_beforeHom D _ g n hk'] at e₁ e₂ e₃ e₄
      exact ⟨e₁, e₂, e₃, e₄⟩
    crossed_braid := fun {k} hk hk' => by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      have hcb : Braids _ _ := crossedTwist_braid h hr hl hd hhalf
      have e := hcb.map ((surfaceHom D g).comp (joinAt D g (n + 1)))
      simp only [MonoidHom.comp_apply, joinAt_beforeHom D _ g n hk'] at e
      exact e
    crossed_chain := fun {k} hk hk' => by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      have e := congrArg ((surfaceHom D g).comp (joinAt D g (n + 1)))
        (crossedTwist_chain h (b := b))
      simp only [MonoidHom.comp_apply, map_mul, map_pow, joinAt_afterHom D _ g (n + 1) hk',
        joinAt_beforeHom D _ g n hk'] at e
      exact e
    middle_commute := fun {k} hk hk' => by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
      obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := middleTwist_commute h hl hd hhalf hlantern
      let f := (surfaceHom D g).comp (tripleAt D g (n + 1))
      have e₁ := c₁.map f
      have e₂ := c₂.map f
      have e₃ := c₃.map f
      have e₄ := c₄.map f
      have e₅ := c₅.map f
      simp only [f, MonoidHom.comp_apply,
        beforeHom_pair, tripleAt_afterHom D _ g (n + 1) (show n + 1 + 1 < g by omega),
        tripleAt_beforeHom D _ g n hk', joinAt_afterHom D _ g (n + 1) (show n + 1 < g by omega),
        joinAt_beforeHom D _ g n (show n + 1 < g by omega),
        joinAt_beforeHom D _ g (n + 1) hk'] at e₁ e₂ e₃ e₄ e₅
      exact ⟨e₁, e₂, e₃, e₄, e₅⟩
    middle_braid := fun {k} hk hk' => by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
      have hmb : Braids _ _ := middleTwist_braid h hr hl hd hhalf hlantern hH
      have e := hmb.map ((surfaceHom D g).comp (tripleAt D g (n + 1)))
      simp only [MonoidHom.comp_apply,
        tripleAt_afterHom D _ g (n + 1) (show n + 1 + 1 < g by omega),
        joinAt_afterHom D _ g (n + 1) (show n + 1 < g by omega)] at e
      exact e
    middle_braid' := fun {k} hk hk' => by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
      have hmb : Braids _ _ := middleTwist_braid' h hr hl hd hhalf hlantern hH
      have e := hmb.map ((surfaceHom D g).comp (tripleAt D g (n + 1)))
      simp only [MonoidHom.comp_apply, beforeHom_pair, tripleAt_beforeHom D _ g n hk',
        joinAt_beforeHom D _ g (n + 1) hk'] at e
      exact e
    middle_lantern := fun {k} hk hk' => by
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
      have e := congrArg ((surfaceHom D g).comp (tripleAt D g (n + 1)))
        (middleTwist_lantern h (b := b))
      simp only [MonoidHom.comp_apply, map_mul, map_inv,
        beforeHom_pair, tripleAt_afterHom D _ g (n + 1) (show n + 1 + 1 < g by omega),
        tripleAt_beforeHom D _ g n hk', joinAt_afterHom D _ g (n + 1) (show n + 1 < g by omega),
        joinAt_beforeHom D _ g n (show n + 1 < g by omega),
        joinAt_beforeHom D _ g (n + 1) hk'] at e
      exact e }

/-- **The relations of handle twists** in the automorphisms of the closed surface. -/
theorem torusRow_isClosedHandleTwists (hD : D.IsAnomalyFree)
    (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
    (hb : b.hom = D.dehnTwistA)
    {g : ℕ} (hg : 1 ≤ g) :
    (torusRow D h b (middleTwist h b) g).toHandleData.IsClosedHandleTwists g :=
  (torusRow_isLocal hD hH hb g).isClosedHandleTwists hg

end BordismPresentation.MappingClass

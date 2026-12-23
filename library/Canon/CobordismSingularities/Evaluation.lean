import Canon.Bordism.Higher.BoundaryTheory
import Canon.CobordismSingularities.Cone
import Canon.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.CobordismSingularities.LoopEvaluation
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The pairs of a functor on the shorter datum and values at the cones

For a singularity datum `X` of length `k + 1` a symmetric monoidal functor out of the bordisms of
`X` restricts to those of the shorter datum and has, for every label of the greatest codimension,
a value at the cone on the link, an arrow out of the unit of the `k`-fold looping whose target is
the value of the restriction at the link.  This gives a map to the homotopy fibre product of the
functors out of the shorter datum and the families of such arrows over the families of objects.

## Main definitions

* `CobordismSingularities.SingularityDatum.pairs X C`: the space of pairs.
* `CobordismSingularities.SingularityDatum.evalPairs X C`: restriction together with the values
  at the cones.

## Main results

* `CobordismSingularities.SingularityDatum.target_cone`: the target of a cone is the link.
* `CobordismSingularities.SingularityDatum.isTrivialOn_cone`: a cone has trivial start and looped
  boundary.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat Limits

namespace CobordismSingularities

variable {n k : ℕ}

/-- A tuple of one bordism with empty parts over every box selected by a part that is to go to
the unit has trivial boundary there. -/
theorem isTrivialOn_of_disjoint (X : SingularityShape n k) {c : Fin n → SimplexCategory}
    (B : UnitPart c) (p : ((X.bord.obj (1 : ℕ)).obj (op c)) _⦋0⦌)
    (h : ∀ ⦃l : Fin n → SimplexCategory⦄ (φ : l ⟶ c), B.Mem φ → ∀ j β, ∀ z ∈ p.1.2 j β,
      z.1.1.2 ∉ boxFamily fun d => (p.1.1 d).reindex (φ d).toOrderHom) :
    B.IsTrivialOn p := by
  intro l φ hφ
  refine Subtype.ext (Prod.ext rfl ?_)
  funext j β
  ext z
  refine iff_of_false (fun hz => ?_) fun hz => h φ hφ j β z hz.1 hz.2
  obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hz
  obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ'
  exact h φ hφ j β' z hz'.1 hz'.2

/-- Restriction of functors along a map of `Γ`-objects and evaluation at a closed cell is
evaluation at its image. -/
theorem loopObjectsEval_map {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (ι : B ⟶ A)
    (i : Fin n) (q : ((B.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌)
    (hq : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn q)
    (hq' : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn
      (((ι.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ q))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun.precomp ι C).app (op (zeroIndex n)) ≫ loopObjectsEval i q hq C =
      loopObjectsEval i (((ι.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ q) hq' C := by
  refine (coherentNat.precomp_comp _ _ _).symm.trans
    (congrArg (fun t => coherentNat.precomp t _) ?_)
  refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun Δ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun s => ?_
  refine Prod.ext ?_ ?_
  swap
  · exact congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _)
  change ((ι.app Y.1).app Y.2).app Δ (((B.obj Y.1).obj Y.2).map _ _) =
    ((A.obj Y.1).obj Y.2).map _ _
  rw [NatTrans.naturality_apply]
  refine congrArg _ ?_
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (ι.naturality (SegalGamma.ofFun (m := 1) fun _ => s.down.1.2)) Y.2) (op ⦋0⦌))
    (((B.obj (1 : ℕ)).map s.down.1.1.op).app _ q)
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((ι.app (1 : ℕ)).naturality s.down.1.1.op) (op ⦋0⦌)) q
  exact h₁.trans (congrArg _ h₂)

namespace SingularityDatum

variable (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The time `1/2` is in none of the intervals `[0, 1/4]`, `[3/4, 1]`. -/
theorem half_notMem_reindex_endIntervals {K a : ℕ} (g : Fin (a + 1) →o Fin (K + 1))
    (hg : ∀ q, g q = g 0) (s : ExtSimplex 0) :
    ¬ (((endIntervals K).reindex g).a 0 s < 1 / 2 ∧
      1 / 2 < ((endIntervals K).reindex g).b (Fin.last a) s) := by
  show ¬ ((endIntervals K).a (g 0) s < 1 / 2 ∧ 1 / 2 < (endIntervals K).b (g (Fin.last a)) s)
  rw [hg (Fin.last a)]
  simp only [endIntervals]
  split <;> norm_num

/-- The link has trivial boundary in the looped directions. -/
theorem isTrivialOn_linkObject :
    (UnitPart.looped k (morphismIndex n k)).IsTrivialOn (A := X.below.bord) (X.linkObject x) := by
  refine isTrivialOn_of_disjoint X.below.toShape _ _ ?_
  rintro l φ ⟨d, hd, a, ha⟩ j β z hz hbox
  have hb : z.1.1.2 ∈ boxFamily fun d => (linkIntervals n k d).reindex (φ d).toOrderHom := hbox
  have h := hb d
  dsimp only at h
  rw [((X.linkObject_cylinder x j hz).1 d hd).1,
    show linkIntervals n k d = endIntervals _ from if_pos hd] at h
  exact half_notMem_reindex_endIntervals _ (fun q => (ha q).trans (ha 0).symm) _ h

/-- In the directions up to its own the cone has time `1/2`, in the last one at least `1/2`. -/
theorem coneGraphs_times (j : Fin (k + 2)) (β : Fin 1) : ∀ z : X.toShape.Graph j 0,
    z ∈ X.coneGraphs x j β →
    (∀ d : Fin n, (d : ℕ) < k → z.1.1.2.1 d = 1 / 2) ∧
      1 / 2 ≤ z.1.1.2.1 X.coneDirection := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · intro z hz
    rw [X.coneGraphs_last] at hz
    exact ⟨fun d hd => hz.2.2.1 d (hd.trans (Nat.lt_succ_self k)),
      (hz.2.2.1 X.coneDirection (Nat.lt_succ_self k)).ge⟩
  · intro z hz
    rw [X.coneGraphs_castSucc] at hz
    obtain ⟨s, hs, y, hy, rfl⟩ := hz
    refine ⟨fun d hd => ?_, ?_⟩
    · show Function.update y.1.1.2.1 X.coneDirection _ d = 1 / 2
      rw [Function.update_of_ne fun h => hd.ne (congrArg Fin.val h)]
      exact ((X.linkObject_cylinder x j hy).1 d hd).1
    · show 1 / 2 ≤ Function.update y.1.1.2.1 X.coneDirection _ X.coneDirection
      rw [Function.update_self]
      linarith [coneRise_nonneg hs.1]

/-- The cone has trivial looped boundary, and its start is empty. -/
theorem isTrivialOn_cone :
    (UnitPart.outOfUnit X.coneDirection (morphismIndex n (k + 1))).IsTrivialOn (A := X.bord)
      (X.cone x) := by
  refine isTrivialOn_of_disjoint X.toShape _ _ ?_
  intro l φ hφ j β z hz hbox
  obtain ⟨hlow, hmid⟩ := X.coneGraphs_times x j β z hz
  have hb : z.1.1.2 ∈ boxFamily fun d => (coneIntervals n k d).reindex (φ d).toOrderHom := hbox
  rcases hφ with ⟨d, hd, a, ha⟩ | hstart
  · have h := hb d
    dsimp only at h
    rw [hlow d hd, show coneIntervals n k d = endIntervals _ from if_pos (le_of_lt hd)] at h
    exact half_notMem_reindex_endIntervals _ (fun q => (ha q).trans (ha 0).symm) _ h
  · have h := (hb X.coneDirection).2
    dsimp only at h
    rw [show coneIntervals n k X.coneDirection = endIntervals _ from if_pos (le_refl k)] at h
    change _ < (endIntervals _).b ((φ X.coneDirection).toOrderHom (Fin.last _)) z.1.1.2.2 at h
    rw [hstart] at h
    simp only [endIntervals, Fin.val_zero, ↓reduceIte] at h
    linarith

/-- The intervals of the target of a cone are those of the link. -/
theorem reindex_coneIntervals (d : Fin n) :
    (coneIntervals n k d).reindex (targetHom X.coneDirection d).toOrderHom =
      linkIntervals n k d := by
  have key : ∀ j s,
      ((coneIntervals n k d).a ((targetHom X.coneDirection d).toOrderHom j) s =
          (linkIntervals n k d).a j s) ∧
        ((coneIntervals n k d).b ((targetHom X.coneDirection d).toOrderHom j) s =
          (linkIntervals n k d).b j s) := by
    intro j s
    by_cases hd : d = X.coneDirection
    · subst hd
      rw [(X.linkIntervals_coneDirection j s).1, (X.linkIntervals_coneDirection j s).2]
      have h1 : (((targetHom X.coneDirection X.coneDirection).toOrderHom j : Fin _) : ℕ) = 1 :=
        targetHom_self_val _ j
      have h2 : (X.coneDirection : ℕ) ≤ k := le_rfl
      simp only [coneIntervals, h2, ↓reduceIte, endIntervals, h1, one_ne_zero, and_self]
    · exact intervals_eq_of_ne (fun h => hd (Fin.ext h)) _ j s (targetHom_ne_val hd j)
  exact IntSimplex.ext (funext fun j => funext fun s => (key j s).1)
    (funext fun j => funext fun s => (key j s).2)

/-- Over `[3/4, 1]` in its direction the cone is the shifted link. -/
theorem coneGraphs_inter_linkBox (j : Fin (k + 2)) (β : Fin 1) :
    X.coneGraphs x j β ∩ {z | z.1.1.2 ∈ boxFamily (linkIntervals n k)} =
      X.toShape.shiftGraphs (fun j _ => linkGraph k k '' X.link (Fin.last k) x j) j β := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [X.coneGraphs_last, SingularityShape.shiftGraphs, Fin.lastCases_last]
    refine Set.eq_empty_of_forall_notMem ?_
    rintro z ⟨hz, hbox⟩
    have h := (hbox X.coneDirection).1
    rw [hz.2.2.1 X.coneDirection (Nat.lt_succ_self k),
      (X.linkIntervals_coneDirection _ _).1] at h
    linarith
  · rw [X.coneGraphs_castSucc, SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
    ext z
    constructor
    · rintro ⟨⟨s, hs, y, hy, rfl⟩, hbox⟩
      have h := hbox X.coneDirection
      rw [(X.linkIntervals_coneDirection _ _).1, (X.linkIntervals_coneDirection _ _).2] at h
      simp only [bendPoint, Function.update_self] at h
      have hle : 5 / 4 ≤ s := le_of_quarter_le_coneRise (by linarith [h.1])
      have hlt : 5 / 4 < s := hle.lt_of_ne fun e => by
        rw [coneRise_of_le hle] at h
        linarith [h.1]
      refine ⟨moveTime X.coneDirection (1 / 2 + coneRise s) y,
        (X.linkObject_cylinder x j hy).2 _ (fun d hd => Function.update_of_ne
          (fun e => hd.ne (congrArg Fin.val e)) _ _)
          (X.moveTime_mem_box (((X.isTuple_linkObject x).1 j).subset_box 0 hy) h.1 h.2), ?_⟩
      simp [bendPoint, GraphInf.shift, moveTime, coneRadial_of_le hle,
        deriv_coneRise_eq_one hlt]
    · rintro ⟨y, hy, rfl⟩
      have hbox := ((X.isTuple_linkObject x).1 j).subset_box 0 hy
      have h := hbox X.coneDirection
      rw [(X.linkIntervals_coneDirection _ _).1, (X.linkIntervals_coneDirection _ _).2] at h
      obtain ⟨s, hs⟩ : ∃ s, s = y.1.1.2.1 X.coneDirection + 1 / 2 := ⟨_, rfl⟩
      have hlt : 5 / 4 < s := by linarith [h.1]
      refine ⟨⟨s, ⟨by linarith, by linarith [h.2]⟩, y, hy, ?_⟩, hbox⟩
      have e : 1 / 2 + coneRise s = y.1.1.2.1 X.coneDirection := by
        rw [coneRise_of_le hlt.le, hs]
        ring
      simp only [GraphInf.shift, bendPoint, coneRadial_of_le hlt.le, deriv_coneRise_eq_one hlt, e,
        sub_self, zero_mul, one_mul, Function.update_eq_self]

/-- The target of the cone on a link is that link included among the bordisms with empty top
stratum. -/
theorem target_cone :
    ((X.bord.obj (1 : ℕ)).map (targetHom X.coneDirection).op).app _ (X.cone x) =
      ((X.inclusion.app (1 : ℕ)).app (op (morphismIndex n k))).app _ (X.linkObject x) := by
  refine Subtype.ext (Prod.ext (funext X.reindex_coneIntervals) ?_)
  funext j β
  show X.coneGraphs x j β ∩ {z | z.1.1.2 ∈ boxFamily fun d =>
    (coneIntervals n k d).reindex (targetHom X.coneDirection d).toOrderHom} = _
  rw [funext X.reindex_coneIntervals]
  exact X.coneGraphs_inter_linkBox x j β

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The space of pairs `(Z₀, η)` of a symmetric monoidal functor `Z₀` out of the bordisms of the
shorter datum into `C` and a family `η x`, one for every label `x` of the greatest codimension
`k + 1`, of arrows from the unit to `Z₀ (E_x)` in the `k`-fold looping of `C`: the homotopy fibre
product of the space of functors `Z₀` and the product of the spaces of arrows out of the unit
over the product of the spaces of objects.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: C is any Γ-object; no equivariance, the labels being sets; a point is Z₀, the arrows and, for each x, a path from Z₀ (E_x) to the target of η x; the homotopy type is the intended one when C has Kan levels. -/
noncomputable def pairs : SSet.{0} :=
  hoPullback
    (Pi.lift fun x => loopObjectsEval X.coneDirection (X.linkObject x)
      (X.isTrivialOn_linkObject x) C)
    (Limits.Pi.map fun _ : X.Label (Fin.last (k + 1)) => loopTarget X.coneDirection C)

/-- The restriction of the value at a cone is the value of the restriction at the link. -/
theorem precomp_inclusion_loopObjectsEval :
    (symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)) ≫
        loopObjectsEval X.coneDirection (X.linkObject x) (X.isTrivialOn_linkObject x) C =
      loopUnitArrowsEval X.coneDirection (X.cone x) (X.isTrivialOn_cone x) C ≫
        loopTarget X.coneDirection C := by
  have hq' : (UnitPart.looped k (morphismIndex n k)).IsTrivialOn (A := X.bord)
      (((X.inclusion.app (1 : ℕ)).app (op (morphismIndex n k))).app _ (X.linkObject x)) := by
    rw [← X.target_cone x]
    exact (X.isTrivialOn_cone x).target (i := X.coneDirection)
  refine (loopObjectsEval_map X.inclusion X.coneDirection (X.linkObject x)
    (X.isTrivialOn_linkObject x) hq' C).trans (Eq.trans ?_
      (loopUnitArrowsEval_comp_loopTarget X.coneDirection (X.cone x) (X.isTrivialOn_cone x) C).symm)
  congr 1
  exact (X.target_cone x).symm

/-- The square of restriction and values at the cones commutes. -/
theorem evalPairs_condition :
    (symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)) ≫
        Pi.lift (fun x => loopObjectsEval X.coneDirection (X.linkObject x)
          (X.isTrivialOn_linkObject x) C) =
      Pi.lift (fun x => loopUnitArrowsEval X.coneDirection (X.cone x) (X.isTrivialOn_cone x) C) ≫
        Limits.Pi.map fun _ : X.Label (Fin.last (k + 1)) => loopTarget X.coneDirection C := by
  refine Limits.Pi.hom_ext _ _ fun x => ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Pi.lift_π _ x)).trans
    ((X.precomp_inclusion_loopObjectsEval x C).trans (Eq.symm ?_)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.Pi.map_π _ x)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Pi.lift_π _ x))

/-- The map that sends a symmetric monoidal functor `Z` out of the bordisms of `X` to its
restriction to those of the shorter datum together with its values at the cones on the links,
with constant paths: the target of a cone is the link, so the values agree strictly.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: C is any Γ-object, the source's having duals and Kan levels, for which it states an equivalence; no equivariance, the labels being sets. -/
noncomputable def evalPairs : (symmMonoidalFun X.bord C).core ⟶ X.pairs C :=
  hoPullback.lift (a := (symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)))
    (b := Pi.lift fun x =>
      loopUnitArrowsEval X.coneDirection (X.cone x) (X.isTrivialOn_cone x) C)
    (X.evalPairs_condition C)

end SingularityDatum

end CobordismSingularities

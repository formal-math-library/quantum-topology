/-
The opposite of a finite conformal net.
-/
import Canon.ConformalNet.MuIndex
import Canon.Lemmas.ConformalNet.IntervalMaps
import Canon.Lemmas.VonNeumann.CentralCorner.Extension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The opposite of a finite conformal net

The axioms of a conformal net are symmetrical under reversal of the orientation: reflection
exchanges the two vacuum sector axioms and preserves all the others. It also exchanges the left
and right quarters of the circle that define the μ-index, so the opposite of a finite net is
finite, with the same indices.

## Main results

* `ConformalNet.Net.IsConformal.reverse`: the opposite of a conformal net is conformal.
* `ConformalNet.Net.muIndex_reverse`: the opposite net has the same μ-index.
* `ConformalNet.Net.IsFinite.reverse`: the opposite of a finite net is finite.
-/

open Filter Topology Set VonNeumannAlgebra
open scoped ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Interval.Emb

variable {I J : Interval}

/-- The points of a reversed embedding are the negatives of those of the embedding. -/
theorem range_reverse (f : Emb I J) : f.reverse.range = -f.range := by
  ext y
  simp only [Set.mem_neg, range, Set.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨-x, neg_mem_of_reverse x.2⟩, (neg_neg _).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨-x, neg_mem_reverse x.2⟩, ?_⟩
    show -(f ⟨- -(x : ℝ), _⟩ : ℝ) = y
    simp [hx]

/-- Reversal is continuous in the smooth topology. -/
theorem TendstoSmooth.reverse {f : ℕ → Emb I J} {g : Emb I J} (h : TendstoSmooth f g) :
    TendstoSmooth (fun n => (f n).reverse) g.reverse := by
  obtain ⟨F, G, hF, hG, hFf, hGg, hd⟩ := h
  refine ⟨fun n t => -F n (-t), fun t => -G (-t), fun n => ((hF n).comp contDiff_neg).neg,
    (hG.comp contDiff_neg).neg, fun n x => congrArg Neg.neg (hFf n ⟨-x, neg_mem_of_reverse x.2⟩),
    fun x => congrArg Neg.neg (hGg ⟨-x, neg_mem_of_reverse x.2⟩), fun k => ?_⟩
  have key : ∀ (u : ℝ → ℝ) (t : ℝ),
      iteratedDeriv k (fun s => -u (-s)) t = -((-1) ^ k * iteratedDeriv k u (-t)) := fun u t => by
    show iteratedDeriv k (-fun s => u (-s)) t = _
    rw [iteratedDeriv_neg, iteratedDeriv_comp_neg, smul_eq_mul]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hd k) ε hε] with n hn t ht
  rw [key, key, Real.dist_eq,
    show -((-1 : ℝ) ^ k * iteratedDeriv k G (-t)) - -((-1) ^ k * iteratedDeriv k (F n) (-t)) =
      (-1) ^ k * (iteratedDeriv k (F n) (-t) - iteratedDeriv k G (-t)) by ring,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm, ← Real.dist_eq]
  exact hn _ (neg_mem_of_reverse ht)

end Interval.Emb

namespace Net

variable {A : Net} {J D D' : Interval}

/-- An extension to a double restricts along a preserving embedding of a double. -/
theorem ExtendsToDouble.comp {M : VonNeumannAlgCat.{0}} {j : (A.alg J).Elements → M.Elements}
    {σ τ : Interval.Emb J D} (h : A.ExtendsToDouble M j σ τ) (e : Interval.Emb D' D)
    (he : e.IsPreserving) (σ' τ' : Interval.Emb J D') (hσ : e.comp σ' = σ)
    (hτ : e.comp τ' = τ) : A.ExtendsToDouble M j σ' τ' := by
  obtain ⟨S, Φ, hΦ, hl, hr⟩ := h
  let ψ : (A.alg D').Elements →⋆ₐ[ℂ] (A.alg D).Elements :=
    { toFun := A.map e
      map_one' := A.map_one e
      map_mul' := A.map_mul e he
      map_zero' := map_zero (A.map e)
      map_add' := map_add (A.map e)
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (map_smul (A.map e) c 1).trans (congrArg (c • ·) (A.map_one e))
      map_star' := A.map_star e }
  refine ⟨S, Φ.comp ψ, hΦ.comp_map (A.map_normal e), fun x => ?_, fun x => ?_⟩
  · show Φ (A.map e (A.map σ' x)) = _
    rw [← A.map_comp, hσ, hl]
  · show Φ (A.map e (A.map τ' x)) = _
    rw [← A.map_comp, hτ, hr]

/-- **The opposite of a conformal net is conformal.** -/
theorem IsConformal.reverse (hA : A.IsConformal) : A.reverse.IsConformal where
  separable I := hA.separable I.reverse
  continuous f g h := hA.continuous (fun n => (f n).reverse) g.reverse h.reverse
  locality f g h := hA.locality f.reverse g.reverse (by
    rw [Interval.Emb.range_reverse, Interval.Emb.range_reverse]
    have := (Homeomorph.neg ℝ).preimage_interior
    simp only [Homeomorph.coe_neg, Set.neg_preimage] at this
    rw [← this, ← this]
    exact h.preimage _)
  strongAdditivity {I J K} f g h := hA.strongAdditivity f.reverse g.reverse (by
    rw [Interval.Emb.range_reverse, Interval.Emb.range_reverse, ← Set.union_neg, h]
    show -Icc K.lo K.hi = Icc (-K.hi) (-K.lo)
    exact Set.neg_Icc _ _)
  split f g hf hg h := hA.split f.reverse g.reverse (Interval.Emb.isPreserving_reverse.2 hf)
    (Interval.Emb.isPreserving_reverse.2 hg) (by
      rw [Interval.Emb.range_reverse, Interval.Emb.range_reverse]
      exact h.preimage _)
  innerCovariance {I} f hf hfix := hA.innerCovariance f.reverse
    (by
      rw [Interval.Emb.range_reverse, hf]
      exact Set.neg_Icc _ _)
    (by
      obtain ⟨ε, hε, h⟩ := hfix
      refine ⟨ε, hε, fun x hx => Subtype.ext ?_⟩
      show -(f ⟨-(x : ℝ), _⟩ : ℝ) = x
      rw [h ⟨-(x : ℝ), Interval.neg_mem_of_reverse x.2⟩ ?_]
      · exact neg_neg _
      · show -(x : ℝ) < I.lo + ε ∨ I.hi - ε < -(x : ℝ)
        rcases hx with hx | hx <;> simp only [Interval.reverse] at hx
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith))
  vacuumSectorLo I {m} h h' := by
    suffices A.ExtendsToDouble (A.alg I.reverse)
        (A.map (Interval.Emb.incl (I := I.reverse.final (neg_lt_neg h)) (J := I.reverse)
          (neg_lt_neg h').le le_rfl))
        (Interval.Emb.incl (I := I.initial h) (J := (I.initial h).doubleLo)
          (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m)).reverse
        (I.initial h).reflectLo.reverse by
      show A.ExtendsToDouble (A.alg I.reverse) (A.map (Interval.Emb.incl (I := I.initial h)
        (J := I) (le_refl I.lo) h'.le).reverse) _ _
      rw [show (Interval.Emb.incl (I := I.initial h) (J := I) (le_refl I.lo) h'.le).reverse =
          Interval.Emb.incl (I := I.reverse.final (neg_lt_neg h)) (J := I.reverse)
            (neg_lt_neg h').le le_rfl from
        Interval.Emb.ext (funext fun x => Subtype.ext (neg_neg _))]
      exact this
    refine ExtendsToDouble.comp (hA.vacuumSectorHi I.reverse (neg_lt_neg h) (neg_lt_neg h'))
      (Interval.Emb.incl (I := (I.initial h).doubleLo.reverse) ?_ ?_)
      (fun _ _ hab => hab) _ _ ?_ ?_
    · simp only [Interval.doubleHi, Interval.doubleLo, Interval.final, Interval.initial,
        Interval.reverse]
      linarith
    · simp only [Interval.doubleHi, Interval.doubleLo, Interval.final, Interval.initial,
        Interval.reverse]
      linarith
    · exact Interval.Emb.ext (funext fun x => Subtype.ext (neg_neg _))
    · refine Interval.Emb.ext (funext fun x => Subtype.ext ?_)
      show -(2 * I.lo - -(x : ℝ)) = 2 * -I.lo - (x : ℝ)
      ring
  vacuumSectorHi I {m} h h' := by
    suffices A.ExtendsToDouble (A.alg I.reverse)
        (A.map (Interval.Emb.incl (I := I.reverse.initial (neg_lt_neg h)) (J := I.reverse)
          le_rfl (neg_lt_neg h').le))
        (Interval.Emb.incl (I := I.final h) (J := (I.final h).doubleHi) (le_refl m)
          (by simp only [Interval.doubleHi, Interval.final]; linarith)).reverse
        (I.final h).reflectHi.reverse by
      show A.ExtendsToDouble (A.alg I.reverse) (A.map (Interval.Emb.incl (I := I.final h)
        (J := I) h'.le (le_refl I.hi)).reverse) _ _
      rw [show (Interval.Emb.incl (I := I.final h) (J := I) h'.le (le_refl I.hi)).reverse =
          Interval.Emb.incl (I := I.reverse.initial (neg_lt_neg h)) (J := I.reverse)
            le_rfl (neg_lt_neg h').le from
        Interval.Emb.ext (funext fun x => Subtype.ext (neg_neg _))]
      exact this
    refine ExtendsToDouble.comp (hA.vacuumSectorLo I.reverse (neg_lt_neg h) (neg_lt_neg h'))
      (Interval.Emb.incl (I := (I.final h).doubleHi.reverse) ?_ ?_)
      (fun _ _ hab => hab) _ _ ?_ ?_
    · simp only [Interval.doubleHi, Interval.doubleLo, Interval.final, Interval.initial,
        Interval.reverse]
      linarith
    · simp only [Interval.doubleHi, Interval.doubleLo, Interval.final, Interval.initial,
        Interval.reverse]
      linarith
    · exact Interval.Emb.ext (funext fun x => Subtype.ext (neg_neg _))
    · refine Interval.Emb.ext (funext fun x => Subtype.ext ?_)
      show -(2 * I.hi - -(x : ℝ)) = 2 * -I.hi - (x : ℝ)
      ring

/-- The opposite of an irreducible net is irreducible. -/
theorem IsIrreducible.reverse (hA : A.IsIrreducible) : A.reverse.IsIrreducible :=
  fun I => hA I.reverse

/-- The μ-index, read on any intervals equal to the upper half and its three pieces. -/
theorem muIndex_eq_iInf (A : Net) {H M L R : Interval} (hH : H = upperHalf) (hM : M = upperMiddle)
    (hL : L = upperLeft) (hR : R = upperRight) (jM : Interval.Emb M H)
    (hjM : ∀ x, (jM x : ℝ) = x) (jL : Interval.Emb L H) (hjL : ∀ x, (jL x : ℝ) = x)
    (jR : Interval.Emb R H) (hjR : ∀ x, (jR x : ℝ) = x) :
    A.muIndex = ⨅ S : StandardForm (A.alg H).alg,
      minimalIndex
        (generated (Set.range (fun x => S.rep (A.map jM x)) ∪
          Set.range fun x => (S.right (A.map jM x)).unop))
        (generated
          ((Set.range (fun x => S.rep (A.map jL x)) ∪
              Set.range fun x => (S.right (A.map jL x)).unop) ∪
            (Set.range (fun x => S.rep (A.map jR x)) ∪
              Set.range fun x => (S.right (A.map jR x)).unop))).commutant := by
  subst hH hM hL hR
  have eM : jM = Interval.Emb.incl (by norm_num [upperMiddle, upperHalf])
      (by norm_num [upperMiddle, upperHalf]) :=
    Interval.Emb.ext (funext fun x => Subtype.ext (hjM x))
  have eL : jL = Interval.Emb.incl (by norm_num [upperLeft, upperHalf])
      (by norm_num [upperLeft, upperHalf]) :=
    Interval.Emb.ext (funext fun x => Subtype.ext (hjL x))
  have eR : jR = Interval.Emb.incl (by norm_num [upperRight, upperHalf])
      (by norm_num [upperRight, upperHalf]) :=
    Interval.Emb.ext (funext fun x => Subtype.ext (hjR x))
  subst eM eL eR
  rfl

/-- **The opposite net has the same μ-index.** -/
theorem muIndex_reverse (A : Net) : A.reverse.muIndex = A.muIndex := by
  have hH : upperHalf.reverse = upperHalf := by
    ext <;> norm_num [upperHalf, Interval.reverse]
  have hM : upperMiddle.reverse = upperMiddle := by
    ext <;> norm_num [upperMiddle, Interval.reverse]
  have hL : upperRight.reverse = upperLeft := by
    ext <;> norm_num [upperLeft, upperRight, Interval.reverse]
  have hR : upperLeft.reverse = upperRight := by
    ext <;> norm_num [upperLeft, upperRight, Interval.reverse]
  rw [A.muIndex_eq_iInf hH hM hL hR
    (Interval.Emb.incl (I := upperMiddle) (J := upperHalf) (by norm_num [upperMiddle, upperHalf])
      (by norm_num [upperMiddle, upperHalf])).reverse (fun x => neg_neg _)
    (Interval.Emb.incl (I := upperRight) (J := upperHalf) (by norm_num [upperRight, upperHalf])
      (by norm_num [upperRight, upperHalf])).reverse (fun x => neg_neg _)
    (Interval.Emb.incl (I := upperLeft) (J := upperHalf) (by norm_num [upperLeft, upperHalf])
      (by norm_num [upperLeft, upperHalf])).reverse (fun x => neg_neg _)]
  refine iInf_congr fun S => ?_
  rw [Set.union_comm (Set.range _ ∪ _) (Set.range _ ∪ _)]
  rfl

/-- The opposite of a direct sum is the direct sum of the opposites. -/
theorem IsDirectSum.reverse {C : Net} {n : ℕ} {A : Fin n → Net} (h : C.IsDirectSum A) :
    C.reverse.IsDirectSum fun i => (A i).reverse := by
  obtain ⟨π, hπ, hb⟩ := h
  exact ⟨fun i I => π i I.reverse, fun i _ _ f x => hπ i f.reverse x, fun I => hb I.reverse⟩

/-- **The opposite of a finite net is finite.** -/
theorem IsFinite.reverse (h : A.IsFinite) : A.reverse.IsFinite := by
  obtain ⟨n, B, hB, hsum⟩ := h
  exact ⟨n, fun i => (B i).reverse,
    fun i => ⟨(hB i).1.reverse, (hB i).2.1.reverse, (B i).muIndex_reverse ▸ (hB i).2.2⟩,
    hsum.reverse⟩

end Net

end ConformalNet

import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.FiniteShifts
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.HeartCase
import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentOfCover
import Canon.Lemmas.DerivedGeometry.QuasiCompactScheme.Proofs.SeparatedDiagonal
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens

/-!
# Pushforward of a sheaf in the heart is coherent when the Čech cohomology is finite

Let `f` be a map of derived schemes almost of finite type and `F` a sheaf on the source with
homology only in degree zero at every chart.  If for affine opens covering the source and each
open of the target with an initial point the Čech complex has finite cohomology over `H₀` there,
then the pushforward of `F` is coherent.

## Main results

* `DerivedGeometry.Prestack.mem_coherentObjects_pushforward_of_finite_complex`: the reduction.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory CartesianMonoidalCategory InfinityCat InfinityFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- **Coherence of the pushforward from finite Čech cohomology.** -/
theorem mem_coherentObjects_pushforward_of_finite_complex (f : X ⟶ Y)
    (hX : IsSchemeAlmostFiniteType X) (hY : IsSchemeAlmostFiniteType Y)
    {G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory}
    (adj : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⊣ G)
    {F : (QCoh X : SSet.{u + 1}) _⦋0⦌}
    (hheart : ∀ (c : AffineChart X) (a) (n : ℤ), n ≠ 0 →
      ((valueTuple X F c.1).obj a).toDGModule.HomologyVanishes n)
    (hfin : ∀ {m : ℕ} {P : Fin m → Set (X.points _⦋0⦌)},
      (∀ i, IsZariskiOpen (animatedAlgebras.piZero k) X.proj (P i) ∧ IsAffineSubprestack (P i)) →
      (∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ i, x ∈ P i) →
      ∀ (D : CoverPoints f P) {Q : Set (Y.points _⦋0⦌)},
        IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q → D.target = {v | v.1.1 ∈ Q} →
        ∀ {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
          (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R) (q : ℕ),
          Module.Finite R.1.zeroHomology ((FinsetComplex.complex
            ((D.system G adj.counit hR).obj (HomotopyCategory.mk F))).homology q))
    {F' : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.hoObj F' ≅ G.obj (HomotopyCategory.mk F)) :
    F' ∈ coherentObjects Y := by
  have hT := isEquivalence_toAnimated k
  have hdX := IsSchemeAlmostFiniteType.hasAffineDiagonal hX
  have hdY := IsSchemeAlmostFiniteType.hasAffineDiagonal hY
  obtain ⟨m, P, hP, hcov⟩ := hX.1.2
  obtain ⟨l, S, hS, hcovS⟩ := hY.1.2
  choose c hcS hcmem using fun i => exists_chart_mem hS i
  have hF : heartOn P (HomotopyCategory.mk F) := fun i d _ n hn =>
    (subsingleton_sheafHomologyIn_iff d.1 n F).2 fun a => hheart d a n hn
  refine mem_coherentObjects_of_charts hT (c := c) (fun x hx => ?_) (exists_basicOpen hT)
    fun i a => ?_
  · obtain ⟨i, hi⟩ := hcovS x hx
    exact ⟨i, hcmem i x hi⟩
  -- the cover over one chart of the target
  obtain ⟨Q, hQ, -, hz, hzi⟩ := (c i).exists_open hT
  obtain ⟨D, hD, hbase⟩ := CoverPoints.nonempty (f := f) (P := P) hT hdX hdY hP
    (R := {v | v.1.1 ∈ Q}) (fun _ _ e h => hQ.mem_of_edge (e.map ((dgPoints Y).ι ≫ fst _ _)) h)
    (z := ⟨(c i).1, hz⟩) hzi
  have hb : D.base.1 = (c i).1 := by
    obtain ⟨T, hTR, hPR, z, hz', d, hd⟩ := D
    obtain rfl : T = {v | v.1.1 ∈ Q} := hD
    exact congrArg Subtype.val (eq_of_heq hbase)
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hnoeth : IsNoetherianRing R.1.zeroHomology := by
    have h := isNoetherianRing_zeroHomology_of_isAffineOpenPoint hY.isAlmostFiniteType
      (c i).1 (c i).2
    rw [← hb, hR] at h
    exact h
  have hSY := isStableCategory_qcoh Y
  obtain ⟨_, _, _, _, _, φ', _, hdist'⟩ := exists_isTriangulated_hoFunctor _ hSY
  have hvan : ∀ n : ℤ, 0 < n ∨ n ≤ -(m : ℤ) →
      ∀ a, ((valueTuple Y F' (c i).1).obj a).toDGModule.HomologyVanishes n := by
    intro n hn
    rw [← hb, ← subsingleton_sheafHomologyIn_iff]
    refine subsingleton_sheafHomologyIn_of_iso _ n e.symm ?_
    rcases hn with hn | hn
    · exact subsingleton_sheafHomologyIn_pushforward hP hcov hdX hdY adj D hQ hD
        (HomotopyCategory.mk F) 0 (fun j d hd' n' hn' => hF j d hd' n' hn'.ne') n hn
    · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = -(q : ℤ) := ⟨(-n).toNat, by omega⟩
      exact subsingleton_pushforward_of_card_le hP hcov hdX hdY adj D hQ hD φ' hdist' hF q
        (by simp; omega)
  refine ⟨⟨-(m : ℤ), 0, fun n hn => hvan n (hn.elim (fun h => .inr h.le) .inl) a⟩, fun n => ?_⟩
  by_cases hn : 0 < n ∨ n ≤ -(m : ℤ)
  · exact ⟨∅, by simp, le_trans (hvan n hn a) le_sup_right⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = -(q : ℤ) := ⟨(-n).toNat, by omega⟩
  have hq := finite_pushforward_shift hP hcov hdX hdY adj D hQ hD hR φ' hdist' hF q
    (hfin hP hcov D hQ hD hR q)
  have : Module.Finite R.1.zeroHomology ((valueHomology hR).obj
      ((shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) (q : ℤ)).obj (SSet.hoObj F'))) :=
    Module.Finite.equiv ((valueHomology hR).mapIso
      ((shiftFunctor (hoFunctor.obj (QCoh Y : SSet.{u + 1})) (q : ℤ)).mapIso e.symm)).toLinearEquiv
  have := hasFiniteHomology_valueTuple_of_finite_shift φ' hR F' (q : ℤ) this
  rw [hb] at this
  exact this a

end DerivedGeometry.Prestack

end

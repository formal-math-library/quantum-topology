/-
Functions given chart by chart.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.GlobalFunctions

/-!
# Functions given chart by chart

A function of the chains framed by the stack charts, natural and independent of the chart, extends
to a natural function of all chains, the charts being a cover.  So such a function, on all chains
or on the correspondence of a cap, is one complex number: the global sections of the structure
sheaves of the chains and of the correspondence in weight zero.

## Main results

* `CautisKamnitzer.Chain.exists_natural_of_chartwise`: the extension.
* `CautisKamnitzer.Chain.existsUnique_of_chartwise`: global functions of chains are constants.
* `CautisKamnitzer.Chain.existsUnique_of_chartwise_cap`: so are those of the cap.
-/

noncomputable section

namespace CautisKamnitzer.Chain

variable {N n j : ℕ}

/-- Functions of the framed chains in a class `Q`, one for each chart. -/
abbrev ChartFun (hn : n ≤ N) (Q : ∀ (A : Type) [CommRing A], Chain A N n → Prop) : Type 1 :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N n) (w : ℕ → Fin 2),
    L.IsFramedBy (stackFrame w hn) → Q A L → A

variable {hn : n ≤ N} {Q : ∀ (A : Type) [CommRing A], Chain A N n → Prop}

/-- Naturality and independence of the chart. -/
structure ChartFun.IsCompatible (F : ChartFun hn Q) : Prop where
  natural : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
    (L : Chain A N n) (w : ℕ → Fin 2) (hw : L.IsFramedBy (stackFrame w hn)) (hQ : Q A L)
    (hQ' : Q B (L.map f.toRingHom)),
    F B (L.map f.toRingHom) w (hw.map f.toRingHom) hQ' = f (F A L w hw hQ)
  chart_indep : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N n) (w w' : ℕ → Fin 2)
    (hw : L.IsFramedBy (stackFrame w hn)) (hw' : L.IsFramedBy (stackFrame w' hn)) (hQ : Q A L),
    F A L w hw hQ = F A L w' hw' hQ

/-- The value at an image chain, in any chart containing it. -/
theorem ChartFun.IsCompatible.value_map {F : ChartFun hn Q} (hF : F.IsCompatible) {C D : Type}
    [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D] (e : C →ₐ[ℂ] D) {L₁ : Chain C N n}
    {L₂ : Chain D N n} (h : L₁.map e.toRingHom = L₂) {w w' : ℕ → Fin 2}
    (hw : L₁.IsFramedBy (stackFrame w hn)) (hw' : L₂.IsFramedBy (stackFrame w' hn))
    (hQ₁ : Q C L₁) (hQ₂ : Q D L₂) : F D L₂ w' hw' hQ₂ = e (F C L₁ w hw hQ₁) := by
  subst h
  exact (hF.chart_indep _ _ _ _ hw' (hw.map e.toRingHom) _).trans
    (hF.natural _ _ e L₁ w hw hQ₁ hQ₂)

/-- The values on the charts glue over one algebra. -/
theorem exists_local_value
    (hQmap : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B) (L : Chain A N n),
      Q A L → Q B (L.map f))
    {F : ChartFun hn Q} (hF : F.IsCompatible) {A : Type} [CommRing A] [Algebra ℂ A]
    (L : Chain A N n) (hQ : Q A L) :
    ∃ a : A, ∀ (g : A) (w : ℕ → Fin 2)
      (hw : (L.map (algebraMap A (Localization.Away g))).IsFramedBy (stackFrame w hn))
      (hQ' : Q _ (L.map (algebraMap A (Localization.Away g)))),
      algebraMap A (Localization.Away g) a = F _ _ w hw hQ' := by
  let S : Set A := {g | ∃ w : ℕ → Fin 2,
    (L.map (algebraMap A (Localization.Away g))).IsFramedBy (stackFrame w hn)}
  have hspan : Ideal.span S = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, hg, w, hw⟩ := exists_isFramedBy_stackFrame hn L ⟨m, hm.isPrime⟩
    exact hg (hle (Ideal.subset_span ⟨w, hw⟩))
  let v (g : S) : Localization.Away g.1 := F _ _ _ g.2.choose_spec (hQmap _ _ _ L hQ)
  obtain ⟨a, ha, -⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top S hspan v
    fun g g' => by
      let P := Localization.Away (g.1 * g'.1)
      let eR : Localization.Away g.1 →ₐ[ℂ] P :=
        ⟨IsLocalization.Away.awayToAwayRight g.1 g'.1, fun c => by
          rw [IsScalarTower.algebraMap_apply ℂ A (Localization.Away g.1),
            IsScalarTower.algebraMap_apply ℂ A P]
          exact IsLocalization.Away.awayToAwayRight_eq g.1 g'.1 _⟩
      let eL : Localization.Away g'.1 →ₐ[ℂ] P :=
        ⟨IsLocalization.Away.awayToAwayLeft g'.1 g.1, fun c => by
          rw [IsScalarTower.algebraMap_apply ℂ A (Localization.Away g'.1),
            IsScalarTower.algebraMap_apply ℂ A P]
          exact IsLocalization.Away.awayToAwayLeft_eq g'.1 g.1 _⟩
      have hR : (L.map (algebraMap A (Localization.Away g.1))).map eR.toRingHom =
          L.map (algebraMap A P) := by
        rw [map_map]
        congr 1
        exact RingHom.ext fun x => IsLocalization.Away.awayToAwayRight_eq g.1 g'.1 x
      have hL : (L.map (algebraMap A (Localization.Away g'.1))).map eL.toRingHom =
          L.map (algebraMap A P) := by
        rw [map_map]
        congr 1
        exact RingHom.ext fun x => IsLocalization.Away.awayToAwayLeft_eq g'.1 g.1 x
      have hwP := hR ▸ g.2.choose_spec.map eR.toRingHom
      exact (hF.value_map eR hR _ hwP (hQmap _ _ _ L hQ) (hQmap _ _ _ L hQ)).symm.trans
        (hF.value_map eL hL _ hwP (hQmap _ _ _ L hQ) (hQmap _ _ _ L hQ))
  exact ⟨a, fun g w hw h => (ha ⟨g, w, hw⟩).trans (hF.chart_indep _ _ _ _ hw _ h).symm⟩

/-- **Functions given chart by chart glue.** -/
theorem exists_natural_of_chartwise
    (hQmap : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B) (L : Chain A N n),
      Q A L → Q B (L.map f))
    (F : ChartFun hn Q) (hF : F.IsCompatible) :
    ∃ φ : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N n), Q A L → A,
      (∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] (f : A →ₐ[ℂ] B)
        (L : Chain A N n) (hQ : Q A L) (hQ' : Q B (L.map f.toRingHom)),
          φ B (L.map f.toRingHom) hQ' = f (φ A L hQ)) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N n) (w : ℕ → Fin 2)
        (hw : L.IsFramedBy (stackFrame w hn)) (hQ : Q A L), φ A L hQ = F A L w hw hQ := by
  choose φ hφ using fun (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (L : Chain A N n)
    (hQ : Q A L) => exists_local_value hQmap hF L hQ
  refine ⟨fun A [i : CommRing A] [k : Algebra ℂ A] L hQ => φ A i k L hQ,
    fun A B _ _ _ _ f L hQ hQ' => ?_, fun A _ _ L w hw hQ => ?_⟩
  · refine Localization.eq_of_forall_exists_away fun q => ?_
    obtain ⟨g, hg, w, hw⟩ := exists_isFramedBy_stackFrame hn L (PrimeSpectrum.comap f.toRingHom q)
    refine ⟨f g, hg, ?_⟩
    obtain ⟨e, hemap⟩ : ∃ e : Localization.Away g →ₐ[ℂ] Localization.Away (f g),
        ∀ x : A, e (algebraMap A (Localization.Away g) x) =
          algebraMap B (Localization.Away (f g)) (f x) :=
      ⟨Localization.awayMapₐ f g, fun x => by
        simp [IsLocalization.Away.mapₐ, IsLocalization.Away.map]⟩
    have he : (L.map (algebraMap A (Localization.Away g))).map e.toRingHom =
        (L.map f.toRingHom).map (algebraMap B (Localization.Away (f g))) := by
      rw [map_map, map_map]
      congr 1
      exact RingHom.ext hemap
    have hw' := he ▸ hw.map e.toRingHom
    exact (hφ B _ _ _ hQ' (f g) w hw' (hQmap _ _ _ _ hQ')).trans
      ((hF.value_map e he hw hw' (hQmap _ _ _ L hQ) _).trans
        ((congrArg e (hφ A _ _ L hQ g w hw _).symm).trans (hemap _)))
  · refine Localization.eq_of_forall_exists_away fun q => ⟨1, q.2.one_notMem, ?_⟩
    let f : A →ₐ[ℂ] Localization.Away (1 : A) := IsScalarTower.toAlgHom ℂ A _
    exact (hφ A _ _ L hQ 1 w (hw.map f.toRingHom) (hQmap _ _ _ L hQ)).trans
      (hF.value_map f rfl hw _ hQ _)

/-- **Global functions of chains are constants.** -/
theorem existsUnique_of_chartwise (F : ChartFun hn fun _ _ _ => True) (hF : F.IsCompatible) :
    ∃! a : ℂ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N n) (w : ℕ → Fin 2)
      (hw : L.IsFramedBy (stackFrame w hn)), F A L w hw trivial = algebraMap ℂ A a := by
  obtain ⟨φ, hnat, hφ⟩ := exists_natural_of_chartwise (fun _ _ _ _ _ _ _ => trivial) F hF
  obtain ⟨a, ha, -⟩ := existsUnique_of_natural (φ := fun A _ _ L => φ A L trivial) hn
    fun A B _ _ _ _ f L => hnat A B f L trivial trivial
  refine ⟨a, fun A _ _ L w hw => (hφ A L w hw trivial).symm.trans (ha A L), fun b hb => ?_⟩
  obtain ⟨L, hL, -⟩ := exists_isFramedBy_pair (N := N) (fun _ => 0) (fun _ => 0) hn
  exact ((hb ℂ L _ hL).symm.trans ((hφ ℂ L _ hL trivial).symm.trans (ha ℂ L)))

/-- **Global functions of the correspondence of a cap are constants.** -/
theorem existsUnique_of_chartwise_cap (hj : j ≤ n) (hN : n + 2 ≤ N)
    (F : ChartFun hN fun A _ L => L.member (j + 2) = (L.member j).comap (shift A N))
    (hF : F.IsCompatible) :
    ∃! a : ℂ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (L : Chain A N (n + 2)) (w : ℕ → Fin 2)
      (hw : L.IsFramedBy (stackFrame w hN))
      (hL : L.member (j + 2) = (L.member j).comap (shift A N)),
      F A L w hw hL = algebraMap ℂ A a := by
  obtain ⟨φ, hnat, hφ⟩ :=
    exists_natural_of_chartwise (fun A B _ _ f L hL => member_map_eq_comap L hj hN hL f) F hF
  obtain ⟨a, ha, -⟩ := existsUnique_of_natural_cap hj hN hnat
  refine ⟨a, fun A _ _ L w hw hL => (hφ A L w hw hL).symm.trans (ha A L hL), fun b hb => ?_⟩
  obtain ⟨M, -, -⟩ := exists_isFramedBy_pair (N := N) (fun _ => 0) (fun _ => 0) (n := n) (by omega)
  obtain ⟨L₁, hL₁⟩ := exists_truncate_eq (K := ℂ) (show j < N by omega) (M.take hj)
  have hL := insertPair_mem M L₁ hj hN hL₁
  obtain ⟨w, hw⟩ := exists_word_of_field hN (insertPair M L₁ hj hN hL₁)
  exact (hb ℂ _ w hw hL).symm.trans ((hφ ℂ _ w hw hL).symm.trans (ha ℂ _ hL))

end CautisKamnitzer.Chain

import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.Free
import Canon.Lemmas.ComplementaryLemmas.DolbeaultPoint.Stability
import Canon.Lemmas.ComplementaryLemmas.TrivialHiggsFibre

/-!
# The trivial Higgs bundle on a point

On the spectrum of a field `k ⊆ ℂ` the trivial bundle of positive rank, with Higgs field zero, is
polystable and of semiharmonic type.

## Main results

* `ComplementaryLemmas.DolbeaultPoint.trivialBundle`: the trivial Higgs bundle of rank `n` on a point.
* `ComplementaryLemmas.DolbeaultPoint.isPolystable_trivialBundle`.
* `ComplementaryLemmas.DolbeaultPoint.isSemiharmonic_trivialBundle`.
-/

open CategoryTheory Limits AlgebraicGeometry Scheme ClassicalLanglands.CurveBridge

noncomputable section

namespace ComplementaryLemmas.DolbeaultPoint

open HilbertDataPoint (data sections)

/-- Two sheaves with frames of `n` global sections are isomorphic. -/
theorem nonempty_iso_of_isFrame {Y : Scheme.{0}} {M N : Y.Modules} {n : ℕ} {e : Fin n → Γ(M, ⊤)}
    (he : IsFrame M e) {e' : Fin n → Γ(N, ⊤)} (he' : IsFrame N e') : Nonempty (M ≅ N) := by
  have free {M : Y.Modules} {e : Fin n → Γ(M, ⊤)} (he : IsFrame M e) :
      Nonempty (SheafOfModules.free (R := Y.ringCatSheaf) (Fin n) ≅ M) :=
    SheafOfModules.nonempty_iso_free_of_bijective M
      (fun i => PresheafOfModules.sectionsMk (fun U => M.presheaf.map (homOfLE le_top).op (e i))
        fun U U' f => (ConcreteCategory.congr_hom (M.presheaf.map_comp _ _) _).symm)
      fun U => he U.unop le_top
  obtain ⟨i⟩ := free he
  obtain ⟨j⟩ := free he'
  exact ⟨i.symm ≪≫ j⟩

variable {k : Type} [Field k]

/-- The dimension of a sheaf with a frame. -/
theorem finrank_of_isFrame {E : (Spec (.of k)).Modules} {n : ℕ} {e : Fin n → Γ(E, ⊤)}
    (he : IsFrame E e) : Module.finrank k (sections E) = n := by
  let r : k ≃+* Γ(Spec (.of k), ⊤) := (ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have hadd (a b : Fin n → k) : frameMap E e le_rfl (fun i => r ((a + b) i)) =
      frameMap E e le_rfl (fun i => r (a i)) + frameMap E e le_rfl (fun i => r (b i)) := by
    simp [frameMap, add_smul, Finset.sum_add_distrib]
  have hsmul (c : k) (a : Fin n → k) : frameMap E e le_rfl (fun i => r ((c • a) i)) =
      r c • frameMap E e le_rfl (fun i => r (a i)) := by
    simp [frameMap, mul_smul, Finset.smul_sum]
  let f : (Fin n → k) →ₗ[k] sections E :=
    { toFun a := frameMap E e le_rfl fun i => r (a i)
      map_add' := hadd
      map_smul' := hsmul }
  have hf : Function.Bijective f :=
    (he ⊤ le_rfl).comp (Equiv.arrowCongr (.refl (Fin n)) r.toEquiv).bijective
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm.trans (Module.finrank_fin_fun k)

variable (k) in
/-- The free sheaf of rank `n` on a point. -/
abbrev freeSheaf (n : ℕ) : (Spec (.of k)).Modules :=
  SheafOfModules.free (R := (Spec (.of k)).ringCatSheaf) (Fin n)

variable (k) in
/-- The trivial Higgs bundle of rank `n` on a point. -/
def trivialBundle (n : ℕ) : (Spec (.of k)).HiggsBundle (data k) where
  sheaf := freeSheaf k n
  field := (0 : freeSheaf k n ⟶ (data k).kaehlerTwist.obj (freeSheaf k n))
  coherent := (TrivialHiggsTorsor.isLocallyFree_of_iso (Iso.refl (freeSheaf k n))).2
  isLocallyFree := (TrivialHiggsTorsor.isLocallyFree_of_iso (Iso.refl (freeSheaf k n))).1
  integrable _ _ _ _ := zero_comp.trans zero_comp.symm

/-- A free sheaf has a frame. -/
theorem exists_isFrame_freeSheaf (n : ℕ) : ∃ e : Fin n → Γ(freeSheaf k n, ⊤), IsFrame _ e :=
  ChernCharacter.exists_isFrame_of_iso (Iso.refl (freeSheaf k n))

/-- The trivial Higgs bundle of positive rank is semistable. -/
theorem isSemistable_trivialBundle {n : ℕ} (hn : 0 < n) : (trivialBundle k n).IsSemistable := by
  obtain ⟨e, he⟩ := exists_isFrame_freeSheaf (k := k) n
  exact isSemistable (trivialBundle k n).coherent (hn.trans_eq (finrank_of_isFrame he).symm)

/-- The trivial Higgs bundle of positive rank is polystable: it is a sum of lines. -/
theorem isPolystable_trivialBundle {n : ℕ} (hn : 0 < n) : (trivialBundle k n).IsPolystable := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨e, he⟩ := exists_isFrame_freeSheaf (k := k) 1
  let i : freeSheaf k 1 ≅ SheafOfModules.unit (Spec (.of k)).ringCatSheaf := coproductUniqueIso _
  exact ⟨m, fun _ => (trivialBundle k 1).toHiggsSheaf, Sigma.mapIso fun _ => i, fun _ =>
    ⟨⟨isStable (trivialBundle k 1).coherent (finrank_of_isFrame he),
      (bundleSlope_eq _).trans (bundleSlope_eq _).symm⟩, hom_kaehlerTwist_eq _ _⟩⟩

variable [Algebra k ℂ]

/-- The base field of the point is `k`, which is a subfield of `ℂ`. -/
instance : Algebra (data k).baseField ℂ := ‹Algebra k ℂ›

/-- The trivial Higgs bundle of positive rank is of semiharmonic type. -/
theorem isSemiharmonic_trivialBundle {n : ℕ} (hn : 0 < n) : (trivialBundle k n).IsSemiharmonic :=
  have ⟨c, _, hc⟩ := ChernCharacter.exists_rationalChernCharacter_of_iso
    (data k).structureMorphism (Iso.refl (freeSheaf k n))
  ⟨isSemistable_trivialBundle hn, c, hc⟩

end ComplementaryLemmas.DolbeaultPoint

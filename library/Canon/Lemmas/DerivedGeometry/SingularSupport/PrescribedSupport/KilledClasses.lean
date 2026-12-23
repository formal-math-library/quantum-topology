import Canon.DerivedGeometry.DG.PrescribedSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeStep
import Canon.Lemmas.DerivedGeometry.SingularSupport.EquivalenceTransport
import Canon.Lemmas.DerivedGeometry.SingularSupport.NilpotentClasses
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Action
import Canon.Lemmas.DerivedGeometry.SingularSupport.SymmetricGenerators

/-!
# Modules killed by powers of homogeneous functions on the singularities

The singular support of a semifree module lies in a conic closed set when powers of the
homogeneous functions vanishing on the set kill its identity, and finitely many such functions
suffice.  Coning off the operator of a homogeneous `f` gives, for each module `P`, a map out of it
through which every map killed by `f` factors, to a module killed by the square of `f` and by the
square of whatever kills `P`.

## Main results

* `DerivedGeometry.DG.mapSupport_subset_iff`: the criterion.
* `DerivedGeometry.DG.IsConicClosed.exists_finite_generators`: finitely many generators.
* `DerivedGeometry.DG.IsConicClosed.exists_finite_equations`: finitely many conditions.
* `DerivedGeometry.DG.homComp_supportOperator_eq_zero_iff`: maps killed by a function.
* `DerivedGeometry.DG.exists_killedCone`: the cone.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG

section Support

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  {N : Set (PrimeSpectrum (SingularityRing R))}

/-- The singular support lies in a closed set when powers of generators of its ideal kill the
identity. -/
theorem mapSupport_subset_of_forall_pow (hN : IsClosed N) {σ : Set (SingularityRing R)}
    (hσ : PrimeSpectrum.vanishingIdeal N ≤ Ideal.span σ) (P : SemifreeModule R.obj)
    (h : ∀ f ∈ σ, ∃ e : ℕ, f ^ e •
      DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0 (homId P.toDGModule) = 0) :
    mapSupport P ⊆ N := fun x hx => by
  rw [← hN.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  refine hσ.trans (Ideal.span_le.2 fun f hf => ?_)
  obtain ⟨e, he⟩ := h f hf
  exact x.isPrime.mem_of_pow_mem e (mapSupport_subset_zeroLocus hx he)

/-- A function vanishing on the singular support of a coherent module has a power that kills the
identity. -/
theorem exists_pow_smul_id_eq_zero {P : SemifreeModule R.obj} (hP : P.toDGModule.IsCoherent)
    {f : SingularityRing R}
    (hf : f ∈ PrimeSpectrum.vanishingIdeal (mapSupport P)) :
    ∃ e : ℕ, f ^ e •
      DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0 (homId P.toDGModule) = 0 :=
    by
  let J : Ideal (SingularityRing R) := (LinearMap.ker (LinearMap.toSpanSingleton (SingularityRing R)
      (TotalHom P P) (DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0
        (homId P.toDGModule))))
  obtain ⟨e, he⟩ : f ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro q ⟨hle, hq⟩
    refine (PrimeSpectrum.mem_vanishingIdeal _ _).1 hf ⟨q, hq⟩ ?_
    by_contra hqP
    obtain ⟨s, hs, hs'⟩ := (notMem_mapSupport_iff hP).1 hqP
    exact hs (hle hs')
  exact ⟨e, he⟩

/-- **The criterion.** The singular support of a coherent module lies in a conic closed set iff a
power of each homogeneous function vanishing on the set kills the identity. -/
theorem mapSupport_subset_iff (hN : IsConicClosed N) {P : SemifreeModule R.obj}
    (hP : P.toDGModule.IsCoherent) :
    mapSupport P ⊆ N ↔
      ∀ (p : ℕ) (f : SingularityRing R), f ∈ degreePart R p →
        f ∈ PrimeSpectrum.vanishingIdeal N → ∃ e : ℕ, f ^ e •
          DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0
            (homId P.toDGModule) = 0 :=
  ⟨fun h _ _ _ hf => exists_pow_smul_id_eq_zero hP (PrimeSpectrum.vanishingIdeal_anti_mono h hf),
    fun h => mapSupport_subset_of_forall_pow hN.1 hN.2 P
      fun f ⟨hf, p, hp⟩ => h p f hp hf⟩

/-- Finitely many homogeneous functions generate the ideal of a conic closed set. -/
theorem IsConicClosed.exists_finite_generators [IsNoetherianRing (SingularityRing R)]
    (hN : IsConicClosed N) :
    ∃ T : Finset (ℕ × SingularityRing R),
      (∀ t ∈ T, t.2 ∈ degreePart R t.1 ∧ t.2 ∈ PrimeSpectrum.vanishingIdeal N) ∧
        PrimeSpectrum.vanishingIdeal N ≤
          Ideal.span (Prod.snd '' (T : Set (ℕ × SingularityRing R))) := by
  classical
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := SingularityRing R)
    {f | f ∈ PrimeSpectrum.vanishingIdeal N ∧ ∃ p, f ∈ degreePart R p}).1
      (IsNoetherian.noetherian _)
  choose w hw using fun f : (s : Set (SingularityRing R)) => (hs f.2).2
  refine ⟨s.attach.image fun f => (w f, f.1), fun t ht => ?_,
    hN.2.trans (hspan.le.trans (Ideal.span_mono fun f hf => ?_))⟩
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨hw f, (hs f.2).1⟩
  · exact ⟨_, Finset.mem_image.2 ⟨⟨f, hf⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩

/-- Finitely many homogeneous functions test support in a conic closed set. -/
theorem IsConicClosed.exists_finite_equations [IsNoetherianRing (SingularityRing R)]
    (hN : IsConicClosed N) :
    ∃ T : Finset (ℕ × SingularityRing R),
      (∀ t ∈ T, t.2 ∈ degreePart R t.1 ∧ t.2 ∈ PrimeSpectrum.vanishingIdeal N) ∧
        ∀ P : SemifreeModule R.obj, (∀ t ∈ T, ∃ e : ℕ, t.2 ^ e •
          DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0
            (homId P.toDGModule) = 0) → mapSupport P ⊆ N := by
  obtain ⟨T, hT, hle⟩ := hN.exists_finite_generators
  refine ⟨T, hT, fun P hP => mapSupport_subset_of_forall_pow hN.1 hle P ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hP t ht

/-- The ring of functions on the singularities of a semifree algebra with finitely generated `H₀`
and perfect differentials of Tor amplitude `[0, 1]` is Noetherian. -/
theorem isNoetherianRing_singularityRing [Algebra ℚ k] [IsNoetherianRing k] (hR : IsSemifree R)
    [Algebra.FiniteType k R.zeroHomology]
    (hA : (differentials R).IsPerfectOfTorAmplitude 0 1) :
    IsNoetherianRing (SingularityRing R) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hR
  have : IsNoetherianRing R.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have : Module.Finite R.zeroHomology (DegreeTwoClass R) := finite_degreeTwoClass G hA
  exact SymmetricAlgebra.isNoetherianRing_of_finite

/-- If `a` kills `i` and `b` kills the classes through `p`, their product kills a module out of
which every class vanishing on `i` factors through `p`. -/
theorem mul_smul_id_eq_zero {F K : SemifreeModule R.obj} {e : ℤ}
    {i : homHomology F.toDGModule K.toDGModule 0} {p : homHomology K.toDGModule F.toDGModule e}
    (hfac : ∀ (W : DGModule R.obj) {n m : ℤ} (hm : e + m = n)
      (y : homHomology K.toDGModule W n),
      homComp (zero_add n) y i = 0 → ∃ a, homComp hm a p = y)
    {a b : SingularityRing R}
    (ha : a • DirectSum.of (fun m => homHomology F.toDGModule K.toDGModule m) 0 i = 0)
    (hb : ∀ (n m : ℤ) (hm : e + m = n) (w : homHomology F.toDGModule K.toDGModule m),
      b • DirectSum.of (fun l => homHomology K.toDGModule K.toDGModule l) n
        (homComp hm w p) = 0) :
    (b * a) • DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
      (homId K.toDGModule) = 0 := by
  classical
  rw [mul_smul]
  generalize hx : a • DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
    (homId K.toDGModule) = x
  obtain ⟨Ψ, hof, hΨ⟩ := exists_precompose (H := K) i
  have h₀ : Ψ x = 0 := by
    rw [← hx, hΨ, hof 0 0 (add_zero 0), homComp_homId_left, ha]
  have hcomp : ∀ n, Ψ x n = homComp (zero_add n) (x n) i := fun n => by
    clear hx h₀
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb, AddMonoidHom.add_apply]
    | of m z =>
      rw [hof m m (zero_add m)]
      obtain rfl | hne := eq_or_ne m n
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero,
          AddMonoidHom.zero_apply]
  rw [← DirectSum.sum_support_of x, Finset.smul_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  obtain ⟨w, hw⟩ := hfac K.toDGModule (add_sub_cancel e n) (x n)
    (by rw [← hcomp, h₀, DirectSum.zero_apply])
  rw [← hw]
  exact hb n _ _ w

end Support

section Operator

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {P W : SemifreeModule R.1.obj} {q : ℕ} {f : SingularityRing R.1}

/-- The identity on elements to the shift by `-2q`: the inverse of `evenShiftCycle`. -/
theorem exists_evenShiftCycle_inverse (P : SemifreeModule R.1.obj) (q : ℤ) :
    ∃ ε : homHomology P.toDGModule (P.shift (-(2 * q))).toDGModule (-(2 * q)),
      homComp (show -(2 * q) + 2 * q = 0 by omega) (homClass (evenShiftCycle P q)) ε =
        homId P.toDGModule := by
  let ε : P.toDGModule.carrier →+ (P.shift (-(2 * q))).toDGModule.carrier :=
    AddMonoidHom.id (P.basis →₀ R.1.obj.carrier)
  refine ⟨homClass ⟨ε, ⟨fun {m} (x : P.basis →₀ R.1.obj.carrier) hx (i : P.basis) => ?_,
    fun {e a} _ x => ?_⟩, AddMonoidHom.ext fun x => ?_⟩, ?_⟩
  · have h : x i ∈ R.1.obj.deg (m - P.degree i) := hx i
    show x i ∈ R.1.obj.deg (m + -(2 * q) - (P.degree i + -(2 * q)))
    rwa [show m + -(2 * q) - (P.degree i + -(2 * q)) = m - P.degree i by ring]
  · rw [show -(2 * q) * e = 2 * (-(q * e)) by ring, Int.negOnePow_two_mul, Units.val_one,
      one_smul]
    rfl
  · have h : P.toDGModule.d ((evenShiftCycle P q).1 (ε x)) - ((2 * q).negOnePow : ℤ) •
        (evenShiftCycle P q).1 ((P.shift (-(2 * q))).toDGModule.d (ε x)) = 0 :=
      DFunLike.congr_fun (evenShiftCycle P q).2.2 (ε x)
    rw [Int.negOnePow_two_mul, Units.val_one, one_smul, sub_eq_zero] at h
    rw [homD_apply, Int.negOnePow_even _ ⟨-q, by ring⟩, Units.val_one, one_smul,
      AddMonoidHom.zero_apply, sub_eq_zero]
    exact h.symm
  · rw [homComp_homClass]
    rfl

/-- A map is killed by the operator of a homogeneous function iff the function kills it. -/
theorem homComp_supportOperator_eq_zero_iff (hf : f ∈ degreePart R.1 q)
    (u : homHomology P.toDGModule W.toDGModule 0) :
    homComp (add_zero 0) u (supportOperator P (q : ℤ) f) = 0 ↔
      f • DirectSum.of (fun m => homHomology P.toDGModule W.toDGModule m) 0 u = 0 := by
  obtain ⟨θ, -, hθ⟩ := exists_natural_class hf (d := -(2 * (q : ℤ))) (by ring)
  obtain ⟨ε, hε⟩ := exists_evenShiftCycle_inverse P (q : ℤ)
  have hop : supportOperator P (q : ℤ) f =
      homComp (show 2 * (q : ℤ) + -(2 * (q : ℤ)) = 0 by omega) (θ P)
        (homClass (evenShiftCycle P (q : ℤ))) := by
    rw [supportOperator, hθ P P 0 _ (add_zero _), DirectSum.of_eq_same, homComp_homId_left]
  rw [hθ P W 0 _ (add_zero _), map_eq_zero_iff _ (DirectSum.of_injective _), hop,
    homComp_assoc (hbc := add_zero (-(2 * (q : ℤ))))
      (h' := show 2 * (q : ℤ) + -(2 * (q : ℤ)) = 0 by omega)]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero, AddMonoidHom.zero_apply]⟩
  have e := congrArg (fun z => homComp (add_zero (-(2 * (q : ℤ)))) z ε) h
  simp only [map_zero, AddMonoidHom.zero_apply] at e
  rw [← homComp_assoc (hab := show -(2 * (q : ℤ)) + 2 * (q : ℤ) = 0 by omega)
    (h := zero_add (-(2 * (q : ℤ)))), hε, homComp_homId_right] at e
  exact e

/-- **The cone of a homogeneous function.** For `f` of weight `q` and a module `P`: a map `i` out
of `P` killed by `f`, through which all maps killed by `f` factor, to a module killed by `f ^ 2`
and by the square of whatever kills `P`, coherent when `P` is. -/
theorem exists_killedCone (hf : f ∈ degreePart R.1 q) (P : SemifreeModule R.1.obj) :
    ∃ (K : SemifreeModule R.1.obj) (i : homHomology P.toDGModule K.toDGModule 0),
      f • DirectSum.of (fun m => homHomology P.toDGModule K.toDGModule m) 0 i = 0 ∧
      (∀ (W : SemifreeModule R.1.obj) (u : homHomology P.toDGModule W.toDGModule 0),
        f • DirectSum.of (fun m => homHomology P.toDGModule W.toDGModule m) 0 u = 0 →
          ∃ u', homComp (add_zero 0) u' i = u) ∧
      f ^ 2 • DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
        (homId K.toDGModule) = 0 ∧
      (∀ s : SingularityRing R.1,
        s • DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0
          (homId P.toDGModule) = 0 →
        s ^ 2 • DirectSum.of (fun m => homHomology K.toDGModule K.toDGModule m) 0
          (homId K.toDGModule) = 0) ∧
      ([IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)] →
        P.toDGModule.IsCoherent → K.toDGModule.IsCoherent) := by
  obtain ⟨θ, hnat, hθ⟩ := exists_natural_class hf (d := -(2 * (q : ℤ))) (by ring)
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (θ P)
  obtain ⟨K, i, p, -, -, -, hic, hcp, hfac, -, hext, f₀, hK⟩ :=
    SemifreeModule.exists_coneStep c
  have hfi : f • DirectSum.of (fun m => homHomology P.toDGModule K.toDGModule m) 0 (homClass i) =
      0 := by
    rw [hθ P K 0 _ (add_zero _), ← hc, hic, map_zero]
  refine ⟨K, homClass i, hfi, fun W u hu => ?_, ?_, fun s hs => ?_, fun hP => ?_⟩
  · rw [hθ P W 0 _ (add_zero _), map_eq_zero_iff _ (DirectSum.of_injective _), ← hc] at hu
    exact hext W.toDGModule (add_zero _) u hu
  · rw [sq]
    refine mul_smul_id_eq_zero hfac hfi fun n m hm w => ?_
    rw [hθ K K n _ rfl,
      ← homComp_assoc (hab := rfl)
        (h := show -(2 * (q : ℤ)) + -(-(2 * (q : ℤ)) + 1) + m = -(2 * (q : ℤ)) + n by omega),
      ← hnat K P _ _ (add_comm _ _) rfl, ← hc, hcp, map_zero, map_zero]
  · rw [sq]
    refine mul_smul_id_eq_zero hfac (smul_eq_zero_of_smul_id_eq_zero hs _) fun n m hm w => ?_
    obtain ⟨Ψ, hof, hΨ⟩ := exists_precompose (H := K) (homClass p)
    rw [← hof m n hm w, ← hΨ, smul_eq_zero_of_smul_id_eq_zero hs, map_zero]
  · subst hK
    exact SemifreeModule.isCoherent_cone f₀ (SemifreeModule.isCoherent_shift hP _) hP

end Operator

end DerivedGeometry.DG

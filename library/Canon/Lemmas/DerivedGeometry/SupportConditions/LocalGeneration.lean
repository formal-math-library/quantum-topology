import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.KilledClasses
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulOperatorCone

/-!
# Modules with prescribed support are built from resolved Koszul duals

On a Koszul chart, let homogeneous functions vanishing on a conic closed set `N` be realised on
Koszul duals by polynomials.  A coherent module with singular support in `N` is killed by powers of
the functions, so every class closed under cofibres and retracts that contains the resolved Koszul
duals of the modules killed by those powers of the polynomials contains it.  Conversely, what
resolves the Koszul dual of a module killed by powers of enough of the polynomials has singular
support in `N`.

## Main results

* `DerivedGeometry.SupportConditions.exists_pow_prop_of_support`: generation;
* `DerivedGeometry.SupportConditions.IsKoszulResolved.pow_smul_id_eq_zero`: the converse.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

open DGModule (homClass homCycleOfHom homComp homCycles homId homHomology)

/-- A power of weight `p` has weight `p e`. -/
theorem DG.pow_mem_degreeTwoPart_pow {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    [Fact (IsSemifree R)] {p : ℕ} {f : DG.SingularityRing R} (hf : f ∈ DG.degreeTwoPart R ^ p)
    (e : ℕ) :
    f ^ e ∈ DG.degreeTwoPart R ^ (p * e) := by
  rw [pow_mul]
  exact Submodule.pow_mem_pow _ hf e

namespace SupportConditions

open SemifreeModule

variable {k : Type u} [CommRing k] {C : Type u} [CommRing C] [Algebra k C] {n : ℕ}
  {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)] {ρ : R.obj ⟶ (exteriorDG k C (Fin n → C)).obj}
  {r : ℕ} {w : Fin r → ℕ} {f : Fin r → DG.SingularityRing R}

/-- What resolves the Koszul dual of a module killed by `g` is killed by a function realised by
`g`. -/
theorem IsKoszulResolved.pow_smul_id_eq_zero {p : ℕ} {x : DG.SingularityRing R}
    {g : MvPolynomial (Fin n) C} (hg : g.IsHomogeneous p) (hreal : IsRealisedOnDuals ρ x p g)
    {Z : Set (MvPolynomial (Fin n) C)} (hgZ : g ∈ Z) {X : SemifreeModule R.obj}
    (hX : IsKoszulResolved ρ Z X) :
    x • DirectSum.of (fun m => homHomology X.toDGModule X.toDGModule m) 0
      (homId X.toDGModule) = 0 := by
  obtain ⟨N, _, _, _, _, G, q, -, hZ, hq⟩ := hX
  obtain ⟨Φ, hΦ⟩ := exists_mulCycle ρ G hg
  have hq' : DGModule.IsQuasiIsoMap (homCycleOfHom q) :=
    DGModule.isQuasiIsoMap_of_homology _ (fun l => (hq l).1) fun l => (hq l).2
  refine totalPostcomp_injective hq' ?_
  rw [map_zero, hreal G _ hq' Φ hΦ 0 (-2 * p) (zero_add _),
    show Φ = 0 from Subtype.ext (AddMonoidHom.ext fun η =>
      (hΦ η).trans (funext fun s => hZ g hgZ _)),
    show homClass (0 : homCycles ((G.koszulDual k).restrictScalars ρ)
      ((G.koszulDual k).restrictScalars ρ) (-2 * p : ℤ)) = 0 from rfl,
    map_zero, AddMonoidHom.zero_apply, map_zero]

/-- **A coherent module with support in `N` is built from resolved Koszul duals of modules killed by
powers of equations of `N`.**  The coherent modules are assumed built from resolved Koszul duals. -/
theorem exists_pow_prop_of_support [IsNoetherianRing C]
    (hbuilt : ∀ {Q : SemifreeModule R.obj → Prop}, IsCofibreClosed Q →
      (∀ X, IsKoszulResolved ρ ∅ X → Q X) → ∀ c : SemifreeModule R.obj,
        c.toDGModule.IsCoherent → Q c)
    {N : Set (PrimeSpectrum (DG.SingularityRing R))}
    (hw : ∀ i, f i ∈ DG.degreeTwoPart R ^ w i) (hf : ∀ i, f i ∈ PrimeSpectrum.vanishingIdeal N)
    (c : SemifreeModule R.obj) (hc : c.toDGModule.IsCoherent) (hcN : DG.mapSupport c ⊆ N) :
    ∃ e : ℕ, ∀ g : Fin r → MvPolynomial (Fin n) C,
      (∀ i, (g i).IsHomogeneous (w i * e) ∧ IsRealisedOnDuals ρ (f i ^ e) (w i * e) (g i)) →
      ∀ Q : SemifreeModule R.obj → Prop, IsCofibreClosed Q →
        (∀ {M L : SemifreeModule R.obj} (a : M.toDGModule ⟶ L.toDGModule)
          (b : L.toDGModule ⟶ M.toDGModule),
          homClass (homCycleOfHom (a ≫ b)) = homId M.toDGModule → Q L → Q M) →
        (∀ X, IsKoszulResolved ρ (Set.range g) X → Q X) → Q c := by
  classical
  choose e he using fun i => DG.exists_pow_smul_id_eq_zero hc
    (PrimeSpectrum.vanishingIdeal_anti_mono hcN (hf i))
  refine ⟨Finset.univ.sum e, fun g hg Q hQ hret hG => ?_⟩
  have hE : ∀ i, f i ^ Finset.univ.sum e • DirectSum.of
      (fun m => homHomology c.toDGModule c.toDGModule m) 0 (homId c.toDGModule) = 0 := fun i => by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le
      (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i))
    rw [ht, pow_add, mul_comm, mul_smul, he, smul_zero]
  choose Φ hΦ hs hact using fun i => DG.exists_strict_class
    (d := -2 * (w i * Finset.univ.sum e : ℕ)) (DG.pow_mem_degreeTwoPart_pow (hw i) _) rfl
  refine prop_of_killed Φ hΦ hs
    (fun s => IsKoszulResolved ρ {x | ∃ i : Fin r, (i : ℕ) < s ∧ g i = x}) c
    (fun i X u => DG.homComp_strict_eq_zero (DG.pow_mem_degreeTwoPart_pow (hw i) _) rfl (hΦ i)
      (hact i) (hE i) X u)
    (fun Q' hQ' hG' => hbuilt hQ' (fun X hX => hG' X (hX.mono fun x ⟨i, hi, _⟩ =>
      absurd hi (Nat.not_lt_zero _))) c hc)
    (fun i Q' hQ' hG' X hX => hX.prop_operatorCone (hg i).1 rfl (hg i).2 (hΦ i) (hs i)
      (fun F => (hact i F F 0 _ (add_zero _) _).trans (congrArg (DirectSum.of _ _)
        (DG.homComp_homId_left _))) hQ' fun Y hY => hG' Y (hY.mono ?_))
    Q hQ hret fun X hX => hG X (hX.mono ?_)
  · rintro x ⟨j, hj, rfl⟩
    rcases (Nat.lt_succ_iff_lt_or_eq.1 hj) with hj | hj
    · exact Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩
    · exact Set.mem_insert_iff.2 (Or.inl (congrArg g (Fin.ext hj)))
  · rintro x ⟨i, rfl⟩
    exact ⟨i, i.2, rfl⟩

end SupportConditions

end DerivedGeometry

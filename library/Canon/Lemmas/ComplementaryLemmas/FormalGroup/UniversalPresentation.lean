import Canon.RingTheory.FormalGroup.FormalAModule.InfiniteDimensional
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.UniversalUnique

/-!
# Formal `A`-modules with a logarithm are images of the universal one

Let `A` be a discrete valuation ring with finite residue field of `q` elements and field of
fractions `K`, and let `B ⊂ L` be `A`-algebras, `L` a `K`-algebra. If `g` over `L` is the logarithm
of a formal `A`-module over `B`, then some `A`-algebra map `A[S] → B` carries the universal
logarithm `f^{S#}` to `g`.
-/

noncomputable section

open Finset MvPowerSeries IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule

variable {A : Type*} [CommRing A] {K : Type*} [Field K] [Algebra A K] {B L : Type*} [CommRing B]
  [CommRing L] [Algebra K L] {m : ℕ}

/-- The specialisation `K[I] → L` at a family of elements of `B`. -/
def specialise {I : Type*} (K : Type*) [Field K] [Algebra K L] (j : B →+* L) (v : I → B) :
    MvPolynomial I K →+* L :=
  MvPolynomial.eval₂Hom (algebraMap K L) fun s ↦ j (v s)

/-- The specialisation on constants. -/
theorem specialise_C {I : Type*} (j : B →+* L) (v : I → B) (c : K) :
    specialise K j v (MvPolynomial.C c) = algebraMap K L c := MvPolynomial.eval₂Hom_C _ _ _

/-- The specialisation on indeterminates. -/
theorem specialise_X {I : Type*} (j : B →+* L) (v : I → B) (s : I) :
    specialise K j v (MvPolynomial.X s) = j (v s) := MvPolynomial.eval₂Hom_X' _ _ _

/-- Specialisations at families that agree in degrees below `N` agree below `N`. -/
theorem agreeBelow_specialise (j : B →+* L) {v v' : SIdx m → B} {N : ℕ}
    (h : ∀ s, indexDegree s < N → v s = v' s) :
    AgreeBelow N (specialise K j v) (specialise K j v') :=
  ⟨fun c ↦ by rw [specialise_C, specialise_C],
    fun s hs ↦ by rw [specialise_X, specialise_X, h s hs]⟩

/-- The law and the `A`-endomorphisms of a formal `A`-module over `B` with logarithm `g` over `L`.
-/
theorem lawOfLog_of_isLogarithm [Algebra A B] [Algebra A L] [Algebra B L]
    {g : Fin m → MvPowerSeries (Fin m) L} {G : InfiniteDimFormalAModule A B (Fin m)}
    (hg : G.IsLogarithm g) :
    (∀ i, lawOfLog g i = MvPowerSeries.map (algebraMap B L) (G.law i)) ∧ ∀ a i,
      smulOfLog g (algebraMap A L a) i = MvPowerSeries.map (algebraMap B L) (G.smul a i) := by
  obtain ⟨-, hg2, hadd, hsmul⟩ := hg
  have hlin (i : Fin m) : ModEqDegree 2 (g i) (X i) := fun n hn ↦ hg2 i n hn
  refine ⟨fun i ↦ congrFun (eq_of_subst_eq hlin (constantCoeff_lawOfLog hlin)
    (ψ := fun j ↦ MvPowerSeries.map (algebraMap B L) (G.law j)) (fun j ↦ ?_) fun j ↦ ?_) i,
    fun a i ↦ congrFun (eq_of_subst_eq hlin (constantCoeff_smulOfLog hlin (algebraMap A L a))
      (ψ := fun j ↦ MvPowerSeries.map (algebraMap B L) (G.smul a j)) (fun j ↦ ?_) fun j ↦ ?_) i⟩
  · rw [constantCoeff_map, ← coeff_zero_eq_constantCoeff_apply, G.coeff_law j 0 (by simp), map_add,
      coeff_zero_X, coeff_zero_X, add_zero, map_zero]
  · rw [subst_lawOfLog hlin, hadd]
    rfl
  · rw [constantCoeff_map, G.constantCoeff_smul, map_zero]
  · rw [subst_smulOfLog hlin, hsmul]

variable [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] [FaithfulSMul A K]
  [Algebra A B] [Algebra A L] [Algebra B L] [IsScalarTower A B L] [IsScalarTower A K L]
  {π : A} {q : ℕ} {g : Fin m → MvPowerSeries (Fin m) L}

omit [IsDomain A] [IsDiscreteValuationRing A] [Finite (ResidueField A)] [FaithfulSMul A K] in
/-- The specialisation of an element of `A[I]` at elements of `B` lies in `B`. -/
theorem specialise_map {I : Type*} (v : I → B) (x : MvPolynomial I A) :
    specialise K (algebraMap B L) v (MvPolynomial.map (algebraMap A K) x) =
      algebraMap B L (MvPolynomial.aeval v x) := by
  refine DFunLike.congr_fun (f := (specialise K (algebraMap B L) v).comp
    (MvPolynomial.map (algebraMap A K)))
    (g := (algebraMap B L).comp (MvPolynomial.aeval (R := A) v).toRingHom)
    (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun s ↦ ?_) x
  · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C, specialise_C]
    change _ = algebraMap B L (MvPolynomial.aeval v (MvPolynomial.C a))
    rw [MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X, specialise_X]
    change _ = algebraMap B L (MvPolynomial.aeval v (MvPolynomial.X s))
    rw [MvPolynomial.aeval_X]

/-- One more degree of a specialisation that carries `f^{S#}` to `g`. -/
theorem exists_specialise_succ (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q)
    (hq : 2 ≤ q) (hg : ∀ i, ModEqDegree 2 (g i) (X i))
    (hlaw : ∀ i e, coeff e (lawOfLog g i) ∈
      LinearMap.range (IsScalarTower.toAlgHom A B L).toLinearMap)
    (hsmul : ∀ a i e, coeff e (smulOfLog g (algebraMap A L a) i) ∈
      LinearMap.range (IsScalarTower.toAlgHom A B L).toLinearMap) {N : ℕ} {v : SIdx m → B}
    (h : ∀ i, ModEqDegree N
      (MvPowerSeries.map (specialise K (algebraMap B L) v) (logSSharp A K π hq m i)) (g i)) :
    ∃ v' : SIdx m → B, (∀ s, indexDegree s < N → v' s = v s) ∧ ∀ i, ModEqDegree (N + 1)
      (MvPowerSeries.map (specialise K (algebraMap B L) v') (logSSharp A K π hq m i)) (g i) := by
  have hf := modEqDegree_two_logSSharp K π hq m
  rcases lt_or_ge N 2 with hN | hN
  · exact ⟨v, fun _ _ ↦ rfl, fun i n hn ↦ (modEqDegree_map_X _ (hf i) n (by omega)).trans
      (hg i n (by omega)).symm⟩
  set P : Submodule A L := LinearMap.range (IsScalarTower.toAlgHom A B L).toLinearMap with hP
  have hlaw' (i : Fin m) (e : Fin 2 × Fin m →₀ ℕ) : coeff e (lawOfLog g i - lawOfLog (fun j ↦
      MvPowerSeries.map (specialise K (algebraMap B L) v) (logSSharp A K π hq m j)) i) ∈ P := by
    obtain ⟨F, hF⟩ := exists_map_eq_lawS K hπ hcard hq m i
    rw [map_sub]
    refine sub_mem (hlaw i e) ?_
    rw [← map_lawOfLog _ hf, coeff_map, show lawOfLog (logSSharp A K π hq m) i = _ from hF.symm,
      coeff_map, specialise_map]
    exact ⟨_, rfl⟩
  have hsmul' (a : A) (i : Fin m) (e : Fin m →₀ ℕ) : coeff e (smulOfLog g (algebraMap A L a) i -
      smulOfLog (fun j ↦ MvPowerSeries.map (specialise K (algebraMap B L) v)
        (logSSharp A K π hq m j)) (algebraMap A L a) i) ∈ P := by
    obtain ⟨G, hG⟩ := exists_map_eq_smulS K hπ hcard hq m a i
    have ha : specialise K (algebraMap B L) v (algebraMap A _ a) = algebraMap A L a := by
      rw [IsScalarTower.algebraMap_apply A K L]
      exact specialise_C _ _ _
    have h2 := map_smulOfLog (specialise K (algebraMap B L) v) hf (algebraMap A _ a) i
    rw [ha] at h2
    rw [map_sub]
    refine sub_mem (hsmul a i e) ?_
    rw [← h2, coeff_map, show smulOfLog (logSSharp A K π hq m) (algebraMap A _ a) i = _ from
      hG.symm, coeff_map, specialise_map]
    exact ⟨_, rfl⟩
  have key (s : SIdx m) (hs : indexDegree s = N) := inv_indexFactor_smul_mem (K := K) (P := P)
    ((mem_maximalIdeal π).2 hπ.not_isUnit) hcard hg (fun j ↦ modEqDegree_map_X _ (hf j))
    (fun j ↦ modEqDegree_symm (h j)) hlaw' hsmul' hs
  choose b hb using key
  obtain ⟨v', hv, hv'⟩ : ∃ v' : SIdx m → B, (∀ s, indexDegree s < N → v' s = v s) ∧
      ∀ s (hs : indexDegree s = N), v' s = v s + b s hs :=
    ⟨fun s ↦ v s + if hs : indexDegree s = N then b s hs else 0,
      fun s hs ↦ (congrArg (v s + ·) (dif_neg hs.ne)).trans (add_zero _),
      fun s hs ↦ congrArg (v s + ·) (dif_pos hs)⟩
  have hagree := agreeBelow_specialise (K := K) (algebraMap B L) hv
  refine ⟨v', hv, fun i n hn ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | hn
  · exact (hagree.modEqDegree_logSSharp π hq i n hn).trans (h i n hn)
  · obtain ⟨s, rfl, rfl⟩ := exists_index (n := n) (by omega) i
    have hs := (degree_indexExponent s).symm.trans hn
    have h1 := hagree.coeff_logSSharp_index π hq hs
    have h2 := hb s hs
    change algebraMap B L (b s hs) = _ at h2
    have h0 := indexFactor_ne_zero (K := K) hπ.ne_zero q s
    rw [specialise_C, specialise_X, specialise_X, hv' s hs, map_add, add_sub_cancel_left, h2,
      ← Algebra.smul_def, smul_inv_smul₀ h0, map_sub, coeff_map] at h1
    rw [coeff_map]
    linear_combination h1

/-- If the law and the `A`-endomorphisms with logarithm `g(X) ≡ X` modulo degree `2` have their
coefficients in `B`, then `f^{S#}` is carried to `g` by a specialisation at elements of `B`. -/
theorem exists_specialise_eq (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q)
    (hq : 2 ≤ q) (hg : ∀ i, ModEqDegree 2 (g i) (X i))
    (hlaw : ∀ i e, coeff e (lawOfLog g i) ∈
      LinearMap.range (IsScalarTower.toAlgHom A B L).toLinearMap)
    (hsmul : ∀ a i e, coeff e (smulOfLog g (algebraMap A L a) i) ∈
      LinearMap.range (IsScalarTower.toAlgHom A B L).toLinearMap) :
    ∃ v : SIdx m → B, ∀ i,
      MvPowerSeries.map (specialise K (algebraMap B L) v) (logSSharp A K π hq m i) = g i := by
  choose next hnext hmod using fun (N : ℕ) (v : {v : SIdx m → B // ∀ i, ModEqDegree N
    (MvPowerSeries.map (specialise K (algebraMap B L) v) (logSSharp A K π hq m i)) (g i)}) ↦
      exists_specialise_succ hπ hcard hq hg hlaw hsmul v.2
  let seq (N : ℕ) : {v : SIdx m → B // ∀ i, ModEqDegree N
      (MvPowerSeries.map (specialise K (algebraMap B L) v) (logSSharp A K π hq m i)) (g i)} :=
    Nat.rec ⟨0, fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩ (fun N v ↦ ⟨next N v, hmod N v⟩) N
  have hseq (N : ℕ) (s : SIdx m) (hs : indexDegree s < N) :
      (seq N).1 s = (seq (indexDegree s + 1)).1 s := by
    induction N with
    | zero => exact absurd hs (Nat.not_lt_zero _)
    | succ N ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | h
      · exact (hnext N (seq N) s h).trans (ih h)
      · rw [h]
  refine ⟨fun s ↦ (seq (indexDegree s + 1)).1 s, fun i ↦ MvPowerSeries.ext fun n ↦ ?_⟩
  exact ((agreeBelow_specialise (K := K) (algebraMap B L) fun s hs ↦
    (hseq (n.degree + 1) s hs).symm).modEqDegree_logSSharp π hq i n (Nat.lt_succ_self _)).trans
      ((seq (n.degree + 1)).2 i n (Nat.lt_succ_self _))

/-- If `g` over `L` is the logarithm of a formal `A`-module over `B`, then `f^{S#}` is carried to
`g` by an `A`-algebra map `A[S] → B`. -/
theorem exists_algHom_specialise_eq (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q)
    (hq : 2 ≤ q) {G : InfiniteDimFormalAModule A B (Fin m)} (hg : G.IsLogarithm g) :
    ∃ φ : MvPolynomial (SIdx m) A →ₐ[A] B, ∀ i,
      MvPowerSeries.map (specialise K (algebraMap B L) fun s ↦ φ (MvPolynomial.X s))
        (logSSharp A K π hq m i) = g i := by
  obtain ⟨h1, h2⟩ := lawOfLog_of_isLogarithm hg
  obtain ⟨v, hv⟩ := exists_specialise_eq (K := K) hπ hcard hq (fun i n hn ↦ hg.2.1 i n hn)
    (fun i e ↦ by rw [h1, coeff_map]; exact ⟨_, rfl⟩)
    fun a i e ↦ by rw [h2, coeff_map]; exact ⟨_, rfl⟩
  exact ⟨MvPolynomial.aeval v, by simpa only [MvPolynomial.aeval_X] using hv⟩

end ComplementaryLemmas.FunctionalEquation

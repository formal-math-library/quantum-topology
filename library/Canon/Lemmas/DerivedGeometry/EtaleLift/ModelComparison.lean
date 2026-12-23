import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareHomology
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareSemifree
import Canon.Lemmas.DerivedGeometry.EtaleLift.AdjoinUniversal

/-!
# Comparison with a model

A map between algebras flat over `R` that is bijective on `H₀` is bijective on all homology, and
an extension of `R[x]` by square cells maps to every algebra under `R` with the same `H₀`.

## Main results

* `CommDGAlgCat.isSemifree_adjoinVariables`: `R[x]` is semifree.
* `CommDGAlgCat.exists_map_of_zeroCycleClass`: the comparison map.
* `CommDGAlgCat.bijective_homologyModuleMap`: flat with the same `H₀` gives the same homology.
-/

universe u

open CategoryTheory DerivedGeometry

/-- The second of two maps is bijective when the first and the composite are base changes and the
second changes the ring by a bijection. -/
theorem LinearMap.IsSemilinearBaseChange.bijective_of_comp {R S T M N O : Type*} [CommRing R]
    [CommRing S] [CommRing T] {φ : R →+* S} {ψ : S →+* T} {χ : R →+* T}
    [RingHomCompTriple φ ψ χ] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    [AddCommGroup O] [Module T O] {f : M →ₛₗ[φ] N} {g : N →ₛₗ[ψ] O}
    (hψ : Function.Bijective ψ) (hf : f.IsSemilinearBaseChange)
    (hgf : (g.comp f : M →ₛₗ[χ] O).IsSemilinearBaseChange) : Function.Bijective g := by
  obtain rfl : ψ.comp φ = χ := RingHomCompTriple.comp_eq
  unfold LinearMap.IsSemilinearBaseChange at hf hgf
  let _ := φ.toAlgebra
  let _ := (ψ.comp φ).toAlgebra
  let _ : Module R N := Module.compHom N φ
  let _ : Module R O := Module.compHom O (ψ.comp φ)
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R T O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let e := RingEquiv.ofBijective ψ hψ
  let _ : Module T N := Module.compHom N e.symm.toRingHom
  have : IsScalarTower R T N := IsScalarTower.of_algebraMap_smul fun a n =>
    congrArg (fun s : S => s • n) (e.symm_apply_apply (φ a))
  let l := hgf.lift
    ({ toFun := f, map_add' := map_add f, map_smul' := fun a x => f.map_smulₛₗ a x } : M →ₗ[R] N)
  have hl : ∀ x, l (g x) = x := fun x => by
    induction x using hf.inductionOn with
    | zero => rw [map_zero, map_zero]
    | tmul m => exact hgf.lift_eq _ m
    | smul s n hn =>
      rw [g.map_smulₛₗ, map_smul, hn]
      exact congrArg (fun s : S => s • n) (e.symm_apply_apply s)
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  refine ⟨fun x y h => by rw [← hl x, h, hl], fun y => ?_⟩
  induction y using hgf.inductionOn with
  | zero => exact ⟨0, map_zero g⟩
  | tmul m => exact ⟨f m, rfl⟩
  | smul t n hn =>
    obtain ⟨s, rfl⟩ := hψ.2 t
    obtain ⟨x, rfl⟩ := hn
    exact ⟨s • x, g.map_smulₛₗ s x⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add g x y⟩

namespace CommDGAlgCat

variable {k : Type u} [CommRing k]

/-- `R[x]` is semifree when `R` is. -/
theorem isSemifree_adjoinVariables [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (hR : IsSemifree R)
    (d : ℕ) : IsSemifree (adjoinVariables R (Fin d)) := by
  obtain ⟨E, ι, X, hE, hd, hu⟩ := exists_variableCells hR d
  obtain ⟨h, h₁, h₂⟩ := hd (toAdjoinVariables R (Fin d)) (adjoinedVariable R (Fin d))
  obtain ⟨h', h₁', h₂'⟩ := exists_desc_adjoinVariables ι X
  refine isSemifree_of_iso ⟨h, h', hu ?_ (fun i => ?_),
    adjoinVariables_hom_ext ?_ fun i => ?_⟩ hE
  · rw [← Category.assoc, h₁, h₁', Category.comp_id]
  · exact (congrArg (zeroCyclesMap h') (h₂ i)).trans (h₂' i)
  · rw [← Category.assoc, h₁', h₁, Category.comp_id]
  · exact (congrArg (zeroCyclesMap h) (h₂' i)).trans (h₂ i)

variable {R S M : CommDGAlgCat.{u} k}

/-- An algebra with the same `H₀` as a model receives a map from it that is bijective on `H₀`. -/
theorem exists_map_of_zeroCycleClass [Algebra ℚ k] (hR : IsSemifree R) {d n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) (zeroCycles (adjoinVariables R (Fin d)))}
    {F : adjoinVariables R (Fin d) ⟶ M} (Q : SquareExtension F f) (g : R ⟶ S)
    (e : S.homologyZero ≃+* M.homologyZero)
    (he : ∀ c, e (homologyZeroMap g c) =
      homologyZeroMap (toAdjoinVariables R (Fin d) ≫ F) c) :
    ∃ m : M ⟶ S, (toAdjoinVariables R (Fin d) ≫ F) ≫ m = g ∧
      Function.Bijective (homologyZeroMap m) := by
  set ι := toAdjoinVariables R (Fin d)
  let χ : zeroCycles M →+* S.homologyZero := e.symm.toRingHom.comp (zeroCycleClass M)
  have hχ : ∀ c : zeroCycles R,
      χ (zeroCyclesMap F (zeroCyclesMap ι c)) = zeroCycleClass S (zeroCyclesMap g c) := fun c =>
    e.symm_apply_eq.2 (he (zeroCycleClass R c)).symm
  choose a ha using fun i => zeroCycleClass_surjective
    (χ (zeroCyclesMap F (adjoinedVariable R (Fin d) i)))
  obtain ⟨h₁, hh₁, hx₁⟩ := exists_desc_adjoinVariables g a
  have hA : ((zeroCycleClass S).comp (zeroCyclesMap h₁).toRingHom) =
      χ.comp (zeroCyclesMap F).toRingHom := by
    refine RingHom.ext fun z => ?_
    obtain ⟨p, rfl⟩ := polynomialCycle_surjective z
    refine RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := ((zeroCycleClass S).comp (zeroCyclesMap h₁).toRingHom).comp (polynomialCycle R (Fin d)))
      (g := (χ.comp (zeroCyclesMap F).toRingHom).comp (polynomialCycle R (Fin d)))
      (fun c => ?_) fun i => ?_) p
    · simp only [RingHom.comp_apply, polynomialCycle, MvPolynomial.eval₂Hom_C]
      refine Eq.trans (congrArg (zeroCycleClass S) (Subtype.ext ?_)) (hχ c).symm
      exact congrArg (fun t : R ⟶ S => t.hom.toAlgHom c.1) hh₁
    · simp only [RingHom.comp_apply, polynomialCycle, MvPolynomial.eval₂Hom_X']
      exact (congrArg (zeroCycleClass S) (hx₁ i)).trans (ha i)
  choose b hb using fun i => zeroCycleClass_surjective (χ (Q.x i))
  have hzero : ∀ {A : CommDGAlgCat.{u} k} (z : zeroCycles A),
      z ∈ zeroBoundaries A → zeroCycleClass A z = 0 := fun {A} z ⟨y, hy, e⟩ =>
    (zeroCycleClass_eq_zero_iff z).2 ⟨y, by simpa using hy, e⟩
  have hb0 : ∀ l, MvPolynomial.eval₂ (zeroCyclesMap h₁).toRingHom b (f l) ∈ zeroBoundaries S :=
      fun l => by
    have h₀ : zeroCycleClass S (MvPolynomial.eval₂ (zeroCyclesMap h₁).toRingHom b (f l)) = 0 := by
      rw [MvPolynomial.eval₂_comp_left, hA,
        show ⇑(zeroCycleClass S) ∘ b = ⇑χ ∘ Q.x from funext hb, ← MvPolynomial.eval₂_comp_left]
      show e.symm (zeroCycleClass M _) = 0
      rw [hzero _ ⟨(Q.y l).1, (Q.y l).2, Q.d_y l⟩, map_zero]
    obtain ⟨y, hy, hdy⟩ := (zeroCycleClass_eq_zero_iff _).1 h₀
    exact ⟨y, by simpa using hy, hdy⟩
  obtain ⟨m, hm, hmx⟩ := Q.exists_map S h₁ b hb0
  refine ⟨m, by rw [Category.assoc, hm, hh₁], ?_⟩
  have hclass : ∀ (A : CommDGAlgCat.{u} k) (c : k),
      zeroCycleClass A (algebraMap k (zeroCycles A) c) = algebraMap k A.homologyZero c := fun A c =>
    Subtype.ext ((RingCon.mkₐ k A.obj.homologyIdeal.ringCon).commutes c)
  let φ₁ : zeroCycles M →ₐ[k] S.homologyZero :=
    { toRingHom := (zeroCycleClass S).comp (zeroCyclesMap m).toRingHom
      commutes' := fun c => by
        show zeroCycleClass S (zeroCyclesMap m (algebraMap k _ c)) = _
        rw [AlgHom.commutes, hclass] }
  let φ₂ : zeroCycles M →ₐ[k] S.homologyZero :=
    { toRingHom := χ
      commutes' := fun c => by
        show χ (algebraMap k (zeroCycles M) c) = _
        rw [← AlgHom.commutes (zeroCyclesMap F), ← AlgHom.commutes (zeroCyclesMap ι), hχ,
          AlgHom.commutes, hclass] }
  have hA' := isSemifree_adjoinVariables hR d
  have key : φ₁ = φ₂ := Q.zeroHomology_hom_ext hA' (Q.isSemifree hA')
    (fun z hz => by
      show zeroCycleClass S (zeroCyclesMap m z) = 0
      obtain ⟨y, hy, e⟩ := hz
      exact hzero _ ⟨m.hom.toAlgHom y, m.hom.map_mem hy, by rw [← m.hom.map_d, e]; rfl⟩)
    (fun z hz => by
      show e.symm (zeroCycleClass M z) = 0
      rw [hzero z hz, map_zero])
    (fun c => by
      show zeroCycleClass S (zeroCyclesMap m (zeroCyclesMap F c)) = χ (zeroCyclesMap F c)
      refine Eq.trans (congrArg (zeroCycleClass S) (Subtype.ext ?_)) (RingHom.congr_fun hA c)
      exact congrArg (fun t : adjoinVariables R (Fin d) ⟶ S => t.hom.toAlgHom c.1) hm)
    fun i => (congrArg (zeroCycleClass S) (hmx i)).trans (hb i)
  have h : ∀ c, homologyZeroMap m c = e.symm c := fun c => by
    obtain ⟨z, rfl⟩ := zeroCycleClass_surjective c
    exact AlgHom.congr_fun key z
  rw [show (⇑(homologyZeroMap m) : M.homologyZero → S.homologyZero) = e.symm from funext h]
  exact e.symm.bijective

/-- A map of algebras flat over `R` that is bijective on `H₀` is bijective on homology. -/
theorem bijective_homologyModuleMap {ψ : R ⟶ M} {φ : R ⟶ S} {m : M ⟶ S} (hm : ψ ≫ m = φ)
    (h₀ : Function.Bijective (homologyZeroMap m)) (hψ : IsHomologyBaseChange ψ)
    (hφ : IsHomologyBaseChange φ) (q : ℤ) : Function.Bijective (homologyModuleMap m q) := by
  subst hm
  have : RingHomCompTriple (homologyZeroMap ψ) (homologyZeroMap m) (homologyZeroMap (ψ ≫ m)) :=
    ⟨(homologyZeroMap_comp ψ m).symm⟩
  refine LinearMap.IsSemilinearBaseChange.bijective_of_comp (R := R.homologyZero)
    (S := M.homologyZero) (T := S.homologyZero) (M := R.homologyModule q)
    (N := M.homologyModule q) (O := S.homologyModule q) (φ := homologyZeroMap ψ)
    (χ := homologyZeroMap (ψ ≫ m)) (f := homologyModuleMap ψ q) h₀ (hψ q) ?_
  have e : (homologyModuleMap m q).comp (homologyModuleMap ψ q) = homologyModuleMap (ψ ≫ m) q :=
    LinearMap.ext fun x => by obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x; rfl
  rw [e]
  exact hφ q

/-- A cycle whose image bounds is a boundary, when the map is injective on homology. -/
theorem exists_primitive_of_injective (m : M ⟶ S) (q : ℤ)
    (h : Function.Injective (homologyModuleMap m q)) {b : M.obj.carrier} (hb : b ∈ M.obj.deg q)
    (hdb : M.obj.d b = 0) {a : S.obj.carrier} (ha : a ∈ S.obj.deg (q + 1))
    (hba : m.hom.toAlgHom b = S.obj.d a) : ∃ b' ∈ M.obj.deg (q + 1), M.obj.d b' = b := by
  have h₀ : homologyModuleMap m q (toHomologyModule M q ⟨b, hb, hdb⟩) = 0 := by
    rw [homologyModuleMap_toHomologyModule, toHomologyModule_eq_zero_iff]
    exact ⟨a, ha, hba.symm⟩
  exact (toHomologyModule_eq_zero_iff _).1 (h (h₀.trans (map_zero _).symm))

/-- Up to boundaries every cycle is an image, when the map is surjective on homology. -/
theorem exists_preimage_of_surjective (m : M ⟶ S) (q : ℤ)
    (h : Function.Surjective (homologyModuleMap m q)) {a : S.obj.carrier} (ha : a ∈ S.obj.deg q)
    (hda : S.obj.d a = 0) : ∃ b ∈ M.obj.deg q, M.obj.d b = 0 ∧
      ∃ c ∈ S.obj.deg (q + 1), m.hom.toAlgHom b + S.obj.d c = a := by
  obtain ⟨x, hx⟩ := h (toHomologyModule S q ⟨a, ha, hda⟩)
  obtain ⟨⟨b, hb, hdb⟩, rfl⟩ := toHomologyModule_surjective q x
  rw [homologyModuleMap_toHomologyModule, eq_comm, ← sub_eq_zero, ← map_sub,
    toHomologyModule_eq_zero_iff] at hx
  obtain ⟨c, hc, hdc⟩ := hx
  exact ⟨b, hb, hdb, c, hc, by rw [hdc]; simp⟩

end CommDGAlgCat

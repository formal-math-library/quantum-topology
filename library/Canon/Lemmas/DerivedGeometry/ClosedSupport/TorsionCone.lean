import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellAcyclic
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso

/-!
# Maps of torsion modules

A map of modules torsion at `f` has torsion cone, so a map of modules torsion at every `f_a` whose
base change to `R[e_1, …, e_r]` is a quasi-isomorphism is a quasi-isomorphism.

* `DerivedGeometry.SemifreeModule.isTorsionAt_cone`.
* `DerivedGeometry.quasiIsomorphisms_of_baseChangeHom_koszulIncl`.
-/

universe u v

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open SemifreeModule

section Cone

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : SemifreeModule A}
  (g : M.toDGModule ⟶ N.toDGModule)

/-- The cone of a map of torsion modules is torsion. -/
theorem SemifreeModule.isTorsionAt_cone {f : A.carrier} (hf : f ∈ A.deg 0) (hdf : A.d f = 0)
    (hM : M.toDGModule.IsTorsionAt f) (hN : N.toDGModule.IsTorsionAt f) :
    (cone g).toDGModule.IsTorsionAt f := by
  rw [SemifreeModule.isTorsionAt_iff] at hM hN ⊢
  intro n (z : N.basis ⊕ M.basis →₀ A.carrier) hz hdz
  obtain ⟨y, hy, x, hx, rfl⟩ := exists_eq_conePair g hz
  obtain ⟨h1, h2⟩ := conePair_injective
    (((extendD_conePair g y x).symm.trans hdz).trans conePair_zero.symm)
  obtain ⟨j, x', hx', hdx'⟩ := hM (n - 1) x hx (neg_eq_zero.1 h2)
  rw [sub_add_cancel] at hx'
  have hc : extendD A N.differential (f ^ j • y + combMap g x') = 0 := by
    rw [map_add, extendD_zero_smul _ (pow_mem_zero hf hdf j).1 (pow_mem_zero hf hdf j).2,
      show extendD A N.differential (combMap g x') = combMap g (extendD A M.differential x') from
        (g.map_d x').symm, hdx', map_smul, ← smul_add, h1, smul_zero]
  obtain ⟨i, y', hy', hdy'⟩ : ∃ i : ℕ, ∃ y' ∈ N.degSubgroup (n + 1),
      extendD A N.differential y' = f ^ i • (f ^ j • y + combMap g x') := hN n _
    (add_mem (smul_mem_zero (pow_mem_zero hf hdf j).1 hy) (g.map_mem hx')) hc
  refine ⟨i + j, conePair y' (-(f ^ i • x')), conePair_mem g hy'
    (by rw [add_sub_cancel_right]; exact neg_mem (smul_mem_zero (pow_mem_zero hf hdf i).1 hx')),
    (extendD_conePair g _ _).trans ?_⟩
  have e₁ : extendD A N.differential y' + combMap g (-(f ^ i • x')) = f ^ (i + j) • y := by
    rw [hdy', map_neg, map_smul, smul_add, ← mul_smul, ← pow_add]
    exact add_neg_cancel_right _ _
  have e₂ : -extendD A M.differential (-(f ^ i • x')) = f ^ (i + j) • x := by
    rw [map_neg, neg_neg, extendD_zero_smul _ (pow_mem_zero hf hdf i).1 (pow_mem_zero hf hdf i).2,
      hdx', ← mul_smul, ← pow_add]
  rw [e₁, e₂]
  refine Finsupp.ext fun b => ?_
  rcases b with l | l
  · exact (conePair_inl _ _ l).trans (congrArg (f ^ (i + j) * ·) (conePair_inl y x l)).symm
  · refine (conePair_inr _ _ l).trans (Eq.trans ?_
      (congrArg (f ^ (i + j) * ·) (conePair_inr y x l)).symm)
    rw [Finsupp.smul_apply, smul_eq_mul, Twist.twist_mul,
      Twist.twist_apply (pow_mem_zero hf hdf (i + j)).1, Int.negOnePow_zero, Units.val_one,
      one_smul]

variable {B : DGAlgCat.{u} k}

/-- If a map with the matrix of a base change of `g` is a quasi-isomorphism, the base change of
the cone of `g` is acyclic. -/
theorem SemifreeModule.isAcyclic_baseChange_cone (φ : A ⟶ B)
    (g' : (M.baseChange φ).toDGModule ⟶ (N.baseChange φ).toDGModule)
    (hg' : ∀ p q : N.basis ⊕ M.basis,
      coneDifferential g' p q = φ.toAlgHom (coneDifferential g p q))
    (h : DGModule.quasiIsomorphisms B g') :
    ((cone g).baseChange φ).toDGModule.IsAcyclic := by
  intro n (z : N.basis ⊕ M.basis →₀ B.carrier) hz
  have e : extendD B (cone g').differential = extendD B ((cone g).baseChange φ).differential :=
    congrArg (extendD B (ι := N.basis ⊕ M.basis)) (funext fun p => Finsupp.ext fun q =>
      (hg' p q).trans (Finsupp.mapRange_apply (hf := map_zero φ.toAlgHom)).symm)
  -- stated on combinations, so that the two modules are never compared
  have hdz : extendD B ((cone g).baseChange φ).differential z =
      (0 : N.basis ⊕ M.basis →₀ B.carrier) := hz.2
  have hdz' : extendD B (cone g').differential z = (0 : N.basis ⊕ M.basis →₀ B.carrier) :=
    (congrArg (fun D : (N.basis ⊕ M.basis →₀ B.carrier) →+ _ => D z) e).trans hdz
  obtain ⟨w, hw, hdw⟩ := mem_boundaries_cone g' h (z := z) (n := n) ⟨hz.1, hdz'⟩
  let w' : N.basis ⊕ M.basis →₀ B.carrier := w
  exact ⟨w', hw,
    (congrArg (fun D : (N.basis ⊕ M.basis →₀ B.carrier) →+ _ => D w') e).symm.trans hdw⟩

end Cone

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}

/-- **A map of modules torsion at every function whose base change to the Koszul algebra is a
quasi-isomorphism is a quasi-isomorphism.** -/
theorem quasiIsomorphisms_of_baseChangeHom_koszulIncl {r : ℕ} (f : Fin r → zeroCycles R)
    {M N : SemifreeModule R.obj} (g : M.toDGModule ⟶ N.toDGModule)
    (hM : ∀ a, M.toDGModule.IsTorsionAt (f a).1) (hN : ∀ a, N.toDGModule.IsTorsionAt (f a).1)
    (hg : DGModule.quasiIsomorphisms (koszulAlgebra f).obj
      (baseChangeHom (koszulIncl f).hom g)) :
    DGModule.quasiIsomorphisms R.obj g := by
  have hA := isAcyclic_baseChange_cone g (koszulIncl f).hom _
    (coneDifferential_baseChangeHom g (koszulIncl f).hom) hg
  exact quasiIsomorphisms_of_cone g fun n z hz =>
    isAcyclic_of_baseChange_koszulIncl (cone g) f
      (fun a => isTorsionAt_cone g (f a).2.1 (f a).2.2 (hM a) (hN a)) hA n hz

end DerivedGeometry

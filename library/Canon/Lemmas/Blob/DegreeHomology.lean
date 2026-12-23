import Canon.Lemmas.Blob.CutChains
import Canon.Lemmas.Blob.StrictChains
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Homology in each degree of a complex of modules

The quotient of cycles by boundaries in each degree, as used by the cut-point argument, for strict
chains and for chain complexes of modules.

## Main results

* `BlobComplex.exists_degreeHomology_equiv`: a chain map that is bijective in homology, elementwise,
  gives an equivalence of the quotients.
* `Blob.StrictChains.exists_homologyEquiv`: strict chains compute the face complex.
* `BlobComplex.exists_homologyIso_degreeHomology`: the quotient is the homology of a chain complex.
* `BlobComplex.exists_homologyEquiv_blobHomology_of_range`: the homology of a complex that embeds as
  the blob chains.
-/

namespace BlobComplex

variable {k : Type*} [CommRing k]

/-- Cycles modulo boundaries in degree `n`. -/
abbrev DegreeHomology {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module k (G i)]
    (dG : ∀ i, G (i + 1) →ₗ[k] G i) (n : ℕ) : Type _ :=
  degreeCycles dG n ⧸ (LinearMap.range (dG n)).comap (degreeCycles dG n).subtype

variable {G H : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module k (G i)]
  [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
  {dG : ∀ i, G (i + 1) →ₗ[k] G i} {dH : ∀ i, H (i + 1) →ₗ[k] H i}

/-- A chain map maps cycles to cycles. -/
theorem map_mem_degreeCycles (φ : ∀ i, G i →ₗ[k] H i)
    (comm : ∀ i x, φ i (dG i x) = dH i (φ (i + 1) x)) :
    ∀ n, ∀ x ∈ degreeCycles dG n, φ n x ∈ degreeCycles dH n
  | 0, _, _ => Submodule.mem_top
  | n + 1, x, hx => by
    rw [degreeCycles, LinearMap.mem_ker] at hx ⊢
    rw [← comm, hx, map_zero]

/-- A chain map that is bijective in homology, elementwise, gives an equivalence of homology. -/
theorem exists_degreeHomology_equiv (φ : ∀ i, G i →ₗ[k] H i)
    (comm : ∀ i x, φ i (dG i x) = dH i (φ (i + 1) x)) (n : ℕ)
    (hinj : ∀ x ∈ degreeCycles dG n, φ n x ∈ LinearMap.range (dH n) →
      x ∈ LinearMap.range (dG n))
    (hsurj : ∀ y ∈ degreeCycles dH n, ∃ x ∈ degreeCycles dG n,
      y - φ n x ∈ LinearMap.range (dH n)) :
    Nonempty (DegreeHomology dG n ≃ₗ[k] DegreeHomology dH n) := by
  let ψ : degreeCycles dG n →ₗ[k] DegreeHomology dH n := (Submodule.mkQ _).comp
    ((φ n).restrict fun x hx => map_mem_degreeCycles φ comm n x hx)
  have hψ : Function.Surjective ψ := fun q => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨x, hx, hxy⟩ := hsurj y hy
    refine ⟨⟨x, hx⟩, (Submodule.Quotient.eq _).2 ?_⟩
    change φ n x - y ∈ LinearMap.range (dH n)
    rw [← neg_sub]
    exact Submodule.neg_mem _ hxy
  have hker : LinearMap.ker ψ =
      (LinearMap.range (dG n)).comap (degreeCycles dG n).subtype := by
    ext x
    simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      LinearMap.coe_restrict_apply]
    refine ⟨hinj x.1 x.2, ?_⟩
    rintro ⟨u, hu⟩
    exact ⟨φ (n + 1) u, by rw [← comm, hu]⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).symm.trans (ψ.quotKerEquivOfSurjective hψ)⟩

end BlobComplex

namespace Blob.StrictChains

open BlobComplex

variable {k : Type*} [CommRing k] {X : ℕ → Type*} [∀ n, AddCommGroup (X n)]
  [∀ n, Module k (X n)] (S : FaceData k X) (O : Type*) [LinearOrder O]

/-- The module of strict chains. -/
noncomputable def strictModule (n : ℕ) : Submodule k (Chains O X n) :=
  Finsupp.supported (X n) k {v | StrictAnti v}

variable {O}

theorem mem_strictModule {n : ℕ} {z : Chains O X n} :
    z ∈ strictModule (k := k) (X := X) O n ↔ IsStrict n z := by
  simp [strictModule, Finsupp.mem_supported, IsStrict, Set.subset_def]

theorem bd_mem_strictModule (n : ℕ) {z : Chains O X (n + 1)}
    (hz : z ∈ strictModule (k := k) (X := X) O (n + 1)) :
    bd S n z ∈ strictModule (k := k) (X := X) O n := by
  rw [← z.sum_single, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun v hv => ?_
  rw [bd_single]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact mem_strictModule.2 (isStrict_single
    ((mem_strictModule.1 hz v (Finsupp.mem_support_iff.1 hv)).comp_strictMono
      (Fin.strictMono_succAbove i)) _)

variable (O)

/-- The differential on strict chains. -/
noncomputable def strictBd (n : ℕ) :
    strictModule (k := k) (X := X) O (n + 1) →ₗ[k] strictModule (k := k) (X := X) O n :=
  (bd S n).restrict fun _ h => bd_mem_strictModule S n h

/-- The strict chains of a linear order without largest element compute the homology of the
alternating face complex. -/
theorem exists_homologyEquiv [Nonempty O] [NoMaxOrder O] (n : ℕ) :
    Nonempty (DegreeHomology (G := fun i => strictModule (k := k) (X := X) O i) (strictBd S O) n
      ≃ₗ[k] DegreeHomology (faceSum S) n) := by
  refine exists_degreeHomology_equiv (G := fun i => strictModule (k := k) (X := X) O i)
    (dG := strictBd S O) (dH := faceSum S)
    (fun i => (augment (k := k) i).comp (strictModule (k := k) (X := X) O i).subtype)
    (fun i x => augment_bd S i x.1) n ?_ ?_
  · intro x hx
    rintro ⟨y, hy⟩
    cases n with
    | zero =>
      obtain ⟨u, hu, hux⟩ := exists_boundary_of_augment_zero S x.1 y hy.symm
      exact ⟨⟨u, mem_strictModule.2 hu⟩, Subtype.ext hux⟩
    | succ n =>
      obtain ⟨u, hu, hux⟩ := exists_boundary_of_augment S n x.1 (mem_strictModule.1 x.2)
        (congrArg Subtype.val (LinearMap.mem_ker.1 hx)) y hy.symm
      exact ⟨⟨u, mem_strictModule.2 hu⟩, Subtype.ext hux⟩
  · intro y hy
    cases n with
    | zero =>
      obtain ⟨z, hz, rfl⟩ := exists_augment_eq (k := k) (O := O) y
      exact ⟨⟨z, mem_strictModule.2 hz⟩, Submodule.mem_top,
        0, by rw [map_zero, LinearMap.comp_apply, Submodule.subtype_apply, sub_self]⟩
    | succ n =>
      obtain ⟨z, hz, hzc, w, hw⟩ :=
        exists_cycle_augment_sub (O := O) S n y (LinearMap.mem_ker.1 hy)
      exact ⟨⟨z, mem_strictModule.2 hz⟩, LinearMap.mem_ker.2 (Subtype.ext hzc), w, hw⟩

end Blob.StrictChains

namespace BlobComplex

open CategoryTheory

universe w u

variable {k : Type u} [CommRing k] (K : ChainComplex (ModuleCat.{w} k) ℕ)

/-- The homology of a chain complex of modules is cycles modulo boundaries. -/
theorem exists_homologyIso_degreeHomology (n : ℕ) :
    Nonempty ((K.homology n : Type w) ≃ₗ[k]
      DegreeHomology (G := fun i => K.X i) (fun i => (K.d (i + 1) i).hom) n) := by
  cases n with
  | zero =>
    let S := K.sc' 1 0 0
    let Φ := (K.homologyIsoSc' 1 0 0 (by simp) (by simp)) ≪≫ S.moduleCatHomologyIso
    have hg : LinearMap.ker S.g.hom = ⊤ := by
      rw [show S.g = 0 from K.shape 0 0 (by simp)]
      exact LinearMap.ker_zero
    refine ⟨Φ.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hg) ?_)⟩
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨S.moduleCatToCycles z, ⟨z, rfl⟩, Subtype.ext hz⟩
  | succ n =>
    let S := K.sc' (n + 2) (n + 1) n
    let Φ := (K.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)) ≪≫ S.moduleCatHomologyIso
    refine ⟨Φ.toLinearEquiv.trans (Submodule.quotEquivOfEq _ _ ?_)⟩
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩

/-- A chain complex that embeds as the blob chains computes their homology. -/
theorem exists_homologyEquiv_blobHomology_of_range {β O F : Type*} [LinearOrder β]
    [AddCommGroup F] [Module k F] {A : Finset β → Finset O → Submodule k F}
    (o : ∀ m, K.X m →ₗ[k] (Finset β →₀ F)) (hinj : ∀ m, Function.Injective (o m))
    (hrange : ∀ m, LinearMap.range (o m) = blobChains A m)
    (hd : ∀ m x, o m ((K.d (m + 1) m).hom x) = boundary k β F (o (m + 1) x)) (n : ℕ) :
    Nonempty ((K.homology n : Type w) ≃ₗ[k] BlobHomology A n) := by
  obtain ⟨e⟩ := exists_homologyIso_degreeHomology K n
  let Z := degreeCycles (G := fun i => K.X i) (fun i => (K.d (i + 1) i).hom) n
  have hZ (q : K.X n) : q ∈ Z ↔ o n q ∈ blobCycles A n := by
    have hq : o n q ∈ blobChains A n := hrange n ▸ LinearMap.mem_range_self _ q
    cases n with
    | zero =>
      exact ⟨fun _ => ⟨hq, LinearMap.mem_ker.2 (Finsupp.ext fun S =>
        boundary_apply_eq_zero fun T hT => (hq T).2 (by omega))⟩, fun _ => Submodule.mem_top⟩
    | succ m =>
      refine ⟨fun h => ⟨hq, ?_⟩, fun h => LinearMap.mem_ker.2 (hinj m ?_)⟩
      · exact LinearMap.mem_ker.2 ((hd m q).symm.trans
          ((congrArg (o m) (LinearMap.mem_ker.1 h)).trans (map_zero _)))
      · exact (hd m q).trans ((LinearMap.mem_ker.1 h.2).trans (map_zero _).symm)
  let ψ : Z →ₗ[k] BlobHomology A n := (Submodule.mkQ _).comp
    (LinearMap.codRestrict _ ((o n).comp Z.subtype) fun z => (hZ z.1).1 z.2)
  have hψ : Function.Surjective ψ := fun y => by
    obtain ⟨⟨c, hc, hc0⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨q, rfl⟩ := (hrange n).ge hc
    exact ⟨⟨q, (hZ q).2 ⟨hc, hc0⟩⟩, rfl⟩
  have hker : LinearMap.ker ψ =
      (LinearMap.range (K.d (n + 1) n).hom).comap Z.subtype := by
    ext ⟨q, hq⟩
    simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · rintro ⟨c, hc, hcq⟩
      obtain ⟨p, rfl⟩ := (hrange (n + 1)).ge hc
      exact ⟨p, hinj n ((hd n p).trans hcq)⟩
    · rintro ⟨p, hp⟩
      exact ⟨o (n + 1) p, hrange (n + 1) ▸ LinearMap.mem_range_self _ p,
        (hd n p).symm.trans (congrArg (o n) hp)⟩
  exact ⟨e.trans ((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (ψ.quotKerEquivOfSurjective hψ))⟩

end BlobComplex

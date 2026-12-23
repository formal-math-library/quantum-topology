import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Coherent
import Mathlib.RingTheory.Support

/-!
# Stalks of quasi-coherent modules through affine sections

The stalk of a quasi-coherent module at a point of an affine open vanishes exactly when the prime
of the point lies outside the support of the module of sections. Hence vanishing passes to
subobjects and quotients, and for finitely generated sections it holds on an open set.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.IsZeroAt`, `SupportedIn`: vanishing of stalks.
* `AlgebraicGeometry.Scheme.Modules.isZeroAt_iff_notMem_support`: the comparison.
* `AlgebraicGeometry.Scheme.Modules.isZero_of_supportedIn_empty`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

/-- The stalk of the module at the point vanishes. -/
def IsZeroAt (M : X.Modules) (x : X) : Prop :=
  ∀ a : M.presheaf.stalk x, a = 0

/-- The stalks outside the set vanish. -/
def SupportedIn (M : X.Modules) (W : Set X) : Prop :=
  ∀ x ∉ W, IsZeroAt M x

/-- A function avoids the prime of a point exactly when it is invertible at the point. -/
theorem notMem_primeIdealOf_iff {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U)
    (f : Γ(X, U)) : f ∉ (hU.primeIdealOf ⟨x, hx⟩).asIdeal ↔ x ∈ X.basicOpen f := by
  rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen f]
  change hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f ↔ _
  rw [hU.fromSpec_primeIdealOf]

/-- The stalk at a point of an affine open vanishes exactly when every section is killed by a
function that avoids the prime of the point. -/
theorem isZeroAt_iff_notMem_support [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) :
    IsZeroAt M x ↔ hU.primeIdealOf ⟨x, hx⟩ ∉ Module.support Γ(X, U) Γ(M, U) := by
  have hloc := isLocalizingOn_of_isAffineOpen (M := M) hU
  rw [Module.notMem_support_iff']
  constructor
  · intro h m
    obtain ⟨W, hxW, i, _, he⟩ := M.presheaf.germ_eq x hx hx m 0
      ((h _).trans (map_zero (M.presheaf.germ U x hx).hom).symm)
    obtain ⟨f, hfW, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
    obtain ⟨n, hn⟩ := hloc.exists_torsion f m (by
      rw [← res_res (show W ≤ U from i.le) hfW]
      have : M.res (show W ≤ U from i.le) m = 0 := he.trans (map_zero _)
      rw [this]; exact map_zero _)
    exact ⟨f ^ n, fun hp => (notMem_primeIdealOf_iff hU hx f).mpr hxf
      ((hU.primeIdealOf ⟨x, hx⟩).isPrime.mem_of_pow_mem n hp), hn⟩
  · intro h a
    obtain ⟨W, hxW, s, rfl⟩ := M.presheaf.exists_germ_eq a
    obtain ⟨f, hfW, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hx
    let s' : Γ(M, X.basicOpen f) := M.res hfW s
    obtain ⟨n, t, ht⟩ := hloc.exists_lift f s'
    obtain ⟨g, hg, hgt⟩ := h t
    have hxg : x ∈ X.basicOpen g := (notMem_primeIdealOf_iff hU hx g).mp hg
    let D : X.Opens := X.basicOpen f ⊓ X.basicOpen g
    have hDU : D ≤ U := inf_le_left.trans (X.basicOpen_le f)
    have hg' : IsUnit (X.presheaf.map (homOfLE hDU).op g) := by
      have h1 : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le g)).op g) :=
        X.toRingedSpace.isUnit_res_basicOpen g
      have h2 := h1.map (X.presheaf.map (homOfLE (inf_le_right : D ≤ _)).op).hom
      rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h2
    have h1 : M.res hDU t = 0 := by
      apply hg'.smul_left_cancel.mp
      rw [← res_smul, hgt, smul_zero]
      exact map_zero _
    have hf' : IsUnit (X.presheaf.map (homOfLE (inf_le_left : D ≤ _)).op
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n)) :=
      ((X.toRingedSpace.isUnit_res_basicOpen f).pow n).map _
    have h2 : M.res (inf_le_left : D ≤ _) s' = 0 := by
      apply hf'.smul_left_cancel.mp
      rw [← res_smul, ← ht, res_res, h1, smul_zero]
    have h3 : M.presheaf.germ D x ⟨hxf, hxg⟩ (M.res (inf_le_left : D ≤ _) s') =
        M.presheaf.germ W x hxW s := by
      simp only [s', res_res]
      exact TopCat.Presheaf.germ_res_apply ..
    rw [← h3, h2]
    exact map_zero _

/-- A module that vanishes at no point of the scheme is zero. -/
theorem isZero_of_forall_isZeroAt (h : ∀ x : X, IsZeroAt M x) : IsZero M :=
  isZero_of_forall_affine fun U _ s => TopCat.Presheaf.section_ext ⟨M.presheaf, M.isSheaf⟩ U s 0
    fun x hx => (h x _).trans (map_zero _).symm

/-- A module supported in the empty set is zero. -/
theorem isZero_of_supportedIn_empty (h : SupportedIn M (∅ : Set X)) : IsZero M :=
  isZero_of_forall_isZeroAt fun x => h x (Set.notMem_empty x)

/-- A point lies in some affine open. -/
theorem exists_isAffineOpen_mem (x : X) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hxU⟩

/-- Vanishing at a point passes to quasi-coherent subobjects. -/
theorem IsZeroAt.of_mono (φ : M ⟶ N) [Mono φ] [M.IsQuasicoherent] [N.IsQuasicoherent] {x : X}
    (h : IsZeroAt N x) : IsZeroAt M x := by
  obtain ⟨U, hU, hx⟩ := exists_isAffineOpen_mem x
  rw [isZeroAt_iff_notMem_support hU hx] at h ⊢
  exact fun hm => h (Module.support_subset_of_injective (φ.appLinearMap U)
    (app_injective_of_mono φ U) hm)

/-- Vanishing at a point passes to quasi-coherent quotients. -/
theorem IsZeroAt.of_epi (φ : M ⟶ N) [Epi φ] [M.IsQuasicoherent] [N.IsQuasicoherent] {x : X}
    (h : IsZeroAt M x) : IsZeroAt N x := by
  obtain ⟨U, hU, hx⟩ := exists_isAffineOpen_mem x
  rw [isZeroAt_iff_notMem_support hU hx] at h ⊢
  exact fun hm => h (Module.support_subset_of_surjective (φ.appLinearMap U)
    (app_surjective_of_epi hU φ) hm)

lemma SupportedIn.of_mono (φ : M ⟶ N) [Mono φ] [M.IsQuasicoherent] [N.IsQuasicoherent]
    {W : Set X} (h : SupportedIn N W) : SupportedIn M W :=
  fun x hx => (h x hx).of_mono φ

lemma SupportedIn.of_epi (φ : M ⟶ N) [Epi φ] [M.IsQuasicoherent] [N.IsQuasicoherent]
    {W : Set X} (h : SupportedIn M W) : SupportedIn N W :=
  fun x hx => (h x hx).of_epi φ

/-- A finite product vanishes where its factors do. -/
theorem isZeroAt_pi {ι : Type u} [Finite ι] (P : ι → X.Modules) [∀ i, (P i).IsQuasicoherent]
    {x : X} (h : ∀ i, IsZeroAt (P i) x) : IsZeroAt (∏ᶜ P) x := by
  obtain ⟨U, hU, hx⟩ := exists_isAffineOpen_mem x
  have := isQuasicoherent_pi P
  rw [isZeroAt_iff_notMem_support hU hx, Module.notMem_support_iff']
  intro m
  have h' (i : ι) := h i
  simp only [isZeroAt_iff_notMem_support hU hx, Module.notMem_support_iff'] at h'
  choose g hg hgm using fun i => h' i ((Pi.π P i).app U m)
  have := Fintype.ofFinite ι
  refine ⟨∏ i, g i, fun hp => ?_, pi_ext P U fun i => ?_⟩
  · obtain ⟨i, -, hi⟩ := (hU.primeIdealOf ⟨x, hx⟩).isPrime.prod_mem_iff.mp hp
    exact hg i hi
  · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem g (Finset.mem_univ i)
    rw [Hom.app_smul, hc, mul_comm, mul_smul, hgm, smul_zero, map_zero]

/-- A module with finitely generated sections vanishes on an open set. -/
theorem exists_isOpen_forall_isZeroAt (hM : coherent M) {x : X} (h : IsZeroAt M x) :
    ∃ V : X.Opens, x ∈ V ∧ ∀ y ∈ V, IsZeroAt M y := by
  have := hM.1
  obtain ⟨U, hU, hx⟩ := exists_isAffineOpen_mem x
  have := hM.2 U hU
  rw [isZeroAt_iff_notMem_support hU hx, Module.mem_support_iff_of_finite,
    SetLike.not_le_iff_exists] at h
  obtain ⟨f, hf, hfp⟩ := h
  refine ⟨X.basicOpen f, (notMem_primeIdealOf_iff hU hx f).mp hfp, fun y hy => ?_⟩
  have hyU := X.basicOpen_le f hy
  rw [isZeroAt_iff_notMem_support hU hyU, Module.mem_support_iff_of_finite,
    SetLike.not_le_iff_exists]
  exact ⟨f, hf, (notMem_primeIdealOf_iff hU hyU f).mpr hy⟩

end AlgebraicGeometry.Scheme.Modules

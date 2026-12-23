import Canon.Lemmas.Algebra.Homology.AlternatingCech.QuasiIso
import Canon.Lemmas.Algebra.Homology.LocalizedHomology
import Mathlib.RingTheory.Ideal.Operations

/-!
# The alternating Čech complex of localisations at a unimodular family

Let `G` be a system of complexes of modules over `B` whose value at `s` is, in every degree, the
localisation of the value at the empty set at the product of the `g k`, `k ∈ s`.  If the `g k`
generate the unit ideal, the augmentation of the alternating Čech complex is a quasi-isomorphism:
after inverting `g k` it is the augmentation of a system contracted by `k`.  Applied to the ring of
a closed subscheme, this is the Čech exactness of a module supported there on any family of basic
opens covering it.

## Main results

* `IsLocalizedModule.of_comp_powers`: a factor of a localisation is a localisation.
* `CategoryTheory.AlternatingCech.quasiIso_augmentation_of_span_eq_top`: the exactness, and
  `quasiIso_augmentation_of_span_sup_eq_top` modulo an ideal killing the values.
-/

universe v u

open CategoryTheory Limits

noncomputable section

variable {B : Type u} [CommRing B]

namespace IsLocalizedModule

variable {M N N' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup N'] [Module B M]
  [Module B N] [Module B N']

/-- If `N` inverts `a` and `N'` inverts `a * b`, the map between them inverts `b`. -/
theorem of_comp_powers (a b : B) (f : M →ₗ[B] N) [IsLocalizedModule (Submonoid.powers a) f]
    (g : M →ₗ[B] N') [IsLocalizedModule (Submonoid.powers (a * b)) g] (h : N →ₗ[B] N')
    (hfg : ∀ x, h (f x) = g x) : IsLocalizedModule (Submonoid.powers b) h := by
  have hab (n : ℕ) {z : N'} (hz : (a * b) ^ n • z = 0) : z = 0 :=
    eq_zero_of_smul_eq_zero g (show (a * b) ^ n ∈ Submonoid.powers (a * b) from ⟨n, rfl⟩) hz
  have ha (n : ℕ) {z : N'} (hz : a ^ n • z = 0) : z = 0 :=
    hab n (by rw [mul_pow, mul_comm, mul_smul, hz, smul_zero])
  refine ⟨?_, fun y ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · rintro ⟨_, n, rfl⟩
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦
      hab n ?_, fun y ↦ ?_⟩
    · rw [mul_pow, mul_smul]
      exact (congrArg (a ^ n • ·) hz).trans (smul_zero _)
    · obtain ⟨z, hz⟩ := exists_smul_eq g
        (show (a * b) ^ n ∈ Submonoid.powers (a * b) from ⟨n, rfl⟩) y
      refine ⟨a ^ n • z, ?_⟩
      rw [Module.algebraMap_end_apply, ← mul_smul, ← mul_pow, mul_comm]
      exact hz
  · obtain ⟨⟨m, _, n, rfl⟩, hm⟩ := surj (Submonoid.powers (a * b)) g y
    obtain ⟨x, hx⟩ := exists_smul_eq f (show a ^ n ∈ Submonoid.powers a from ⟨n, rfl⟩) (f m)
    refine ⟨⟨x, ⟨b ^ n, n, rfl⟩⟩, sub_eq_zero.1 (ha n ?_)⟩
    rw [smul_sub, ← map_smul h, hx, hfg, sub_eq_zero, ← hm]
    simp only [Submonoid.smul_def, ← mul_smul, mul_pow]
  · obtain ⟨⟨m, _, n, rfl⟩, hm⟩ := surj (Submonoid.powers a) f (x - y)
    have hgm : g m = g 0 := by
      rw [← hfg, ← hfg, map_zero f, ← hm, Submonoid.smul_def, map_smul, map_sub, hxy, sub_self,
        smul_zero, map_zero]
    obtain ⟨⟨_, r, rfl⟩, hr⟩ := exists_of_eq (S := Submonoid.powers (a * b)) (f := g) hgm
    refine ⟨⟨b ^ r, r, rfl⟩, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, ← sub_eq_zero, ← smul_sub]
    refine eq_zero_of_smul_eq_zero f (show a ^ (r + n) ∈ Submonoid.powers a from ⟨r + n, rfl⟩) ?_
    rw [Submonoid.smul_def, Submonoid.smul_def, smul_zero] at hr
    have := congrArg f hr
    rw [map_smul, map_zero, ← hm, Submonoid.smul_def] at this
    rw [← mul_smul, pow_add, ← mul_rotate, mul_comm (b ^ r), ← mul_pow, mul_comm, mul_smul,
      smul_comm]
    exact this

/-- Where `b` already acts invertibly, a bijection inverts it. -/
theorem of_dvd (a b : B) (hba : b ∣ a) (f : M →ₗ[B] N) [IsLocalizedModule (Submonoid.powers a) f]
    (h : N →ₗ[B] N') (hh : Function.Bijective h) :
    IsLocalizedModule (Submonoid.powers b) h := by
  obtain ⟨c, rfl⟩ := hba
  have : IsLocalizedModule (Submonoid.powers b) (LinearMap.id : N →ₗ[B] N) := by
    refine ⟨?_, fun y ↦ ⟨⟨y, 1⟩, one_smul _ y⟩, fun {x y} hxy ↦ ⟨1, congrArg _ hxy⟩⟩
    rintro ⟨_, n, rfl⟩
    have hu := map_units f (⟨(b * c) ^ n, n, rfl⟩ : Submonoid.powers (b * c))
    simp only [mul_pow, map_mul] at hu
    exact ((Commute.all _ _).map (algebraMap B (Module.End B N))).isUnit_mul_iff.1 hu |>.1
  exact of_linearEquiv (Submonoid.powers b) (LinearMap.id : N →ₗ[B] N) (.ofBijective h hh)

end IsLocalizedModule

/-- A scalar killing the middle term kills the homology. -/
theorem CategoryTheory.ShortComplex.smul_homology_eq_zero (S : ShortComplex (ModuleCat.{v} B))
    (b : B) (hb : ∀ x : S.X₂, b • x = 0) (y : S.homology) : b • y = 0 := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance y
  have hz : b • z = 0 := (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
    (by rw [map_smul, map_zero, hb])
  rw [← map_smul, hz, map_zero]

namespace CategoryTheory.AlternatingCech

variable {ι : Type} [LinearOrder ι] [Fintype ι]
  {G : Finset ι ⥤ CochainComplex (ModuleCat.{v} B) ℤ} {g : ι → B}

omit [Fintype ι] in
/-- The map to the system shifted by `k` inverts `g k`. -/
theorem isLocalizedModule_toInsertIndex
    (hloc : ∀ (s : Finset ι) (p : ℤ), IsLocalizedModule (Submonoid.powers (∏ i ∈ s, g i))
      ((FinsetComplex.trans G (Finset.empty_subset s)).f p).hom) (k : ι) (s : Finset ι) (p : ℤ) :
    IsLocalizedModule (Submonoid.powers (g k)) (((toInsertIndex G k).app s).f p).hom := by
  have hcomp : ∀ x, ((FinsetComplex.trans G (Finset.subset_insert k s)).f p)
      ((FinsetComplex.trans G (Finset.empty_subset s)).f p x) =
        (FinsetComplex.trans G (Finset.empty_subset (insert k s))).f p x := fun x ↦ by
    rw [← FinsetComplex.trans_comp G (Finset.empty_subset s) (Finset.subset_insert k s)]
    rfl
  have := hloc s p
  by_cases hk : k ∈ s
  · have e : insert k s = s := Finset.insert_eq_of_mem hk
    have : IsIso (FinsetComplex.trans G (Finset.subset_insert k s)) := by
      have : IsIso (homOfLE (Finset.subset_insert k s) : s ⟶ insert k s) :=
        ⟨homOfLE e.le, rfl, rfl⟩
      exact Functor.map_isIso G _
    refine IsLocalizedModule.of_dvd (∏ i ∈ s, g i) (g k) (Finset.dvd_prod_of_mem g hk)
      ((FinsetComplex.trans G (Finset.empty_subset s)).f p).hom _ ?_
    exact (ConcreteCategory.isIso_iff_bijective
      ((FinsetComplex.trans G (Finset.subset_insert k s)).f p)).1 inferInstance
  · have : IsLocalizedModule (Submonoid.powers ((∏ i ∈ s, g i) * g k))
        ((FinsetComplex.trans G (Finset.empty_subset (insert k s))).f p).hom := by
      rw [mul_comm, ← Finset.prod_insert hk]
      exact hloc _ p
    exact IsLocalizedModule.of_comp_powers (∏ i ∈ s, g i) (g k)
      ((FinsetComplex.trans G (Finset.empty_subset s)).f p).hom
      ((FinsetComplex.trans G (Finset.empty_subset (insert k s))).f p).hom _ hcomp

/-- **Čech exactness on a family unimodular modulo an annihilator.** If the values are the
localisations at the products of a family that generates the unit ideal together with an ideal
killing the value at the empty set, the augmentation is a quasi-isomorphism. -/
theorem quasiIso_augmentation_of_span_sup_eq_top
    (hloc : ∀ (s : Finset ι) (p : ℤ), IsLocalizedModule (Submonoid.powers (∏ i ∈ s, g i))
      ((FinsetComplex.trans G (Finset.empty_subset s)).f p).hom)
    (I : Ideal B) (hI : ∀ (p : ℤ), ∀ b ∈ I, ∀ x : (G.obj ∅).X p, b • x = 0)
    (hspan : Ideal.span (Set.range g) ⊔ I = ⊤) : QuasiIso (augmentation G) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  let a := HomologicalComplex.homologyMap (augmentation G) n
  have hlocal (k : ι) :
      (∀ x, a x = 0 → ∃ r : ℕ, g k ^ r • x = 0) ∧ ∀ y, ∃ (r : ℕ) (x : _), a x = g k ^ r • y := by
    have hα := isLocalizedModule_toInsertIndex hloc k
    have h₀ := HomologicalComplex.isLocalizedModule_homologyMap _ ((toInsertIndex G k).app ∅)
      (hα ∅) n
    have h₁ := isLocalizedModule_homologyMap (U := nonemptyFamily ι) (Submonoid.powers (g k))
      (isUpperFamily_nonemptyFamily ι) (toInsertIndex G k) (fun s _ ↦ hα s) n
    have hiso (s : Finset ι) :
        IsIso (FinsetComplex.trans (insertIndex G k) (Finset.subset_insert k s)) := by
      have : IsIso ((Monotone.functor (f := fun s : Finset ι ↦ insert k s)
          (fun _ _ h ↦ Finset.insert_subset_insert k h)).map
            (homOfLE (Finset.subset_insert k s) : s ⟶ insert k s)) :=
        ⟨homOfLE (show insert k (insert k s) ⊆ insert k s by simp), rfl, rfl⟩
      exact Functor.map_isIso G _
    have : QuasiIso (augmentation (insertIndex G k)) :=
      quasiIso_augmentation _ k fun s _ ↦ by have := hiso s; infer_instance
    let b := HomologicalComplex.homologyMap (augmentation (insertIndex G k)) n
    let α₀ := HomologicalComplex.homologyMap ((toInsertIndex G k).app ∅) n
    let α₁ := HomologicalComplex.homologyMap ((cech ι (ModuleCat.{v} B)).map (toInsertIndex G k)) n
    have hb : Function.Bijective b :=
      (ConcreteCategory.isIso_iff_bijective b).1 inferInstance
    have hnat (x) : α₁ (a x) = b (α₀ x) := by
      have := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n)
        (augmentation_naturality (toInsertIndex G k))
      simp only [HomologicalComplex.homologyMap_comp] at this
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom this) x
    refine ⟨fun x hx ↦ ?_, fun y ↦ ?_⟩
    · have h0 : α₀ x = α₀ 0 := hb.1 (by rw [← hnat, hx, map_zero, map_zero, map_zero])
      obtain ⟨⟨_, r, rfl⟩, hr⟩ :=
        IsLocalizedModule.exists_of_eq (S := Submonoid.powers (g k)) (f := α₀.hom) h0
      exact ⟨r, by simpa [Submonoid.smul_def] using hr⟩
    · obtain ⟨x', hx'⟩ := hb.2 (α₁ y)
      obtain ⟨⟨x, _, r, rfl⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers (g k)) α₀.hom x'
      have h0 : α₁ (a x) = α₁ (g k ^ r • y) := by
        rw [hnat, map_smul, ← hx', ← map_smul]
        exact congrArg b hx.symm
      obtain ⟨⟨_, r', rfl⟩, hr⟩ :=
        IsLocalizedModule.exists_of_eq (S := Submonoid.powers (g k)) (f := α₁.hom) h0
      refine ⟨r' + r, g k ^ r' • x, ?_⟩
      rw [map_smul, pow_add, mul_smul]
      exact hr
  have hI' (s : Finset ι) (p : ℤ) (b : B) (hb : b ∈ I) (x : (G.obj s).X p) : b • x = 0 := by
    obtain ⟨⟨y, c⟩, hy⟩ := IsLocalizedModule.surj (Submonoid.powers (∏ i ∈ s, g i))
      ((FinsetComplex.trans G (Finset.empty_subset s)).f p).hom x
    refine IsLocalizedModule.eq_zero_of_smul_eq_zero
      ((FinsetComplex.trans G (Finset.empty_subset s)).f p).hom c.2 ?_
    have := hloc s p
    rw [smul_comm, show (c : B) • x = _ from hy, ← map_smul, hI p b hb y, map_zero]
  have hkill : ∀ b ∈ I, ∀ y : ((cech ι (ModuleCat.{v} B)).obj G).homology n, b • y = 0 :=
    fun b hb ↦ ShortComplex.smul_homology_eq_zero _ b fun x ↦
      Concrete.limit_ext _ _ _ fun ⟨s⟩ ↦
        (map_smul _ b x).trans ((hI' _ _ b hb _).trans (map_zero _).symm)
  have hkill₀ : ∀ b ∈ I, ∀ x : (G.obj ∅).homology n, b • x = 0 :=
    fun b hb ↦ ShortComplex.smul_homology_eq_zero _ b (hI n b hb)
  have hspan' : Ideal.span (Set.range g ∪ (I : Set B)) = ⊤ := by
    rw [Ideal.span_union, Ideal.span_eq, hspan]
  refine ⟨(injective_iff_map_eq_zero a.hom).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
  · refine (Submodule.mem_bot B).1 <|
      Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥ _ hspan' x fun ⟨c, hc⟩ ↦ ?_
    rcases hc with ⟨k, rfl⟩ | hc
    · obtain ⟨r, hr⟩ := (hlocal k).1 x hx
      exact ⟨r, (Submodule.mem_bot B).2 hr⟩
    · exact ⟨1, (Submodule.mem_bot B).2 (by rw [pow_one]; exact hkill₀ c hc x)⟩
  · refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (LinearMap.range a.hom) _ hspan' y
      fun ⟨c, hc⟩ ↦ ?_
    rcases hc with ⟨k, rfl⟩ | hc
    · obtain ⟨r, x, hx⟩ := (hlocal k).2 y
      exact ⟨r, x, hx⟩
    · exact ⟨1, 0, by simp [hkill c hc y]⟩

/-- **Čech exactness on a unimodular family.** If the values are the localisations at the products
of a family generating the unit ideal, the augmentation is a quasi-isomorphism. -/
theorem quasiIso_augmentation_of_span_eq_top
    (hloc : ∀ (s : Finset ι) (p : ℤ), IsLocalizedModule (Submonoid.powers (∏ i ∈ s, g i))
      ((FinsetComplex.trans G (Finset.empty_subset s)).f p).hom)
    (hspan : Ideal.span (Set.range g) = ⊤) : QuasiIso (augmentation G) :=
  quasiIso_augmentation_of_span_sup_eq_top hloc ⊥
    (fun _ b hb x ↦ by rw [(Submodule.mem_bot B).1 hb, zero_smul]) (by rw [hspan, top_sup_eq])

end CategoryTheory.AlternatingCech

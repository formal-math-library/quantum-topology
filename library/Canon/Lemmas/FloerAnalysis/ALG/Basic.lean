/-
Homology of differential modules over the field with two elements: induced maps and cones.
-/
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-!
# Chain maps, homotopies and cones over the field with two elements

A differential module is a vector space over the field with two elements with an endomorphism
`δ`; its homology is `HeegaardFloer.differentialHomology δ`.

## Main definitions and results

* `FloerAnalysis.homologyMk δ`: the class of a cycle.
* `FloerAnalysis.homologyMap f hf`: the map of homology of a chain map, with its functoriality;
  `FloerAnalysis.homologyMap_eq_of_homotopic`: homotopic chain maps induce equal maps.
* `FloerAnalysis.homologyEquivOfHomotopic`: a homotopy equivalence gives an isomorphism.
* `FloerAnalysis.cone δ δ' f`: the mapping cone of a chain map `f` from `δ'` to `δ`, with the
  exact triangle of its homology and the rank identity
  `FloerAnalysis.finrank_homology_cone_add`.
-/

namespace FloerAnalysis

open HeegaardFloer

variable {U V W : Type*} [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W] {δU : U →ₗ[ZMod 2] U} {δV : V →ₗ[ZMod 2] V}
  {δW : W →ₗ[ZMod 2] W}

section Classes

/-- The class in the homology of a cycle. -/
def homologyMk (δ : V →ₗ[ZMod 2] V) : LinearMap.ker δ →ₗ[ZMod 2] differentialHomology δ :=
  ((LinearMap.range δ).comap (LinearMap.ker δ).subtype).mkQ

/-- Every class has a cycle. -/
theorem homologyMk_surjective (δ : V →ₗ[ZMod 2] V) : Function.Surjective (homologyMk δ) :=
  Submodule.mkQ_surjective _

/-- A class vanishes exactly when its cycle is a boundary. -/
theorem homologyMk_eq_zero_iff {δ : V →ₗ[ZMod 2] V} {c : LinearMap.ker δ} :
    homologyMk δ c = 0 ↔ (c : V) ∈ LinearMap.range δ :=
  Submodule.Quotient.mk_eq_zero _

/-- Two cycles have one class exactly when their difference is a boundary. -/
theorem homologyMk_eq_iff {δ : V →ₗ[ZMod 2] V} {c c' : LinearMap.ker δ} :
    homologyMk δ c = homologyMk δ c' ↔ (c : V) - c' ∈ LinearMap.range δ :=
  Submodule.Quotient.eq _

/-- The homology of a finite-dimensional space is finite-dimensional. -/
theorem finite_differentialHomology [Module.Finite (ZMod 2) V] (δ : V →ₗ[ZMod 2] V) :
    Module.Finite (ZMod 2) (differentialHomology δ) :=
  Module.Finite.of_surjective (homologyMk δ) (homologyMk_surjective δ)

end Classes

section Maps

/-- A chain map carries cycles to cycles. -/
theorem mem_ker_of_chainMap (f : U →ₗ[ZMod 2] V) (hf : f ∘ₗ δU = δV ∘ₗ f)
    (c : LinearMap.ker δU) : f c ∈ LinearMap.ker δV := by
  have h := LinearMap.congr_fun hf c
  simp only [LinearMap.comp_apply, LinearMap.mem_ker.1 c.2, map_zero] at h
  exact h.symm

/-- The map of homology that a chain map induces. -/
def homologyMap (f : U →ₗ[ZMod 2] V) (hf : f ∘ₗ δU = δV ∘ₗ f) :
    differentialHomology δU →ₗ[ZMod 2] differentialHomology δV :=
  Submodule.liftQ _
    (homologyMk δV ∘ₗ (f ∘ₗ (LinearMap.ker δU).subtype).codRestrict _ (mem_ker_of_chainMap f hf))
    (by
      rintro c ⟨e, he⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, homologyMk_eq_zero_iff]
      refine ⟨f e, ?_⟩
      have h := LinearMap.congr_fun hf e
      simp only [LinearMap.comp_apply, he] at h
      exact h.symm)

/-- The induced map on the class of a cycle. -/
theorem homologyMap_homologyMk (f : U →ₗ[ZMod 2] V) (hf : f ∘ₗ δU = δV ∘ₗ f)
    (c : LinearMap.ker δU) :
    homologyMap f hf (homologyMk δU c) = homologyMk δV ⟨f c, mem_ker_of_chainMap f hf c⟩ :=
  rfl

/-- The identity induces the identity. -/
theorem homologyMap_id (h : LinearMap.id ∘ₗ δU = δU ∘ₗ LinearMap.id) :
    homologyMap LinearMap.id h = LinearMap.id := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨c, rfl⟩ := homologyMk_surjective δU a
  rfl

/-- A composite of chain maps is a chain map. -/
theorem comp_comm {f : U →ₗ[ZMod 2] V} {g : V →ₗ[ZMod 2] W} (hf : f ∘ₗ δU = δV ∘ₗ f)
    (hg : g ∘ₗ δV = δW ∘ₗ g) : (g ∘ₗ f) ∘ₗ δU = δW ∘ₗ g ∘ₗ f := by
  rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc]

/-- A composite induces the composite. -/
theorem homologyMap_comp {f : U →ₗ[ZMod 2] V} {g : V →ₗ[ZMod 2] W} (hf : f ∘ₗ δU = δV ∘ₗ f)
    (hg : g ∘ₗ δV = δW ∘ₗ g) :
    homologyMap (g ∘ₗ f) (comp_comm hf hg) = homologyMap g hg ∘ₗ homologyMap f hf := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨c, rfl⟩ := homologyMk_surjective δU a
  rfl

/-- Homotopic chain maps induce equal maps of homology. -/
theorem homologyMap_eq_of_homotopic {f g : U →ₗ[ZMod 2] V} (hf : f ∘ₗ δU = δV ∘ₗ f)
    (hg : g ∘ₗ δU = δV ∘ₗ g) (k : U →ₗ[ZMod 2] V) (hk : δV ∘ₗ k + k ∘ₗ δU = f - g) :
    homologyMap f hf = homologyMap g hg := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨c, rfl⟩ := homologyMk_surjective δU a
  rw [homologyMap_homologyMk, homologyMap_homologyMk, homologyMk_eq_iff]
  refine ⟨k c, ?_⟩
  have h := LinearMap.congr_fun hk c
  simpa [LinearMap.mem_ker.1 c.2] using h

/-- A chain map that is null homotopic induces zero. -/
theorem homologyMap_eq_zero_of_homotopic {f : U →ₗ[ZMod 2] V} (hf : f ∘ₗ δU = δV ∘ₗ f)
    (k : U →ₗ[ZMod 2] V) (hk : δV ∘ₗ k + k ∘ₗ δU = f) : homologyMap f hf = 0 := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨c, rfl⟩ := homologyMk_surjective δU a
  rw [homologyMap_homologyMk, LinearMap.zero_apply, homologyMk_eq_zero_iff]
  refine ⟨k c, ?_⟩
  have h := LinearMap.congr_fun hk c
  simpa [LinearMap.mem_ker.1 c.2] using h

/-- Chain maps that are inverse to each other up to homotopy give an isomorphism of homology. -/
def homologyEquivOfHomotopic (f : U →ₗ[ZMod 2] V) (g : V →ₗ[ZMod 2] U)
    (hf : f ∘ₗ δU = δV ∘ₗ f) (hg : g ∘ₗ δV = δU ∘ₗ g) (k : U →ₗ[ZMod 2] U)
    (k' : V →ₗ[ZMod 2] V) (hk : δU ∘ₗ k + k ∘ₗ δU = g ∘ₗ f - LinearMap.id)
    (hk' : δV ∘ₗ k' + k' ∘ₗ δV = f ∘ₗ g - LinearMap.id) :
    differentialHomology δU ≃ₗ[ZMod 2] differentialHomology δV :=
  LinearEquiv.ofLinearMap (homologyMap f hf) (homologyMap g hg)
    (by
      rw [← homologyMap_comp hg hf, homologyMap_eq_of_homotopic (comp_comm hg hf)
        (g := LinearMap.id) (by simp) k' hk']
      exact homologyMap_id _)
    (by
      rw [← homologyMap_comp hf hg, homologyMap_eq_of_homotopic (comp_comm hf hg)
        (g := LinearMap.id) (by simp) k hk]
      exact homologyMap_id _)

/-- A linear isomorphism that commutes with the endomorphisms gives an isomorphism of homology. -/
def homologyEquivOfEquiv (e : U ≃ₗ[ZMod 2] V) (he : e.toLinearMap ∘ₗ δU = δV ∘ₗ e.toLinearMap) :
    differentialHomology δU ≃ₗ[ZMod 2] differentialHomology δV :=
  homologyEquivOfHomotopic e.toLinearMap e.symm.toLinearMap he
    (LinearMap.ext fun v => by
      apply e.injective
      have h := LinearMap.congr_fun he (e.symm v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] at h ⊢
      exact h.symm)
    0 0 (LinearMap.ext fun u => by simp) (LinearMap.ext fun v => by simp)

end Maps

section Cone

variable (δU δV) in
/-- The mapping cone of a map `f` from `δV` to `δU`: the endomorphism
`(u, v) ↦ (δU u + f v, δV v)` of `U × V`.  No signs are needed over two elements. -/
def cone (f : V →ₗ[ZMod 2] U) : U × V →ₗ[ZMod 2] U × V :=
  (δU.coprod f).prod (δV ∘ₗ LinearMap.snd (ZMod 2) U V)

/-- The cone on an element. -/
theorem cone_apply (f : V →ₗ[ZMod 2] U) (p : U × V) :
    cone δU δV f p = (δU p.1 + f p.2, δV p.2) :=
  rfl

/-- The cone of a chain map between differentials is a differential. -/
theorem cone_comp_self {f : V →ₗ[ZMod 2] U} (hU : δU ∘ₗ δU = 0) (hV : δV ∘ₗ δV = 0)
    (hf : f ∘ₗ δV = δU ∘ₗ f) : cone δU δV f ∘ₗ cone δU δV f = 0 := by
  refine LinearMap.ext fun p => ?_
  have h1 := LinearMap.congr_fun hU p.1
  have h2 := LinearMap.congr_fun hV p.2
  have h3 := LinearMap.congr_fun hf p.2
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2 h3
  simp only [LinearMap.comp_apply, cone_apply, map_add, h1, h2, h3, zero_add,
    ZModModule.add_self, LinearMap.zero_apply]
  rfl

/-- The inclusion of the target into the cone is a chain map. -/
theorem inl_comp_comm (f : V →ₗ[ZMod 2] U) :
    LinearMap.inl (ZMod 2) U V ∘ₗ δU = cone δU δV f ∘ₗ LinearMap.inl (ZMod 2) U V := by
  refine LinearMap.ext fun u => ?_
  simp [cone_apply]

/-- The projection of the cone onto the source is a chain map. -/
theorem snd_comp_comm (f : V →ₗ[ZMod 2] U) :
    LinearMap.snd (ZMod 2) U V ∘ₗ cone δU δV f = δV ∘ₗ LinearMap.snd (ZMod 2) U V :=
  rfl

/-- The homology of the target, of the cone and of the source: exactness at the cone. -/
theorem exact_inl_snd (f : V →ₗ[ZMod 2] U) (hf : f ∘ₗ δV = δU ∘ₗ f) :
    Function.Exact (homologyMap (LinearMap.inl (ZMod 2) U V) (inl_comp_comm (δV := δV) f))
      (homologyMap (LinearMap.snd (ZMod 2) U V) (snd_comp_comm (δU := δU) f)) := by
  intro a
  obtain ⟨⟨⟨u, v⟩, huv⟩, rfl⟩ := homologyMk_surjective _ a
  rw [homologyMap_homologyMk, homologyMk_eq_zero_iff]
  rw [LinearMap.mem_ker, cone_apply, Prod.mk_eq_zero] at huv
  constructor
  · rintro ⟨t, ht⟩
    have ht' : δV t = v := ht
    have hc : δU (u + f t) = 0 := by
      have h := LinearMap.congr_fun hf t
      simp only [LinearMap.comp_apply, ht'] at h
      rw [map_add, ← h, huv.1]
    refine ⟨homologyMk δU ⟨u + f t, hc⟩, ?_⟩
    rw [homologyMap_homologyMk, homologyMk_eq_iff]
    exact ⟨(0, t), by simp [cone_apply, ht', ZModModule.sub_eq_add, add_comm u, add_assoc,
      ZModModule.add_self]⟩
  · rintro ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := homologyMk_surjective δU b
    rw [homologyMap_homologyMk, homologyMk_eq_iff] at hb
    obtain ⟨⟨s, t⟩, hst⟩ := hb
    refine ⟨-t, ?_⟩
    have h2 := congrArg Prod.snd hst
    simp only [cone_apply, LinearMap.inl_apply, Prod.snd_sub, zero_sub] at h2
    rw [map_neg, h2, neg_neg]
    rfl

/-- The homology of the cone, of the source and of the target: exactness at the source. -/
theorem exact_snd_map (f : V →ₗ[ZMod 2] U) (hf : f ∘ₗ δV = δU ∘ₗ f) :
    Function.Exact (homologyMap (LinearMap.snd (ZMod 2) U V) (snd_comp_comm (δU := δU) f))
      (homologyMap f hf) := by
  intro a
  obtain ⟨c, rfl⟩ := homologyMk_surjective _ a
  rw [homologyMap_homologyMk, homologyMk_eq_zero_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hk : (u, (c : V)) ∈ LinearMap.ker (cone δU δV f) := by
      have hu' : δU u = f c := hu
      simp [cone_apply, hu', ZModModule.add_self, LinearMap.mem_ker.1 c.2]
    exact ⟨homologyMk _ ⟨_, hk⟩, rfl⟩
  · rintro ⟨b, hb⟩
    obtain ⟨⟨⟨u, v⟩, huv⟩, rfl⟩ := homologyMk_surjective _ b
    rw [homologyMap_homologyMk, homologyMk_eq_iff] at hb
    obtain ⟨t, ht⟩ := hb
    rw [LinearMap.mem_ker, cone_apply, Prod.mk_eq_zero] at huv
    have h := LinearMap.congr_fun hf t
    simp only [LinearMap.comp_apply] at h
    refine ⟨-u - f t, ?_⟩
    have hft : f (δV t) = f v - f c := by rw [ht]; simp
    rw [map_sub, map_neg, ← h, hft, ← neg_eq_of_add_eq_zero_right huv.1]
    simp

/-- The homology of the source, of the target and of the cone: exactness at the target. -/
theorem exact_map_inl (f : V →ₗ[ZMod 2] U) (hf : f ∘ₗ δV = δU ∘ₗ f) :
    Function.Exact (homologyMap f hf)
      (homologyMap (LinearMap.inl (ZMod 2) U V) (inl_comp_comm (δV := δV) f)) := by
  intro a
  obtain ⟨c, rfl⟩ := homologyMk_surjective _ a
  rw [homologyMap_homologyMk, homologyMk_eq_zero_iff]
  constructor
  · rintro ⟨⟨u, v⟩, huv⟩
    simp only [cone_apply, LinearMap.inl_apply, Prod.mk.injEq] at huv
    refine ⟨homologyMk δV ⟨v, huv.2⟩, ?_⟩
    rw [homologyMap_homologyMk, homologyMk_eq_iff]
    exact ⟨-u, by simp [← huv.1]⟩
  · rintro ⟨b, hb⟩
    obtain ⟨v, rfl⟩ := homologyMk_surjective _ b
    rw [homologyMap_homologyMk, homologyMk_eq_iff] at hb
    obtain ⟨u, hu⟩ := hb
    refine ⟨(-u, v), ?_⟩
    simp [cone_apply, hu, LinearMap.mem_ker.1 v.2]

/-- In the homology of a cone, `dim H(cone f) + 2 · rank (f on homology)` is the sum of the
dimensions of the homologies of the source and of the target. -/
theorem finrank_homology_cone_add [Module.Finite (ZMod 2) U] [Module.Finite (ZMod 2) V]
    (f : V →ₗ[ZMod 2] U) (hf : f ∘ₗ δV = δU ∘ₗ f) :
    Module.finrank (ZMod 2) (differentialHomology (cone δU δV f)) +
        2 * Module.finrank (ZMod 2) (LinearMap.range (homologyMap f hf)) =
      Module.finrank (ZMod 2) (differentialHomology δU) +
        Module.finrank (ZMod 2) (differentialHomology δV) := by
  have := finite_differentialHomology δU
  have := finite_differentialHomology δV
  have := finite_differentialHomology (cone δU δV f)
  have h1 := (LinearMap.exact_iff.1 (exact_inl_snd f hf))
  have h2 := (LinearMap.exact_iff.1 (exact_snd_map f hf))
  have h3 := (LinearMap.exact_iff.1 (exact_map_inl f hf))
  have r0 := (homologyMap f hf).finrank_range_add_finrank_ker
  have r1 := (homologyMap (δU := δU) (δV := cone δU δV f) (LinearMap.inl (ZMod 2) U V)
    (inl_comp_comm (δV := δV) f)).finrank_range_add_finrank_ker
  have r2 := (homologyMap (δU := cone δU δV f) (δV := δV) (LinearMap.snd (ZMod 2) U V)
    (snd_comp_comm (δU := δU) f)).finrank_range_add_finrank_ker
  rw [h2] at r0
  rw [h3] at r1
  rw [h1] at r2
  omega

end Cone

end FloerAnalysis

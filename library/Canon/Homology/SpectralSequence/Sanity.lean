import Canon.Homology.SpectralSequence
import Canon.Algebra.Homology.SpectralSequence.Basic
import Canon.Homology.Filtration
import Canon.Lemmas.Homology.StepFiltration
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace FilteredComplex
namespace Sanity

section General

variable {R : Type*} [Ring R]
variable {A₀ A B C D : Type*} [AddCommGroup A₀] [Module R A₀] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- Membership in `Z_r^p`, with the target index given up to a proved equality. -/
theorem mem_cycles_iff (d : B →ₗ[R] C) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    {r p s : ℤ} (hs : s = p + r) (z : B) :
    z ∈ cycles d FB FC r p ↔ z ∈ FB p ∧ d z ∈ FC s := by
  subst hs
  exact Iff.rfl

/-- Membership in the denominator of `E_r^p`, with indices given up to proved equalities. -/
theorem mem_boundaries_iff (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) {r p s t : ℤ} (hs : s = p + r)
    (ht : t = p - r + 1) (z : B) :
    z ∈ boundaries dIn dOut FA FB FC r p ↔
      ∃ u a, u ∈ FB (p + 1) ∧ dOut u ∈ FC s ∧ a ∈ FA t ∧ dIn a ∈ FB p ∧ u + dIn a = z := by
  subst hs ht
  unfold boundaries cycles
  have e1 : p + 1 + (r - 1) = p + r := by ring
  have e2 : p - r + 1 + (r - 1) = p := by ring
  rw [e1, e2]
  constructor
  · intro h
    obtain ⟨u, hu, v, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨u, a, hu.1, hu.2, ha.1, ha.2, rfl⟩
  · rintro ⟨u, a, h1, h2, h3, h4, rfl⟩
    exact Submodule.add_mem_sup ⟨h1, h2⟩ ⟨a, ⟨h3, h4⟩, rfl⟩

/-- The class of a cycle in a term of the spectral sequence vanishes exactly when the cycle
lies in the denominator. -/
theorem page_mk_eq_zero_iff (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (r p : ℤ)
    (z : cycles dOut FB FC r p) :
    (Submodule.Quotient.mk z : page dIn dOut FA FB FC r p) = 0 ↔
      (z : B) ∈ boundaries dIn dOut FA FB FC r p := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

/-- The differential of a term sends the class of `z` to the class of `d z`. -/
theorem pageDifferential_mk (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (dNext : C →ₗ[R] D)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (FD : ℤ → Submodule R D) (hIn : dOut ∘ₗ dIn = 0) (hOut : dNext ∘ₗ dOut = 0) (r p : ℤ)
    (z : cycles dOut FB FC r p) :
    pageDifferential dIn dOut dNext FA FB FC FD hIn hOut r p (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (cyclesMap dOut dNext FB FC FD hOut r p z) := rfl

theorem cyclesMap_coe (dOut : B →ₗ[R] C) (dNext : C →ₗ[R] D) (FB : ℤ → Submodule R B)
    (FC : ℤ → Submodule R C) (FD : ℤ → Submodule R D) (hOut : dNext ∘ₗ dOut = 0) (r p : ℤ)
    (z : cycles dOut FB FC r p) :
    (cyclesMap dOut dNext FB FC FD hOut r p z : C) = dOut z := rfl

/-- The differentials of a page compose to zero. -/
theorem pageDifferential_comp (d₀ : A₀ →ₗ[R] A) (d₁ : A →ₗ[R] B) (d₂ : B →ₗ[R] C)
    (d₃ : C →ₗ[R] D) (F₀ : ℤ → Submodule R A₀) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (FD : ℤ → Submodule R D)
    (h01 : d₁ ∘ₗ d₀ = 0) (h12 : d₂ ∘ₗ d₁ = 0) (h23 : d₃ ∘ₗ d₂ = 0) (r p : ℤ) :
    pageDifferential d₁ d₂ d₃ FA FB FC FD h12 h23 r (p + r) ∘ₗ
      pageDifferential d₀ d₁ d₂ F₀ FA FB FC h01 h12 r p = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
  rw [pageDifferential_mk, pageDifferential_mk, page_mk_eq_zero_iff]
  rw [cyclesMap_coe, cyclesMap_coe]
  have h : d₂ (d₁ z) = 0 := LinearMap.congr_fun h12 z
  rw [h]
  exact zero_mem _

/-- When the filtration of the target decreases, `Z_(r+1)^q` lies in `Z_r^q`. -/
theorem cycles_succ_le (d : B →ₗ[R] C) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (hC : Antitone FC) (r q : ℤ) : cycles d FB FC (r + 1) q ≤ cycles d FB FC r q := by
  intro z hz
  rw [mem_cycles_iff d FB FC rfl] at hz ⊢
  exact ⟨hz.1, hC (by omega) hz.2⟩

/-- A class of `E_r^p` is killed by the differential exactly when it is the class of an element of
`Z_(r+1)^p`. -/
theorem pageDifferential_mk_eq_zero_iff (d₁ : A →ₗ[R] B) (d₂ : B →ₗ[R] C) (d₃ : C →ₗ[R] D)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (FD : ℤ → Submodule R D) (h12 : d₂ ∘ₗ d₁ = 0) (h23 : d₃ ∘ₗ d₂ = 0) (hB : Antitone FB)
    (hC : Antitone FC) (r p : ℤ) (z : cycles d₂ FB FC r p) :
    pageDifferential d₁ d₂ d₃ FA FB FC FD h12 h23 r p (Submodule.Quotient.mk z) = 0 ↔
      ∃ w, (Submodule.Quotient.mk (Submodule.inclusion (cycles_succ_le d₂ FB FC hC r p) w) :
        page d₁ d₂ FA FB FC r p) = Submodule.Quotient.mk z := by
  rw [pageDifferential_mk, page_mk_eq_zero_iff, cyclesMap_coe,
    mem_boundaries_iff d₂ d₃ FB FC FD (s := p + r + r) (t := p + 1) rfl (by ring)]
  have hz := (mem_cycles_iff d₂ FB FC (s := p + r) rfl (z : B)).1 z.2
  constructor
  · rintro ⟨u, a, hu, -, ha, hda, hsum⟩
    have hw : (z : B) - a ∈ cycles d₂ FB FC (r + 1) p := by
      rw [mem_cycles_iff d₂ FB FC (s := p + r + 1) (by ring), map_sub, ← hsum,
        add_sub_cancel_right]
      exact ⟨sub_mem hz.1 (hB (by omega) ha), hu⟩
    refine ⟨⟨(z : B) - a, hw⟩, ?_⟩
    rw [Submodule.Quotient.eq]
    change (z : B) - a - (z : B) ∈ boundaries d₁ d₂ FA FB FC r p
    rw [mem_boundaries_iff d₁ d₂ FA FB FC rfl rfl]
    exact ⟨-a, 0, neg_mem ha, by rw [map_neg]; exact neg_mem hda, zero_mem _, by simp, by simp⟩
  · rintro ⟨w, hw⟩
    have hw' := (mem_cycles_iff d₂ FB FC (s := p + r + 1) (by ring) (w : B)).1 w.2
    rw [Submodule.Quotient.eq] at hw
    change (w : B) - (z : B) ∈ boundaries d₁ d₂ FA FB FC r p at hw
    rw [mem_boundaries_iff d₁ d₂ FA FB FC (s := p + r) rfl rfl] at hw
    obtain ⟨u, a, hu, hdu, -, -, hsum⟩ := hw
    have h12' : d₂ (d₁ a) = 0 := LinearMap.congr_fun h12 a
    have h23' : d₃ (d₂ (w : B)) = 0 := LinearMap.congr_fun h23 _
    refine ⟨d₂ w, -u, hw'.2, by rw [h23']; exact zero_mem _, neg_mem hu,
      by rw [map_neg]; exact neg_mem hdu, ?_⟩
    have e : (w : B) = z + (u + d₁ a) := by rw [hsum]; abel
    rw [e, map_neg, map_add, map_add, h12']
    abel

/-- The class in `E_r^(p+r)` of an element of `Z_(r+1)^(p+r)` is in the image of the differential
exactly when the element lies in the denominator of `E_(r+1)^(p+r)`. -/
theorem mk_mem_range_pageDifferential_iff (d₀ : A₀ →ₗ[R] A) (d₁ : A →ₗ[R] B) (d₂ : B →ₗ[R] C)
    (F₀ : ℤ → Submodule R A₀) (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B)
    (FC : ℤ → Submodule R C) (h01 : d₁ ∘ₗ d₀ = 0) (h12 : d₂ ∘ₗ d₁ = 0) (hA : Antitone FA)
    (hC : Antitone FC) (r p : ℤ) (z : cycles d₂ FB FC (r + 1) (p + r)) :
    (Submodule.Quotient.mk (Submodule.inclusion (cycles_succ_le d₂ FB FC hC r (p + r)) z) :
          page d₁ d₂ FA FB FC r (p + r)) ∈
        LinearMap.range (pageDifferential d₀ d₁ d₂ F₀ FA FB FC h01 h12 r p) ↔
      (z : B) ∈ boundaries d₁ d₂ FA FB FC (r + 1) (p + r) := by
  have h12' : ∀ a, d₂ (d₁ a) = 0 := fun a => LinearMap.congr_fun h12 a
  have hz := (mem_cycles_iff d₂ FB FC (s := p + r + r + 1) (by ring) (z : B)).1 z.2
  rw [mem_boundaries_iff d₁ d₂ FA FB FC (s := p + r + r + 1) (t := p) (by ring) (by ring)]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have ha := (mem_cycles_iff d₁ FA FB (s := p + r) rfl (a : A)).1 a.2
    rw [pageDifferential_mk, Submodule.Quotient.eq] at hw
    change d₁ a - (z : B) ∈ boundaries d₁ d₂ FA FB FC r (p + r) at hw
    rw [mem_boundaries_iff d₁ d₂ FA FB FC (s := p + r + r) (t := p + 1) rfl (by ring)] at hw
    obtain ⟨u, a', hu, -, ha', hda', hsum⟩ := hw
    have hu' : u = d₁ a - (z : B) - d₁ a' := by rw [← hsum]; abel
    refine ⟨-u, (a : A) - a', neg_mem hu, ?_, sub_mem ha.1 (hA (by omega) ha'), ?_, ?_⟩
    · rw [hu', map_neg, map_sub, map_sub, h12', h12', zero_sub, sub_zero, neg_neg]
      exact hz.2
    · rw [map_sub]; exact sub_mem ha.2 hda'
    · rw [map_sub, hu']; abel
  · rintro ⟨u, a, hu, hdu, ha, hda, hsum⟩
    have ha' : a ∈ cycles d₁ FA FB r p := (mem_cycles_iff d₁ FA FB (s := p + r) rfl a).2 ⟨ha, hda⟩
    refine ⟨Submodule.Quotient.mk ⟨a, ha'⟩, ?_⟩
    rw [pageDifferential_mk, Submodule.Quotient.eq]
    change d₁ a - (z : B) ∈ boundaries d₁ d₂ FA FB FC r (p + r)
    rw [mem_boundaries_iff d₁ d₂ FA FB FC (s := p + r + r) (t := p + 1) rfl (by ring)]
    refine ⟨-u, 0, neg_mem hu, ?_, zero_mem _, by simp, ?_⟩
    · rw [map_neg]; exact neg_mem (hC (by omega) hdu)
    · rw [map_zero, add_zero, ← hsum]; abel

/-- The homology of a page at a term is the corresponding term of the next page: for five
modules in a row with decreasing filtrations and vanishing composites, the kernel of the
outgoing `d_r` modulo the image of the incoming `d_r` is isomorphic to `E_(r+1)`. -/
theorem page_succ_equiv_homology (d₀ : A₀ →ₗ[R] A) (d₁ : A →ₗ[R] B) (d₂ : B →ₗ[R] C)
    (d₃ : C →ₗ[R] D) (F₀ : ℤ → Submodule R A₀) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (FD : ℤ → Submodule R D)
    (h01 : d₁ ∘ₗ d₀ = 0) (h12 : d₂ ∘ₗ d₁ = 0) (h23 : d₃ ∘ₗ d₂ = 0)
    (hA : Antitone FA) (hB : Antitone FB) (hC : Antitone FC) (r p : ℤ) :
    Nonempty ((↥(LinearMap.ker (pageDifferential d₁ d₂ d₃ FA FB FC FD h12 h23 r (p + r))) ⧸
        (LinearMap.range (pageDifferential d₀ d₁ d₂ F₀ FA FB FC h01 h12 r p)).submoduleOf
          (LinearMap.ker (pageDifferential d₁ d₂ d₃ FA FB FC FD h12 h23 r (p + r)))) ≃ₗ[R]
      page d₁ d₂ FA FB FC (r + 1) (p + r)) := by
  set dout := pageDifferential d₁ d₂ d₃ FA FB FC FD h12 h23 r (p + r) with hdout
  set din := pageDifferential d₀ d₁ d₂ F₀ FA FB FC h01 h12 r p with hdin
  -- the map from `Z_(r+1)` to the term of page `r`
  let ψ : ↥(cycles d₂ FB FC (r + 1) (p + r)) →ₗ[R] page d₁ d₂ FA FB FC r (p + r) :=
    (Submodule.mkQ _).comp (Submodule.inclusion (cycles_succ_le d₂ FB FC hC r (p + r)))
  have hψ : ∀ x, x ∈ LinearMap.ker dout ↔ ∃ w, ψ w = x := by
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact pageDifferential_mk_eq_zero_iff d₁ d₂ d₃ FA FB FC FD h12 h23 hB hC r (p + r) z
  let φ : ↥(cycles d₂ FB FC (r + 1) (p + r)) →ₗ[R]
      ↥(LinearMap.ker dout) ⧸ (LinearMap.range din).submoduleOf (LinearMap.ker dout) :=
    (Submodule.mkQ _).comp (ψ.codRestrict (LinearMap.ker dout) fun z => (hψ _).2 ⟨z, rfl⟩)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨w, rfl⟩ := (hψ x).1 hx
    exact ⟨w, rfl⟩
  have hker : LinearMap.ker φ =
      (boundaries d₁ d₂ FA FB FC (r + 1) (p + r)).submoduleOf
        (cycles d₂ FB FC (r + 1) (p + r)) := by
    ext z
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = 0 ↔ (z : B) ∈ boundaries d₁ d₂ FA FB FC (r + 1) (p + r)
    rw [Submodule.Quotient.mk_eq_zero]
    exact mk_mem_range_pageDifferential_iff d₀ d₁ d₂ F₀ FA FB FC h01 h12 hA hC r p z
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivOfSurjective hsurj)).symm⟩

/-- For an increasing filtration `G`, read as the decreasing one `p ↦ G (-p)`, the cycles up
to filtration `r` at index `-p` are the elements of `G p` whose image lies in `G (p - r)`. -/
theorem cycles_neg (d : B →ₗ[R] C) (GB : ℤ → Submodule R B) (GC : ℤ → Submodule R C)
    (r p : ℤ) :
    cycles d (fun q => GB (-q)) (fun q => GC (-q)) r (-p) = GB p ⊓ (GC (p - r)).comap d := by
  unfold cycles
  have e1 : -(-p) = p := by ring
  have e2 : -(-p + r) = p - r := by ring
  simp only [e1, e2]

/-- The zeroth page is the associated graded module: when the maps respect decreasing
filtrations, `E_0^p` is `F^p / F^(p+1)`. -/
theorem page_zero_equiv (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (hB : Antitone FB)
    (hIn : ∀ q, ∀ a ∈ FA q, dIn a ∈ FB q) (hOut : ∀ q, ∀ b ∈ FB q, dOut b ∈ FC q) (p : ℤ) :
    Nonempty (page dIn dOut FA FB FC 0 p ≃ₗ[R] (↥(FB p) ⧸ (FB (p + 1)).submoduleOf (FB p))) := by
  refine Submodule.nonempty_subquotient_congr ?_ ?_
  · ext z
    rw [mem_cycles_iff dOut FB FC (s := p) (by ring)]
    exact ⟨fun h => h.1, fun h => ⟨h, hOut p z h⟩⟩
  · ext z
    rw [mem_boundaries_iff dIn dOut FA FB FC (s := p) (t := p + 1) (by ring) (by ring)]
    constructor
    · rintro ⟨u, a, hu, -, ha, -, rfl⟩
      exact add_mem hu (hIn _ a ha)
    · intro hz
      exact ⟨z, 0, hz, hOut p z (hB (by omega) hz), zero_mem _, by simp, by simp⟩

/-- For a filtered complex the terms of index `r ≤ 0` are the associated graded module as well:
when the maps respect decreasing filtrations, `E_r^p` is `F^p / F^(p+1)` for every `r ≤ 0`. -/
theorem page_equiv_of_nonpos (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (hA : Antitone FA) (hC : Antitone FC)
    (hIn : ∀ q, ∀ a ∈ FA q, dIn a ∈ FB q) (hOut : ∀ q, ∀ b ∈ FB q, dOut b ∈ FC q)
    (r : ℤ) (hr : r ≤ 0) (p : ℤ) :
    Nonempty (page dIn dOut FA FB FC r p ≃ₗ[R] (↥(FB p) ⧸ (FB (p + 1)).submoduleOf (FB p))) := by
  refine Submodule.nonempty_subquotient_congr ?_ ?_
  · ext z
    rw [mem_cycles_iff dOut FB FC (s := p + r) rfl]
    exact ⟨fun h => h.1, fun h => ⟨h, hC (by omega) (hOut p z h)⟩⟩
  · ext z
    rw [mem_boundaries_iff dIn dOut FA FB FC (s := p + r) (t := p - r + 1) rfl rfl]
    constructor
    · rintro ⟨u, a, hu, -, ha, -, rfl⟩
      exact add_mem hu (hIn _ a (hA (by omega) ha))
    · intro hz
      exact ⟨z, 0, hz, hC (by omega) (hOut _ z hz), zero_mem _, by simp, by simp⟩

/-- The term `E_r^p` in the form `(Z_r^p + F^(p+1)) / (d Z_(r-1)^(p-r+1) + F^(p+1))`. -/
theorem page_equiv_sup_form (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (hB : Antitone FB)
    (h : dOut ∘ₗ dIn = 0) (r p : ℤ) :
    Nonempty (page dIn dOut FA FB FC r p ≃ₗ[R]
      (↥(cycles dOut FB FC r p ⊔ FB (p + 1)) ⧸
        ((cycles dIn FA FB (r - 1) (p - r + 1)).map dIn ⊔ FB (p + 1)).submoduleOf
          (cycles dOut FB FC r p ⊔ FB (p + 1)))) := by
  have hI : (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn ≤ cycles dOut FB FC r p := by
    rintro _ ⟨a, ha, rfl⟩
    have ha' := (mem_cycles_iff dIn FA FB (s := p) (by ring) a).1 ha
    have h0 : dOut (dIn a) = 0 := LinearMap.congr_fun h a
    refine ⟨ha'.2, ?_⟩
    change dOut (dIn a) ∈ FC (p + r)
    rw [h0]
    exact zero_mem _
  obtain ⟨e⟩ := Submodule.nonempty_subquotient_sup_equiv (F := FB (p + 1)) hI
  have hb : boundaries dIn dOut FA FB FC r p =
      (cycles dOut FB FC r p ⊓ FB (p + 1)) ⊔ (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn := by
    unfold boundaries
    congr 1
    ext z
    rw [mem_cycles_iff dOut FB FC (s := p + r) (by ring), Submodule.mem_inf,
      mem_cycles_iff dOut FB FC (s := p + r) rfl]
    exact ⟨fun hz => ⟨⟨hB (by omega) hz.1, hz.2⟩, hz.1⟩, fun hz => ⟨hz.2, hz.1.2⟩⟩
  obtain ⟨e'⟩ := Submodule.nonempty_subquotient_congr
    (M := cycles dOut FB FC r p) (M' := cycles dOut FB FC r p) rfl hb
  exact ⟨e'.trans e⟩

/-- When the filtration of the target decreases and reaches zero, the elements that are cycles
up to every filtration are the genuine cycles. -/
theorem iInf_cycles_eq (d : B →ₗ[R] C) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (hC : Antitone FC) {s : ℤ} (hs : FC s = ⊥) (p : ℤ) :
    (⨅ r : ℕ, cycles d FB FC r p) = FB p ⊓ LinearMap.ker d := by
  ext z
  simp only [Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · intro h
    have h1 := (mem_cycles_iff d FB FC rfl z).1 (h (s - p).toNat)
    have h2 : d z ∈ FC s := hC (by omega) h1.2
    rw [hs] at h2
    exact ⟨h1.1, (Submodule.mem_bot R).1 h2⟩
  · rintro ⟨h1, h2⟩ r
    rw [mem_cycles_iff d FB FC rfl]
    exact ⟨h1, by rw [h2]; exact zero_mem _⟩

/-- When the filtration of the source decreases and exhausts it, the images of the cycles up
to filtration, taken over all `r`, are all the boundaries of filtration degree `p`. -/
theorem iSup_map_cycles_eq (d : A →ₗ[R] B) (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B)
    (hA : Antitone FA) (hex : ⨆ t, FA t = ⊤) (p : ℤ) :
    (⨆ r : ℕ, (cycles d FA FB (r - 1) (p - r + 1)).map d) = FB p ⊓ LinearMap.range d := by
  apply le_antisymm
  · refine iSup_le fun r => ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha' := (mem_cycles_iff d FA FB (s := p) (by ring) a).1 ha
    exact ⟨ha'.2, a, rfl⟩
  · rintro _ ⟨hz, a, rfl⟩
    have hdir : Directed (· ≤ ·) FA := fun i j =>
      ⟨min i j, hA (min_le_left i j), hA (min_le_right i j)⟩
    have hmem : a ∈ ⨆ t, FA t := by rw [hex]; exact Submodule.mem_top
    obtain ⟨t, ht⟩ := (Submodule.mem_iSup_of_directed FA hdir).1 hmem
    refine Submodule.mem_iSup_of_mem (p + 1 - t).toNat ⟨a, ?_, rfl⟩
    change a ∈ cycles d FA FB _ _
    rw [mem_cycles_iff d FA FB (s := p) (by ring)]
    exact ⟨hA (by omega) ht, hz⟩

/-- Two quotients `M / (N ∩ M)` and `M' / (N' ∩ M')` with `M' ≤ M` are identified by the classes
of common elements exactly when every element of `M` is the sum of an element of `M'` and an
element of `N`, and an element of `M'` lies in `N` exactly when it lies in `N'`. -/
theorem exists_subquotient_equiv_iff {V : Type*} [AddCommGroup V] [Module R V]
    {M M' N N' : Submodule R V} (hle : M' ≤ M) :
    (∃ e : (↥M ⧸ N.submoduleOf M) ≃ₗ[R] (↥M' ⧸ N'.submoduleOf M'),
      ∀ (x : ↥M) (y : ↥M'), (x : V) = y →
        e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ↔
      M ≤ M' ⊔ N ∧ M' ⊓ N = M' ⊓ N' := by
  constructor
  · rintro ⟨e, he⟩
    have key : ∀ (z : V) (hz : z ∈ M'), z ∈ N ↔ z ∈ N' := by
      intro z hz
      have h1 := he ⟨z, hle hz⟩ ⟨z, hz⟩ rfl
      constructor
      · intro hN
        have h0 : (Submodule.Quotient.mk ⟨z, hle hz⟩ : ↥M ⧸ N.submoduleOf M) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 hN
        rw [h0, map_zero] at h1
        exact (Submodule.Quotient.mk_eq_zero (N'.submoduleOf M')).1 h1.symm
      · intro hN'
        have h0 : (Submodule.Quotient.mk ⟨z, hz⟩ : ↥M' ⧸ N'.submoduleOf M') = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 hN'
        rw [h0] at h1
        have h2 := e.injective (h1.trans (map_zero e).symm)
        exact (Submodule.Quotient.mk_eq_zero (N.submoduleOf M)).1 h2
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e (Submodule.Quotient.mk ⟨x, hx⟩))
      have h1 := he ⟨y, hle y.2⟩ y rfl
      have h2 := e.injective (h1.trans hy)
      rw [Submodule.Quotient.eq] at h2
      have h3 : (y : V) - x ∈ N := h2
      have h4 : x = (y : V) + -((y : V) - x) := by abel
      rw [h4]
      exact Submodule.add_mem_sup y.2 (neg_mem h3)
    · ext z
      simp only [Submodule.mem_inf]
      exact ⟨fun h => ⟨h.1, (key z h.1).1 h.2⟩, fun h => ⟨h.1, (key z h.1).2 h.2⟩⟩
  · rintro ⟨h1, h2⟩
    let ψ : ↥M' →ₗ[R] ↥M ⧸ N.submoduleOf M := (N.submoduleOf M).mkQ ∘ₗ Submodule.inclusion hle
    have hsurj : Function.Surjective ψ := by
      intro X
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ X
      obtain ⟨y, hy, n, hn, hyn⟩ := Submodule.mem_sup.1 (h1 x.2)
      refine ⟨⟨y, hy⟩, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      change y - (x : V) ∈ N
      have : y - (x : V) = -n := by rw [← hyn]; abel
      rw [this]
      exact neg_mem hn
    have hker : LinearMap.ker ψ = N'.submoduleOf M' := by
      ext y
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk _ = 0 ↔ (y : V) ∈ N'
      rw [Submodule.Quotient.mk_eq_zero]
      change (y : V) ∈ N ↔ _
      have h3 : (y : V) ∈ M' ⊓ N ↔ (y : V) ∈ M' ⊓ N' := by rw [h2]
      simp only [Submodule.mem_inf] at h3
      exact ⟨fun h => (h3.1 ⟨y.2, h⟩).2, fun h => (h3.2 ⟨y.2, h⟩).2⟩
    refine ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (ψ.quotKerEquivOfSurjective hsurj)).symm, fun x y hxy => ?_⟩
    rw [LinearEquiv.symm_apply_eq]
    change Submodule.Quotient.mk x = ψ y
    change Submodule.Quotient.mk x = Submodule.Quotient.mk _
    congr 1
    exact Subtype.ext hxy

/-- The numerator of the limit term for a filtration that reaches zero: when the filtration of the
target decreases and reaches zero, the elements that lie in `Z_r^p + F^(p+1)` for every `r` are the
sums of a cycle of filtration degree `p` and an element of filtration degree `p + 1`. -/
theorem iInf_cycles_sup_eq (d : B →ₗ[R] C) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (hC : Antitone FC) {s : ℤ} (hs : FC s = ⊥) (p : ℤ) :
    (⨅ r : ℕ, (cycles d FB FC r p ⊔ FB (p + 1))) = (FB p ⊓ LinearMap.ker d) ⊔ FB (p + 1) := by
  rw [← iInf_cycles_eq d FB FC hC hs p]
  refine le_antisymm ?_ (le_iInf fun r => sup_le_sup_right (iInf_le _ r) _)
  refine (iInf_le _ (s - p).toNat).trans (sup_le_sup_right (fun z hz => ?_) _)
  rw [iInf_cycles_eq d FB FC hC hs p]
  rw [mem_cycles_iff d FB FC rfl] at hz
  have h : d z ∈ FC s := hC (by omega) hz.2
  rw [hs] at h
  exact ⟨hz.1, (Submodule.mem_bot R).1 h⟩

/-- A cycle of filtration degree `p` lies in the numerator of the limit term. -/
theorem mem_iInf_cycles_sup_of_mem_ker (d : B →ₗ[R] C) (FB : ℤ → Submodule R B)
    (FC : ℤ → Submodule R C) (p : ℤ) {z : B} (hz : z ∈ FB p ⊓ LinearMap.ker d) :
    z ∈ ⨅ r : ℕ, (cycles d FB FC r p ⊔ FB (p + 1)) := by
  rw [Submodule.mem_iInf]
  intro r
  refine Submodule.mem_sup_left ((mem_cycles_iff d FB FC rfl z).2 ⟨hz.1, ?_⟩)
  rw [LinearMap.mem_ker.1 hz.2]
  exact zero_mem _

/-- A family indexed by the integers in which each step contains the next one decreases, and
conversely. -/
theorem succ_le_iff_antitone {α : Type*} [Preorder α] (F : ℤ → α) :
    (∀ p : ℤ, F (p + 1) ≤ F p) ↔ Antitone F :=
  ⟨fun h => antitone_int_of_succ_le h, fun h p => h (by omega)⟩

/-- Convergence in terms of submodules of the middle module.  The three modules are terms of a
filtered complex: the image of the first map lies in the kernel of the second, the three
filtrations are decreasing families, and each map sends every step of its source into the same
step of its target.  Up to elements of filtration degree `p + 1`, the elements that survive to every
page are the cycles of filtration degree `p`, and those that are killed on some page are the
boundaries of filtration degree `p`. -/
theorem converges_iff (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) :
    Converges dIn dOut FA FB FC ↔
      (LinearMap.range dIn ≤ LinearMap.ker dOut ∧ Antitone FA ∧ Antitone FB ∧ Antitone FC ∧
        (∀ p : ℤ, (FA p).map dIn ≤ FB p) ∧ ∀ p : ℤ, (FB p).map dOut ≤ FC p) ∧
      ∀ p : ℤ,
        (⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1))) =
            (FB p ⊓ LinearMap.ker dOut) ⊔ FB (p + 1) ∧
          (⨆ r : ℕ, (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn) ⊔ FB (p + 1) =
            (FB p ⊓ LinearMap.range dIn) ⊔ FB (p + 1) := by
  have hlaws : (dOut ∘ₗ dIn = 0 ∧ (∀ p : ℤ, FA (p + 1) ≤ FA p) ∧ (∀ p : ℤ, FB (p + 1) ≤ FB p) ∧
      (∀ p : ℤ, FC (p + 1) ≤ FC p) ∧ (∀ p : ℤ, FA p ≤ (FB p).comap dIn) ∧
      ∀ p : ℤ, FB p ≤ (FC p).comap dOut) ↔
      (LinearMap.range dIn ≤ LinearMap.ker dOut ∧ Antitone FA ∧ Antitone FB ∧ Antitone FC ∧
        (∀ p : ℤ, (FA p).map dIn ≤ FB p) ∧ ∀ p : ℤ, (FB p).map dOut ≤ FC p) := by
    rw [LinearMap.range_le_ker_iff, succ_le_iff_antitone FA, succ_le_iff_antitone FB,
      succ_le_iff_antitone FC]
    simp only [Submodule.map_le_iff_le_comap]
  unfold Converges
  rw [hlaws]
  refine and_congr_right fun h => forall_congr' fun p => ?_
  have hBZ : FB p ⊓ LinearMap.range dIn ≤ FB p ⊓ LinearMap.ker dOut := inf_le_inf_left _ h.1
  have hDB : (⨆ r : ℕ, (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn) ≤
      FB p ⊓ LinearMap.range dIn := by
    refine iSup_le fun r => ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨((mem_cycles_iff dIn FA FB (s := p) (by ring) a).1 ha).2, a, rfl⟩
  have hF : FB (p + 1) ⊓ (FB p ⊓ LinearMap.ker dOut) = FB (p + 1) ⊓ LinearMap.ker dOut := by
    rw [← inf_assoc, inf_eq_left.2 (h.2.2.1 (by omega : p ≤ p + 1))]
  rw [exists_subquotient_equiv_iff fun _ hz => mem_iInf_cycles_sup_of_mem_ker dOut FB FC p hz]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨le_antisymm (h1.trans (sup_le le_sup_left (sup_le ?_ le_sup_right))) ?_,
      le_antisymm (sup_le_sup_right hDB _) (sup_le ?_ le_sup_right)⟩
    · exact hDB.trans (hBZ.trans le_sup_left)
    · exact sup_le (fun z hz => mem_iInf_cycles_sup_of_mem_ker dOut FB FC p hz)
        (le_iInf fun r => le_sup_right)
    · exact (le_inf hBZ le_sup_right).trans (h2.symm.le.trans inf_le_right)
  · rintro ⟨h1, h2⟩
    refine ⟨h1.le.trans (sup_le_sup_left le_sup_right _), ?_⟩
    rw [h2, inf_comm, sup_inf_assoc_of_le _ hBZ, hF, sup_comm]
    exact (inf_eq_right.2 (sup_le (inf_le_inf_right _ (h.2.2.1 (by omega))) hBZ)).symm

/-- Convergence for exhaustive decreasing filtrations that reach zero (the situation of the
classical convergence theorem).  Take three consecutive terms of a filtered complex: the
composite of the maps is zero, the filtrations decrease and the maps respect them.  If the
filtration of the first term is exhaustive and that of the last term reaches zero, the spectral
sequence converges. -/
theorem converges_of_exhaustive_of_bounded (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (hd : dOut ∘ₗ dIn = 0) (hA : Antitone FA) (hB : Antitone FB) (hC : Antitone FC)
    (hIn : ∀ p, FA p ≤ (FB p).comap dIn) (hOut : ∀ p, FB p ≤ (FC p).comap dOut)
    (hex : ⨆ t, FA t = ⊤) {s : ℤ} (hs : FC s = ⊥) :
    Converges dIn dOut FA FB FC :=
  (converges_iff dIn dOut FA FB FC).2 ⟨⟨LinearMap.range_le_ker_iff.2 hd, hA, hB, hC,
    fun p => Submodule.map_le_iff_le_comap.2 (hIn p),
    fun p => Submodule.map_le_iff_le_comap.2 (hOut p)⟩,
    fun p => ⟨iInf_cycles_sup_eq dOut FB FC hC hs p,
      by rw [iSup_map_cycles_eq dIn FA FB hA hex p]⟩⟩

/-- Where the spectral sequence converges, adding `F^(p+1)` before or after the intersection over `r`
makes no difference, whatever the filtration: the elements that lie in `Z_r^p + F^(p+1)` for every
`r` are the sums of an element that lies in every `Z_r^p` and an element of `F^(p+1)`. -/
theorem iInf_cycles_sup_eq_of_converges (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (h : Converges dIn dOut FA FB FC) (p : ℤ) :
    (⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1))) =
      (⨅ r : ℕ, cycles dOut FB FC r p) ⊔ FB (p + 1) := by
  refine le_antisymm ?_ (le_iInf fun r => sup_le_sup_right (iInf_le _ r) _)
  rw [(((converges_iff dIn dOut FA FB FC).1 h).2 p).1]
  refine sup_le_sup_right (le_iInf fun r z hz => (mem_cycles_iff dOut FB FC rfl z).2 ⟨hz.1, ?_⟩) _
  rw [LinearMap.mem_ker.1 hz.2]
  exact zero_mem _

/-- Convergence gives the isomorphism of the source for the limit term as formula (24.7.4) prints
it, whatever the filtration: the quotient `(C^∞ + F^(p+1)) / (d C^∞ + F^(p+1))`, where `C^∞` is the
intersection of the `Z_r^p` and `d C^∞` the union of the images `dIn (Z_(r-1)^(p-r+1))`, is the
`p`-th graded piece of the homology, the classes of one element corresponding. -/
theorem exists_equiv_grHomology_of_converges (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (h : Converges dIn dOut FA FB FC) (p : ℤ) :
    ∃ e : (↥((⨅ r : ℕ, cycles dOut FB FC r p) ⊔ FB (p + 1)) ⧸
        ((⨆ r : ℕ, (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn) ⊔ FB (p + 1)).submoduleOf
          ((⨅ r : ℕ, cycles dOut FB FC r p) ⊔ FB (p + 1))) ≃ₗ[R] grHomology dIn dOut FB p,
      ∀ (x : ↥((⨅ r : ℕ, cycles dOut FB FC r p) ⊔ FB (p + 1)))
        (y : ↥(FB p ⊓ LinearMap.ker dOut)),
        (x : B) = y → e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y := by
  rw [← iInf_cycles_sup_eq_of_converges dIn dOut FA FB FC h p]
  exact h.2 p

/-- The isomorphism of the definition of convergence is unique: two isomorphisms from a limit
term onto the graded piece of the homology that carry the class of every cycle to its class
are equal. -/
theorem converges_equiv_unique (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (FA : ℤ → Submodule R A)
    (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C) (p : ℤ)
    (e e' : pageInfty dIn dOut FA FB FC p ≃ₗ[R] grHomology dIn dOut FB p)
    (he : ∀ (x : ↥(⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1))))
      (y : ↥(FB p ⊓ LinearMap.ker dOut)),
      (x : B) = y → e (Submodule.Quotient.mk x) = Submodule.Quotient.mk y)
    (he' : ∀ (x : ↥(⨅ r : ℕ, (cycles dOut FB FC r p ⊔ FB (p + 1))))
      (y : ↥(FB p ⊓ LinearMap.ker dOut)),
      (x : B) = y → e' (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) : e = e' := by
  refine LinearEquiv.ext fun X => ?_
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e X)
  have h1 := he ⟨y, mem_iInf_cycles_sup_of_mem_ker dOut FB FC p y.2⟩ y rfl
  have h2 : Submodule.Quotient.mk ⟨(y : B), mem_iInf_cycles_sup_of_mem_ker dOut FB FC p y.2⟩ = X :=
    e.injective (h1.trans hy)
  rw [← h2, h1]
  exact (he' ⟨y, mem_iInf_cycles_sup_of_mem_ker dOut FB FC p y.2⟩ y rfl).symm

/-- The limit term for an increasing filtration `G`, read as the decreasing one `p ↦ G (-p)`.  In
degree `-p` it consists of the elements that for every `r ≥ 1` are the sum of an element of `G_p`
sent into `G_(p-r)` and an element of `G_(p-1)`, modulo `G_(p-1)` and the union over `r ≥ 1` of the
images in `G_p` of the elements of `G_(p+r-1)`. -/
theorem pageInfty_neg_equiv (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (GA : ℤ → Submodule R A) (GB : ℤ → Submodule R B) (GC : ℤ → Submodule R C)
    (hA : Monotone GA) (hC : Monotone GC) (p : ℤ) :
    Nonempty (pageInfty dIn dOut (fun q => GA (-q)) (fun q => GB (-q)) (fun q => GC (-q)) (-p)
        ≃ₗ[R]
      (↥(⨅ r : ℕ, (GB p ⊓ (GC (p - (r + 1))).comap dOut) ⊔ GB (p - 1)) ⧸
        ((⨆ r : ℕ, (GA (p + r) ⊓ (GB p).comap dIn).map dIn) ⊔ GB (p - 1)).submoduleOf
          (⨅ r : ℕ, (GB p ⊓ (GC (p - (r + 1))).comap dOut) ⊔ GB (p - 1)))) := by
  have e1 : GB (-(-p + 1)) = GB (p - 1) := congrArg GB (by ring)
  have hi : (⨅ r : ℕ, (cycles dOut (fun q => GB (-q)) (fun q => GC (-q)) r (-p) ⊔
      GB (-(-p + 1)))) = ⨅ r : ℕ, (GB p ⊓ (GC (p - (r + 1))).comap dOut) ⊔ GB (p - 1) := by
    rw [e1]
    refine le_antisymm (le_iInf fun r => ?_) (le_iInf fun r => ?_)
    · refine le_trans (iInf_le _ (r + 1)) (le_of_eq ?_)
      rw [cycles_neg]
      push_cast
      rfl
    · refine le_trans (iInf_le _ r) (sup_le_sup_right (le_of_le_of_eq ?_
        (cycles_neg dOut GB GC r p).symm) _)
      exact inf_le_inf_left _ (Submodule.comap_mono (hC (by omega)))
  have key : ∀ r : ℕ, cycles dIn (fun q => GA (-q)) (fun q => GB (-q)) (r - 1) (-p - r + 1) =
      GA (p + r - 1) ⊓ (GB p).comap dIn := by
    intro r
    have e2 : -p - (r : ℤ) + 1 = -(p + r - 1) := by ring
    have e3 : p + (r : ℤ) - 1 - (r - 1) = p := by ring
    rw [e2, cycles_neg, e3]
  have hs : (⨆ r : ℕ, (cycles dIn (fun q => GA (-q)) (fun q => GB (-q)) (r - 1)
        (-p - r + 1)).map dIn) = ⨆ r : ℕ, (GA (p + r) ⊓ (GB p).comap dIn).map dIn := by
    simp only [key]
    refine le_antisymm (iSup_le fun r => ?_) (iSup_le fun r => ?_)
    · exact le_trans (Submodule.map_mono (inf_le_inf_right _ (hA (by omega))))
        (le_iSup (fun r : ℕ => (GA (p + r) ⊓ (GB p).comap dIn).map dIn) r)
    · exact le_trans (Submodule.map_mono (inf_le_inf_right _ (hA (by omega))))
        (le_iSup (fun r : ℕ => (GA (p + r - 1) ⊓ (GB p).comap dIn).map dIn) (r + 1))
  exact Submodule.nonempty_subquotient_congr hi (congrArg₂ (· ⊔ ·) hs e1)

/-- Formula (24.7.4) as it is printed, for an increasing filtration `G` that reaches zero in the
next degree: with `F^q = G_(-q)` the limit term of degree `-p` is the module
`(C^∞_p + G_(p-1)) / (d C^∞ + G_(p-1))`, where `C^∞_p` consists of the elements of `G_p` sent into
`G_(p-r)` for every `r ≥ 1` and `d C^∞` is the union over `r ≥ 1` of the images in `G_p` of the
elements of `G_(p+r-1)`. -/
theorem pageInfty_neg_equiv_of_eq_bot (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (GA : ℤ → Submodule R A) (GB : ℤ → Submodule R B) (GC : ℤ → Submodule R C)
    (hA : Monotone GA) (hC : Monotone GC) {s : ℤ} (hs : GC s = ⊥) (p : ℤ) :
    Nonempty (pageInfty dIn dOut (fun q => GA (-q)) (fun q => GB (-q)) (fun q => GC (-q)) (-p)
        ≃ₗ[R]
      (↥((⨅ r : ℕ, GB p ⊓ (GC (p - (r + 1))).comap dOut) ⊔ GB (p - 1)) ⧸
        ((⨆ r : ℕ, (GA (p + r) ⊓ (GB p).comap dIn).map dIn) ⊔ GB (p - 1)).submoduleOf
          ((⨅ r : ℕ, GB p ⊓ (GC (p - (r + 1))).comap dOut) ⊔ GB (p - 1)))) := by
  obtain ⟨e⟩ := pageInfty_neg_equiv dIn dOut GA GB GC hA hC p
  have h : (⨅ r : ℕ, (GB p ⊓ (GC (p - (r + 1))).comap dOut) ⊔ GB (p - 1)) =
      (⨅ r : ℕ, GB p ⊓ (GC (p - (r + 1))).comap dOut) ⊔ GB (p - 1) := by
    refine le_antisymm ?_ (le_iInf fun r => sup_le_sup_right (iInf_le _ r) _)
    refine (iInf_le _ (p - s).toNat).trans (sup_le_sup_right (le_iInf fun r => ?_) _)
    refine inf_le_inf_left _ (Submodule.comap_mono ?_)
    exact (hC (by omega)).trans (hs.le.trans bot_le)
  obtain ⟨e'⟩ := Submodule.nonempty_subquotient_congr h
    (rfl : (⨆ r : ℕ, (GA (p + r) ⊓ (GB p).comap dIn).map dIn) ⊔ GB (p - 1) = _)
  exact ⟨e.trans e'⟩

/-- For filtrations of finite length the spectral sequence stops: once `r` is large, the term
`E_r^p` of a filtered complex is the limit term `E_∞^p`. -/
theorem page_equiv_pageInfty (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B) (FC : ℤ → Submodule R C)
    (h : dOut ∘ₗ dIn = 0) (hA : Antitone FA) (hB : Antitone FB) (hC : Antitone FC) {s t : ℤ}
    (ht : FA t = ⊤) (hs : FC s = ⊥) (r p : ℤ) (h1 : s ≤ p + r) (h2 : p - r + 1 ≤ t) :
    Nonempty (page dIn dOut FA FB FC r p ≃ₗ[R] pageInfty dIn dOut FA FB FC p) := by
  have hex : ⨆ t, FA t = ⊤ := eq_top_iff.2 (ht ▸ le_iSup FA t)
  have hZ : cycles dOut FB FC r p = FB p ⊓ LinearMap.ker dOut := by
    ext z
    rw [mem_cycles_iff dOut FB FC rfl, (eq_bot_iff.2 (hs ▸ hC h1) : FC (p + r) = ⊥),
      Submodule.mem_bot]
    exact Iff.rfl
  have hD : (cycles dIn FA FB (r - 1) (p - r + 1)).map dIn = FB p ⊓ LinearMap.range dIn := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨((mem_cycles_iff dIn FA FB (s := p) (by ring) a).1 ha).2, a, rfl⟩
    · rintro _ ⟨hz, a, rfl⟩
      refine ⟨a, (mem_cycles_iff dIn FA FB (s := p) (by ring) a).2 ⟨?_, hz⟩, rfl⟩
      rw [(eq_top_iff.2 (ht ▸ hA h2) : FA (p - r + 1) = ⊤)]
      exact Submodule.mem_top
  obtain ⟨e⟩ := page_equiv_sup_form dIn dOut FA FB FC hB h r p
  rw [hZ, hD, ← iInf_cycles_sup_eq dOut FB FC hC hs p, ← iSup_map_cycles_eq dIn FA FB hA hex p] at e
  exact ⟨e⟩

/-- The graded piece of the homology as a quotient of consecutive terms of the filtration of
the homology: with `S q` the classes in `ker dOut / im dIn` of the cycles lying in `FB q`, the
module `grHomology` at `p` is `S p / S (p + 1)`. -/
theorem grHomology_equiv_quotient (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (FB : ℤ → Submodule R B) (hB : Antitone FB) (p : ℤ) :
    Nonempty (grHomology dIn dOut FB p ≃ₗ[R]
      (↥(((FB p).submoduleOf (LinearMap.ker dOut)).map
          ((LinearMap.range dIn).submoduleOf (LinearMap.ker dOut)).mkQ) ⧸
        (((FB (p + 1)).submoduleOf (LinearMap.ker dOut)).map
          ((LinearMap.range dIn).submoduleOf (LinearMap.ker dOut)).mkQ).submoduleOf
            (((FB p).submoduleOf (LinearMap.ker dOut)).map
              ((LinearMap.range dIn).submoduleOf (LinearMap.ker dOut)).mkQ))) := by
  set K := LinearMap.ker dOut with hK
  set Rg := (LinearMap.range dIn).submoduleOf K with hRg
  set S : ℤ → Submodule R (↥K ⧸ Rg) := fun q => ((FB q).submoduleOf K).map Rg.mkQ with hS
  change Nonempty (grHomology dIn dOut FB p ≃ₗ[R] (↥(S p) ⧸ (S (p + 1)).submoduleOf (S p)))
  let ψ : ↥(FB p ⊓ K) →ₗ[R] ↥(S p) :=
    (Rg.mkQ.comp (Submodule.inclusion inf_le_right)).codRestrict (S p) (fun z =>
      ⟨⟨(z : B), z.2.2⟩, z.2.1, rfl⟩)
  let φ : ↥(FB p ⊓ K) →ₗ[R] (↥(S p) ⧸ (S (p + 1)).submoduleOf (S p)) :=
    (Submodule.mkQ _).comp ψ
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨k, hk, rfl⟩ := hx
    exact ⟨⟨(k : B), hk, k.2⟩, rfl⟩
  have hker : LinearMap.ker φ =
      ((FB (p + 1) ⊓ K) ⊔ (FB p ⊓ LinearMap.range dIn)).submoduleOf (FB p ⊓ K) := by
    ext z
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = 0 ↔
      (z : B) ∈ (FB (p + 1) ⊓ K) ⊔ (FB p ⊓ LinearMap.range dIn)
    rw [Submodule.Quotient.mk_eq_zero]
    change Rg.mkQ ⟨(z : B), z.2.2⟩ ∈ S (p + 1) ↔ _
    constructor
    · rintro ⟨k, hk, hkz⟩
      have h1 : k - ⟨(z : B), z.2.2⟩ ∈ Rg := by
        rw [← Submodule.Quotient.eq]
        exact hkz
      have h2 : (k : B) - (z : B) ∈ LinearMap.range dIn := h1
      have h3 : (z : B) = (k : B) + ((z : B) - (k : B)) := by abel
      rw [h3]
      refine Submodule.add_mem_sup ⟨hk, k.2⟩ ⟨sub_mem z.2.1 (hB (by omega) hk), ?_⟩
      have h4 : (z : B) - (k : B) = -((k : B) - (z : B)) := by abel
      rw [h4]
      exact neg_mem h2
    · intro h
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h
      refine ⟨⟨u, hu.2⟩, hu.1, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      change u - (z : B) ∈ LinearMap.range dIn
      have h5 : u - (z : B) = -v := by rw [← huv]; abel
      rw [h5]
      exact neg_mem hv.2
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivOfSurjective hsurj))⟩

/-- For a differential module, the graded piece of the homology is the quotient of consecutive
terms of the filtration induced on the homology. -/
theorem grHomology_equiv_inducedFiltration (d : B →ₗ[R] B) (F : ℤ → Submodule R B)
    (hF : Antitone F) (p : ℤ) :
    Nonempty (grHomology d d F p ≃ₗ[R]
      (↥(inducedFiltration d F p) ⧸
        (inducedFiltration d F (p + 1)).submoduleOf (inducedFiltration d F p))) :=
  grHomology_equiv_quotient d d F hF p

end General

section Cochain

open CategoryTheory

universe u v

variable {R : Type u} [Ring R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
  (F : GradedModule.DecreasingFiltration R (fun n => K.X n))

/-- Consecutive differentials of a cochain complex of modules, as linear maps, compose to zero. -/
theorem d_hom_comp (i j k : ℤ) : (K.d j k).hom ∘ₗ (K.d i j).hom = 0 := by
  rw [← ModuleCat.hom_comp, K.d_comp_d, ModuleCat.hom_zero]

/-- The term `E_r^p` of a filtered cochain complex at the second of three degrees. -/
abbrev term (r p i j k : ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R (page (K.d i j).hom (K.d j k).hom (F.piece · i) (F.piece · j) (F.piece · k) r p)

/-- The differential `pageDifferential` of a filtered cochain complex, followed by the identity
between two names of one term. -/
def termMap (r : ℤ) {p i j k l p' i' j' k' : ℤ} (hi : j = i') (hj : k = j') (hk : l = k')
    (hp : p + r = p') : term F r p i j k ⟶ term F r p' i' j' k' :=
  ModuleCat.ofHom (pageDifferential (K.d i j).hom (K.d j k).hom (K.d k l).hom (F.piece · i)
    (F.piece · j) (F.piece · k) (F.piece · l) (d_hom_comp i j k) (d_hom_comp j k l) r p) ≫
    eqToHom (by rw [hi, hj, hk, hp])

/-- Consecutive differentials of a page compose to zero. -/
theorem termMap_comp (r : ℤ) {p i j k l p' i' j' k' l' p'' i'' j'' k'' : ℤ} (hi : j = i')
    (hj : k = j') (hk : l = k') (hp : p + r = p') (hi' : j' = i'') (hj' : k' = j'')
    (hk' : l' = k'') (hp' : p' + r = p'') :
    (termMap F r hi hj hk hp : term F r p i j k ⟶ term F r p' i' j' k') ≫
      (termMap F r hi' hj' hk' hp' : term F r p' i' j' k' ⟶ term F r p'' i'' j'' k'') = 0 := by
  subst hi hj hk hp hi' hj' hk' hp'
  simp only [termMap, eqToHom_refl, Category.comp_id, ← ModuleCat.ofHom_comp]
  rw [pageDifferential_comp]
  rfl

/-- The page `E_r` of a filtered cochain complex, as a complex: the term `page` of filtration degree
`p` in degree `p + q` at the index `(p, q)`, with the differentials `pageDifferential`. -/
noncomputable def pageComplex (r : ℤ) :
    HomologicalComplex (ModuleCat.{v} R) (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) where
  X pq := term F r pq.1 (pq.1 + pq.2 - 1) (pq.1 + pq.2) (pq.1 + pq.2 + 1)
  d a b := open Classical in if h : a + (r, 1 - r) = b then
      termMap F r (l := a.1 + a.2 + 2) (by rw [← h]; simp; ring) (by rw [← h]; simp; ring)
        (by rw [← h]; simp; ring) (by rw [← h]; simp)
    else 0
  shape a b h := dif_neg h
  d_comp_d' a b c hab hbc := by
    rw [dif_pos (show a + (r, 1 - r) = b from hab), dif_pos (show b + (r, 1 - r) = c from hbc)]
    exact termMap_comp F r _ _ _ _ _ _ _ _

/-- The submodule `Z_r^p` of a filtered cochain complex in degree `p + q`. -/
abbrev cyclesAt (r : ℤ) (pq : ℤ × ℤ) : Submodule R (K.X (pq.1 + pq.2)) :=
  cycles (K.d (pq.1 + pq.2) (pq.1 + pq.2 + 1)).hom (F.piece · (pq.1 + pq.2))
    (F.piece · (pq.1 + pq.2 + 1)) r pq.1

/-- The denominator of `E_r^p` of a filtered cochain complex in degree `p + q`. -/
abbrev boundariesAt (r : ℤ) (pq : ℤ × ℤ) : Submodule R (K.X (pq.1 + pq.2)) :=
  boundaries (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom (K.d (pq.1 + pq.2) (pq.1 + pq.2 + 1)).hom
    (F.piece · (pq.1 + pq.2 - 1)) (F.piece · (pq.1 + pq.2)) (F.piece · (pq.1 + pq.2 + 1)) r pq.1

/-- The class in the page `E_r` of an element of `Z_s`, for `r ≤ s`. -/
noncomputable def classAt {r s : ℤ} (h : r ≤ s) (pq : ℤ × ℤ) :
    ModuleCat.of R ↥(cyclesAt F s pq) ⟶ (pageComplex F r).X pq :=
  ModuleCat.ofHom (Submodule.mkQ _ ∘ₗ Submodule.inclusion fun z hz =>
    ⟨hz.1, F.anti (by omega : pq.1 + r ≤ pq.1 + s) _ hz.2⟩)

/-- Two elements have the same class in the page `E_r` exactly when their difference lies in the
denominator. -/
theorem classAt_eq_iff {r s s' : ℤ} (h : r ≤ s) (h' : r ≤ s') (pq : ℤ × ℤ) (z : cyclesAt F s pq)
    (z' : cyclesAt F s' pq) :
    (classAt F h pq).hom z = (classAt F h' pq).hom z' ↔
      (z : K.X (pq.1 + pq.2)) - z' ∈ boundariesAt F r pq :=
  Submodule.Quotient.eq _

/-- An element of a page is killed by the differential exactly when it is the class of an element of
`Z_(r+1)`. -/
theorem d_apply_eq_zero_iff (r : ℤ) (pq : ℤ × ℤ) (x : (pageComplex F r).X pq) :
    ((pageComplex F r).d pq (pq + (r, 1 - r))).hom x = 0 ↔
      ∃ w, (classAt F (by omega : r ≤ r + 1) pq).hom w = x := by
  have key : ∀ {p i j k l p' i' j' k' : ℤ} (hi : j = i') (hj : k = j') (hk : l = k')
      (hp : p + r = p') (x : term F r p i j k),
      (termMap F r hi hj hk hp : term F r p i j k ⟶ term F r p' i' j' k').hom x = 0 ↔
        ∃ w, Submodule.Quotient.mk (Submodule.inclusion
          (cycles_succ_le (K.d j k).hom (F.piece · j) _ (fun _ _ h => F.anti h k) r p) w) = x := by
    intro p i j k l p' i' j' k' hi hj hk hp x
    subst hi hj hk hp
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [termMap, eqToHom_refl, Category.comp_id]
    exact pageDifferential_mk_eq_zero_iff _ _ _ _ _ _ _ (d_hom_comp i j k) (d_hom_comp j k l)
      (fun _ _ h => F.anti h j) (fun _ _ h => F.anti h k) r p z
  rw [show (pageComplex F r).d pq (pq + (r, 1 - r)) = _ from dif_pos rfl]
  exact key _ _ _ _ x

/-- The class of an element of `Z_(r+1)` is in the image of the differential of the page `E_r`
exactly when the element lies in the denominator of `E_(r+1)`. -/
theorem classAt_mem_range_d_iff (r : ℤ) (pq : ℤ × ℤ) (w : cyclesAt F (r + 1) pq) :
    (classAt F (by omega : r ≤ r + 1) pq).hom w ∈
        LinearMap.range ((pageComplex F r).d (pq - (r, 1 - r)) pq).hom ↔
      (w : K.X (pq.1 + pq.2)) ∈ boundariesAt F (r + 1) pq := by
  have key : ∀ {p i j k l p' i' j' k' : ℤ} (hi : j = i') (hj : k = j') (hk : l = k')
      (hp : p + r = p') (w : cycles (K.d j' k').hom (F.piece · j') (F.piece · k') (r + 1) p'),
      (Submodule.Quotient.mk (Submodule.inclusion (cycles_succ_le (K.d j' k').hom (F.piece · j') _
          (fun _ _ h => F.anti h k') r p') w) : term F r p' i' j' k') ∈ LinearMap.range
          (termMap F r hi hj hk hp : term F r p i j k ⟶ term F r p' i' j' k').hom ↔
        (w : K.X j') ∈ boundaries (K.d i' j').hom (K.d j' k').hom (F.piece · i') (F.piece · j')
          (F.piece · k') (r + 1) p' := by
    intro p i j k l p' i' j' k' hi hj hk hp w
    subst hi hj hk hp
    rw [termMap, eqToHom_refl, Category.comp_id]
    exact mk_mem_range_pageDifferential_iff _ _ _ _ _ _ _ (d_hom_comp i j k) (d_hom_comp j k l)
      (fun _ _ h => F.anti h j) (fun _ _ h => F.anti h l) r p w
  rw [show (pageComplex F r).d (pq - (r, 1 - r)) pq = _ from dif_pos (sub_add_cancel _ _)]
  exact key _ _ _ _ w

/-- An element of `Z_(r+1)` as a cycle of the complex `E_r`. -/
noncomputable def toCycles (r : ℤ) (pq : ℤ × ℤ) :
    ModuleCat.of R ↥(cyclesAt F (r + 1) pq) ⟶ (pageComplex F r).cycles pq :=
  (pageComplex F r).liftCycles (classAt F (by omega : r ≤ r + 1) pq) (pq + (r, 1 - r))
    (ComplexShape.next_eq' _ rfl)
    (ModuleCat.hom_ext (LinearMap.ext fun w => (d_apply_eq_zero_iff F r pq _).2 ⟨w, rfl⟩))

/-- The underlying element of the page is the class. -/
theorem iCycles_toCycles (r : ℤ) (pq : ℤ × ℤ) (w : cyclesAt F (r + 1) pq) :
    ((pageComplex F r).iCycles pq).hom ((toCycles F r pq).hom w) =
      (classAt F (by omega : r ≤ r + 1) pq).hom w := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, toCycles, HomologicalComplex.liftCycles_i]

/-- Every cycle of the complex `E_r` comes from an element of `Z_(r+1)`. -/
theorem toCycles_surjective (r : ℤ) (pq : ℤ × ℤ) :
    Function.Surjective (toCycles F r pq).hom := by
  intro y
  obtain ⟨w, hw⟩ := (d_apply_eq_zero_iff F r pq (((pageComplex F r).iCycles pq).hom y)).1 (by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d]
    rfl)
  exact ⟨w, (ModuleCat.mono_iff_injective ((pageComplex F r).iCycles pq)).1 inferInstance
    ((iCycles_toCycles F r pq w).trans hw)⟩

/-- The homology class in `E_r` of an element of `Z_(r+1)` vanishes exactly when the element lies in
the denominator of `E_(r+1)`. -/
theorem homologyπ_toCycles_eq_zero_iff (r : ℤ) (pq : ℤ × ℤ) (w : cyclesAt F (r + 1) pq) :
    (toCycles F r pq ≫ (pageComplex F r).homologyπ pq).hom w = 0 ↔
      (w : K.X (pq.1 + pq.2)) ∈ boundariesAt F (r + 1) pq := by
  have h : ((pageComplex F r).pOpcycles pq).hom ((classAt F (by omega : r ≤ r + 1) pq).hom w) =
      ((pageComplex F r).homologyι pq).hom
        ((toCycles F r pq ≫ (pageComplex F r).homologyπ pq).hom w) := by
    rw [← iCycles_toCycles, ModuleCat.hom_comp, LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← ModuleCat.hom_comp, ← HomologicalComplex.homology_π_ι, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  rw [← classAt_mem_range_d_iff, ← map_eq_zero_iff _ ((ModuleCat.mono_iff_injective
    ((pageComplex F r).homologyι pq)).1 inferInstance), ← h,
    ← ComplexShape.prev_eq' (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) (sub_add_cancel pq (r, 1 - r))]
  exact ((pageComplex F r).sc pq).moduleCat_pOpcycles_eq_zero_iff _

/-- The homology of the page `E_r` is the page `E_(r+1)`, classes of one element corresponding. -/
noncomputable def pageIso (r : ℤ) (pq : ℤ × ℤ) :
    (pageComplex F r).homology pq ≅ (pageComplex F (r + 1)).X pq :=
  ((Submodule.quotEquivOfEq _ _ (Submodule.ext fun w =>
      (homologyπ_toCycles_eq_zero_iff F r pq w).symm)).trans
    (LinearMap.quotKerEquivOfSurjective (toCycles F r pq ≫ (pageComplex F r).homologyπ pq).hom (by
      rw [ModuleCat.hom_comp]
      exact ((ModuleCat.epi_iff_surjective ((pageComplex F r).homologyπ pq)).1 inferInstance).comp
        (toCycles_surjective F r pq)))).toModuleIso.symm

/-- The isomorphism from the homology of `E_r` to `E_(r+1)` carries the homology class of an element
of `Z_(r+1)` to its class. -/
theorem pageIso_hom_apply (r : ℤ) (pq : ℤ × ℤ) (w : cyclesAt F (r + 1) pq) :
    (pageIso F r pq).hom.hom ((toCycles F r pq ≫ (pageComplex F r).homologyπ pq).hom w) =
      (classAt F (le_refl (r + 1)) pq).hom w := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  rfl

/-- The pages of a filtered cochain complex, with the differentials `pageDifferential`, form a
spectral sequence in Mathlib's sense, starting at `E_1`. -/
noncomputable def spectralSequence : CohomologicalSpectralSequence (ModuleCat.{v} R) 1 where
  page r _ := pageComplex F r
  iso r _ pq h _ := pageIso F r pq ≪≫ eqToIso (by rw [h])

/-- A boundary of filtration degree `p` lies in `Z_s^p` for every `s`. -/
theorem boundary_mem_cyclesAt (s : ℤ) (pq : ℤ × ℤ) {a : K.X (pq.1 + pq.2 - 1)}
    (ha : (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom a ∈ F.piece pq.1 (pq.1 + pq.2)) :
    (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom a ∈ cyclesAt F s pq := by
  refine (mem_cycles_iff _ _ _ rfl _).2 ⟨ha, ?_⟩
  rw [show (K.d (pq.1 + pq.2) (pq.1 + pq.2 + 1)).hom
    ((K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom a) = 0 from LinearMap.congr_fun (d_hom_comp _ _ _) a]
  exact zero_mem _

/-- An element of a page survives to an element of a later page exactly when the two are the classes
of one element of `Z_s`, where `s` is the index of the later page. -/
theorem mem_pageRel_iff (pq : ℤ × ℤ) (k : ℕ) (r s : ℤ) (h₁ : 1 ≤ r) (h₂ : s = r + k)
    (x : (pageComplex F r).X pq) (y : (pageComplex F s).X pq) :
    (x, y) ∈ (spectralSequence F).pageRel pq k r s h₁ h₂ ↔
      ∃ w, (classAt F (by omega : r ≤ s) pq).hom w = x ∧ (classAt F (le_refl s) pq).hom w = y := by
  induction k generalizing r with
  | zero =>
    obtain rfl : s = r := by omega
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      exact ⟨w, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
    · rintro ⟨w, rfl, rfl⟩
      exact ⟨(classAt F (le_refl s) pq).hom w, rfl⟩
  | succ k ih =>
    constructor
    · rintro ⟨y₁, ⟨c, hc⟩, h⟩
      obtain ⟨w₁, rfl⟩ := toCycles_surjective F r pq c
      obtain ⟨w₂, hw₂, rfl⟩ := (ih (r + 1) (by omega) (by push_cast at h₂; omega) _).1 h
      obtain rfl : (classAt F (by omega : r ≤ r + 1) pq).hom w₁ = x :=
        (iCycles_toCycles F r pq w₁).symm.trans (congrArg Prod.fst hc)
      have h₃ : (classAt F (by omega : r + 1 ≤ s) pq).hom w₂ =
          (classAt F (le_refl (r + 1)) pq).hom w₁ :=
        hw₂.trans ((congrArg Prod.snd hc).symm.trans (pageIso_hom_apply F r pq w₁))
      rw [classAt_eq_iff, mem_boundaries_iff _ _ _ _ _ (s := pq.1 + r + 1) (t := pq.1 - r)
        (by ring) (by ring)] at h₃
      obtain ⟨u, a, hu, hdu, ha, hda, hsum⟩ := h₃
      refine ⟨⟨_, sub_mem w₂.2 (boundary_mem_cyclesAt F s pq hda)⟩,
        (classAt_eq_iff F _ _ pq _ w₁).2 ?_, (classAt_eq_iff F _ _ pq _ w₂).2 ?_⟩
      · rw [mem_boundaries_iff _ _ _ _ _ rfl rfl]
        exact ⟨u, 0, hu, F.anti (by omega) _ hdu, zero_mem _, by simp, by
          rw [map_zero, add_zero, sub_right_comm, ← hsum, add_sub_cancel_right]⟩
      · rw [mem_boundaries_iff _ _ _ _ _ rfl rfl]
        exact ⟨0, -a, zero_mem _, by simp, neg_mem (F.anti (by omega) _ ha), by
          rw [map_neg]; exact neg_mem hda, by
          rw [map_neg, zero_add]; exact (sub_sub_cancel_left _ _).symm⟩
    · rintro ⟨w, rfl, rfl⟩
      have hw : (w : K.X (pq.1 + pq.2)) ∈ cyclesAt F (r + 1) pq :=
        ⟨w.2.1, F.anti (by omega) _ w.2.2⟩
      exact ⟨(classAt F (le_refl (r + 1)) pq).hom ⟨w, hw⟩, ⟨(toCycles F r pq).hom ⟨w, hw⟩,
        Prod.ext (iCycles_toCycles F r pq _) (pageIso_hom_apply F r pq _)⟩,
        (ih (r + 1) (by omega) (by push_cast at h₂; omega) _).2 ⟨w, rfl, rfl⟩⟩

/-- An element of the page `E_1` lies in `Z^∞` exactly when it is the class of an element of `Z_r`
for every `r ≥ 1`. -/
theorem mem_infCycles_iff (pq : ℤ × ℤ) (x : (pageComplex F 1).X pq) :
    x ∈ (spectralSequence F).infCycles pq ↔
      ∀ k : ℕ, ∃ w, (classAt F (by omega : (1 : ℤ) ≤ 1 + k) pq).hom w = x := by
  refine (Submodule.mem_iInf ((spectralSequence F).cyclesSubmodule pq)).trans
    (forall_congr' fun k => ⟨?_, ?_⟩)
  · rintro ⟨⟨x', y⟩, hxy, rfl⟩
    obtain ⟨w, hw, -⟩ := (mem_pageRel_iff F pq k 1 (1 + k) le_rfl rfl x' y).1 hxy
    exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    exact ⟨(_, _), (mem_pageRel_iff F pq k 1 (1 + k) le_rfl rfl _ _).2 ⟨w, rfl, rfl⟩, rfl⟩

/-- An element of the page `E_1` lies in `B^∞` exactly when it is the class of a boundary `d a` of
filtration degree `p`, for an element `a` of some step of the filtration. -/
theorem mem_supBoundaries_iff (pq : ℤ × ℤ) (x : (pageComplex F 1).X pq) :
    x ∈ (spectralSequence F).supBoundaries pq ↔
      ∃ k : ℕ, ∃ a ∈ F.piece (pq.1 - k) (pq.1 + pq.2 - 1),
        ∃ h : (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom a ∈ F.piece pq.1 (pq.1 + pq.2),
          (classAt F (le_refl 1) pq).hom ⟨_, boundary_mem_cyclesAt F 1 pq h⟩ = x := by
  have key : ∀ (k : ℕ) x, x ∈ (spectralSequence F).boundariesSubmodule pq k ↔
      ∃ a ∈ F.piece (pq.1 - k) (pq.1 + pq.2 - 1),
        ∃ h : (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom a ∈ F.piece pq.1 (pq.1 + pq.2),
          (classAt F (le_refl 1) pq).hom ⟨_, boundary_mem_cyclesAt F 1 pq h⟩ = x := by
    intro k x
    refine (mem_pageRel_iff F pq k 1 (1 + k) le_rfl rfl x 0).trans ⟨?_, ?_⟩
    · rintro ⟨w, rfl, hw⟩
      obtain ⟨u, a, hu, hdu, ha, hda, hw⟩ := (mem_boundaries_iff _ _ _ _ _ rfl
        (by ring : pq.1 - k = pq.1 - (1 + k) + 1) _).1 ((page_mk_eq_zero_iff _ _ _ _ _ _ _ _).1 hw)
      have hw : u + (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom a = (w : K.X (pq.1 + pq.2)) := hw
      refine ⟨a, ha, hda, (classAt_eq_iff F _ _ pq _ w).2 ?_⟩
      rw [mem_boundaries_iff _ _ _ _ _ rfl rfl]
      exact ⟨-u, 0, neg_mem hu, by rw [map_neg]; exact neg_mem (F.anti (by omega) _ hdu),
        zero_mem _, by simp, by
          rw [map_zero, add_zero, ← hw]; exact (sub_add_cancel_right _ _).symm⟩
    · rintro ⟨a, ha, hda, rfl⟩
      refine ⟨⟨_, boundary_mem_cyclesAt F (1 + k) pq hda⟩, rfl,
        (page_mk_eq_zero_iff _ _ _ _ _ _ _ _).2 ?_⟩
      exact (mem_boundaries_iff _ _ _ _ _ rfl (by ring : pq.1 - k = pq.1 - (1 + k) + 1) _).2
        ⟨0, a, zero_mem _, by simp, ha, hda, zero_add _⟩
  have hmono : Monotone ((spectralSequence F).boundariesSubmodule pq) := by
    intro k l hkl x hx
    obtain ⟨a, ha, hda, h⟩ := (key k x).1 hx
    exact (key l x).2 ⟨a, F.anti (by omega) _ ha, hda, h⟩
  exact (Submodule.mem_iSup_of_directed _ hmono.directed_le).trans (exists_congr fun k => key k x)

/-- The numerator of the limit term of a filtered cochain complex at the index `(p, q)`. -/
abbrev limitCyclesAt (pq : ℤ × ℤ) : Submodule R (K.X (pq.1 + pq.2)) :=
  ⨅ r : ℕ, (cyclesAt F r pq ⊔ F.piece (pq.1 + 1) (pq.1 + pq.2))

variable (hd : ∀ p i j, F.piece p i ≤ (F.piece p j).comap (K.d i j).hom)

include hd in
/-- The numerator of the limit term lies in `Z_1`. -/
theorem limitCyclesAt_le (pq : ℤ × ℤ) : limitCyclesAt F pq ≤ cyclesAt F 1 pq :=
  (iInf_le _ 1).trans (sup_le le_rfl fun _ hu => ⟨F.anti (by omega) _ hu, hd _ _ _ hu⟩)

include hd in
/-- An element of the numerator of the limit term has a class in the page `E_1` that survives to
every page. -/
theorem classAt_mem_infCycles (pq : ℤ × ℤ) (x : limitCyclesAt F pq) :
    (classAt F (le_refl 1) pq).hom (Submodule.inclusion (limitCyclesAt_le F hd pq) x) ∈
      (spectralSequence F).infCycles pq := by
  refine (mem_infCycles_iff F pq _).2 fun k => ?_
  obtain ⟨w, hw, u, hu, hx⟩ := Submodule.mem_sup.1 ((Submodule.mem_iInf _).1 x.2 (1 + k))
  refine ⟨⟨w, by exact_mod_cast hw⟩, (classAt_eq_iff F _ (le_refl 1) pq _ _).2
    ((mem_boundaries_iff _ _ _ _ _ rfl rfl _).2
      ⟨-u, 0, neg_mem hu, ?_, zero_mem _, by simp, ?_⟩)⟩
  · exact hd _ _ _ (neg_mem hu)
  · rw [map_zero, add_zero]
    change -u = w - (x : K.X (pq.1 + pq.2))
    rw [← hx]
    exact (sub_add_cancel_left w u).symm

/-- The class in `E_∞ = Z^∞/B^∞` of an element of the numerator of the limit term. -/
noncomputable def limitClass (pq : ℤ × ℤ) :
    ↥(limitCyclesAt F pq) →ₗ[R] (spectralSequence F).eInfty pq :=
  Submodule.mkQ _ ∘ₗ LinearMap.codRestrict ((spectralSequence F).infCycles pq)
    ((classAt F (le_refl 1) pq).hom ∘ₗ Submodule.inclusion (limitCyclesAt_le F hd pq))
    (classAt_mem_infCycles F hd pq)

/-- An element of the numerator of the limit term has class zero in `E_∞ = Z^∞/B^∞` exactly when it
lies in the denominator. -/
theorem limitClass_eq_zero_iff (pq : ℤ × ℤ) (x : ↥(limitCyclesAt F pq)) :
    limitClass F hd pq x = 0 ↔
      (x : K.X (pq.1 + pq.2)) ∈
        (⨆ r : ℕ, (cycles (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom (F.piece · (pq.1 + pq.2 - 1))
          (F.piece · (pq.1 + pq.2)) (r - 1) (pq.1 - r + 1)).map
            (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom) ⊔ F.piece (pq.1 + 1) (pq.1 + pq.2) := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ((mem_supBoundaries_iff F pq _).trans ?_)
  constructor
  · rintro ⟨k, a, ha, hda, h⟩
    obtain ⟨u, a', hu, -, ha', hda', hx⟩ := (mem_boundaries_iff _ _ _ _ _ rfl rfl _).1
      ((classAt_eq_iff F (le_refl 1) (le_refl 1) pq _ _).1 h)
    have hx : (x : K.X (pq.1 + pq.2)) =
        (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom (a - a') + -u := by
      rw [map_sub, ← sub_eq_add_neg, sub_sub, add_comm _ u, hx]
      exact (sub_sub_cancel _ _).symm
    rw [hx]
    refine Submodule.add_mem_sup (Submodule.mem_iSup_of_mem (k + 1)
      ⟨a - a', (mem_cycles_iff _ _ _ (s := pq.1) (by push_cast; ring) _).2 ⟨sub_mem
        (F.anti (by push_cast; omega) _ ha) (F.anti (by push_cast; omega) _ ha'), ?_⟩, rfl⟩)
      (neg_mem hu)
    rw [map_sub]
    exact sub_mem hda hda'
  · intro h
    obtain ⟨v, hv, u, hu, hx⟩ := Submodule.mem_sup.1 h
    have hmono : Monotone fun r : ℕ => (cycles (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom
        (F.piece · (pq.1 + pq.2 - 1)) (F.piece · (pq.1 + pq.2)) (r - 1) (pq.1 - r + 1)).map
          (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom := fun r s hrs =>
      Submodule.map_mono fun a ha => ⟨F.anti (by omega) _ ha.1, F.anti (by omega) _ ha.2⟩
    obtain ⟨k, a, ha, rfl⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 hv
    have ha := (mem_cycles_iff _ _ _ (s := pq.1) (by ring) a).1 ha
    refine ⟨k, a, F.anti (by omega) _ ha.1, ha.2, (classAt_eq_iff F _ (le_refl 1) pq _ _).2
      ((mem_boundaries_iff _ _ _ _ _ rfl rfl _).2
        ⟨-u, 0, neg_mem hu, hd _ _ _ (neg_mem hu), zero_mem _, by simp, ?_⟩)⟩
    rw [map_zero, add_zero]
    refine Eq.trans ?_ (congrArg (_ - ·) hx)
    exact (sub_add_cancel_left _ u).symm

/-- **The limit term is `E_∞`.**  For every filtered cochain complex the limit term is the term
`E_∞ = Z^∞/B^∞` of the spectral sequence formed by the pages, an element of the middle module having
corresponding classes.  Nothing is asked of the ends of the filtration. -/
theorem exists_pageInfty_equiv_eInfty (pq : ℤ × ℤ) :
    ∃ e : pageInfty (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom
        (K.d (pq.1 + pq.2) (pq.1 + pq.2 + 1)).hom (F.piece · (pq.1 + pq.2 - 1))
        (F.piece · (pq.1 + pq.2)) (F.piece · (pq.1 + pq.2 + 1)) pq.1 ≃ₗ[R]
        (spectralSequence F).eInfty pq,
      ∀ x, e (Submodule.Quotient.mk x) = limitClass F hd pq x := by
  refine ⟨(Submodule.quotEquivOfEq _ _ (Submodule.ext fun x =>
    (limitClass_eq_zero_iff F hd pq x).symm)).trans
      ((limitClass F hd pq).quotKerEquivOfSurjective fun y => ?_), fun _ => rfl⟩
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine ⟨⟨x, (Submodule.mem_iInf _).2 fun r => ?_⟩, rfl⟩
  obtain ⟨w, hw⟩ := (mem_infCycles_iff F pq _).1 hy r
  obtain ⟨u, a, hu, -, -, hda, hwx⟩ := (mem_boundaries_iff _ _ _ _ _ rfl rfl _).1
    ((classAt_eq_iff F _ (le_refl 1) pq w x).1 hw)
  have hx : (x : K.X (pq.1 + pq.2)) =
      ((w : K.X (pq.1 + pq.2)) - (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom a) + -u := by
    rw [← sub_eq_add_neg, sub_sub, add_comm _ u, hwx]
    exact (sub_sub_cancel _ _).symm
  rw [hx]
  exact Submodule.add_mem_sup (sub_mem ⟨w.2.1, F.anti (by omega) _ w.2.2⟩
    (boundary_mem_cyclesAt F r pq hda)) (neg_mem hu)

/-- Convergence read with `E_∞ = Z^∞/B^∞`: a filtered cochain complex converges in every degree
exactly when each term `E_∞^{p,q}` of the spectral sequence formed by the pages is the `p`-th graded
piece of the homology in degree `p + q`, the classes of one element corresponding. -/
theorem converges_iff_eInfty :
    (∀ n, Converges (K.d (n - 1) n).hom (K.d n (n + 1)).hom (F.piece · (n - 1)) (F.piece · n)
        (F.piece · (n + 1))) ↔
      ∀ pq : ℤ × ℤ, ∃ e : (spectralSequence F).eInfty pq ≃ₗ[R]
          grHomology (K.d (pq.1 + pq.2 - 1) (pq.1 + pq.2)).hom
            (K.d (pq.1 + pq.2) (pq.1 + pq.2 + 1)).hom (F.piece · (pq.1 + pq.2)) pq.1,
        ∀ (x : ↥(limitCyclesAt F pq)) (y : ↥(F.piece pq.1 (pq.1 + pq.2) ⊓
          LinearMap.ker (K.d (pq.1 + pq.2) (pq.1 + pq.2 + 1)).hom)),
          (x : K.X (pq.1 + pq.2)) = y → e (limitClass F hd pq x) = Submodule.Quotient.mk y := by
  constructor
  · intro h pq
    obtain ⟨e₁, he₁⟩ := exists_pageInfty_equiv_eInfty F hd pq
    obtain ⟨e, he⟩ := (h (pq.1 + pq.2)).2 pq.1
    exact ⟨e₁.symm.trans e, fun x y hxy => by
      rw [← he₁, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      exact he x y hxy⟩
  · intro h n
    refine ⟨⟨d_hom_comp _ _ _, fun p => F.anti (by omega) _, fun p => F.anti (by omega) _,
      fun p => F.anti (by omega) _, fun p => hd p _ _, fun p => hd p _ _⟩, fun p => ?_⟩
    obtain ⟨q, rfl⟩ : ∃ q, n = p + q := ⟨n - p, by ring⟩
    obtain ⟨e₁, he₁⟩ := exists_pageInfty_equiv_eInfty F hd (p, q)
    obtain ⟨e, he⟩ := h (p, q)
    exact ⟨e₁.trans e, fun x y hxy => by
      rw [LinearEquiv.trans_apply, he₁]
      exact he x y hxy⟩

end Cochain

section Unbounded

open CategoryTheory

/-- The identity of the integers as a cochain complex in the degrees `0` and `1`. -/
def identityComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d i j := if i = 0 ∧ j = 1 then 𝟙 _ else 0
  shape i j h := if_neg (by rintro ⟨rfl, rfl⟩; exact h rfl)
  d_comp_d' i j k _ _ := by
    by_cases h : i = 0 ∧ j = 1
    · rw [if_neg (show ¬ (j = 0 ∧ k = 1) by omega), Limits.comp_zero]
    · rw [if_neg h, Limits.zero_comp]

/-- The filtration `ℤ ⊇ 3ℤ ⊇ 0` in degree `0` and the powers of two in degree `1`. -/
def twoAdicFiltration : GradedModule.DecreasingFiltration ℤ (fun n => identityComplex.X n) where
  piece p n := if n = 0 then (if p ≤ 0 then ⊤ else if p ≤ 1 then Ideal.span {(3 : ℤ)} else ⊥ :
      Ideal ℤ) else (if n = 1 then Ideal.span {(2 : ℤ) ^ (p - 1).toNat} else ⊥ : Ideal ℤ)
  anti p q h n := by
    change ((if n = 0 then _ else _) : Ideal ℤ) ≤ ((if n = 0 then _ else _) : Ideal ℤ)
    by_cases h0 : n = 0
    · rw [if_pos h0, if_pos h0]
      by_cases hp : p ≤ 0
      · rw [if_pos hp]
        exact le_top
      · rw [if_neg hp, if_neg (show ¬ q ≤ 0 by omega)]
        by_cases hp1 : p ≤ 1
        · rw [if_pos hp1]
          split_ifs
          exacts [le_rfl, bot_le]
        · rw [if_neg hp1, if_neg (show ¬ q ≤ 1 by omega)]
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : n = 1
      · rw [if_pos h1, if_pos h1, Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow 2 (by omega)
      · rw [if_neg h1, if_neg h1]

/-- The steps of the filtration in degree `1` are generated by the powers of two. -/
theorem mem_twoAdicFiltration_one {p z : ℤ} :
    z ∈ (twoAdicFiltration.piece p (0 + 0 + 1) : Ideal ℤ) ↔ 2 ^ (p - 1).toNat ∣ z :=
  Ideal.mem_span_singleton

/-- The denominators of the pages of this filtration at the index `(0, 0)`. -/
theorem mem_boundariesAt_twoAdicFiltration {r z : ℤ} :
    z ∈ (boundariesAt twoAdicFiltration r (0, 0) : Ideal ℤ) ↔ 3 ∣ z ∧ 2 ^ (r - 1).toNat ∣ z := by
  refine (mem_boundaries_iff _ _ _ _ _ (s := r) (t := 0 - r + 1) (by simp) rfl z).trans ?_
  constructor
  · rintro ⟨u, a, hu, hdu, -, -, rfl⟩
    exact ⟨(Ideal.mem_span_singleton.1 hu).add (dvd_zero 3),
      (mem_twoAdicFiltration_one.1 hdu).add (dvd_zero _)⟩
  · rintro ⟨h3, h2⟩
    have h0 : (identityComplex.d (0 + 0 - 1) (0 + 0)).hom 0 = 0 := map_zero _
    exact ⟨z, 0, Ideal.mem_span_singleton.2 h3, mem_twoAdicFiltration_one.2 h2, zero_mem _,
      (congrArg (· ∈ (⊤ : Ideal ℤ)) h0).mpr (zero_mem _), (congrArg (z + ·) h0).trans (add_zero z)⟩

/-- The identity of the integers respects this filtration. -/
theorem twoAdicFiltration_le_comap (p i j : ℤ) : twoAdicFiltration.piece p i ≤
    (twoAdicFiltration.piece p j).comap (identityComplex.d i j).hom := by
  by_cases h : i = 0 ∧ j = 1
  · obtain ⟨rfl, rfl⟩ := h
    intro z hz
    refine mem_twoAdicFiltration_one.2 ?_
    by_cases hp : p ≤ 1
    · rw [show (p - 1).toNat = 0 by omega, pow_zero]
      exact one_dvd _
    · have hz : z ∈ ((if p ≤ 0 then ⊤ else
          if p ≤ 1 then Ideal.span {(3 : ℤ)} else ⊥) : Ideal ℤ) := hz
      rw [if_neg (by omega), if_neg hp] at hz
      have hz : (z : ℤ) = 0 := (Submodule.mem_bot ℤ).1 hz
      exact hz ▸ dvd_zero _
  · intro z _
    rw [show identityComplex.d i j = 0 from if_neg h]
    exact Submodule.zero_mem (twoAdicFiltration.piece p j)

/-- Only zero lies in `Z_r^0` for every `r`: no other integer is divisible by all powers of two. -/
theorem iInf_cyclesAt_twoAdicFiltration :
    (⨅ r : ℕ, cyclesAt twoAdicFiltration r (0, 0)) = ⊥ := by
  refine eq_bot_iff.2 fun z hz => (Submodule.mem_bot ℤ).2 ?_
  by_contra h0
  have h1 : (2 : ℤ) ^ (Int.natAbs z) ∣ z := by
    simpa using mem_twoAdicFiltration_one.1 ((Submodule.mem_iInf _).1 hz (Int.natAbs z + 1)).2
  exact absurd Nat.lt_two_pow_self (not_lt.2 (Nat.le_of_dvd (Int.natAbs_pos.2 h0)
    (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 h1)))

/-- The class of `1` modulo three survives to every page, since it is the class of `4^k` for every
`k`, and is not zero in `E_∞ = Z^∞/B^∞`. -/
theorem eInfty_twoAdicFiltration_nontrivial :
    Nontrivial ((spectralSequence twoAdicFiltration).eInfty (0, 0)) := by
  have h1 : (1 : ℤ) ∈ cyclesAt twoAdicFiltration 1 (0, 0) :=
    ⟨Submodule.mem_top (R := ℤ) (M := ℤ), mem_twoAdicFiltration_one.2 (one_dvd _)⟩
  have h2 : (classAt twoAdicFiltration (le_refl 1) (0, 0)).hom ⟨(1 : ℤ), h1⟩ ∈
      (spectralSequence twoAdicFiltration).infCycles (0, 0) := by
    refine (mem_infCycles_iff _ _ _).2 fun k => ⟨⟨(4 : ℤ) ^ k, ?_⟩, ?_⟩
    · refine ⟨Submodule.mem_top (R := ℤ) (M := ℤ), mem_twoAdicFiltration_one.2 ?_⟩
      rw [show (((0, 0) : ℤ × ℤ).1 + (1 + (k : ℤ)) - 1).toNat = k by simp]
      exact pow_dvd_pow_of_dvd (by norm_num) k
    · have h : (3 : ℤ) ∣ 4 ^ k - 1 := by simpa using sub_dvd_pow_sub_pow (4 : ℤ) 1 k
      exact (classAt_eq_iff _ _ _ _ _ _).2
        (mem_boundariesAt_twoAdicFiltration.2 ⟨h, one_dvd _⟩)
  refine ⟨Submodule.Quotient.mk ⟨_, h2⟩, 0, fun h => ?_⟩
  obtain ⟨k, a, -, ha, h⟩ := (mem_supBoundaries_iff _ _ _).1 ((Submodule.Quotient.mk_eq_zero
    (((spectralSequence twoAdicFiltration).supBoundaries (0, 0)).comap
      ((spectralSequence twoAdicFiltration).infCycles (0, 0)).subtype)).1 h)
  have h3 : (3 : ℤ) ∣ 0 - 1 := (mem_boundariesAt_twoAdicFiltration.1 ((classAt_eq_iff
    twoAdicFiltration (le_refl 1) (le_refl 1) (0, 0) ⟨_, boundary_mem_cyclesAt _ 1 (0, 0) ha⟩
      ⟨(1 : ℤ), h1⟩).1 h)).1
  exact absurd h3 (by decide)

/-- A filtration that never reaches zero.  Filter the integers in degree `0` by `ℤ ⊇ 3ℤ ⊇ 0` and in
degree `1` by the powers of two, the differential being the identity.  The limit term at `(0, 0)` is
not zero, although only zero lies in `Z_r^0` for every `r`. -/
theorem pageInfty_twoAdicFiltration_nontrivial :
    Nontrivial (pageInfty (identityComplex.d (0 + 0 - 1) (0 + 0)).hom
      (identityComplex.d (0 + 0) (0 + 0 + 1)).hom (twoAdicFiltration.piece · (0 + 0 - 1))
      (twoAdicFiltration.piece · (0 + 0)) (twoAdicFiltration.piece · (0 + 0 + 1)) 0) := by
  obtain ⟨e, -⟩ := exists_pageInfty_equiv_eInfty twoAdicFiltration twoAdicFiltration_le_comap (0, 0)
  have := eInfty_twoAdicFiltration_nontrivial
  exact e.toEquiv.nontrivial

/-- The spectral sequence of this filtration does not converge: the homology vanishes in degree `0`,
and the limit term at `(0, 0)` does not. -/
theorem not_converges_twoAdicFiltration :
    ¬ Converges (identityComplex.d (0 + 0 - 1) (0 + 0)).hom
      (identityComplex.d (0 + 0) (0 + 0 + 1)).hom (twoAdicFiltration.piece · (0 + 0 - 1))
      (twoAdicFiltration.piece · (0 + 0)) (twoAdicFiltration.piece · (0 + 0 + 1)) := by
  intro h
  obtain ⟨e, -⟩ := h.2 0
  have h1 := pageInfty_twoAdicFiltration_nontrivial
  have h2 : Subsingleton (grHomology (identityComplex.d (0 + 0 - 1) (0 + 0)).hom
      (identityComplex.d (0 + 0) (0 + 0 + 1)).hom (twoAdicFiltration.piece · (0 + 0)) 0) := by
    refine Submodule.subsingleton_subquotient_of_le fun z hz => ?_
    have h3 : z = 0 := hz.2
    rw [h3]
    exact zero_mem _
  exact not_subsingleton _ e.toEquiv.subsingleton

end Unbounded

section Model

/-- The differential of the model: the endomorphism `(x, y) ↦ (0, x)` of the rational plane. -/
def shiftMap : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ :=
  LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ

/-- The value of the differential of the model. -/
theorem shiftMap_apply (z : ℚ × ℚ) : shiftMap z = (0, z.1) := rfl

/-- The differential of the model squares to zero. -/
theorem shiftMap_comp_shiftMap : shiftMap ∘ₗ shiftMap = 0 := by
  ext <;> simp [shiftMap]

/-- The filtration of the model, with a step of length `k`: the whole plane in degrees `p ≤ 0`,
the second coordinate axis in degrees `1, …, k`, and zero above `k` (for `k ≥ 0`). -/
def stepFiltration (k p : ℤ) : Submodule ℚ (ℚ × ℚ) where
  carrier := {z | (0 < p → z.1 = 0) ∧ (k < p → z.2 = 0)}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨fun h => by simp [ha1 h, hb1 h], fun h => by simp [ha2 h, hb2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    exact ⟨fun h => by simp [ha1 h], fun h => by simp [ha2 h]⟩

/-- Membership in a term of the filtration of the model. -/
theorem mem_stepFiltration {k p : ℤ} {z : ℚ × ℚ} :
    z ∈ stepFiltration k p ↔ (0 < p → z.1 = 0) ∧ (k < p → z.2 = 0) := Iff.rfl

/-- The filtration of the model decreases. -/
theorem stepFiltration_antitone (k : ℤ) : Antitone (stepFiltration k) := by
  intro p q hpq z hz
  exact ⟨fun h => hz.1 (lt_of_lt_of_le h hpq), fun h => hz.2 (lt_of_lt_of_le h hpq)⟩

/-- The differential of the model is the map of the same name in
`Canon.Lemmas.Homology.StepFiltration`. -/
theorem shiftMap_eq : shiftMap = FilteredComplex.shiftMap := rfl

/-- The filtration of the model is the one of the same name in
`Canon.Lemmas.Homology.StepFiltration`. -/
theorem stepFiltration_eq : stepFiltration = FilteredComplex.stepFiltration := rfl

/-- Membership in `Z_r^p` of the model, spelled out in coordinates. -/
theorem mem_cycles_step {k r p : ℤ} {z : ℚ × ℚ} :
    z ∈ cycles shiftMap (stepFiltration k) (stepFiltration k) r p ↔
      ((0 < p → z.1 = 0) ∧ (k < p → z.2 = 0)) ∧ (k < p + r → z.1 = 0) := by
  rw [mem_cycles_iff shiftMap (stepFiltration k) (stepFiltration k) rfl, mem_stepFiltration,
    mem_stepFiltration, shiftMap_apply]
  simp

/-- Membership in the denominator of `E_r^p` of the model, spelled out in coordinates. -/
theorem mem_boundaries_step {k r p : ℤ} {z : ℚ × ℚ} :
    z ∈ boundaries shiftMap shiftMap (stepFiltration k) (stepFiltration k) (stepFiltration k) r p ↔
      ∃ u a : ℚ × ℚ, ((0 < p + 1 → u.1 = 0) ∧ (k < p + 1 → u.2 = 0)) ∧ (k < p + r → u.1 = 0) ∧
        ((0 < p - r + 1 → a.1 = 0) ∧ (k < p - r + 1 → a.2 = 0)) ∧ (k < p → a.1 = 0) ∧
        u + (0, a.1) = z := by
  rw [mem_boundaries_iff shiftMap shiftMap (stepFiltration k) (stepFiltration k)
    (stepFiltration k) rfl rfl]
  simp only [mem_stepFiltration, shiftMap_apply]
  simp

/-- In the model with a step of length `k ≥ 1`, the term `E_r^0` is a line for `r ≤ k`. -/
theorem page_step_zero {k r : ℤ} (hk : 1 ≤ k) (hr : r ≤ k) :
    Nonempty (page shiftMap shiftMap (stepFiltration k) (stepFiltration k) (stepFiltration k)
      r 0 ≃ₗ[ℚ] ℚ) := by
  refine Submodule.nonempty_subquotient_linearEquiv (LinearMap.fst ℚ ℚ ℚ) (LinearMap.inl ℚ ℚ ℚ)
    ?_ ?_ ?_ ?_
  · intro a
    rw [mem_cycles_step]
    refine ⟨⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (by omega)⟩, fun h => ?_⟩
    omega
  · intro a
    rfl
  · intro w hw
    obtain ⟨u, a, hu, -, -, -, rfl⟩ := mem_boundaries_step.1 hw
    have := hu.1 (by omega)
    simp [this]
  · intro w _
    rw [mem_boundaries_step]
    refine ⟨(0, w.2), 0, ⟨fun _ => rfl, fun h => ?_⟩, fun _ => rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
      fun _ => rfl, ?_⟩
    · omega
    · ext <;> simp

/-- In the model with a step of length `k ≥ 1`, the term `E_r^k` is a line for `r ≤ k`. -/
theorem page_step_top {k r : ℤ} (hk : 1 ≤ k) (hr : r ≤ k) :
    Nonempty (page shiftMap shiftMap (stepFiltration k) (stepFiltration k) (stepFiltration k)
      r k ≃ₗ[ℚ] ℚ) := by
  refine Submodule.nonempty_subquotient_linearEquiv (LinearMap.snd ℚ ℚ ℚ) (LinearMap.inr ℚ ℚ ℚ)
    ?_ ?_ ?_ ?_
  · intro a
    rw [mem_cycles_step]
    exact ⟨⟨fun _ => rfl, fun h => absurd h (lt_irrefl k)⟩, fun _ => rfl⟩
  · intro a
    rfl
  · intro w hw
    obtain ⟨u, a, hu, -, ha, -, rfl⟩ := mem_boundaries_step.1 hw
    have h1 := hu.2 (by omega)
    have h2 := ha.1 (by omega)
    simp [h1, h2]
  · intro w hw
    rw [mem_boundaries_step]
    have hw1 := (mem_cycles_step.1 hw).1.1 (by omega)
    refine ⟨0, 0, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
      fun _ => rfl, ?_⟩
    ext <;> simp [hw1]

/-- In the model, the terms `E_r^0` and `E_r^k` vanish once `r > k`. -/
theorem page_step_zero_subsingleton {k r : ℤ} (hk : 1 ≤ k) (hr : k < r) :
    Subsingleton (page shiftMap shiftMap (stepFiltration k) (stepFiltration k) (stepFiltration k)
      r 0) := by
  refine Submodule.subsingleton_subquotient_of_le fun z hz => ?_
  have hz1 := (mem_cycles_step.1 hz).2 (by omega)
  rw [mem_boundaries_step]
  refine ⟨z, 0, ⟨fun _ => hz1, fun h => ?_⟩, fun _ => hz1, ⟨fun _ => rfl, fun _ => rfl⟩,
    fun _ => rfl, ?_⟩
  · omega
  · ext <;> simp

/-- In the model, the term `E_r^k` vanishes once `r > k`. -/
theorem page_step_top_subsingleton {k r : ℤ} (hk : 1 ≤ k) (hr : k < r) :
    Subsingleton (page shiftMap shiftMap (stepFiltration k) (stepFiltration k) (stepFiltration k)
      r k) := by
  refine Submodule.subsingleton_subquotient_of_le fun z hz => ?_
  have hz1 := (mem_cycles_step.1 hz).1.1 (by omega)
  rw [mem_boundaries_step]
  refine ⟨0, (z.2, 0), ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, ⟨fun h => ?_, fun _ => rfl⟩,
    fun h => absurd h (lt_irrefl k), ?_⟩
  · omega
  · ext <;> simp [hz1]

/-- In the model, every term away from the filtration degrees `0` and `k` vanishes. -/
theorem page_step_subsingleton {k r p : ℤ} (hk : 1 ≤ k) (hp0 : p ≠ 0) (hpk : p ≠ k) :
    Subsingleton (page shiftMap shiftMap (stepFiltration k) (stepFiltration k) (stepFiltration k)
      r p) := by
  refine Submodule.subsingleton_subquotient_of_le fun z hz => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cycles_step.1 hz
  rw [mem_boundaries_step]
  refine ⟨z, 0, ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, h3,
    ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, ?_⟩
  ext <;> simp

/-- In the model with a step of length `k ≥ 1`, the differential `d_k` from `E_k^0` to `E_k^k`
is bijective: it is the only differential of the spectral sequence that is not zero. -/
theorem pageDifferential_step_bijective {k : ℤ} (hk : 1 ≤ k) :
    Function.Bijective (pageDifferential shiftMap shiftMap shiftMap (stepFiltration k)
      (stepFiltration k) (stepFiltration k) (stepFiltration k) shiftMap_comp_shiftMap
      shiftMap_comp_shiftMap k 0) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [pageDifferential_mk, page_mk_eq_zero_iff, cyclesMap_coe, mem_boundaries_step] at hx
    obtain ⟨u, a, hu, -, ha, -, hsum⟩ := hx
    have h1 := hu.1 (by omega)
    have h2 := hu.2 (by omega)
    have h3 := ha.1 (by omega)
    have h4 : (z : ℚ × ℚ).1 = 0 := by
      have := congrArg Prod.snd hsum
      simp only [shiftMap_apply, Prod.snd_add] at this
      rw [← this, h2, h3, add_zero]
    rw [page_mk_eq_zero_iff, mem_boundaries_step]
    refine ⟨(z : ℚ × ℚ), 0, ⟨fun _ => h4, fun h => ?_⟩, fun _ => h4,
      ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, ?_⟩
    · omega
    · ext <;> simp
  · intro y
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hw1 := (mem_cycles_step.1 w.2).1.1 (by omega)
    have hz : ((w : ℚ × ℚ).2, (0 : ℚ)) ∈
        cycles shiftMap (stepFiltration k) (stepFiltration k) k 0 := by
      rw [mem_cycles_step]
      refine ⟨⟨fun h => absurd h (lt_irrefl 0), fun h => ?_⟩, fun h => ?_⟩ <;> omega
    refine ⟨Submodule.Quotient.mk ⟨_, hz⟩, ?_⟩
    rw [pageDifferential_mk]
    congr 1
    apply Subtype.ext
    rw [cyclesMap_coe, shiftMap_apply]
    ext
    · exact hw1.symm
    · rfl

/-- In the model with a step of length `2`, the differential `d_1` out of `E_1^0` is zero. -/
theorem pageDifferential_step_two_one :
    pageDifferential shiftMap shiftMap shiftMap (stepFiltration 2) (stepFiltration 2)
      (stepFiltration 2) (stepFiltration 2) shiftMap_comp_shiftMap shiftMap_comp_shiftMap 1 0
      = 0 := by
  have : Subsingleton (page shiftMap shiftMap (stepFiltration 2) (stepFiltration 2)
      (stepFiltration 2) 1 (0 + 1)) := page_step_subsingleton (by norm_num) (by norm_num)
    (by norm_num)
  exact LinearMap.ext fun x => Subsingleton.elim _ _

/-- A value of a differential: in the model with a step of length `1`, the differential `d_1`
sends the class of `(1, 0)` in `E_1^0` to the class of `(0, 1)` in `E_1^1`. -/
theorem pageDifferential_step_one_value
    (h1 : ((1 : ℚ), (0 : ℚ)) ∈ cycles shiftMap (stepFiltration 1) (stepFiltration 1) 1 0)
    (h2 : ((0 : ℚ), (1 : ℚ)) ∈ cycles shiftMap (stepFiltration 1) (stepFiltration 1) 1 (0 + 1)) :
    pageDifferential shiftMap shiftMap shiftMap (stepFiltration 1) (stepFiltration 1)
      (stepFiltration 1) (stepFiltration 1) shiftMap_comp_shiftMap shiftMap_comp_shiftMap 1 0
      (Submodule.Quotient.mk ⟨((1 : ℚ), (0 : ℚ)), h1⟩) =
      Submodule.Quotient.mk ⟨((0 : ℚ), (1 : ℚ)), h2⟩ := by
  rw [pageDifferential_mk]
  congr 1

/-- The two cycles used in `pageDifferential_step_one_value` are cycles, and the class of
`(0, 1)` is not zero: the value is a generator of the line `E_1^1`. -/
theorem pageDifferential_step_one_value_ne_zero :
    ∃ (h1 : ((1 : ℚ), (0 : ℚ)) ∈ cycles shiftMap (stepFiltration 1) (stepFiltration 1) 1 0),
      pageDifferential shiftMap shiftMap shiftMap (stepFiltration 1) (stepFiltration 1)
        (stepFiltration 1) (stepFiltration 1) shiftMap_comp_shiftMap shiftMap_comp_shiftMap 1 0
        (Submodule.Quotient.mk ⟨((1 : ℚ), (0 : ℚ)), h1⟩) ≠ 0 := by
  have h1 : ((1 : ℚ), (0 : ℚ)) ∈ cycles shiftMap (stepFiltration 1) (stepFiltration 1) 1 0 := by
    rw [mem_cycles_step]
    norm_num
  refine ⟨h1, fun h0 => ?_⟩
  rw [pageDifferential_mk, page_mk_eq_zero_iff, cyclesMap_coe, mem_boundaries_step] at h0
  obtain ⟨u, a, hu, -, ha, -, hsum⟩ := h0
  have e1 := hu.2 (by norm_num)
  have e2 := ha.1 (by norm_num)
  have e3 := congrArg Prod.snd hsum
  simp [shiftMap_apply, e1, e2] at e3

/-- In the model with a step of length `k`, every differential `d_r` with `r ≠ k` is zero, out
of every filtration degree: for `k ≥ 1` the differential `d_k` out of `E_k^0` is the only
differential of the spectral sequence that is not zero. -/
theorem pageDifferential_step_eq_zero {k r p : ℤ} (hr : r ≠ k) :
    pageDifferential shiftMap shiftMap shiftMap (stepFiltration k) (stepFiltration k)
      (stepFiltration k) (stepFiltration k) shiftMap_comp_shiftMap shiftMap_comp_shiftMap r p
      = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [pageDifferential_mk, LinearMap.zero_apply, page_mk_eq_zero_iff, cyclesMap_coe,
    shiftMap_apply, mem_boundaries_step]
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cycles_step.1 z.2
  rcases lt_trichotomy p 0 with hp | hp | hp
  · refine ⟨0, ((z : ℚ × ℚ).1, 0), ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
      ⟨fun h => ?_, fun _ => rfl⟩, h3, ?_⟩
    · omega
    · ext <;> simp
  · refine ⟨(0, (z : ℚ × ℚ).1), 0, ⟨fun _ => rfl, fun h => ?_⟩, fun _ => rfl,
      ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, ?_⟩
    · exact h3 (by omega)
    · ext <;> simp
  · refine ⟨0, 0, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
      fun _ => rfl, ?_⟩
    ext <;> simp [h1 hp]

end Model

section Limit

variable {R : Type*} [Ring R]
variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- With zero maps nothing happens: every term `E_r^p` is the graded piece `F^p / F^(p+1)`. -/
theorem page_of_zero (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B)
    (FC : ℤ → Submodule R C) (r p : ℤ) :
    Nonempty (page (0 : A →ₗ[R] B) (0 : B →ₗ[R] C) FA FB FC r p ≃ₗ[R]
      (↥(FB p) ⧸ (FB (p + 1)).submoduleOf (FB p))) := by
  refine Submodule.nonempty_subquotient_congr ?_ ?_
  · ext z
    rw [mem_cycles_iff (0 : B →ₗ[R] C) FB FC rfl]
    simp
  · ext z
    rw [mem_boundaries_iff (0 : A →ₗ[R] B) (0 : B →ₗ[R] C) FA FB FC rfl rfl]
    constructor
    · rintro ⟨u, a, hu, -, -, -, rfl⟩
      simpa using hu
    · intro hz
      exact ⟨z, 0, hz, by simp, zero_mem _, by simp, by simp⟩

/-- With zero maps the limit term is the graded piece `F^p / F^(p+1)` as well. -/
theorem pageInfty_of_zero (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B)
    (FC : ℤ → Submodule R C) (hB : Antitone FB) (p : ℤ) :
    Nonempty (pageInfty (0 : A →ₗ[R] B) (0 : B →ₗ[R] C) FA FB FC p ≃ₗ[R]
      (↥(FB p) ⧸ (FB (p + 1)).submoduleOf (FB p))) := by
  have key : ∀ r : ℕ, cycles (0 : B →ₗ[R] C) FB FC r p ⊔ FB (p + 1) = FB p := by
    intro r
    refine le_antisymm (sup_le inf_le_left (hB (by omega))) (le_sup_of_le_left fun z hz => ?_)
    exact (mem_cycles_iff (0 : B →ₗ[R] C) FB FC rfl z).2 ⟨hz, by simp⟩
  refine Submodule.nonempty_subquotient_congr ?_ ?_
  · simp only [key, ciInf_const]
  · simp

/-- With zero maps the homology is the middle module, and its graded piece is
`F^p / F^(p+1)`. -/
theorem grHomology_of_zero (FB : ℤ → Submodule R B) (p : ℤ) :
    Nonempty (grHomology (0 : A →ₗ[R] B) (0 : B →ₗ[R] C) FB p ≃ₗ[R]
      (↥(FB p) ⧸ (FB (p + 1)).submoduleOf (FB p))) := by
  refine Submodule.nonempty_subquotient_congr ?_ ?_
  · simp
  · simp

/-- With zero maps the spectral sequence converges, whatever the decreasing filtrations are. -/
theorem converges_of_zero (FA : ℤ → Submodule R A) (FB : ℤ → Submodule R B)
    (FC : ℤ → Submodule R C) (hA : Antitone FA) (hB : Antitone FB) (hC : Antitone FC) :
    Converges (0 : A →ₗ[R] B) (0 : B →ₗ[R] C) FA FB FC := by
  refine (converges_iff _ _ _ _ _).2 ⟨⟨by simp, hA, hB, hC, fun p => by simp, fun p => by simp⟩,
    fun p => ⟨?_, by simp⟩⟩
  have key : ∀ r : ℕ, cycles (0 : B →ₗ[R] C) FB FC r p =
      FB p ⊓ LinearMap.ker (0 : B →ₗ[R] C) := by
    intro r
    ext z
    rw [mem_cycles_iff (0 : B →ₗ[R] C) FB FC rfl]
    simp
  simp only [key, ciInf_const]

/-- The filtration of the model is exhaustive. -/
theorem iSup_stepFiltration (k : ℤ) : ⨆ t, stepFiltration k t = ⊤ := by
  refine eq_top_iff.2 (le_trans ?_ (le_iSup (stepFiltration k) (min k 0)))
  intro z _
  exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

/-- The filtration of the model reaches zero. -/
theorem stepFiltration_eq_bot (k : ℤ) : stepFiltration k (max k 0 + 1) = ⊥ := by
  refine eq_bot_iff.2 fun z hz => ?_
  have h1 := hz.1 (by omega)
  have h2 := hz.2 (by omega)
  rw [Submodule.mem_bot]
  ext <;> assumption

/-- The spectral sequence of the model converges. -/
theorem converges_step {k : ℤ} (hk : 0 ≤ k) :
    Converges shiftMap shiftMap (stepFiltration k) (stepFiltration k) (stepFiltration k) := by
  have hd : ∀ p : ℤ, stepFiltration k p ≤ (stepFiltration k p).comap shiftMap := fun p z hz =>
    FilteredComplex.shiftMap_mem_stepFiltration hk hz
  exact converges_of_exhaustive_of_bounded shiftMap shiftMap _ _ _ shiftMap_comp_shiftMap
    (stepFiltration_antitone k) (stepFiltration_antitone k) (stepFiltration_antitone k) hd hd
    (iSup_stepFiltration k) (stepFiltration_eq_bot k)

/-- The homology of the model vanishes, so all its graded pieces do. -/
theorem grHomology_step_subsingleton {k p : ℤ} :
    Subsingleton (grHomology shiftMap shiftMap (stepFiltration k) p) := by
  refine Submodule.subsingleton_subquotient_of_le fun z hz => ?_
  refine Submodule.mem_sup_right ⟨hz.1, (z.2, 0), ?_⟩
  have h : shiftMap z = 0 := hz.2
  rw [shiftMap_apply] at h
  have h1 : z.1 = 0 := by simpa using congrArg Prod.snd h
  rw [shiftMap_apply]
  ext
  · exact h1.symm
  · rfl

/-- The limit terms of the model vanish: its spectral sequence converges to zero. -/
theorem pageInfty_step_subsingleton {k p : ℤ} (hk : 0 ≤ k) :
    Subsingleton (pageInfty shiftMap shiftMap (stepFiltration k) (stepFiltration k)
      (stepFiltration k) p) := by
  obtain ⟨e, -⟩ := (converges_step hk).2 p
  have := grHomology_step_subsingleton (k := k) (p := p)
  exact e.toEquiv.subsingleton

/-- A limit term that is not zero: the plane with zero differential and the step of
length `1` has the line `F^0 / F^1` as limit term in degree `0`. -/
theorem pageInfty_zero_map_step :
    Nonempty (pageInfty (0 : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (0 : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (stepFiltration 1)
      (stepFiltration 1) (stepFiltration 1) 0 ≃ₗ[ℚ] ℚ) := by
  obtain ⟨e⟩ := pageInfty_of_zero (A := ℚ × ℚ) (C := ℚ × ℚ) (stepFiltration 1) (stepFiltration 1)
    (stepFiltration 1) (stepFiltration_antitone 1) 0
  obtain ⟨e'⟩ : Nonempty ((↥(stepFiltration 1 0) ⧸
      (stepFiltration 1 (0 + 1)).submoduleOf (stepFiltration 1 0)) ≃ₗ[ℚ] ℚ) := by
    refine Submodule.nonempty_subquotient_linearEquiv (LinearMap.fst ℚ ℚ ℚ)
      (LinearMap.inl ℚ ℚ ℚ) ?_ ?_ ?_ ?_
    · intro a
      exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (by norm_num)⟩
    · intro a
      rfl
    · intro w hw
      exact hw.1 (by norm_num)
    · intro w _
      exact ⟨fun _ => by simp, fun h => absurd h (by norm_num)⟩
  exact ⟨e.trans e'⟩

/-- The limit term of degree `0` of the plane with zero differential and the step of length
`1` is not zero. -/
theorem pageInfty_zero_map_nontrivial :
    Nontrivial (pageInfty (0 : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (0 : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (stepFiltration 1)
      (stepFiltration 1) (stepFiltration 1) 0) := by
  obtain ⟨e⟩ := pageInfty_zero_map_step
  exact e.toEquiv.nontrivial

/-- A graded piece of the homology that is not zero: the plane with zero differential and the
step of length `1` has the line `F^0 / F^1` as piece of degree `0`. -/
theorem grHomology_zero_map_step :
    Nonempty (grHomology (0 : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (0 : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (stepFiltration 1) 0
      ≃ₗ[ℚ] ℚ) := by
  refine Submodule.nonempty_subquotient_linearEquiv (LinearMap.fst ℚ ℚ ℚ)
    (LinearMap.inl ℚ ℚ ℚ) ?_ ?_ ?_ ?_
  · intro a
    exact ⟨⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (by norm_num)⟩, by simp⟩
  · intro a
    rfl
  · intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
    have h1 : u.1 = 0 := hu.1.1 (by norm_num)
    have h2 : v = 0 := by simpa using hv.2
    simp [h1, h2]
  · intro w _
    refine Submodule.mem_sup_left ⟨⟨fun _ => by simp, fun h => absurd h (by norm_num)⟩, by simp⟩

/-- The graded piece of degree `0` of the homology of the plane with zero differential and the
step of length `1` is not zero. -/
theorem grHomology_zero_map_nontrivial :
    Nontrivial (grHomology (0 : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (0 : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (stepFiltration 1)
      0) := by
  obtain ⟨e⟩ := grHomology_zero_map_step
  exact e.toEquiv.nontrivial

/-- The plane with zero differential and the step of length `1`: its spectral sequence
converges, and not to zero. -/
theorem converges_zero_map_step :
    Converges (0 : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (0 : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) (stepFiltration 1)
      (stepFiltration 1) (stepFiltration 1) :=
  converges_of_zero _ _ _ (stepFiltration_antitone 1) (stepFiltration_antitone 1)
    (stepFiltration_antitone 1)

/-- A filtered complex that lacks the property: a filtration that does not exhaust the source
spoils convergence.  Take the identity of `ℚ` followed by the zero map, with the source filtered
by zero, the middle term by `ℚ ⊇ 0` and the target by zero: the composite is zero, the
filtrations decrease and the maps respect them, but the limit term in degree `0` is `ℚ`, no
boundary being divided out, although the homology vanishes. -/
theorem not_converges_of_not_exhaustive :
    ¬ Converges (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (0 : ℚ →ₗ[ℚ] ℚ) (fun _ => ⊥)
      (fun p => if p ≤ 0 then ⊤ else ⊥) (fun _ => ⊥) := by
  intro h
  have h1 := ((converges_iff _ _ _ _ _).1 h).2 0
  have h2 : (1 : ℚ) ∈ (⨆ r : ℕ, (cycles (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (fun _ => ⊥)
      (fun p => if p ≤ 0 then ⊤ else ⊥) (r - 1) (0 - r + 1)).map (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) ⊔
        (if (0 : ℤ) + 1 ≤ 0 then ⊤ else ⊥) := by
    rw [h1.2]
    simp
  have h3 : (⨆ r : ℕ, (cycles (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (fun _ => ⊥)
      (fun p => if p ≤ 0 then ⊤ else ⊥) (r - 1) (0 - r + 1)).map
        (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) ≤ ⊥ := by
    refine iSup_le fun r => ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ((mem_cycles_iff (LinearMap.id : ℚ →ₗ[ℚ] ℚ) _ _ rfl a).1 ha).1
  have h4 := sup_le h3 (by simp : (if (0 : ℤ) + 1 ≤ 0 then (⊤ : Submodule ℚ ℚ) else ⊥) ≤ ⊥) h2
  simp at h4

/-- A filtration of the target that never reaches zero spoils convergence, even when the limit
term and the graded piece of the homology are isomorphic modules in every degree.  Take the
integers, filtered by `ℤ ⊇ 0`, and their reduction modulo two, the target being filtered by the
whole of `ZMod 2` in every degree.  Every integer is a cycle up to every filtration, so that the
limit term of degree `0` is `ℤ`; the cycles are the even integers, so that the graded piece of
degree `0` of the homology is `2ℤ`, which is isomorphic to `ℤ`.  But the class of `2` in the
limit term is twice the class of `1`, and the class of `2` in the graded piece is not twice
another class: no isomorphism carries the one to the other. -/
theorem not_converges_of_not_separated :
    (∀ p : ℤ, Nonempty (pageInfty (0 : ℤ →ₗ[ℤ] ℤ) (Int.castAddHom (ZMod 2)).toIntLinearMap
        (fun _ => ⊥) (fun p => if p ≤ 0 then ⊤ else ⊥) (fun _ => ⊤) p ≃ₗ[ℤ]
      grHomology (0 : ℤ →ₗ[ℤ] ℤ) (Int.castAddHom (ZMod 2)).toIntLinearMap
        (fun p => if p ≤ 0 then ⊤ else ⊥) p)) ∧
      ¬ Converges (0 : ℤ →ₗ[ℤ] ℤ) (Int.castAddHom (ZMod 2)).toIntLinearMap (fun _ => ⊥)
        (fun p => if p ≤ 0 then ⊤ else ⊥) (fun _ => ⊤) := by
  set d : ℤ →ₗ[ℤ] ZMod 2 := (Int.castAddHom (ZMod 2)).toIntLinearMap with hd
  set F : ℤ → Submodule ℤ ℤ := fun p => if p ≤ 0 then ⊤ else ⊥ with hF
  have hFle : ∀ p : ℤ, p ≤ 0 → F p = ⊤ := fun p hp => if_pos hp
  have hFgt : ∀ p : ℤ, 0 < p → F p = ⊥ := fun p hp => if_neg (not_le.2 hp)
  have hFsup : ∀ p : ℤ, F p ⊔ F (p + 1) = F p := by
    intro p
    rcases le_or_gt p 0 with hp | hp
    · rw [hFle p hp, top_sup_eq]
    · rw [hFgt p hp, hFgt (p + 1) (by omega), sup_bot_eq]
  have hcyc : ∀ p : ℤ, (⨅ r : ℕ, (cycles d F (fun _ => ⊤) r p ⊔ F (p + 1))) = F p := by
    intro p
    have h : ∀ r : ℕ, cycles d F (fun _ => ⊤) r p = F p := fun r => inf_eq_left.2 fun _ _ =>
      Submodule.mem_top
    simp only [h, hFsup, ciInf_const]
  have hden : ((⨆ r : ℕ, (cycles (0 : ℤ →ₗ[ℤ] ℤ) (fun _ => ⊥) F (r - 1) (0 - r + 1)).map
          (0 : ℤ →ₗ[ℤ] ℤ)) ⊔ F (0 + 1)) ≤ ⊥ ∧
      ((F (0 + 1) ⊓ LinearMap.ker d) ⊔ (F 0 ⊓ LinearMap.range (0 : ℤ →ₗ[ℤ] ℤ))) ≤ ⊥ := by
    rw [hFgt (0 + 1) (by norm_num)]
    simp
  have hker : ∀ w : ℤ, w ∈ LinearMap.ker d ↔ (2 : ℤ) ∣ w := by
    intro w
    rw [LinearMap.mem_ker]
    change ((w : ℤ) : ZMod 2) = 0 ↔ _
    exact ZMod.intCast_zmod_eq_zero_iff_dvd w 2
  constructor
  · intro p
    rcases lt_trichotomy p 0 with hp | hp | hp
    · have h1 : Subsingleton (pageInfty (0 : ℤ →ₗ[ℤ] ℤ) d (fun _ => ⊥) F (fun _ => ⊤) p) := by
        refine Submodule.subsingleton_subquotient_of_le fun z hz => Submodule.mem_sup_right ?_
        rw [hFle (p + 1) (by omega)]
        exact Submodule.mem_top
      have h2 : Subsingleton (grHomology (0 : ℤ →ₗ[ℤ] ℤ) d F p) := by
        refine Submodule.subsingleton_subquotient_of_le fun z hz => ?_
        refine Submodule.mem_sup_left ⟨?_, hz.2⟩
        rw [hFle (p + 1) (by omega)]
        exact Submodule.mem_top
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
    · subst hp
      obtain ⟨e1⟩ : Nonempty
          (pageInfty (0 : ℤ →ₗ[ℤ] ℤ) d (fun _ => ⊥) F (fun _ => ⊤) 0 ≃ₗ[ℤ] ℤ) := by
        refine Submodule.nonempty_subquotient_linearEquiv LinearMap.id LinearMap.id ?_ ?_ ?_ ?_
        · intro a
          rw [hcyc, hFle 0 le_rfl]
          exact Submodule.mem_top
        · intro a
          rfl
        · intro w hw
          simpa using hden.1 hw
        · intro w _
          simp
      let f : ℤ →ₗ[ℤ] grHomology (0 : ℤ →ₗ[ℤ] ℤ) d F 0 :=
        (Submodule.mkQ _).comp (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).codRestrict
          (F 0 ⊓ LinearMap.ker d) (fun a => ⟨by rw [hFle 0 le_rfl]; exact Submodule.mem_top,
            (hker _).2 ⟨a, by simp⟩⟩))
      have hf : Function.Bijective f := by
        constructor
        · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
          intro a ha
          change Submodule.Quotient.mk _ = 0 at ha
          rw [Submodule.Quotient.mk_eq_zero] at ha
          have h0 : (2 : ℤ) • a ∈ (⊥ : Submodule ℤ ℤ) := hden.2 ha
          have h1 : (2 : ℤ) * a = 0 := by simpa using h0
          omega
        · intro Y
          obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ Y
          obtain ⟨c, rfl⟩ := (hker w).1 hw.2
          refine ⟨c, ?_⟩
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
          congr 1
      exact ⟨e1.trans (LinearEquiv.ofBijective f hf)⟩
    · have h1 : Subsingleton (pageInfty (0 : ℤ →ₗ[ℤ] ℤ) d (fun _ => ⊥) F (fun _ => ⊤) p) := by
        refine Submodule.subsingleton_subquotient_of_le ?_
        rw [hcyc, hFgt p hp]
        exact bot_le
      have h2 : Subsingleton (grHomology (0 : ℤ →ₗ[ℤ] ℤ) d F p) := by
        refine Submodule.subsingleton_subquotient_of_le (inf_le_left.trans ?_)
        rw [hFgt p hp]
        exact bot_le
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · intro h
    have h1 := (((converges_iff _ _ _ _ _).1 h).2 0).1
    rw [hcyc, hFle 0 le_rfl, hFgt (0 + 1) (by norm_num), sup_bot_eq, top_inf_eq] at h1
    have h2 := (hker 1).1 (h1 ▸ Submodule.mem_top)
    omega

/-- The limit term of degree `0` in the example of `not_converges_of_not_exhaustive` is the
line `ℚ`: the source is filtered by zero, so no boundary is divided out, although the homology
vanishes. -/
theorem pageInfty_not_exhaustive :
    Nonempty (pageInfty (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (0 : ℚ →ₗ[ℚ] ℚ) (fun _ => ⊥)
      (fun p => if p ≤ 0 then ⊤ else ⊥) (fun _ => ⊥) 0 ≃ₗ[ℚ] ℚ) := by
  refine Submodule.nonempty_subquotient_linearEquiv (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ?_ ?_ ?_ ?_
  · intro a
    refine (Submodule.mem_iInf _).2 fun r => Submodule.mem_sup_left ?_
    rw [mem_cycles_iff (0 : ℚ →ₗ[ℚ] ℚ) _ _ rfl]
    simp
  · intro a
    rfl
  · intro w hw
    have h : (⨆ r : ℕ, (cycles (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (fun _ => ⊥)
        (fun p => if p ≤ 0 then ⊤ else ⊥) (r - 1) (0 - r + 1)).map
          (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) ≤ ⊥ := by
      refine iSup_le fun r => ?_
      rintro _ ⟨a, ha, rfl⟩
      exact ((mem_cycles_iff (LinearMap.id : ℚ →ₗ[ℚ] ℚ) _ _ rfl a).1 ha).1
    exact sup_le h (by simp : (if (0 : ℤ) + 1 ≤ 0 then (⊤ : Submodule ℚ ℚ) else ⊥) ≤ ⊥) hw
  · intro w _
    simp

/-- The maps of `not_converges_of_not_exhaustive` with the source filtered like the middle
term, by `ℚ ⊇ 0`: now the filtration of the source is exhaustive, and the spectral sequence
converges. -/
theorem converges_id_of_exhaustive :
    Converges (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (0 : ℚ →ₗ[ℚ] ℚ) (fun p => if p ≤ 0 then ⊤ else ⊥)
      (fun p => if p ≤ 0 then ⊤ else ⊥) (fun _ => ⊥) := by
  have hF : Antitone fun p : ℤ => if p ≤ 0 then (⊤ : Submodule ℚ ℚ) else ⊥ := by
    intro p q hpq
    by_cases hq : q ≤ 0
    · simp [hq, le_trans hpq hq]
    · simp [hq]
  refine converges_of_exhaustive_of_bounded _ _ _ _ _ (LinearMap.zero_comp _) hF hF
    (fun _ _ _ => le_rfl) (fun p z hz => hz) (fun p z _ => by simp) ?_ (s := 0) rfl
  · exact eq_top_iff.2 (le_trans (by simp)
      (le_iSup (fun p : ℤ => if p ≤ 0 then (⊤ : Submodule ℚ ℚ) else ⊥) 0))

/-- A limit term for a filtration that does not jump: for the reduction of the integers modulo two,
both modules being filtered by the whole module in every degree, every element of filtration degree
`p` has filtration degree `p + 1` as well, so that every limit term is zero. -/
theorem pageInfty_top_subsingleton (p : ℤ) :
    Subsingleton (pageInfty (0 : ℤ →ₗ[ℤ] ℤ) (Int.castAddHom (ZMod 2)).toIntLinearMap
      (fun _ => ⊥) (fun _ => ⊤) (fun _ => ⊤) p) :=
  Submodule.subsingleton_subquotient_of_le fun _ _ => Submodule.mem_sup_right Submodule.mem_top

/-- A filtration that never reaches zero may still converge: the reduction of the integers
modulo two, both modules being filtered by the whole module in every degree, converges, every
limit term and every graded piece of the homology being zero. -/
theorem converges_top :
    Converges (0 : ℤ →ₗ[ℤ] ℤ) (Int.castAddHom (ZMod 2)).toIntLinearMap (fun _ => ⊥) (fun _ => ⊤)
      (fun _ => ⊤) := by
  refine ⟨⟨LinearMap.comp_zero _, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
    fun _ => bot_le, fun _ _ _ => Submodule.mem_top⟩, fun p => ?_⟩
  have h1 := pageInfty_top_subsingleton p
  have h2 : Subsingleton (grHomology (0 : ℤ →ₗ[ℤ] ℤ) (Int.castAddHom (ZMod 2)).toIntLinearMap
      (fun _ => ⊤) p) :=
    Submodule.subsingleton_subquotient_of_le fun z hz =>
      Submodule.mem_sup_left ⟨Submodule.mem_top, hz.2⟩
  exact ⟨LinearEquiv.ofSubsingleton _ _, fun _ _ _ => Subsingleton.elim _ _⟩

open Polynomial in
/-- A filtration that is exhaustive but not bounded: the identity of the polynomial ring `ℚ[X]`
followed by the zero map, with the first two modules filtered by the degree, the step `p` being
the polynomials of degree at most `-p`, and the last one by zero.  No step is the whole module,
and the spectral sequence converges. -/
theorem converges_degree_filtration :
    (∀ p : ℤ, Polynomial.degreeLT ℚ (1 - p).toNat ≠ ⊤) ∧
      Converges (LinearMap.id : ℚ[X] →ₗ[ℚ] ℚ[X]) (0 : ℚ[X] →ₗ[ℚ] ℚ[X])
        (fun p => Polynomial.degreeLT ℚ (1 - p).toNat)
        (fun p => Polynomial.degreeLT ℚ (1 - p).toNat) (fun _ => ⊥) := by
  have hF : Antitone fun p : ℤ => Polynomial.degreeLT ℚ (1 - p).toNat := fun p q hpq =>
    Polynomial.degreeLT_mono (by omega)
  refine ⟨fun p h => ?_, converges_of_exhaustive_of_bounded _ _ _ _ _ (LinearMap.zero_comp _)
    hF hF (fun _ _ _ => le_rfl) (fun p z hz => hz) (fun p z _ => by simp) ?_ (s := 0) rfl⟩
  · have h1 : (X : ℚ[X]) ^ (1 - p).toNat ∈ Polynomial.degreeLT ℚ (1 - p).toNat := by
      rw [h]
      exact Submodule.mem_top
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow] at h1
    exact lt_irrefl _ h1
  · refine eq_top_iff.2 fun f _ => ?_
    refine Submodule.mem_iSup_of_mem (-(f.natDegree : ℤ)) ?_
    rw [Polynomial.mem_degreeLT]
    have e : (1 - -(f.natDegree : ℤ)).toNat = f.natDegree + 1 := by omega
    rw [e]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _)

/-- Convergence is a property of terms of a filtered complex, and the composite of the two maps
must be zero: the identity of `ℚ` followed by itself does not converge, although with all three
filtrations zero every limit term and every graded piece is zero. -/
theorem not_converges_of_comp_ne_zero :
    ¬ Converges (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (fun _ => ⊥) (fun _ => ⊥)
      (fun _ => ⊥) := by
  intro h
  have h1 := LinearMap.congr_fun h.1.1 (1 : ℚ)
  simp at h1

/-- The filtration of the first module must decrease.  An increasing family, zero below degree
`0` and `ℚ` from degree `0` on, is not admitted as it stands (it has to be reindexed by
`p ↦ -p`): with zero maps and the other two modules filtered by zero there is no convergence. -/
theorem not_converges_of_increasing_left :
    ¬ Converges (0 : ℚ →ₗ[ℚ] ℚ) (0 : ℚ →ₗ[ℚ] ℚ) (fun p => if 0 ≤ p then ⊤ else ⊥) (fun _ => ⊥)
      (fun _ => ⊥) := by
  intro h
  have h1 := h.1.2.1 (-1)
  simp at h1

/-- The filtration of the middle module must decrease: zero maps with the middle module filtered
by the increasing family, zero below degree `0` and `ℚ` from degree `0` on, and the other two by
zero, do not converge, although every limit term and every graded piece is zero. -/
theorem not_converges_of_increasing_middle :
    ¬ Converges (0 : ℚ →ₗ[ℚ] ℚ) (0 : ℚ →ₗ[ℚ] ℚ) (fun _ => ⊥) (fun p => if 0 ≤ p then ⊤ else ⊥)
      (fun _ => ⊥) := by
  intro h
  have h1 := h.1.2.2.1 (-1)
  simp at h1

/-- The filtration of the last module must decrease: zero maps with the last module filtered by
the increasing family, zero below degree `0` and `ℚ` from degree `0` on, and the other two by
zero, do not converge. -/
theorem not_converges_of_increasing_right :
    ¬ Converges (0 : ℚ →ₗ[ℚ] ℚ) (0 : ℚ →ₗ[ℚ] ℚ) (fun _ => ⊥) (fun _ => ⊥)
      (fun p => if 0 ≤ p then ⊤ else ⊥) := by
  intro h
  have h1 := h.1.2.2.2.1 (-1)
  simp at h1

/-- The first map must respect the filtrations: the identity of `ℚ` followed by zero, with the
first module filtered by `ℚ` in every degree and the other two by zero, does not converge. -/
theorem not_converges_of_not_filtered_left :
    ¬ Converges (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (0 : ℚ →ₗ[ℚ] ℚ) (fun _ => ⊤) (fun _ => ⊥)
      (fun _ => ⊥) := by
  intro h
  have h1 := h.1.2.2.2.2.1 0 (Submodule.mem_top : (1 : ℚ) ∈ (⊤ : Submodule ℚ ℚ))
  simp at h1

/-- The second map must respect the filtrations: zero followed by the identity of `ℚ`, with the
middle module filtered by `ℚ` in every degree and the other two by zero, does not converge. -/
theorem not_converges_of_not_filtered_right :
    ¬ Converges (0 : ℚ →ₗ[ℚ] ℚ) (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (fun _ => ⊥) (fun _ => ⊤)
      (fun _ => ⊥) := by
  intro h
  have h1 := h.1.2.2.2.2.2 0 (Submodule.mem_top : (1 : ℚ) ∈ (⊤ : Submodule ℚ ℚ))
  simp at h1

end Limit



end Sanity
end FilteredComplex

import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.Frame

/-!
# A criterion for line bundles

A quasi-coherent module is a line bundle when each point has an affine neighbourhood over which
its sections form an invertible module: a linear form and a section with value invertible at the
point give a generator near it.

## Main results

* `Scheme.Modules.isInvertible_of_invertible_sections`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- Restriction of functions to an equal open is bijective. -/
theorem map_bijective_of_le (X : Scheme.{u}) {V W : X.Opens} (h : V ≤ W) (h' : W ≤ V) :
    Function.Bijective (X.presheaf.map (homOfLE h).op) :=
  have : IsIso (homOfLE h) := ⟨homOfLE h', Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  ConcreteCategory.bijective_of_isIso _

namespace Modules

variable {X : Scheme.{u}} {L : X.Modules}

/-- A section freely generating over the basic opens of an affine open which it contains is a
generator. -/
theorem isGenerator_of_basicOpen {U D : X.Opens} (hU : IsAffineOpen U) (hD : D ≤ U) {e : Γ(L, D)}
    (h : ∀ (f : Γ(X, U)) (hf : X.basicOpen f ≤ D),
      Function.Bijective fun r : Γ(X, X.basicOpen f) ↦ r • L.res hf e) : IsGenerator L e := by
  intro V hV
  let ι := {f : Γ(X, U) // X.basicOpen f ≤ V}
  have hcov : V ≤ ⨆ f : ι, X.basicOpen f.1 := fun x hx ↦ by
    obtain ⟨f, hfV, hxf⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ ((hV.trans hD) hx)
    exact Opens.mem_iSup.2 ⟨⟨f, hfV⟩, hxf⟩
  have hres : ∀ {W : X.Opens} (hW : W ≤ V) (r : Γ(X, V)), L.res hW (r • L.res hV e) =
      X.presheaf.map (homOfLE hW).op r • L.res (hW.trans hV) e := fun hW r ↦ by
    rw [res_smul, res_res]
  refine ⟨fun a b hab ↦ X.sheaf.eq_of_locally_eq' (fun f : ι ↦ X.basicOpen f.1) V
    (fun f ↦ homOfLE f.2) hcov a b fun f ↦ (h f.1 (f.2.trans hV)).1 ?_, fun y ↦ ?_⟩
  · exact (hres f.2 a).symm.trans ((congrArg (L.res f.2) hab).trans (hres f.2 b))
  · choose c hc using fun f : ι ↦ (h f.1 (f.2.trans hV)).2 (L.res f.2 y)
    obtain ⟨r, hr, -⟩ := X.sheaf.existsUnique_gluing' (fun f : ι ↦ X.basicOpen f.1) V
      (fun f ↦ homOfLE f.2) hcov c fun f g ↦ by
        have e₁ := congrArg (L.res (inf_le_left : X.basicOpen f.1 ⊓ X.basicOpen g.1 ≤ _)) (hc f)
        have e₂ := congrArg (L.res (inf_le_right : X.basicOpen f.1 ⊓ X.basicOpen g.1 ≤ _)) (hc g)
        simp only [res_smul, res_res] at e₁ e₂
        have hfg : X.basicOpen (f.1 * g.1) = X.basicOpen f.1 ⊓ X.basicOpen g.1 :=
          X.basicOpen_mul _ _
        have hle : X.basicOpen (f.1 * g.1) ≤ D := hfg.le.trans (inf_le_left.trans (f.2.trans hV))
        refine (Scheme.map_bijective_of_le X hfg.le hfg.ge).1 ((h _ hle).1 ?_)
        have e₃ := congrArg (L.res hfg.le) (e₁.trans e₂.symm)
        simp only [res_smul, res_res] at e₃
        exact e₃
    refine ⟨r, TopCat.Presheaf.IsSheaf.section_ext L.isSheaf fun x hx ↦ ?_⟩
    obtain ⟨f, hxf⟩ := Opens.mem_iSup.1 (hcov hx)
    exact ⟨_, f.2, hxf, (hres f.2 r).trans
      ((congrArg (fun z : Γ(X, X.basicOpen f.1) ↦ z • L.res (f.2.trans hV) e) (hr f)).trans
        (hc f))⟩

/-- A quasi-coherent module with invertible modules of sections on affine opens covering the
scheme is a line bundle. -/
theorem isInvertible_of_invertible_sections [L.IsQuasicoherent]
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : x ∈ U),
      Module.Invertible Γ(X, U) Γ(L, U)) : L.IsInvertible := by
  refine isInvertible_of_isGenerator fun x ↦ ?_
  obtain ⟨U, hU, hx, hinv⟩ := h x
  obtain ⟨φ, t, hxg⟩ : ∃ (φ : Module.Dual Γ(X, U) Γ(L, U)) (t : Γ(L, U)),
      x ∈ X.basicOpen (φ t) := by
    by_contra hne
    obtain ⟨z, hz⟩ := (Module.Invertible.bijective (R := Γ(X, U)) (M := Γ(L, U))).2 1
    have key : ∀ z, contractLeft Γ(X, U) Γ(L, U) z ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul φ t =>
        rw [contractLeft_apply]
        by_contra hg
        refine hne ⟨φ, t, ?_⟩
        have h1 : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen (φ t) := by
          change hU.primeIdealOf ⟨x, hx⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen (φ t)
          rw [hU.fromSpec_preimage_basicOpen]
          exact hg
        rwa [hU.fromSpec_primeIdealOf] at h1
    exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.one_notMem (hz ▸ key z)
  refine ⟨X.basicOpen (φ t), hxg, L.res (X.basicOpen_le _) t,
    isGenerator_of_basicOpen hU (X.basicOpen_le _) fun f hf ↦ ?_⟩
  have hloc := isLocalizingOn_of_isAffineOpen (M := L) hU
  let := hU.isLocalization_basicOpen f
  let ρ := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  have hu : IsUnit (ρ f) := RingedSpace.isUnit_res_basicOpen X.toRingedSpace f
  have hg : IsUnit (ρ (φ t)) := by
    have h1 := (RingedSpace.isUnit_res_basicOpen X.toRingedSpace (φ t)).map
      (X.presheaf.map (homOfLE hf).op).hom
    convert! h1 using 1
    exact ConcreteCategory.congr_hom
      (X.presheaf.map_comp (homOfLE (X.basicOpen_le (φ t))).op (homOfLE hf).op) (φ t)
  simp only [res_res]
  have hres : ∀ (a : Γ(X, U)) (m : Γ(L, U)),
      L.res (X.basicOpen_le f) (a • m) = ρ a • L.res (X.basicOpen_le f) m := res_smul _
  refine ⟨(injective_iff_map_eq_zero
    (LinearMap.toSpanSingleton Γ(X, X.basicOpen f) Γ(L, X.basicOpen f)
      (L.res (X.basicOpen_le f) t))).2 fun r hr ↦ ?_, fun y ↦ ?_⟩
  · rw [LinearMap.toSpanSingleton_apply] at hr
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f r
    have ha' : r * ρ f ^ n = ρ a := ha
    obtain ⟨m, hm⟩ := hloc.exists_torsion f (a • t) (by
      rw [hres, ← ha', mul_comm r, mul_smul, hr, smul_zero])
    have h1 := congrArg φ hm
    rw [map_zero, LinearMap.map_smul, LinearMap.map_smul] at h1
    simp only [smul_eq_mul] at h1
    have h2 := congrArg ρ h1
    rw [map_mul, map_mul, map_pow, map_zero, (hu.pow m).mul_right_eq_zero,
      hg.mul_left_eq_zero, ← ha'] at h2
    exact (hu.pow n).mul_left_eq_zero.1 h2
  · obtain ⟨n, m, hm⟩ := hloc.exists_lift f y
    obtain ⟨c, hc⟩ := (hu.pow n).mul hg
    refine ⟨↑c⁻¹ * ρ (φ m), ?_⟩
    have h1 := congrArg (L.res (X.basicOpen_le f)) (Module.Invertible.apply_smul_comm φ m t)
    rw [hres, hres, hm, smul_smul] at h1
    change (↑c⁻¹ * ρ (φ m)) • L.res _ t = y
    rw [mul_smul, h1, mul_comm (ρ (φ t)), ← hc, smul_smul, c.inv_mul, one_smul]

end Modules

end AlgebraicGeometry.Scheme

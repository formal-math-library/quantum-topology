import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Extension

/-!
# Coherent submodules containing given sections

On a Noetherian scheme finitely many sections, over arbitrary open sets, of a quasi-coherent
module lie in one coherent submodule. On each member of a finite affine cover the submodule is
cut out by the span of finitely many lifts of the given sections.

Finiteness of affine sections is checked on an affine cover.

## Main results

* `AlgebraicGeometry.Scheme.Modules.hasFiniteSections_of_iSup_eq_top`.
* `AlgebraicGeometry.Scheme.Modules.exists_coherent_subobject_of_sections`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

/-- On `D(f)` a power of `f` is invertible. -/
lemma isUnit_map_basicOpen_pow {U : X.Opens} (f : Γ(X, U)) (n : ℕ) :
    IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n :) :=
  have h : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f :) :=
    RingedSpace.isUnit_res_basicOpen X.toRingedSpace f
  h.pow n

/-- Functions invertible on `D(f)` allow cancelling a power of `f`. -/
lemma eq_zero_of_map_pow_smul_eq_zero {U : X.Opens} (f : Γ(X, U)) (n : ℕ)
    {z : Γ(M, X.basicOpen f)}
    (h : X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n • z = 0) : z = 0 :=
  (isUnit_map_basicOpen_pow f n).smul_left_cancel.mp
    (h.trans (smul_zero _).symm)

/-- Sections over `D(f)` in the span of restrictions become restrictions after multiplication by
a power of `f`. -/
lemma exists_pow_smul_eq_res_of_mem_span {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U))
    (S : Set Γ(M, U)) {y : Γ(M, X.basicOpen f)}
    (hy : y ∈ Submodule.span Γ(X, X.basicOpen f) (M.res (X.basicOpen_le f) '' S)) :
    ∃ (n : ℕ) (t : Γ(M, U)), t ∈ Submodule.span Γ(X, U) S ∧
      M.res (X.basicOpen_le f) t = X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n • y := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨0, x, Submodule.subset_span hx, by simp⟩
  | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp [res]⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, s, hs, hsy⟩ := hy
    obtain ⟨n, t, ht, htz⟩ := hz
    refine ⟨m + n, f ^ n • s + f ^ m • t,
      add_mem (Submodule.smul_mem _ _ hs) (Submodule.smul_mem _ _ ht), ?_⟩
    rw [res, map_add]
    change M.res _ (f ^ n • s) + M.res _ (f ^ m • t) = _
    rw [res_smul, res_smul, hsy, htz, map_pow, map_pow, ← mul_smul, ← mul_smul, ← pow_add,
      ← pow_add, add_comm n m, smul_add]
  | smul r y _ hy =>
    obtain ⟨m, s, hs, hsy⟩ := hy
    let := hU.isLocalization_basicOpen f
    obtain ⟨⟨a, _, k, rfl⟩, hk⟩ := IsLocalization.surj (Submonoid.powers f) r
    refine ⟨m + k, a • s, Submodule.smul_mem _ _ hs, ?_⟩
    have hk' : r * X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ k =
        X.presheaf.map (homOfLE (X.basicOpen_le f)).op a := by
      rw [← map_pow]
      exact hk
    rw [res_smul, hsy, ← hk', ← mul_smul, ← mul_smul, pow_add]
    congr 1
    ring

/-- Finitely generated sections over an affine open restrict to finitely generated sections over
its basic open subsets. -/
theorem finite_sections_basicOpen [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (f : Γ(X, U)) (h : Module.Finite Γ(X, U) Γ(M, U)) :
    Module.Finite Γ(X, X.basicOpen f) Γ(M, X.basicOpen f) := by
  classical
  obtain ⟨T, hT⟩ := h.fg_top
  refine ⟨⟨T.image (M.res (X.basicOpen_le f)), top_le_iff.mp fun y _ => ?_⟩⟩
  obtain ⟨n, t, ht⟩ := (isLocalizingOn_of_isAffineOpen hU).exists_lift f y
  obtain ⟨u, hu⟩ := isUnit_map_basicOpen_pow f n
  have ht' : M.res (X.basicOpen_le f) t ∈
      Submodule.span Γ(X, X.basicOpen f) (M.res (X.basicOpen_le f) '' ↑T) := by
    have : t ∈ Submodule.span Γ(X, U) (T : Set Γ(M, U)) := hT.ge trivial
    clear ht
    induction this using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero => simp [res]
    | add y z _ _ hy hz => rw [res, map_add]; exact add_mem hy hz
    | smul r y _ hy => rw [res_smul]; exact Submodule.smul_mem _ _ hy
  rw [Finset.coe_image]
  have hy : y = (↑u⁻¹ : Γ(X, X.basicOpen f)) • M.res (X.basicOpen_le f) t := by
    rw [ht, ← mul_smul, ← hu.trans rfl, Units.inv_mul, one_smul]
  exact hy ▸ Submodule.smul_mem _ _ ht'

/-- Sections over an affine open are finitely generated when they are on basic open subsets
covering it. -/
theorem finite_sections_of_span_eq_top [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (s : Finset Γ(X, U)) (hs : Ideal.span (s : Set Γ(X, U)) = ⊤)
    (h : ∀ f ∈ s, Module.Finite Γ(X, X.basicOpen f) Γ(M, X.basicOpen f)) :
    Module.Finite Γ(X, U) Γ(M, U) := by
  classical
  have hG (f : s) : ∃ T : Finset Γ(M, U), ∀ y : Γ(M, X.basicOpen f.1),
      y ∈ Submodule.span Γ(X, X.basicOpen f.1) (M.res (X.basicOpen_le f.1) '' ↑T) := by
    obtain ⟨G, hG⟩ := (h f.1 f.2).fg_top
    choose n t ht using (isLocalizingOn_of_isAffineOpen (M := M) hU).exists_lift f.1
    refine ⟨G.image t, fun y => (Submodule.span_le.mpr fun z hz => ?_) (hG.ge trivial)⟩
    obtain ⟨u, hu⟩ := isUnit_map_basicOpen_pow f.1 (n z)
    have hz' : z = (↑u⁻¹ : Γ(X, X.basicOpen f.1)) • M.res (X.basicOpen_le f.1) (t z) := by
      rw [ht, ← mul_smul, ← hu.trans rfl, Units.inv_mul, one_smul]
    refine hz' ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨t z, ?_, rfl⟩)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem t hz)
  choose T hT using hG
  let P := Submodule.span Γ(X, U) (Finset.univ.biUnion T : Set Γ(M, U))
  refine ⟨⟨Finset.univ.biUnion T, top_le_iff.mp fun x _ => ?_⟩⟩
  let I : Ideal Γ(X, U) := P.comap (LinearMap.toSpanSingleton Γ(X, U) Γ(M, U) x)
  suffices I = ⊤ by
    have h1 : (1 : Γ(X, U)) ∈ I := this ▸ Submodule.mem_top
    simpa [I, P] using h1
  refine Ideal.radical_eq_top.mp (top_le_iff.mp (hs ▸ Ideal.span_le.mpr fun f hf => ?_))
  obtain ⟨n, t, ht, htx⟩ := exists_pow_smul_eq_res_of_mem_span hU f _
    (hT ⟨f, hf⟩ (M.res (X.basicOpen_le f) x))
  obtain ⟨k, hk⟩ := (isLocalizingOn_of_isAffineOpen hU).exists_torsion f (f ^ n • x - t) <| by
    rw [res, map_sub, sub_eq_zero]
    change M.res _ (f ^ n • x) = M.res _ t
    rw [res_smul, htx, map_pow]
  refine ⟨k + n, ?_⟩
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at hk
  change f ^ (k + n) • x ∈ P
  rw [hk]
  exact Submodule.smul_mem _ _ (Submodule.span_mono (fun y hy =>
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, hy⟩)) ht)

/-- Finiteness of affine sections is local: it suffices to check it on an affine cover. -/
theorem hasFiniteSections_of_iSup_eq_top [M.IsQuasicoherent] {ι : Type*} (W : ι → X.Opens)
    (hW : ∀ i, IsAffineOpen (W i)) (hcov : ⨆ i, W i = ⊤)
    (h : ∀ i, Module.Finite Γ(X, W i) Γ(M, W i)) : M.HasFiniteSections := by
  intro U hU
  let S : Set Γ(X, U) := {f | Module.Finite Γ(X, X.basicOpen f) Γ(M, X.basicOpen f)}
  have hS : Ideal.span S = ⊤ := hU.self_le_iSup_basicOpen_iff.mp fun x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Set.mem_univ x))
    obtain ⟨f, g, e, hxf⟩ := exists_basicOpen_le_affine_inter hU (hW i) x ⟨hx, hi⟩
    refine Opens.mem_iSup.mpr ⟨⟨f, ?_⟩, hxf⟩
    change Module.Finite Γ(X, X.basicOpen f) Γ(M, X.basicOpen f)
    exact e ▸ finite_sections_basicOpen (hW i) g (h i)
  obtain ⟨s, hsS, hs⟩ := (Ideal.span_eq_top_iff_finite S).mp hS
  exact finite_sections_of_span_eq_top hU s hs fun f hf => hsS hf

/-- On a Noetherian scheme finitely many sections, over arbitrary open sets, of a quasi-coherent
module lie in one coherent submodule. -/
theorem exists_coherent_subobject_of_sections [IsNoetherian X] (B : X.Modules) [B.IsQuasicoherent]
    {σ : Type*} [Finite σ] (V : σ → X.Opens) (x : ∀ i, Γ(B, V i)) :
    ∃ (E : X.Modules) (ι : E ⟶ B), Mono ι ∧ coherent E ∧ ∀ i, ∃ y, ι.app (V i) y = x i := by
  classical
  obtain ⟨W, hWfin, hW⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
    ⟨(NoetherianSpace.isCompact (Set.univ : Set X)), isOpen_univ⟩
  have := hWfin.to_subtype
  have hcov (i : σ) (w : W) : ∃ s : Set Γ(X, w.1.1), s.Finite ∧
      (∀ f ∈ s, X.basicOpen f ≤ V i) ∧ ∀ z ∈ V i ⊓ w.1.1, ∃ f ∈ s, z ∈ X.basicOpen f := by
    choose f hf₁ hf₂ using fun z : (V i ⊓ w.1.1 : X.Opens) =>
      w.1.2.exists_basicOpen_le (V := V i) ⟨z.1, z.2.1⟩ z.2.2
    obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact ((V i ⊓ w.1.1 : X.Opens) : Set X))
      |>.elim_finite_subcover (fun z => (X.basicOpen (f z) : Set X)) (fun z => (X.basicOpen (f z)).2)
      fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hf₂ ⟨z, hz⟩⟩
    refine ⟨f '' t, t.finite_toSet.image f, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, -, rfl⟩
      exact hf₁ z
    · obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp (ht hz)
      exact ⟨f a, ⟨a, ha, rfl⟩, hza⟩
  choose s hsfin hsV hscov using hcov
  have (i : σ) (w : W) := (hsfin i w).to_subtype
  choose n t ht using fun (w : W) (p : Σ i, s i w) =>
    (isLocalizingOn_of_isAffineOpen (M := B) w.1.2).exists_lift p.2.1
      (B.res (hsV p.1 w p.2.1 p.2.2) (x p.1))
  choose C q hC hq hinj using fun w : W =>
    exists_hom_app_eq_zero_iff (B := B) w.1.2 (Submodule.span Γ(X, w.1.1) (Set.range (t w)))
  have := isQuasicoherent_pi C
  let Q : B ⟶ ∏ᶜ C := Pi.lift q
  have := isQuasicoherent_kernel Q
  have hQ (w : W) (U : X.Opens) (y : Γ(kernel Q, U)) : (q w).app U ((kernel.ι Q).app U y) = 0 := by
    rw [← Pi.lift_π q w, ← ConcreteCategory.comp_apply, ← Hom.comp_app,
      kernel.condition_assoc, zero_comp]
    rfl
  refine ⟨kernel Q, kernel.ι Q, inferInstance, ⟨inferInstance, ?_⟩, fun i => ?_⟩
  · refine hasFiniteSections_of_iSup_eq_top (fun w : W => w.1.1) (fun w => w.1.2) ?_ fun w => ?_
    · refine top_le_iff.mp fun z _ => ?_
      obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hW.le (Set.mem_univ z))
      exact Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hzw⟩
    · have := isNoetherianRing_sections w.1.2
      have : Module.Finite Γ(X, w.1.1) (Submodule.span Γ(X, w.1.1) (Set.range (t w))) :=
        Module.Finite.span_of_finite _ (Set.finite_range _)
      refine Module.Finite.of_injective (((kernel.ι Q).appLinearMap w.1.1).codRestrict _
        fun y => (hq w _).mp (hQ w _ y)) fun y z h => ?_
      exact app_injective_of_mono (kernel.ι Q) _ (congrArg Subtype.val h)
  · refine exists_app_eq_of_exact (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk _ _ (kernel.condition Q)) (kernelIsKernel Q)) (V i) (x i) ?_
    refine pi_ext C (V i) fun w => ?_
    rw [map_zero, ← ConcreteCategory.comp_apply, ← Hom.comp_app, Pi.lift_π]
    apply hinj w (V i)
    rw [res_app]
    refine Eq.trans ?_ (map_zero _).symm
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, (C w).isSheaf⟩
      (fun f : s i w => V i ⊓ w.1.1 ⊓ X.basicOpen f.1) (V i ⊓ w.1.1)
      (fun f => homOfLE inf_le_left) (fun z hz => ?_) _ _ fun f => ?_
    · obtain ⟨f, hf, hzf⟩ := hscov i w z hz
      exact Opens.mem_iSup.mpr ⟨⟨f, hf⟩, hz, hzf⟩
    · have hf : (q w).app (X.basicOpen f.1) (B.res (hsV i w f.1 f.2) (x i)) = 0 := by
        refine eq_zero_of_map_pow_smul_eq_zero f.1 (n w ⟨i, f⟩) ?_
        rw [← Hom.app_smul, ← ht w ⟨i, f⟩, ← res_app,
          (hq w _).mpr (Submodule.subset_span (Set.mem_range_self _))]
        simp [res]
      refine Eq.trans ?_ (map_zero _).symm
      change (C w).res inf_le_left ((q w).app (V i ⊓ w.1.1) (B.res inf_le_left (x i))) = 0
      rw [res_app, res_res, ← res_res (hsV i w f.1 f.2) inf_le_right, ← res_app, hf]
      simp [res]

end AlgebraicGeometry.Scheme.Modules

import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.CoherentExtension

/-!
# Countably generated quasi-coherent submodules

On a quasi-compact quasi-separated scheme with a finite affine cover every section over a member
of the cover of a quasi-coherent module lies in a quasi-coherent submodule whose sections over
each member are countably generated: close the section under taking lifts of restrictions to the
basic opens that cover the intersections of the members.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_countable_subobject_of_section`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A section over a member of a finite affine cover lies in a quasi-coherent submodule whose
sections over the members are countably generated. -/
theorem exists_countable_subobject_of_section [QuasiSeparatedSpace X] (B : X.Modules)
    [B.IsQuasicoherent] {S : Type u} [Finite S] (W : S → X.Opens) (hW : ∀ w, IsAffineOpen (W w))
    (w₀ : S) (x : Γ(B, W w₀)) :
    ∃ (E : X.Modules) (ι : E ⟶ B) (e : ∀ w, ℕ → Γ(E, W w)), Mono ι ∧ E.IsQuasicoherent ∧
      (∀ w, Submodule.span Γ(X, W w) (Set.range (e w)) = ⊤) ∧
        ∃ y, ι.app (W w₀) y = x := by
  classical
  have hqs (w v : S) : IsCompact ((W w ⊓ W v : X.Opens) : Set X) :=
    QuasiSeparatedSpace.inter_isCompact _ _ (W w).2 (hW w).isCompact (W v).2 (hW v).isCompact
  have hcov (w v : S) : ∃ s : Set Γ(X, W w), s.Finite ∧ (∀ f ∈ s, X.basicOpen f ≤ W v) ∧
      ∀ z ∈ W w ⊓ W v, ∃ f ∈ s, z ∈ X.basicOpen f := by
    choose f hf₁ hf₂ using fun z : (W w ⊓ W v : X.Opens) =>
      (hW w).exists_basicOpen_le (V := W v) ⟨z.1, z.2.2⟩ z.2.1
    obtain ⟨t, ht⟩ := (hqs w v).elim_finite_subcover
      (fun z => (X.basicOpen (f z) : Set X)) (fun z => (X.basicOpen (f z)).2)
      fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hf₂ ⟨z, hz⟩⟩
    refine ⟨f '' t, t.finite_toSet.image f, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, -, rfl⟩
      exact hf₁ z
    · obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp (ht hz)
      exact ⟨f a, ⟨a, ha, rfl⟩, hza⟩
  choose s hsfin hsV hscov using hcov
  choose n t ht using fun (w v : S) (f : s w v) (a : Γ(B, W v)) =>
    (isLocalizingOn_of_isAffineOpen (M := B) (hW w)).exists_lift f.1
      (B.res (hsV w v f.1 f.2) a)
  have (w v : S) := (hsfin w v).to_subtype
  let step (T : ∀ w, Set Γ(B, W w)) (w : S) : Set Γ(B, W w) :=
    T w ∪ ⋃ (v : S) (f : s w v), t w v f '' T v
  let T₀ (w : S) : Set Γ(B, W w) :=
    insert 0 (if h : w₀ = w then {h ▸ x} else ∅)
  let T (m : ℕ) : ∀ w, Set Γ(B, W w) := step^[m] T₀
  let U (w : S) : Set Γ(B, W w) := ⋃ m, T m w
  have hT₀ (w : S) : T₀ w ⊆ U w := fun a ha => Set.mem_iUnion.mpr ⟨0, ha⟩
  have hU (w : S) : (U w).Countable := by
    refine Set.countable_iUnion fun m => ?_
    induction m generalizing w with
    | zero =>
      change (T₀ w).Countable
      refine Set.Countable.insert 0 ?_
      split_ifs <;> simp
    | succ m ih =>
      simp only [T, Function.iterate_succ_apply']
      exact (ih w).union (Set.countable_iUnion fun v => Set.countable_iUnion fun f =>
        (ih v).image _)
  have hclosed (w v : S) (f : s w v) (a : Γ(B, W v)) (ha : a ∈ U v) : t w v f a ∈ U w := by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ha
    refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
    simp only [T, Function.iterate_succ_apply']
    exact Or.inr (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨f, a, hm, rfl⟩⟩)
  choose e he using fun w => (hU w).exists_eq_range ⟨0, hT₀ w (Set.mem_insert _ _)⟩
  choose C q hC hq hinj using fun w : S =>
    exists_hom_app_eq_zero_iff (B := B) (hW w) (Submodule.span Γ(X, W w) (U w))
  have := isQuasicoherent_pi C
  let Q : B ⟶ ∏ᶜ C := Pi.lift q
  have := isQuasicoherent_kernel Q
  have hQ (w : S) (V : X.Opens) (y : Γ(kernel Q, V)) : (q w).app V ((kernel.ι Q).app V y) = 0 := by
    rw [← Pi.lift_π q w, ← ConcreteCategory.comp_apply, ← Hom.comp_app,
      kernel.condition_assoc, zero_comp]
    rfl
  have hmem (w : S) (a : Γ(B, W w)) (ha : a ∈ U w) :
      ∃ y, (kernel.ι Q).app (W w) y = a := by
    refine exists_app_eq_of_exact (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk _ _ (kernel.condition Q)) (kernelIsKernel Q)) (W w) a ?_
    refine pi_ext C (W w) fun v => ?_
    rw [map_zero, ← ConcreteCategory.comp_apply, ← Hom.comp_app, Pi.lift_π]
    apply hinj v (W w)
    rw [res_app]
    refine Eq.trans ?_ (map_zero _).symm
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, (C v).isSheaf⟩
      (fun f : s v w => W w ⊓ W v ⊓ X.basicOpen f.1) (W w ⊓ W v)
      (fun f => homOfLE inf_le_left) (fun z hz => ?_) _ _ fun f => ?_
    · obtain ⟨f, hf, hzf⟩ := hscov v w z ⟨hz.2, hz.1⟩
      exact Opens.mem_iSup.mpr ⟨⟨f, hf⟩, hz, hzf⟩
    · have hf : (q v).app (X.basicOpen f.1) (B.res (hsV v w f.1 f.2) a) = 0 := by
        refine eq_zero_of_map_pow_smul_eq_zero f.1 (n v w f a) ?_
        rw [← Hom.app_smul, ← ht v w f a, ← res_app,
          (hq v _).mpr (Submodule.subset_span (hclosed v w f a ha))]
        simp [res]
      refine Eq.trans ?_ (map_zero _).symm
      change (C v).res inf_le_left ((q v).app (W w ⊓ W v) (B.res inf_le_left a)) = 0
      rw [res_app, res_res, ← res_res (hsV v w f.1 f.2) inf_le_right, ← res_app, hf]
      simp [res]
  choose g hg using fun (w : S) (m : ℕ) =>
    hmem w (e w m) ((he w).symm ▸ Set.mem_range_self m)
  refine ⟨kernel Q, kernel.ι Q, g, inferInstance, inferInstance, fun w => ?_,
    hmem w₀ x (hT₀ w₀ (Set.mem_insert_of_mem _ (by simp)))⟩
  refine top_le_iff.1 fun y _ => ?_
  let φ := (kernel.ι Q).appLinearMap (W w)
  have hy : φ y ∈ Submodule.map φ (Submodule.span Γ(X, W w) (Set.range (g w))) := by
    rw [Submodule.map_span]
    refine (Submodule.span_mono ?_) ((hq w _).mp (hQ w _ y))
    rw [he w]
    rintro _ ⟨m, rfl⟩
    exact ⟨g w m, Set.mem_range_self m, hg w m⟩
  obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hy
  exact (app_injective_of_mono (kernel.ι Q) _ hzy) ▸ hz

end AlgebraicGeometry.Scheme.Modules

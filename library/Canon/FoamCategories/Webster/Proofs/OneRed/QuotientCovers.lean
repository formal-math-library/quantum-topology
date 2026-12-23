/-
Resolutions in C↑ of a quotient from the resolved parts of its kernel.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.ResolvedBalance
import Canon.Lemmas.FloerLinks.Homology.InduceQuotient
import Canon.Lemmas.FloerLinks.Webster.SlopeRecursion
import Canon.Lemmas.GradedModule.InduceFinite

/-!
# Slope one for a quotient, read on `Ext`

Let a block be the quotient of a graded algebra `T` over which its modules have covers of slope
`D`, and let the kernel be resolved, idempotent by idempotent, by summands killed in the block
except at the place `L ≥ 1`, where their shifts are at least `s ≥ (L + 1) D`. The syzygies over
`T`, induced to the block, form sequences that are short exact except for a kernel at the place
`L` that vanishes up to `m + s`. Shifting the degree of `Ext` along these sequences shows that the
`p`-th `Ext` into simple modules vanishes below the bound of slope `D`.

## Main results

* `FloerLinks.Webster.OneRed.subsingleton_ext_of_steps`
* `FloerLinks.Webster.OneRed.hasUpperResolutions_of_isResolved`
-/

universe w u v w' w''

open CategoryTheory Limits CategoryTheory.Abelian

noncomputable section

namespace FloerLinks.Webster.OneRed

section Steps

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]

/-- `Ext` out of an object is trivial when it is for an object that it is a retract of. -/
theorem subsingleton_ext_of_retract {X Y N : A} {n : ℕ} (f : X ⟶ Y) (g : Y ⟶ X) (h : f ≫ g = 𝟙 X)
    [Subsingleton (Ext Y N n)] : Subsingleton (Ext X N n) :=
  subsingleton_of_forall_eq 0 fun x => by
    rw [← Ext.mk₀_id_comp x, ← h, ← Ext.mk₀_comp_mk₀_assoc,
      Subsingleton.elim ((Ext.mk₀ g).comp x (zero_add n)) 0, Ext.comp_zero]

/-- **`Ext` along steps.** Exact steps `Z (i + 1) ⟶ X i ⟶ Z i ⟶ 0` with projective middle carry
the vanishing of maps out of `X p` to the `p`-th `Ext` out of `Z 0`, if the kernels of the steps
have trivial `Ext` two degrees below. -/
theorem subsingleton_ext_of_steps {N : A} {X Z : ℕ → A} (π : ∀ i, X i ⟶ Z i) [∀ i, Epi (π i)]
    [∀ i, Projective (X i)] (ι : ∀ i, Z (i + 1) ⟶ X i) (w : ∀ i, ι i ≫ π i = 0)
    (hex : ∀ i, (ShortComplex.mk (ι i) (π i) (w i)).Exact) {p : ℕ}
    (hX : ∀ f : X p ⟶ N, f = 0)
    (hker : ∀ i r, i + r + 2 = p → Subsingleton (Ext (kernel (ι i)) N r)) :
    ∀ r i, i + r = p → Subsingleton (Ext (Z i) N r) := by
  intro r
  induction r with
  | zero =>
    intro i hi
    obtain rfl : i = p := hi
    refine subsingleton_of_forall_eq 0 fun x => Ext.addEquiv₀.injective ?_
    rw [map_zero, ← cancel_epi (π i), comp_zero]
    exact hX _
  | succ r ih =>
    intro i hi
    let a : Z (i + 1) ⟶ kernel (π i) := kernel.lift (π i) (ι i) (w i)
    have ha : Epi a := (ShortComplex.mk (ι i) (π i) (w i)).exact_iff_epi_kernel_lift.1 (hex i)
    have hlift : a ≫ kernel.ι (π i) = ι i := kernel.lift_ι _ _ _
    have := ih (i + 1) (by omega)
    -- the image of a step
    have himage : Subsingleton (Ext (kernel (π i)) N r) := by
      let S := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel a) }
      refine subsingleton_of_forall_eq 0 fun x => ?_
      have h0 : (Ext.mk₀ a).comp x (zero_add r) = 0 := Subsingleton.elim _ _
      rcases r with - | r
      · refine Ext.precomp_mk₀_injective_of_epi N a ?_
        rw [map_zero]
        exact h0
      · obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS N x h0 (add_comm 1 r)
        have := hker i r (by omega)
        have : Subsingleton (Ext (kernel a) N r) := by
          let e : kernel (ι i) ≅ kernel a :=
            kernelIsoOfEq hlift.symm ≪≫ kernelCompMono a (kernel.ι (π i))
          exact subsingleton_ext_of_retract e.inv e.hom e.inv_hom_id
        rw [Subsingleton.elim y 0, Ext.comp_zero]
    let S := ShortComplex.mk (kernel.ι (π i)) (π i) (kernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS N x (Ext.eq_zero_of_projective _)
      (add_comm 1 r)
    rw [Subsingleton.elim y 0, Ext.comp_zero]

end Steps

section Induce

open GradedModuleCatB

variable {A B : Type u} [Ring A] [Ring B] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] (φ : A →+* B)

/-- Induction is exact on the right. -/
theorem exists_induceMap_eq_of_induceMk_eq_zero
    {L P M : GradedModuleCatB 𝒜} (i : L ⟶ P) (π : P ⟶ M) (hπ : Function.Surjective π.1)
    (hex : ∀ x, π.1 x = 0 → ∃ y, i.1 y = x) {v : P}
    (hv : induceMk φ.toNonUnitalRingHom M 1 (π.1 v) = 0) :
    ∃ y, induceMap φ.toNonUnitalRingHom i.1 y = induceMk φ.toNonUnitalRingHom P 1 v := by
  let R := LinearMap.range (induceMap φ.toNonUnitalRingHom i.1)
  let η : P →+ _ := R.mkQ.toAddMonoidHom.comp (induceMkHom φ.toNonUnitalRingHom P 1)
  have hker : π.1.toAddMonoidHom.ker ≤ η.ker := fun x hx => by
    obtain ⟨y, rfl⟩ := hex x hx
    exact (Submodule.Quotient.mk_eq_zero R).2 ⟨induceMk φ.toNonUnitalRingHom L 1 y, rfl⟩
  let g := π.1.toAddMonoidHom.liftOfSurjective hπ ⟨η, hker⟩
  have hg : ∀ x, g (π.1 x) = η x :=
    π.1.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨η, hker⟩
  have hsmul : ∀ (a : A) (m : M), g (a • m) = φ.toNonUnitalRingHom a • g m := fun a m => by
    obtain ⟨x, rfl⟩ := hπ m
    rw [← map_smul, hg, hg]
    show R.mkQ (induceMk φ.toNonUnitalRingHom P 1 (a • x)) = _
    rw [induceMk_one_smul, map_smul]
    rfl
  have h := congrArg (induceLift φ.toNonUnitalRingHom g hsmul) hv
  rw [induceLift_mk, map_zero, one_smul, hg] at h
  exact (Submodule.Quotient.mk_eq_zero R).1 h

end Induce

open KLR KLR.CupCap QuantumGroup FoamCat.Webster GradedModuleCatB

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)
  {T : Type (max u v)} [Ring T] [Algebra k T] {deg : ℤ → Submodule k T} [GradedAlgebra deg]
  (φ : T →+* TensorProductAlgebra Q ls ν)
  (hφ : ∀ n, ∀ a ∈ deg n,
    φ a ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ls ν n)
  (hk : ∀ (c : k) a, φ (c • a) = c • φ a) (hsurj : Function.Surjective φ)
  {σ : Type w'} {e : σ → T} (he : ∀ s, e s * e s = e s) (he0 : ∀ s, e s ∈ deg 0)
  {J : Type w''} [Fintype J] {zz : J → σ}

include hφ hk hsurj he he0 in
/-- **Slope one for the quotient.** If the modules of the block have resolutions of slope `D`
over `T` and the parts of the kernel at idempotents that sum to one in the block are resolved by
summands killed in the block except at the place `L`, of shifts at least `s ≥ (L + 1) D` there,
the block has resolutions in `C↑`. -/
theorem hasUpperResolutions_of_isResolved {n : J → ℕ} (hone : φ (∑ j, e (zz j)) = 1) {L : ℕ}
    {s : ℤ} (hL : 1 ≤ L)
    (hK : ∀ j, IsResolved e deg (n j)
      (fun p t c => (p + 1 ≠ L → φ (e t) = 0) ∧ (p + 1 = L → s ≤ c))
      (fun _ : Unit => 0) (asColumn {r | e (zz j) * r = r ∧ φ r = 0}))
    (hs : ((L + 1 : ℕ) : ℤ) * D ≤ s) {Low : ℤ → ObjectProperty (GradedModuleCatB deg)}
    (hLow : ∀ n P, Low n P → Module.Finite T P ∧ ∀ j ≤ n, P.deg j = ⊥) {c : ℤ}
    (hres : ∀ (m : ℤ) (X : GradedModuleCatB deg), isFiniteDimensional k deg X →
      (∀ j ≤ m, X.deg j = ⊥) → IsResolvable Low (D : ℤ) (m - c) X) :
    HasUpperResolutions C Q D ls ν := by
  let := HasExt.standard (Mod C Q D ls ν)
  have := preservesHomology_forget C Q D ls ν
  refine hasUpperResolutions_of_subsingleton_ext C Q D ls ν c fun m M hM p => ?_
  induction p using Nat.strong_induction_on generalizing m M with
  | h p ih =>
    intro N hN
    let M₀ := (GradedModuleCatB.restrict φ.toNonUnitalRingHom hφ).obj M.obj
    have hlow₀ : ∀ j ≤ m, M₀.deg j = ⊥ := fun j hj => (AddSubgroup.eq_bot_iff_forall _).2
      fun x hx => Subtype.ext ((AddSubgroup.eq_bot_iff_forall _).1 (hM j hj) _ hx)
    choose cP cπ hcproj hclow hcepi hcres using
      fun (x : {x : ℤ × GradedModuleCatB deg // IsResolvable Low (D : ℤ) x.1 x.2}) =>
        x.2.exists_cover
    let syz : ℕ → {x : ℤ × GradedModuleCatB deg // IsResolvable Low (D : ℤ) x.1 x.2} :=
      Nat.rec ⟨(m - c, M₀), hres m M₀
        (isFiniteDimensional_restrict φ.toNonUnitalRingHom hφ hk M.obj M.2) hlow₀⟩
        fun _ x => ⟨(x.1.1 + D, kernel (cπ x)), hcres x⟩
    have hbound : ∀ i : ℕ, (syz i).1.1 = m - c + i * D := fun i => by
      induction i with
      | zero => show m - c = _; simp
      | succ i hi =>
        show (syz i).1.1 + (D : ℤ) = _
        rw [hi]
        push_cast
        ring
    let P (i : ℕ) : GradedModuleCatB deg := cP (syz i)
    let π (i : ℕ) : P i ⟶ (syz i).1.2 := cπ (syz i)
    let ι (i : ℕ) : (syz (i + 1)).1.2 ⟶ P i := kernel.ι (cπ (syz i))
    have hπ : ∀ i, Function.Surjective (π i).1 := fun i =>
      @surjective_of_epi_hom _ _ _ _ _ _ _ _ _ (π i) (hcepi (syz i))
    have hι : ∀ i, Function.Injective (ι i).1 := fun i =>
      injective_of_mono (kernel.ι (cπ (syz i)))
    have hzero : ∀ i y, (π i).1 ((ι i).1 y) = 0 := fun i y =>
      congrArg (fun t : _ ⟶ (syz i).1.2 => t.1 y) (kernel.condition (π i))
    have hex : ∀ i x, (π i).1 x = 0 → ∃ y, (ι i).1 y = x := fun i x hx => by
      obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (kernelIsKernel (π i)) (kernelι (π i))
        (kernelι_comp (π i))
      exact ⟨l.1 ⟨x, hx⟩, congrArg (fun t : kernelObj (π i) ⟶ P i => t.1 ⟨x, hx⟩) hl⟩
    have hPfin : ∀ i, Module.Finite T (P i) := fun i => (hLow _ _ (hclow (syz i))).1
    have hproj : ∀ i, Module.Projective T (P i) := fun i => by
      have := hPfin i
      refine (isFGProjective_of_exists_section (P i) fun N' _ g hg => ?_).2
      have : Epi g := ⟨fun a b hab => hom_ext_apply fun y => by
        obtain ⟨x, rfl⟩ := hg y
        exact congrArg (fun t : N' ⟶ _ => t.1 x) hab⟩
      exact (hcproj (syz i)).factors (𝟙 (P i)) g
    let F := GradedModuleCatB.induce φ.toNonUnitalRingHom hφ
    let X (i : ℕ) : Mod C Q D ls ν := ⟨F.obj (P i), by
      have := hPfin i
      exact (finiteModules_iff_finite C Q D ls ν _).2 (finite_induce_obj φ hφ (P i) hsurj)⟩
    let Z (i : ℕ) : Mod C Q D ls ν := ⟨F.obj (syz i).1.2, by
      have := hPfin i
      have := Module.Finite.of_surjective (π i).1 (hπ i)
      exact (finiteModules_iff_finite C Q D ls ν _).2 (finite_induce_obj φ hφ _ hsurj)⟩
    let πA (i : ℕ) : X i ⟶ Z i := ObjectProperty.homMk (F.map (π i))
    let ιA (i : ℕ) : Z (i + 1) ⟶ X i := ObjectProperty.homMk (F.map (ι i))
    have : ∀ i, Epi (πA i) := fun i => GradedModuleCatB.epi_of_surjective (πA i) fun y => by
      obtain ⟨x, rfl⟩ := surjective_induceMk_one φ _ hsurj y
      obtain ⟨v, rfl⟩ := hπ i x
      exact ⟨induceMk φ.toNonUnitalRingHom (P i) 1 v, rfl⟩
    have : ∀ i, Projective (X i) := fun i =>
      have := hproj i
      (projective_mod_iff C Q D ls ν (X i)).2 (projective_induce_obj φ hφ (P i))
    have hw : ∀ i, ιA i ≫ πA i = 0 := fun i => ObjectProperty.hom_ext _ (hom_ext_apply fun y => by
      obtain ⟨x, rfl⟩ := surjective_induceMk_one φ _ hsurj y
      show induceMk φ.toNonUnitalRingHom _ 1 ((π i).1 ((ι i).1 x)) =
        (0 : (F.obj (syz i).1.2).carrier)
      rw [hzero]
      exact induceMk_zero_right _ _ 1)
    have hAex : ∀ i, (ShortComplex.mk (ιA i) (πA i) (hw i)).Exact := fun i => by
      rw [← (ShortComplex.mk (ιA i) (πA i) (hw i)).exact_map_iff_of_faithful
        (TensorProductAlgebra.FMod.forget _ _ Q ls ν), ShortComplex.moduleCat_exact_iff]
      intro y hy
      obtain ⟨v, rfl⟩ := surjective_induceMk_one φ (P i) hsurj y
      exact exists_induceMap_eq_of_induceMk_eq_zero φ (ι i) (π i) (hπ i) (hex i) hy
    -- what a step kills in low degrees
    have hbal : ∀ i j, (i + 1 ≠ L ∨ j ≤ m + s) → ∀ y ∈ (Z (i + 1)).obj.deg j,
        (ιA i).hom.1 y = 0 → y = 0 := fun i j hij y hy hy0 => by
      obtain ⟨x, hx, rfl⟩ := exists_induceMk_one_eq φ hφ _ hsurj hy
      have := hproj i
      refine induceMk_one_eq_zero_of_mem φ _ ?_
      refine mem_ker_smul_top_of_isResolved φ he he0 hone hK ι π hι hπ hzero hex hproj
        (M := fun i => (syz i).1.2) (fun j' t a hta z hz hzdeg => ?_) hx
        (mem_ker_smul_top_of_induceMk_eq_zero φ (P i) hy0)
      by_cases hi : i + 1 = L
      · have hj := hij.resolve_left fun h => h hi
        have := hta.2 hi
        exact (AddSubgroup.eq_bot_iff_forall _).1 (hlow₀ (j - a) (by omega)) z hzdeg
      · refine hz.symm.trans (Subtype.ext ?_)
        show φ (e t) • (z : M₀).1 = 0
        rw [hta.1 hi, zero_smul]
    have hklow : ∀ i j, (i + 1 ≠ L ∨ j ≤ m + s) → (kernel (ιA i)).obj.deg j = ⊥ := fun i j hij =>
      (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => by
        have hinj : Function.Injective (kernel.ι (ιA i)).hom.1 := (ModuleCat.mono_iff_injective
          ((TensorProductAlgebra.FMod.forget _ _ Q ls ν).map (kernel.ι (ιA i)))).1 inferInstance
        exact hinj ((hbal i j hij _ ((kernel.ι (ιA i)).hom.2 _ _ hy) (congrArg
          (fun t : kernel (ιA i) ⟶ X i => t.hom.1 y) (kernel.condition (ιA i)))).trans
            (map_zero _).symm)
    -- the module is the first induced syzygy
    let f : Z 0 ⟶ M := ObjectProperty.homMk
      (induceLiftHom φ.toNonUnitalRingHom hφ (N := M.obj) (𝟙 M₀))
    have hf : ∀ x : M₀, f.hom.1 (induceMk φ.toNonUnitalRingHom M₀ 1 x) = x.1 := fun x =>
      (induceLiftHom_mk φ.toNonUnitalRingHom hφ (N := M.obj) (𝟙 M₀) 1 x).trans (one_smul _ _)
    have : Epi f := GradedModuleCatB.epi_of_surjective f fun x =>
      ⟨_, hf ⟨x, by show φ 1 • x = x; rw [map_one, one_smul]⟩⟩
    have : Mono f := ⟨fun a b hab => ObjectProperty.hom_ext _ (hom_ext_apply fun y => by
      have h := congrArg (fun t => t.hom.1 y) hab
      obtain ⟨x, hx⟩ := surjective_induceMk_one φ M₀ hsurj (a.hom.1 y)
      obtain ⟨x', hx'⟩ := surjective_induceMk_one φ M₀ hsurj (b.hom.1 y)
      rw [← hx, ← hx']
      refine congrArg _ (Subtype.ext ((hf x).symm.trans (Eq.trans ?_ (hf x'))))
      rw [hx, hx']
      exact h)⟩
    have := isIso_of_mono_of_epi f
    have hp : Subsingleton (Ext (Z 0) N p) := by
      refine subsingleton_ext_of_steps πA ιA hw hAex (fun g => ?_) (fun i r hr => ?_) p 0
        (zero_add p)
      · refine eq_zero_of_isLow_isBelow le_rfl (fun j hj => (AddSubgroup.eq_bot_iff_forall _).2
          fun y hy => ?_) hN.2 g
        obtain ⟨v, hv, rfl⟩ := exists_induceMk_one_eq φ hφ (P p) hsurj hy
        rw [(AddSubgroup.eq_bot_iff_forall _).1
          ((hLow _ _ (hclow (syz p))).2 j (by rw [hbound]; exact hj)) v hv]
        exact induceMk_zero_right _ _ 1
      · by_cases hi : i + 1 = L
        · refine ih r (by omega) (m + s) (kernel (ιA i)) (fun j hj => hklow i j (Or.inr hj)) N
            ⟨hN.1, fun j hj => hN.2 j ?_⟩
          have hpr : (p : ℤ) = r + ((L + 1 : ℕ) : ℤ) := by omega
          rw [hpr, add_mul]
          linarith
        · have hk0 : IsZero (kernel (ιA i)) :=
            isZero_of_deg_eq_bot C Q D ls ν _ fun j => hklow i j (Or.inl hi)
          exact subsingleton_of_forall_eq 0 fun x => by
            rw [← Ext.mk₀_id_comp x, hk0.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
    exact subsingleton_ext_of_retract (inv f) f (IsIso.inv_hom_id f)

end FloerLinks.Webster.OneRed

end

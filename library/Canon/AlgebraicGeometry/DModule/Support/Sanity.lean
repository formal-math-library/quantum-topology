import Canon.AlgebraicGeometry.DModule.Support
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial DModule

universe u w

namespace SupportSanity

section Sheaf

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Isomorphic sheaves of modules have the same support. -/
lemma support_congr {M N : SheafOfModules.{u} R} (e : M ≅ N) : M.support = N.support := by
  ext x
  simp only [SheafOfModules.support, TopCat.Presheaf.stalkSupport, Set.mem_ofPred_eq]
  exact not_congr ⟨fun h => h.of_iso ((TopCat.Presheaf.stalkFunctor _ x).mapIso
      ((SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf _).mapIso e.symm)),
    fun h => h.of_iso ((TopCat.Presheaf.stalkFunctor _ x).mapIso
      ((SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf _).mapIso e))⟩

/-- Degenerate (`supp 0 = ∅`): a zero sheaf of modules has empty support. -/
theorem support_eq_empty_of_isZero {M : SheafOfModules.{u} R} (h : IsZero M) :
    M.support = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => hx ((TopCat.Presheaf.stalkFunctor _ x).map_isZero
    ((SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf _).map_isZero h))

open AlgebraicGeometry in
/-- Every stalk of `𝒪_X` is nonzero (the germ of `1` is not `0`). -/
lemma nontrivial_stalk_unit (Z : AlgebraicGeometry.Scheme.{u}) (x : Z) :
    Nontrivial ((AlgebraicGeometry.Scheme.Modules.presheaf
      (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)).stalk x) := by
  refine ⟨⟨(AlgebraicGeometry.Scheme.Modules.presheaf
    (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)).germ ⊤ x trivial
    (show Γ(Z, ⊤) from 1), 0, fun h => ?_⟩⟩
  rw [← map_zero ((AlgebraicGeometry.Scheme.Modules.presheaf
    (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)).germ ⊤ x trivial).hom] at h
  obtain ⟨W, hxW, i, j, hW⟩ := TopCat.Presheaf.germ_eq _ x (U := ⊤) (V := ⊤) trivial trivial _ _ h
  have h1 : (Z.presheaf.map i.op (1 : Γ(Z, ⊤))) = 0 := by
    rw [map_zero] at hW
    exact hW
  have h2 := congrArg (Z.presheaf.germ W x hxW) h1
  simp only [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- Instance (`R = 𝒪_X`, not a `D_λ`; the sheaf of rings `𝒪_X` as a module over itself): the
structure sheaf of a scheme is supported everywhere. -/
theorem support_unit (Z : AlgebraicGeometry.Scheme.{u}) :
    (SheafOfModules.unit Z.ringCatSheaf).support = Set.univ :=
  Set.eq_univ_of_forall fun x => by
    simp only [SheafOfModules.support, TopCat.Presheaf.stalkSupport, Set.mem_ofPred_eq,
      AddCommGrpCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
    exact nontrivial_stalk_unit Z x

/-- If `1 ≠ 0` in `R(W)` for every open `W ∋ x`, then `x ∈ supp R` (`R` as a module over
itself). -/
lemma mem_support_unit_of_one_ne_zero (x : X)
    (h : ∀ W : Opens X, x ∈ W → (1 : R.obj.obj (Opposite.op W)) ≠ 0) :
    x ∈ (SheafOfModules.unit R).support := by
  simp only [SheafOfModules.support, TopCat.Presheaf.stalkSupport, Set.mem_ofPred_eq,
    AddCommGrpCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
  let P : TopCat.Presheaf AddCommGrpCat.{u} X :=
    (SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf _).obj (SheafOfModules.unit R)
  refine ⟨⟨P.germ ⊤ x trivial (show R.obj.obj (Opposite.op ⊤) from 1), 0, fun e => ?_⟩⟩
  obtain ⟨W, hxW, i, j, hW⟩ := TopCat.Presheaf.germ_eq _ x (U := ⊤) (V := ⊤) trivial trivial _ _
    (e.trans (map_zero (P.germ ⊤ x trivial).hom).symm)
  exact h W hxW (by rw [map_zero] at hW; exact (map_one (R.obj.map i.op).hom).symm.trans hW)

open AlgebraicGeometry Opposite in
/-- `1 ≠ 0` in every section ring `D_X(W)` over an open `W ∋ x`: if `1 = 0` there, then by
local injectivity of sheafification `1 = 0` in `diffOpFamilies` on some `V ∋ x`, hence on the
affine `A ∋ x` inside `V` the identity of `Γ(X, A)` vanishes, while `Γ(X, A) → 𝒪_{X,x}` sends
`1` to `1 ≠ 0`. -/
lemma diffOpSheaf_one_ne_zero {k : Type u} [CommRing k] (Z : AlgebraicGeometry.Scheme.{u})
    (ι : k →+* Γ(Z, ⊤)) (W : Z.Opens) (x : Z) (hx : x ∈ W) :
    (1 : (Z.diffOpSheaf ι).obj.obj (op W)) ≠ 0 := fun h => by
  have h' : (toSheafify (Opens.grothendieckTopology Z) (Z.diffOpPresheaf ι)).app (op W) 1 =
      (toSheafify (Opens.grothendieckTopology Z) (Z.diffOpPresheaf ι)).app (op W) 0 := by
    rw [map_one, map_zero]; exact h
  obtain ⟨V, f, hf, hxV⟩ := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology Z) _ _ _ h' x hx
  obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAV⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  have h1 : (1 : Z.diffOpFamilies ι V) = 0 := by
    simp only [Presheaf.equalizerSieve_apply, map_one, map_zero] at hf
    exact hf
  have h2 : (1 : Γ(Z, A)) = 0 := congrArg (fun P : Z.diffOpFamilies ι V =>
    P.1 ⟨⟨A, hA⟩, (show (A : Set Z) ⊆ V from hAV)⟩ (1 : Γ(Z, A))) h1
  have h3 := congrArg (Z.presheaf.germ A x hxA) h2
  simp only [map_one, map_zero] at h3
  exact one_ne_zero h3

open AlgebraicGeometry in
/-- Test (`supp D_λ = X`, at the untwisted `D_λ = D_X`, the library's `diffOpSheaf`, as a
module over itself): the sheaf of differential operators is supported everywhere. -/
theorem support_unit_diffOpSheaf {k : Type u} [CommRing k] (Z : AlgebraicGeometry.Scheme.{u})
    (ι : k →+* Γ(Z, ⊤)) : (SheafOfModules.unit (Z.diffOpSheaf ι)).support = Set.univ :=
  Set.eq_univ_of_forall fun x =>
    mem_support_unit_of_one_ne_zero x fun W hx => diffOpSheaf_one_ne_zero Z ι W x hx

/-- Agreement: on `𝒪_X`-modules the support is `Scheme.Modules.support`. -/
theorem support_eq_schemeModules_support {Z : AlgebraicGeometry.Scheme.{u}} (M : Z.Modules) :
    SheafOfModules.support M = AlgebraicGeometry.Scheme.Modules.support M :=
  rfl

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- Degenerate: a zero complex has empty support. -/
theorem sheafSupport_eq_empty_of_isZero {K : DerivedCategory (SheafOfModules.{u} R)}
    (h : IsZero K) : DerivedCategory.sheafSupport K = ∅ := by
  simp only [DerivedCategory.sheafSupport, Set.iUnion_eq_empty]
  exact fun p => support_eq_empty_of_isZero ((DerivedCategory.homologyFunctor _ p).map_isZero h)

/-- Characterisation (all integer degrees count, negative ones included): a sheaf placed in any
degree `n : ℤ` contributes its support, `supp V ⊆ supp (V[-n])`. -/
theorem support_subset_sheafSupport_single (n : ℤ) (M : SheafOfModules.{u} R) :
    M.support ⊆ DerivedCategory.sheafSupport ((DerivedCategory.singleFunctor _ n).obj M) := by
  intro x hx
  simp only [DerivedCategory.sheafSupport, Set.mem_iUnion]
  exact ⟨n, (Set.ext_iff.1 (support_congr
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ n).app M)) x).2 hx⟩

/-- A sheaf placed in degree `n` has no support outside its own, `supp (V[-n]) ⊆ supp V`
(the homology in degrees `p ≠ n` vanishes). -/
lemma sheafSupport_single_subset (n : ℤ) (M : SheafOfModules.{u} R) :
    DerivedCategory.sheafSupport ((DerivedCategory.singleFunctor _ n).obj M) ⊆ M.support := by
  intro x hx
  simp only [DerivedCategory.sheafSupport, Set.mem_iUnion] at hx
  obtain ⟨p, hp⟩ := hx
  by_cases hpn : p = n
  · subst hpn
    exact (Set.ext_iff.1 (support_congr
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ p).app M)) x).1 hp
  · have hz : IsZero ((DerivedCategory.homologyFunctor _ p).obj
        ((DerivedCategory.singleFunctor _ n).obj M)) :=
      IsZero.of_iso (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hpn)
        ((DerivedCategory.homologyFunctor _ p).mapIso
            ((DerivedCategory.singleFunctorIsoCompQ _ n).app M) ≪≫
          (DerivedCategory.homologyFunctorFactors _ p).app _)
    rw [support_eq_empty_of_isZero hz] at hp
    exact hp.elim

/-- Characterisation (the single complex): a sheaf `V` placed in any degree `n : ℤ` has exactly
the support of `V`, `supp (V[-n]) = supp V` (this fails for an all-or-nothing notion of
support). -/
theorem sheafSupport_single (n : ℤ) (M : SheafOfModules.{u} R) :
    DerivedCategory.sheafSupport ((DerivedCategory.singleFunctor _ n).obj M) = M.support :=
  (sheafSupport_single_subset n M).antisymm (support_subset_sheafSupport_single n M)

end Sheaf

section AffineLine

variable (k : Type) [Field k] [CharZero k]

/-- The fibre coordinate `ξ` of `T*𝔸¹`. -/
abbrev fibreCoord : CotangentCoordRing k 1 := X (Sum.inr 0)

/-- The zero section `{ξ = 0}` of `T*𝔸¹`. -/
abbrev zeroSection : Set (PrimeSpectrum (CotangentCoordRing k 1)) :=
  PrimeSpectrum.zeroLocus {fibreCoord k}

omit [CharZero k] in
variable {k} in
/-- Multiplication operators have order `< j + 1` for every `j`. -/
lemma mulLeft_mem_orderLT {n : ℕ} (g : MvPolynomial (Fin n) k) (j : ℕ) :
    LinearMap.mulLeft k g ∈
      Algebra.diffOpOrderLT (AlgHom.id k (MvPolynomial (Fin n) k)) (j + 1) := by
  rw [Algebra.mem_diffOpOrderLT_succ]
  intro b
  convert zero_mem (Algebra.diffOpOrderLT (AlgHom.id k (MvPolynomial (Fin n) k)) j)
  refine LinearMap.ext fun x => ?_
  simp [Algebra.diffOpCommutator, mul_left_comm]

/-- The multiplication operator by `g` as a differential operator. -/
def mulOp (g : MvPolynomial (Fin 1) k) : Algebra.diffOp k (MvPolynomial (Fin 1) k) :=
  ⟨LinearMap.mulLeft k g, by
    show _ ∈ Algebra.diffOpAlong _
    exact Submodule.mem_iSup_of_mem 1 (mulLeft_mem_orderLT g 0)⟩

omit [CharZero k] in
variable {k} in
/-- `[∂, b] = ∂b`. -/
lemma commutator_pderiv (b : MvPolynomial (Fin 1) k) :
    Algebra.diffOpCommutator (AlgHom.id k (MvPolynomial (Fin 1) k))
      ((pderiv 0 : Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) :
        Module.End k (MvPolynomial (Fin 1) k)) b = LinearMap.mulLeft k (pderiv 0 b) := by
  refine LinearMap.ext fun x => ?_
  simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, Derivation.coeFn_coe, Derivation.leibniz,
    smul_eq_mul]
  ring

omit [CharZero k] in
variable {k} in
/-- `∂ = d/dx` has order `< 2`. -/
lemma pderiv_mem_orderLT :
    ((pderiv 0 : Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) :
      Module.End k (MvPolynomial (Fin 1) k)) ∈
        Algebra.diffOpOrderLT (AlgHom.id k (MvPolynomial (Fin 1) k)) (1 + 1) :=
  (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [commutator_pderiv]
    exact mulLeft_mem_orderLT _ 0

/-- `∂ = d/dx` as a differential operator of order `≤ 1`. -/
def derivOp : Algebra.diffOp k (MvPolynomial (Fin 1) k) :=
  ⟨((pderiv 0 : Derivation k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) :
      Module.End k (MvPolynomial (Fin 1) k)), by
    show _ ∈ Algebra.diffOpAlong _
    exact Submodule.mem_iSup_of_mem 2 pderiv_mem_orderLT⟩

/-- The filtration `F^j = A` of `O_X = A`. -/
def topFiltration :
    Algebra.DModuleFiltration k (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k) where
  piece _ := ⊤
  smul_mem _ _ _ _ := AddSubgroup.mem_top _
  exhaustive _ := ⟨0, AddSubgroup.mem_top _⟩

/-- The filtration `F^j = 0` of a zero module. -/
def botFiltration (F : Type) [AddCommGroup F] [Subsingleton F]
    [Module (Algebra.diffOp k (MvPolynomial (Fin 1) k)) F] :
    Algebra.DModuleFiltration k (MvPolynomial (Fin 1) k) F where
  piece _ := ⊥
  smul_mem _ _ m _ := by rw [Subsingleton.elim m 0, smul_zero]; exact zero_mem _
  exhaustive m := ⟨0, by rw [Subsingleton.elim m 0]; exact zero_mem _⟩

variable {k} in
/-- On `𝔸¹`, `σ_i(P) = (ad_x^i P)(1)/i! · ξ^i`. -/
lemma symbol_one (i : ℕ) (P : Module.End k (MvPolynomial (Fin 1) k)) :
    symbol k 1 i P = C ((i.factorial : k))⁻¹ * rename Sum.inl ((adCoord k 1 0 ^ i) P 1) *
      X (Sum.inr 0) ^ i := by
  simp [symbol, Finset.Nat.antidiagonalTuple_one, List.ofFn_succ]

/-- `σ_1(∂) = ξ`. -/
lemma symbol_derivOp : symbol k 1 1 (derivOp k) = fibreCoord k := by
  rw [symbol_one]
  simp [derivOp, adCoord]

/-- `ξ` lies in the characteristic ideal of `(O_X, F^j = A)`. -/
lemma fibreCoord_mem_charIdeal : fibreCoord k ∈ charIdeal (topFiltration k) :=
  Ideal.subset_span ⟨1, derivOp k, pderiv_mem_orderLT,
    fun j m _ => by rw [Nat.add_comm]; exact AddSubgroup.mem_top _, (symbol_derivOp k).symm⟩

omit [CharZero k] in
/-- The filtration `F^j = O_X` of `O_X` on `𝔸¹` is good. -/
lemma isGood_topFiltration : IsGood (topFiltration k) := by
  refine ⟨{(1, 0)}, fun j => le_antisymm (fun g _ => AddSubgroup.subset_closure ?_) le_top⟩
  refine ⟨1, 0, Finset.mem_singleton_self _, Nat.zero_le _, mulOp k g, ?_, ?_⟩
  · rw [Nat.sub_zero]
    exact mulLeft_mem_orderLT g j
  · rw [Subalgebra.smul_def, Module.End.smul_def]
    simp [mulOp]

/-- `SS(O_X) ⊆ {ξ = 0}` on `𝔸¹`. -/
lemma singularSupport_affineLine_subset :
    singularSupport k 1 (MvPolynomial (Fin 1) k) ⊆ zeroSection k := fun _ hp =>
  (PrimeSpectrum.mem_zeroLocus _ _).2 (Set.singleton_subset_iff.2
    ((PrimeSpectrum.mem_zeroLocus _ _).1
      ((Set.iInter₂_subset (topFiltration k) (isGood_topFiltration k) :
        singularSupport k 1 _ ⊆ characteristicVariety (topFiltration k)) hp)
      (fibreCoord_mem_charIdeal k)))

/-- A zero module has empty singular support. -/
lemma singularSupport_of_subsingleton (F : Type) [AddCommGroup F] [Subsingleton F]
    [Module (Algebra.diffOp k (MvPolynomial (Fin 1) k)) F] : singularSupport k 1 F = ∅ := by
  refine Set.subset_empty_iff.1 ((Set.iInter₂_subset (botFiltration k F) ?_).trans ?_)
  · exact ⟨∅, fun j => AddSubgroup.ext fun m => by
      rw [Subsingleton.elim m 0]
      exact iff_of_true (zero_mem _) (zero_mem _)⟩
  · refine (PrimeSpectrum.zeroLocus_empty_iff_eq_top.2 ?_).subset
    rw [Ideal.eq_top_iff_one]
    refine Ideal.subset_span ⟨0, 1, ?_, fun j m _ => ?_, ?_⟩
    · refine (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun x => ?_
      simp [Algebra.diffOpCommutator]
    · rw [Subsingleton.elim ((1 : Algebra.diffOp k (MvPolynomial (Fin 1) k)) • m) 0]
      exact zero_mem _
    · rw [symbol_one]
      simp

/-- Test (Miličić, Example 8.2): `sing supp(O_1) = ∅`, since `Ch(O_1) = k × {0}` has no point
with `ξ ≠ 0`. -/
theorem singSupp_affineLine : singSupp k 1 (MvPolynomial (Fin 1) k) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x ⟨ξ, hξ, hmem⟩ => hξ ?_
  have h := (PrimeSpectrum.mem_zeroLocus _ _).1 (singularSupport_affineLine_subset k hmem)
    (Set.mem_singleton (fibreCoord k))
  funext i
  rw [Subsingleton.elim i 0]
  simpa [fibreCoord] using h

/-- Degenerate: the zero module has empty singular support. -/
theorem singSupp_punit : singSupp k 1 PUnit.{1} = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x ⟨ξ, _, hmem⟩ => ?_
  rw [singularSupport_of_subsingleton] at hmem
  exact hmem

/-- Non-degenerate (`sing supp` can be nonempty; the constant-`∅` definition fails): if
`Ch(F) = T*𝔸¹` (the value for a module with no good filtration), then `sing supp F = 𝔸¹`. -/
theorem singSupp_eq_univ_of_singularSupport_eq_univ (F : Type) [AddCommGroup F]
    [Module (Algebra.diffOp k (MvPolynomial (Fin 1) k)) F]
    (h : singularSupport k 1 F = Set.univ) : singSupp k 1 F = Set.univ :=
  Set.eq_univ_of_forall fun _ =>
    ⟨fun _ => 1, fun h1 => one_ne_zero (congrFun h1 0), by rw [h]; trivial⟩

/-- Instance (a proper, nonempty value depending on the base point, `n = 2`): if `Ch(F)` is the
conormal `{x₁ = 0, ξ₂ = 0}` of the line `x₁ = 0` (the characteristic variety of
`D/(D x₁ + D ∂₂)`), then `sing supp F` is that line. A definition ignoring `x`, or asking
`ξ i ≠ 0` for every `i`, fails. -/
theorem singSupp_conormal_line (F : Type) [AddCommGroup F]
    [Module (Algebra.diffOp k (MvPolynomial (Fin 2) k)) F]
    (h : singularSupport k 2 F = PrimeSpectrum.zeroLocus {X (Sum.inl 0), X (Sum.inr 1)}) :
    singSupp k 2 F = {x | x 0 = 0} := by
  ext x
  simp only [singSupp, h, PrimeSpectrum.mem_zeroLocus, Set.insert_subset_iff,
    Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, eval_X,
    Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ξ, -, hx, -⟩
    exact hx
  · intro hx
    exact ⟨![1, 0], fun h1 => one_ne_zero (congrFun h1 0), hx, rfl⟩

end AffineLine

section Coherent

variable {Z : AlgebraicGeometry.Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian Z]

/-- Degenerate (`Y = X`): `Coh_X(X) = Coh(X)`, the finitely presented `𝒪_X`-modules. -/
theorem coherentSupportedIn_top (M : Z.Modules) :
    Z.coherentSupportedIn ⊤ M ↔ SheafOfModules.IsFinitePresentation M :=
  ⟨And.left, fun h => ⟨h, fun _ _ => by simp⟩⟩

/-- Non-instance (`Y = ∅`): on a nonempty scheme, `𝒪_X` is not supported on the empty set. -/
theorem unit_not_mem_coherentSupportedIn_bot [Nonempty Z] :
    ¬ Z.coherentSupportedIn ⊥ (SheafOfModules.unit Z.ringCatSheaf) := fun h => by
  obtain ⟨x⟩ := ‹Nonempty Z›
  have := h.2 (show x ∈ (SheafOfModules.unit Z.ringCatSheaf).support by
    rw [support_unit]; trivial)
  simp at this

/-- Instance (a proper `Y` in general): a finitely presented `𝒪_X`-module lies in `Coh_Y(X)` for
`Y` the closure of its support. -/
theorem coherentSupportedIn_closure_support (M : Z.Modules)
    (h : SheafOfModules.IsFinitePresentation (R := Z.ringCatSheaf) M) :
    Z.coherentSupportedIn (Closeds.closure (SheafOfModules.support M)) M :=
  ⟨h, subset_closure⟩

/-- Characterisation (`α = 𝟙`): `mod^c(𝒪_X) = Coh(X)`, the finitely presented `𝒪_X`-modules. -/
theorem coherentModulesOver_id_iff (M : Z.Modules) :
    AlgebraicGeometry.Scheme.coherentModulesOver (𝟙 Z.ringCatSheaf) M ↔
      SheafOfModules.IsFinitePresentation M :=
  Iff.rfl

/-- Characterisation (`α = 𝟙`): `mod^c_Y(𝒪_X) = Coh_Y(X)`. -/
theorem coherentModulesOverSupportedIn_id_iff (Y : Closeds Z) (M : Z.Modules) :
    AlgebraicGeometry.Scheme.coherentModulesOverSupportedIn (𝟙 Z.ringCatSheaf) Y M ↔
      Z.coherentSupportedIn Y M :=
  Iff.rfl

/-- Non-instance (`α = 𝟙`, `Y = ∅`): on a nonempty scheme, `𝒪_X ∉ mod^c_∅(𝒪_X)`. -/
theorem unit_not_mem_coherentModulesOverSupportedIn_id_bot [Nonempty Z] :
    ¬ AlgebraicGeometry.Scheme.coherentModulesOverSupportedIn (𝟙 Z.ringCatSheaf) ⊥
      (SheafOfModules.unit Z.ringCatSheaf) := fun h =>
  unit_not_mem_coherentSupportedIn_bot ((coherentModulesOverSupportedIn_id_iff ⊥ _).1 h)

variable {A : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}} (α : Z.ringCatSheaf ⟶ A)

/-- Degenerate (`Y = X`): `mod^c_X(A) = mod^c(A)`. -/
theorem coherentModulesOverSupportedIn_top (M : SheafOfModules.{u} A) :
    AlgebraicGeometry.Scheme.coherentModulesOverSupportedIn α ⊤ M ↔
      AlgebraicGeometry.Scheme.coherentModulesOver α M :=
  ⟨And.left, fun h => ⟨h, fun _ _ => by simp⟩⟩

/-- Degenerate (`Y = ∅`): an object of `mod^c_∅(A)` has underlying `𝒪_X`-module of empty
support. -/
theorem support_eq_empty_of_coherentModulesOverSupportedIn_bot {M : SheafOfModules.{u} A}
    (h : AlgebraicGeometry.Scheme.coherentModulesOverSupportedIn α ⊥ M) :
    ((SheafOfModules.restrictScalars α).obj M).support = ∅ :=
  Set.subset_empty_iff.1 (by simpa using h.2)

end Coherent

end SupportSanity

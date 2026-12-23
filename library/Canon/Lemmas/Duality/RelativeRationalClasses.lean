/-
Rational representatives of real relative classes of a pair with homology of finite type, and
their extension to a space in which the pair is embedded.
-/
import Canon.Lemmas.Duality.LocallyConstantFactor
import Canon.Lemmas.Duality.Oriented.PairingCohomology
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.SingularHomology.CycleGenerators

/-!
# Rational representatives of real relative classes

Let `(X, S)` be a pair of spaces whose integral homology is finitely generated.  The real relative
cohomology of a positive degree has finite dimension and every class is a real combination of
classes of rational relative cocycles.  If `S` has a neighbourhood `N` deforming onto it and `X`
is compact, embedded in `V` with the complement of `S` open in `V`, every rational relative
cocycle is, up to a relative coboundary, the restriction of a cocycle of `V` with compact support
off the image of `S`.

## Main results

* `AlgebraicTopology.exists_fg_relativeCycles`.
* `AlgebraicTopology.finiteDimensional_relativeCohomology_real`,
  `AlgebraicTopology.exists_sum_rat_sub_mem_relativeCoboundaries`.
* `AlgebraicTopology.exists_compactSupportCocycle_extending`.
-/

open Set Module CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

section Coefficients

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {q : ℕ}

/-- An additive map of coefficients commutes with the evaluation on chains. -/
theorem linearCombination_comp_addMonoidHom (h : A →+ B) (φ : singularCochain X A q)
    (c : singularChain X q) :
    Finsupp.linearCombination ℤ (h ∘ φ : singularCochain X B q) c =
      h (Finsupp.linearCombination ℤ φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single s a =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_zsmul]
    rfl

/-- An additive map of coefficients commutes with the coboundary. -/
theorem singularCoboundary_comp_addMonoidHom_ringChange (R R' : Type) [CommRing R] [CommRing R'] [Module R A]
    [Module R' B] (h : A →+ B) (φ : singularCochain X A q) :
    singularCoboundary R' X B q (h ∘ φ : singularCochain X B q) =
      (h ∘ singularCoboundary R X A q φ : singularCochain X B (q + 1)) := by
  funext τ
  rw [singularCoboundary_apply_eq_linearCombination, linearCombination_comp_addMonoidHom,
    ← singularCoboundary_apply_eq_linearCombination (R := R)]
  rfl

/-- The real cochain of a rational cochain. -/
abbrev realCochain (φ : singularCochain X ℚ q) : singularCochain X ℝ q :=
  (Rat.castHom ℝ).toAddMonoidHom ∘ φ

end Coefficients

section Generators

variable {S : Set X} {m : ℕ}

/-- The relative cycles of a pair with homology of finite type are, up to chains of the subspace
and boundaries, those of a finitely generated subgroup. -/
theorem exists_fg_relativeCycles {N N' : ℕ} (hX : IsHomologyFinite X N)
    (hS : IsHomologyFinite S N') :
    ∃ G : Submodule ℤ (singularChain X (m + 1)), G.FG ∧ G ≤ relativeCycles X S (m + 1) ∧
      relativeCycles X S (m + 1) ≤ G ⊔ singularChainsIn X S (m + 1) ⊔
        LinearMap.range (singularChainBoundary X (m + 1 + 1)) := by
  classical
  obtain ⟨G₁, hG₁, hG₁c, hgen₁⟩ := hX.exists_fg_cycles (m + 1)
  obtain ⟨G₀, hG₀, hG₀c, hgen₀⟩ := hS.exists_fg_cycles m
  set ι := singularChainPush m (subsetInclusion S)
  set f := singularChainBoundary X (m + 1)
  have hin : ∀ {j : ℕ} (c : singularChain S j),
      singularChainPush j (subsetInclusion S) c ∈ singularChainsIn X S j := fun c => ⟨c, rfl⟩
  obtain ⟨s, hs⟩ : (G₀.map ι ⊓ LinearMap.range f).FG :=
    isNoetherian_submodule.1 (isNoetherian_of_fg_of_noetherian _ (hG₀.map ι)) _ inf_le_left
  have hlift : ∀ y : s, ∃ x, f x = (y : singularChain X m) := fun y =>
    (hs.le (Submodule.subset_span y.2)).2
  choose l hl using hlift
  set G₂ : Submodule ℤ (singularChain X (m + 1)) :=
    Submodule.span ℤ ↑((Finset.univ : Finset s).image l)
  have hmap : G₂.map f = G₀.map ι ⊓ LinearMap.range f := by
    rw [Submodule.map_span, ← hs]
    congr 1
    ext y
    simp [hl]
  refine ⟨G₁ ⊔ G₂, hG₁.sup ⟨_, rfl⟩, sup_le (fun x hx => ?_) fun x hx => ?_, fun z hz => ?_⟩
  · rw [mem_relativeCycles, LinearMap.mem_ker.1 (hG₁c hx)]
    exact Submodule.zero_mem _
  · obtain ⟨c, -, hc⟩ := (hmap.le (Submodule.mem_map_of_mem hx)).1
    have hm : f x ∈ singularChainsIn X S m := by
      rw [← hc]
      exact hin c
    rw [mem_relativeCycles]
    exact hm
  · have hz' : singularChainBoundary X (m + 1) z ∈ singularChainsIn X S (m + 1 - 1) :=
      mem_relativeCycles.1 hz
    obtain ⟨c, hcz⟩ : ∃ c, ι c = f z := hz'
    have hc0 : singularChainBoundary S m c = 0 := by
      apply singularChainPush_injective (m - 1) (f := subsetInclusion S) Subtype.val_injective
      rw [← singularChainBoundary_singularChainPush, map_zero]
      exact (congrArg (singularChainBoundary X m) hcz).trans
        (singularChainBoundary_singularChainBoundary_succ m z)
    obtain ⟨g, hg, b, ⟨w, rfl⟩, hgw⟩ := Submodule.mem_sup.1 (hgen₀ hc0)
    set w' := singularChainPush (m + 1) (subsetInclusion S) w
    have hw : f w' = ι (singularChainBoundary S (m + 1) w) :=
      singularChainBoundary_singularChainPush (m + 1) (subsetInclusion S) w
    have hgf : ι g = f (z - w') := by
      rw [map_sub, hw, ← hcz, ← hgw, map_add, add_sub_cancel_right]
    obtain ⟨y, hy, hyf⟩ : f (z - w') ∈ G₂.map f := by
      rw [hmap]
      exact ⟨⟨g, hg, hgf⟩, LinearMap.mem_range_self f _⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      (hgen₁ (LinearMap.mem_ker.2 (show f (z - w' - y) = 0 by rw [map_sub, hyf, sub_self])))
    have hz' : z = a + y + w' + b := by
      rw [add_right_comm a y, add_right_comm (a + w'), add_right_comm a w', hab]
      abel
    rw [hz']
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.add_mem_sup ha hy) (hin w)) hb

variable {G : Submodule ℤ (singularChain X (m + 1))} (hfg : G.FG)
  (hG : G ≤ relativeCycles X S (m + 1))
  (hgen : relativeCycles X S (m + 1) ≤
    G ⊔ singularChainsIn X S (m + 1) ⊔ LinearMap.range (singularChainBoundary X (m + 1 + 1)))

include hgen in
/-- A real relative cocycle which kills the generators is a relative coboundary. -/
theorem mem_relativeCoboundaries_of_forall_eq_zero {φ : singularCochain X ℝ (m + 1)}
    (hφ : φ ∈ relativeCocycles ℝ X ℝ S (m + 1))
    (h : ∀ g ∈ G, Finsupp.linearCombination ℤ φ g = 0) :
    φ ∈ relativeCoboundaries ℝ X ℝ S (m + 1) := by
  have hφS : IsVanishingOn φ S := mem_relativeCochains_iff_forall.1 (Submodule.mem_inf.1 hφ).1
  have hφd : singularCoboundary ℝ X ℝ (m + 1) φ = 0 :=
    mem_singularCocycles_iff.1 (Submodule.mem_inf.1 hφ).2
  obtain ⟨χ, hχ, hδ⟩ := exists_isVanishingOn_coboundary_eq (R := ℝ) (Module.Baer.of_divisible ℝ)
    (S := S) (φ := φ) fun z hz => by
      obtain ⟨u, hu, b, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hgen hz)
      obtain ⟨g, hg, c, hc, rfl⟩ := Submodule.mem_sup.1 hu
      rw [map_add, map_add, h g hg, hφS.linearCombination_eq_zero hc,
        ← linearCombination_singularCoboundary_eq (R := ℝ), hφd, linearCombination_zero_cochain]
      simp
  exact ⟨χ, mem_relativeCochains_iff_forall.2 hχ, hδ⟩

include hfg hG hgen in
/-- The real relative cohomology has finite dimension. -/
theorem finiteDimensional_relativeCohomology_real :
    FiniteDimensional ℝ (relativeCohomology ℝ X ℝ S (m + 1)) := by
  obtain ⟨s, rfl⟩ := hfg
  let e : relativeCohomology ℝ X ℝ S (m + 1) →ₗ[ℝ] (s → ℝ) := LinearMap.pi fun g =>
    relativeCohomology.evalChain ℝ ℝ (g : singularChain X (m + 1)) (hG (Submodule.subset_span g.2))
  refine FiniteDimensional.of_injective e ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (Submodule.Quotient.mk_eq_zero _).2
    (mem_relativeCoboundaries_of_forall_eq_zero hgen φ.2 fun g hg => ?_)
  refine Submodule.span_induction (fun g hg => congrFun hx ⟨g, hg⟩) (map_zero _)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha => by rw [map_zsmul, ha, zsmul_zero]) hg

include hfg hgen in
/-- A real relative cocycle is, up to a relative coboundary, a real combination of rational
relative cocycles. -/
theorem exists_sum_rat_sub_mem_relativeCoboundaries {φ : singularCochain X ℝ (m + 1)}
    (hφ : φ ∈ relativeCocycles ℝ X ℝ S (m + 1)) :
    ∃ (N : ℕ) (r : Fin N → ℝ) (ψ : Fin N → singularCochain X ℚ (m + 1)),
      (∀ i, IsVanishingOn (ψ i) S ∧ singularCoboundary ℚ X ℚ (m + 1) (ψ i) = 0) ∧
      φ - ∑ i, r i • realCochain (ψ i) ∈ relativeCoboundaries ℝ X ℝ S (m + 1) := by
  have hφS : IsVanishingOn φ S := mem_relativeCochains_iff_forall.1 (Submodule.mem_inf.1 hφ).1
  have hφd : singularCoboundary ℝ X ℝ (m + 1) φ = 0 :=
    mem_singularCocycles_iff.1 (Submodule.mem_inf.1 hφ).2
  obtain ⟨s, rfl⟩ := hfg
  set P : Submodule ℚ ℝ := Submodule.span ℚ ((Finsupp.linearCombination ℤ φ) '' (s : Set _))
  have : FiniteDimensional ℚ P := FiniteDimensional.span_of_finite ℚ (s.finite_toSet.image _)
  let b := Module.finBasis ℚ P
  choose h hh using fun i => LinearMap.exists_extend (b.coord i)
  have hsum : ∀ v ∈ P, ∑ i, (b i : ℝ) * (h i v : ℝ) = v := fun v hv => by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
    rw [Submodule.coe_sum] at h1
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
    rw [SetLike.val_smul, Rat.smul_def, mul_comm,
      show h i v = b.repr ⟨v, hv⟩ i from LinearMap.congr_fun (hh i) ⟨v, hv⟩]
  have hrel : ∀ i, realCochain ((h i).toAddMonoidHom ∘ φ) ∈ relativeCocycles ℝ X ℝ S (m + 1) :=
    fun i => ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => by
      simp [realCochain, hφS σ hσ], mem_singularCocycles_iff.2 (by
        rw [realCochain, singularCoboundary_comp_addMonoidHom_ringChange ℚ ℝ,
          singularCoboundary_comp_addMonoidHom_ringChange ℝ ℚ, hφd]
        funext τ
        simp)⟩
  refine ⟨_, fun i => (b i : ℝ), fun i => (h i).toAddMonoidHom ∘ φ, fun i =>
    ⟨fun σ hσ => by simp [hφS σ hσ], ?_⟩, ?_⟩
  · rw [singularCoboundary_comp_addMonoidHom_ringChange ℝ ℚ, hφd]
    funext τ
    simp
  refine mem_relativeCoboundaries_of_forall_eq_zero hgen
    (Submodule.sub_mem _ hφ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hrel i)))
    fun g hg => ?_
  refine Submodule.span_induction (fun g hg => ?_) (map_zero _)
    (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha => by rw [map_zsmul, ha, zsmul_zero]) hg
  have h2 := hsum _ (Submodule.subset_span ⟨g, hg, rfl⟩)
  rw [← cochainEval_apply (R := ℝ) g, map_sub, map_sum, sub_eq_zero, cochainEval_apply]
  refine h2.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, cochainEval_apply, smul_eq_mul, realCochain, linearCombination_comp_addMonoidHom,
    linearCombination_comp_addMonoidHom]
  rfl

end Generators

section Extension

variable {S N : Set X} {m : ℕ}

/-- A cocycle vanishing on a subset is, up to the coboundary of a cochain vanishing there, one
vanishing on a neighbourhood which deforms onto the subset. -/
theorem exists_isVanishingOn_sub_coboundary_of_deformation (hSN : S ⊆ N) (H : C(unitInterval × N, N))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : X) ∈ S)
    (h1S : ∀ x : N, (x : X) ∈ S → H (1, x) = x) {ψ : singularCochain X ℚ (m + 1)}
    (hψS : IsVanishingOn ψ S) (hψd : singularCoboundary ℚ X ℚ (m + 1) ψ = 0) :
    ∃ η : singularCochain X ℚ m, IsVanishingOn η S ∧
      IsVanishingOn (ψ - singularCoboundary ℚ X ℚ m η) N := by
  let r : C(N, N) := homotopySlice H 1
  let ι := subsetInclusion N
  set ψN := singularCochainMap ℚ ℚ (m + 1) ι ψ
  have hψN : singularCochainMap ℚ ℚ (m + 1) r ψN = 0 := funext fun σ =>
    hψS _ fun t => h1 _
  obtain ⟨η₀, hη₀⟩ : ψN ∈ singularCoboundariesB ℚ N ℚ (m + 1) := by
    rw [← coboundariesOn_univ]
    refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun c _ hc => ?_
    rw [linearCombination_singularCochainMap_eq]
    have hc0 : homotopySlice (ι.comp H) 0 = ι :=
      ContinuousMap.ext fun x => congrArg Subtype.val (h0 x)
    have hc1 : homotopySlice (ι.comp H) 1 = ι.comp r := rfl
    have hψ' : ψ ∈ cocyclesOn (univ : Set X) (m + 1) := by
      rw [mem_cocyclesOn, hψd]
      exact isVanishingOn_zero _ _
    rw [← hc0, ← linearCombination_singularChainPush_eq_of_homotopy (ι.comp H)
      (fun p => mem_univ _) hψ' hc, hc1, singularChainPush_comp,
      ← linearCombination_singularCochainMap_eq (R := ℚ),
      ← linearCombination_singularCochainMap_eq (R := ℚ), hψN, linearCombination_zero_cochain]
  refine ⟨extendByZero N (η₀ - singularCochainMap ℚ ℚ m r η₀), fun σ hσ => ?_, ?_⟩
  · rw [extendByZero_apply_of_mem _ σ fun t => hSN (hσ t)]
    have : singularSimplexMap m r (restrictSimplex σ fun t => hSN (hσ t)) =
        restrictSimplex σ fun t => hSN (hσ t) := SingularSimplex.ext_toMap fun t => by
      rw [toMap_singularSimplexMap]
      exact h1S _ (hσ t)
    exact sub_eq_zero.2 (congrArg η₀ this.symm)
  · refine (isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => ?_
    have hres : singularCochainMap ℚ ℚ m ι (extendByZero N (η₀ - singularCochainMap ℚ ℚ m r η₀)) =
        η₀ - singularCochainMap ℚ ℚ m r η₀ :=
      funext fun σ => extendByZero_singularSimplexMap _ σ
    have h := singularCochainMap_singularCoboundary ℚ ℚ m ι
      (extendByZero N (η₀ - singularCochainMap ℚ ℚ m r η₀))
    rw [hres, map_sub, ← singularCochainMap_singularCoboundary, hη₀, hψN, sub_zero] at h
    exact sub_eq_zero.2 (congrFun h τ).symm

variable [CompactSpace X] {V : Type} [TopologicalSpace V] [T2Space V]

/-- A rational relative cocycle extends, up to a relative coboundary, to a cocycle with compact
support off the subset. -/
theorem exists_compactSupportCocycle_extending (hN : IsOpen N) (hS : IsClosed S) (hSN : S ⊆ N)
    (H : C(unitInterval × N, N)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : X) ∈ S)
    (h1S : ∀ x : N, (x : X) ∈ S → H (1, x) = x) (j : C(X, V)) (hj : Function.Injective j)
    (hjo : IsOpen (j '' Sᶜ)) {ψ : singularCochain X ℚ (m + 1)}
    (hψS : IsVanishingOn ψ S) (hψd : singularCoboundary ℚ X ℚ (m + 1) ψ = 0) :
    ∃ Ψ ∈ compactSupportCocycles (j '' Sᶜ) (m + 1),
      ∃ ζ : singularCochain X ℚ m, IsVanishingOn ζ S ∧
        singularCoboundary ℚ X ℚ m ζ = singularCochainMap ℚ ℚ (m + 1) j Ψ - ψ := by
  obtain ⟨η, hηS, hη⟩ := exists_isVanishingOn_sub_coboundary_of_deformation hSN H h0 h1 h1S hψS hψd
  set ψ' := ψ - singularCoboundary ℚ X ℚ m η
  have hψ'd : singularCoboundary ℚ X ℚ (m + 1) ψ' = 0 := by
    rw [map_sub, hψd, singularCoboundary_sq_apply, sub_zero]
  have hje : Topology.IsClosedEmbedding j := j.continuous.isClosedEmbedding hj
  let e : X ≃ₜ range j := hje.isEmbedding.toHomeomorph
  set Ψ₀ : singularCochain V ℚ (m + 1) :=
    extendByZero (range j) (singularCochainMap ℚ ℚ (m + 1) (e.symm : C(range j, X)) ψ')
  have hΨ₀ : singularCochainMap ℚ ℚ (m + 1) j Ψ₀ = ψ' := funext fun σ => by
    show Ψ₀ (singularSimplexMap (m + 1) j σ) = _
    have h : ∀ t, SingularSimplex.toMap (singularSimplexMap (m + 1) j σ) t ∈ range j :=
      fun t => mem_range_self _
    refine (extendByZero_apply_of_mem _ _ h).trans (congrArg ψ' ?_)
    refine SingularSimplex.ext_toMap fun t => ?_
    rw [toMap_singularSimplexMap]
    exact e.symm_apply_apply _
  have hlift : ∀ {q : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of V)) _⦋q⦌),
      (∀ t, SingularSimplex.toMap σ t ∈ range j) →
        ∃ τ, singularSimplexMap q j τ = σ := fun {q} σ hσ => by
    refine ⟨singularSimplexMap q (e.symm : C(range j, X)) (restrictSimplex σ hσ),
      SingularSimplex.ext_toMap fun t => ?_⟩
    rw [toMap_singularSimplexMap, toMap_singularSimplexMap]
    exact (congrArg Subtype.val (e.apply_symm_apply _)).trans (toMap_restrictSimplex σ hσ t)
  set K := j '' Nᶜ
  have hK : IsCompact K := hN.isClosed_compl.isCompact.image j.continuous
  have hKU : K ⊆ j '' Sᶜ := image_mono (compl_subset_compl.2 hSN)
  have hΨ₀K : IsVanishingOn Ψ₀ Kᶜ := fun σ hσ => by
    by_cases h : ∀ t, SingularSimplex.toMap σ t ∈ range j
    · obtain ⟨τ, rfl⟩ := hlift σ h
      refine (congrFun hΨ₀ τ).trans (hη τ fun t => ?_)
      by_contra ht
      exact hσ t ⟨_, ht, rfl⟩
    · exact dif_neg h
  have hΨ₀U : IsVanishingOn (singularCoboundary ℚ V ℚ (m + 1) Ψ₀) (j '' Sᶜ) := fun σ hσ => by
    obtain ⟨τ, rfl⟩ := hlift σ fun t => image_subset_range _ _ (hσ t)
    have h := congrFun (singularCochainMap_singularCoboundary ℚ ℚ (m + 1) j Ψ₀) τ
    rw [hΨ₀, hψ'd] at h
    exact h
  obtain ⟨Ψ, hΨd, hΨU, hΨK⟩ := exists_isVanishingOn_coboundary_union (R := ℚ) hjo
    hK.isClosed.isOpen_compl Ψ₀ hΨ₀U (hΨ₀K.singularCoboundary ℚ)
  have huniv : j '' Sᶜ ∪ Kᶜ = univ := eq_univ_of_forall fun x =>
    or_iff_not_imp_right.2 fun h => hKU (not_not.1 h)
  rw [huniv, isVanishingOn_univ_iff] at hΨd
  have hΨK' : IsVanishingOn Ψ Kᶜ := by simpa using hΨK.add hΨ₀K
  refine ⟨Ψ, ⟨⟨K, hK, hKU, hΨK'⟩, hΨd⟩, ?_⟩
  set D := singularCochainMap ℚ ℚ (m + 1) j Ψ - ψ'
  have hDS : IsVanishingOn D Sᶜ := fun σ hσ => by
    have h : (Ψ - Ψ₀) (singularSimplexMap (m + 1) j σ) = 0 :=
      hΨU _ fun t => ⟨_, hσ t, rfl⟩
    show Ψ _ - ψ' σ = 0
    rwa [← hΨ₀]
  have hDN : IsVanishingOn D N := fun σ hσ => by
    have h : Ψ (singularSimplexMap (m + 1) j σ) = 0 := hΨK' _ fun t ⟨x, hx, hxt⟩ =>
      hx (hj hxt ▸ hσ t)
    show Ψ _ - ψ' σ = 0
    rw [h, hη σ hσ, sub_zero]
  have hDd : singularCoboundary ℚ X ℚ (m + 1) D = 0 := by
    rw [map_sub, ← singularCochainMap_singularCoboundary, hΨd, map_zero, hψ'd, sub_zero]
  obtain ⟨ζ, hζN, -, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℚ) hN
    hS.isOpen_compl D hDN hDS (by rw [hDd]; exact isVanishingOn_zero _ _)
  have hcov : N ∪ Sᶜ = univ := eq_univ_of_forall fun x => (em (x ∈ S)).imp (fun h => hSN h) id
  rw [hcov, isVanishingOn_univ_iff, sub_eq_zero] at hζ
  refine ⟨ζ - η, (hζN.mono hSN).sub hηS, ?_⟩
  rw [map_sub, ← hζ, sub_sub, sub_add_cancel]

end Extension

end AlgebraicTopology
